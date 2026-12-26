/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.BundleDistribution
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Besov.BundleDistribution
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Invertible pseudodifferential operators between function spaces of distributional sections

Let `E` and `F` be smooth complex vector bundles of finite rank over a σ-compact manifold `M`
modelled on `ℝⁿ`, `n ≠ 0`, and let `P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be mutually inverse
classical pseudodifferential operators of orders `m` and `-m`. On a compact manifold the order of
the inverse is automatic when `P` is elliptic
(`mem_sectionClassicalPseudodifferentialOperators_of_comp_eq_id`, in the namespace
`TauCeti.IsSectionClassicalElliptic`).
The actions of `P` and `Q` on distributional sections are then mutually inverse as well, and since
each loses its order of regularity and no more, `P` is an isomorphism of Banach spaces

* `H^{s,p}(E) ≃ H^{t,p}(F)` for `m = s - t` and `1 < p < ∞`
  (`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialEquiv`);
* `B^s_{p,q}(E) ≃ B^t_{p,q}(F)` for `m = s - t` and `1 ≤ p, q ≤ ∞`
  (`TauCeti.SquareChartPartition.besovSectionPseudodifferentialEquiv`), in particular
  `𝒞^s(E) ≃ 𝒞^t(F)` on the Hölder–Zygmund spaces, `p = q = ∞`;
* `b^s_{p,∞}(E) ≃ b^t_{p,∞}(F)` for `m = s - t` and `1 ≤ p ≤ ∞`, on the little Besov spaces
  (`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialEquiv`).

The spaces are those of distributional sections defined by square chart partitions `A` and `B` of
the dual-density bundles of `E` and `F`. The orders are written `s - t` and `t - s` in terms of the
two regularity exponents, so that the inverse isomorphism is the same construction with `P` and `Q`
exchanged.

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (the inverse of an elliptic operator on a compact manifold is pseudodifferential).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` scale).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (Besov spaces on manifolds).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold ENNReal CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [∀ x, IsTopologicalAddGroup (F x)]
  [∀ x, ContinuousSMul ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

namespace SquareChartPartition

open BundleTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (V →L[ℝ] ℝ)
    (fun x ↦ E x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (W →L[ℝ] ℝ)
    (fun x ↦ F x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {s t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hP : P ∈ sectionClassicalPseudodifferentialOperators (s - t))
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (t - s))
  (hQP : Q ∘ₗ P = LinearMap.id) (hPQ : P ∘ₗ Q = LinearMap.id)

/-! ### Bessel-potential spaces -/

section BesselPotential

variable (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))

/-- **Invertible pseudodifferential operators are isomorphisms on the `H^{s,p}` scale.** Let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be mutually inverse classical pseudodifferential operators
of orders `s - t` and `t - s`, for real `s` and `t`, and let `A` and `B` be square chart partitions
of the dual-density bundles of `E` and `F`. For `1 < p < ∞`, the action of `P` on distributional
sections is an isomorphism from the Bessel-potential space `H^{s,p}` of `A` to the Bessel-potential
space `H^{t,p}` of `B`. Its inverse is the action of `Q`. -/
def besselPotentialSectionPseudodifferentialEquiv :
    A.besselPotentialSpace s p ≃L[ℝ] B.besselPotentialSpace t p :=
  .ofContinuousLinearMap
    (B.besselPotentialInclusion (sub_sub_cancel s t).ge ∘L
      A.besselPotentialSectionPseudodifferentialCLM B s p hP hp hp_top)
    (A.besselPotentialInclusion (sub_sub_cancel t s).ge ∘L
      B.besselPotentialSectionPseudodifferentialCLM A t p hQ hp hp_top)
    (ContinuousLinearMap.ext fun u ↦ B.besselPotentialToDistribution_injective <| by
      simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id hQ hP hPQ])
    (ContinuousLinearMap.ext fun u ↦ A.besselPotentialToDistribution_injective <| by
      simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id hP hQ hQP])

/-- The isomorphism `H^{s,p}(A) ≃ H^{t,p}(B)` given by `P` sends the element representing `u` to
the element representing `P u`. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialEquiv
    (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution t p
        (A.besselPotentialSectionPseudodifferentialEquiv B hP hQ hQP hPQ hp hp_top u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besselPotentialToDistribution s p u) := by
  simp [besselPotentialSectionPseudodifferentialEquiv]

/-- The isomorphism `H^{s,p}(A) ≃ H^{t,p}(B)` given by `P` sends the element of `H^{s,p}(A)` built
from a distributional section `u` to the element of `H^{t,p}(B)` built from `P u`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialEquiv_ofMemBesselPotential
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemBesselPotential s p u) :
    A.besselPotentialSectionPseudodifferentialEquiv B hP hQ hQP hPQ hp hp_top
        (A.ofMemBesselPotential hu) =
      B.ofMemBesselPotential ((hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP hp
        hp_top).of_le (sub_sub_cancel s t).ge) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The inverse of the isomorphism `H^{s,p}(A) ≃ H^{t,p}(B)` given by `P` is the isomorphism given
by the inverse `Q` of `P`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialEquiv_symm :
    (A.besselPotentialSectionPseudodifferentialEquiv B hP hQ hQP hPQ hp hp_top).symm =
      B.besselPotentialSectionPseudodifferentialEquiv A hQ hP hPQ hQP hp hp_top :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

end BesselPotential

/-! ### Besov spaces -/

section Besov

variable (φ : ContDiffBump (0 : CoordinateSpace n)) {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Invertible pseudodifferential operators are isomorphisms on the Besov scale.** Let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be mutually inverse classical pseudodifferential operators
of orders `s - t` and `t - s`, for real `s` and `t`, and let `A` and `B` be square chart partitions
of the dual-density bundles of `E` and `F`. For `1 ≤ p, q ≤ ∞`, the action of `P` on distributional
sections is an isomorphism from the Besov space `B^s_{p,q}` of `A` to the Besov space `B^t_{p,q}` of
`B`. Its inverse is the action of `Q`. For `p = q = ∞` it is an isomorphism `𝒞^s ≃ 𝒞^t` of
Hölder–Zygmund spaces. -/
def besovSectionPseudodifferentialEquiv :
    A.besovSpace φ s p q ≃L[ℝ] B.besovSpace φ t p q :=
  .ofContinuousLinearMap
    (B.besovInclusion φ p (sub_sub_cancel s t).ge le_rfl ∘L
      A.besovSectionPseudodifferentialCLM B φ s p q hP)
    (A.besovInclusion φ p (sub_sub_cancel t s).ge le_rfl ∘L
      B.besovSectionPseudodifferentialCLM A φ t p q hQ)
    (ContinuousLinearMap.ext fun u ↦ B.besovToDistribution_injective φ <| by
      simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id hQ hP hPQ])
    (ContinuousLinearMap.ext fun u ↦ A.besovToDistribution_injective φ <| by
      simp [extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id hP hQ hQP])

/-- The isomorphism `B^s_{p,q}(A) ≃ B^t_{p,q}(B)` given by `P` sends the element representing `u` to
the element representing `P u`. -/
@[simp]
theorem besovToDistribution_besovSectionPseudodifferentialEquiv (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ t p q (A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ u) =
      (sectionPseudodifferentialCLM P hP).extendBundleDistributionCLM
        (A.besovToDistribution φ s p q u) := by
  simp [besovSectionPseudodifferentialEquiv]

/-- The isomorphism `B^s_{p,q}(A) ≃ B^t_{p,q}(B)` given by `P` sends the element of `B^s_{p,q}(A)`
built from a distributional section `u` to the element of `B^t_{p,q}(B)` built from `P u`. -/
@[simp]
theorem besovSectionPseudodifferentialEquiv_ofMemBesov
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemBesov φ s p q u) :
    A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ (A.ofMemBesov φ hu) =
      B.ofMemBesov φ ((hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP).mono
        (sub_sub_cancel s t).ge le_rfl) :=
  B.besovToDistribution_injective φ (by simp)

/-- The inverse of the isomorphism `B^s_{p,q}(A) ≃ B^t_{p,q}(B)` given by `P` is the isomorphism
given by the inverse `Q` of `P`. -/
@[simp]
theorem besovSectionPseudodifferentialEquiv_symm :
    (A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ (p := p) (q := q)).symm =
      B.besovSectionPseudodifferentialEquiv A hQ hP hPQ hQP φ :=
  ContinuousLinearEquiv.symm_ofContinuousLinearMap _ _ _ _

/-! ### Little Besov spaces -/

/-- The isomorphism `B^s_{p,∞}(A) ≃ B^t_{p,∞}(B)` given by an invertible pseudodifferential operator
identifies the little Besov spaces `b^s_{p,∞}` and `b^t_{p,∞}`. -/
@[simp]
theorem besovSectionPseudodifferentialEquiv_mem_littleBesovSpace_iff
    {u : A.besovSpace φ s p ∞} :
    A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ u ∈ B.littleBesovSpace φ t p ↔
      u ∈ A.littleBesovSpace φ s p := by
  rw [B.mem_littleBesovSpace_iff_memLittleBesov, A.mem_littleBesovSpace_iff_memLittleBesov,
    besovToDistribution_besovSectionPseudodifferentialEquiv]
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · simpa [extendBundleDistributionCLM_sectionPseudodifferentialCLM_of_comp_eq_id hP hQ hQP] using
      hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM A hQ
  · simpa using hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP

/-- **Invertible pseudodifferential operators are isomorphisms on the little Besov scale.** Let
`P : Γ(E) → Γ(F)` and `Q : Γ(F) → Γ(E)` be mutually inverse classical pseudodifferential operators
of orders `s - t` and `t - s`, for real `s` and `t`. For `1 ≤ p ≤ ∞`, the isomorphism
`B^s_{p,∞}(A) ≃ B^t_{p,∞}(B)` given by `P`
(`TauCeti.SquareChartPartition.besovSectionPseudodifferentialEquiv`) restricts to an isomorphism
`b^s_{p,∞}(A) ≃ b^t_{p,∞}(B)` of little Besov spaces. For `p = ∞` it is an isomorphism `c^s ≃ c^t`
of little Hölder–Zygmund spaces. -/
def littleBesovSectionPseudodifferentialEquiv :
    A.littleBesovSpace φ s p ≃L[ℝ] B.littleBesovSpace φ t p :=
  .ofSubmodules (A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ) _ _ <|
    Submodule.map_equiv_eq_iff.2 fun _ ↦
      A.besovSectionPseudodifferentialEquiv_mem_littleBesovSpace_iff B hP hQ hQP hPQ φ

/-- On the little Besov space, the isomorphism given by `P` is that on the Besov space
`B^s_{p,∞}`. -/
@[simp]
theorem coe_littleBesovSectionPseudodifferentialEquiv_apply (u : A.littleBesovSpace φ s p) :
    (A.littleBesovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ u : B.besovSpace φ t p ∞) =
      A.besovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ u :=
  ContinuousLinearEquiv.ofSubmodules_apply _ _ u

/-- The isomorphism `b^s_{p,∞}(A) ≃ b^t_{p,∞}(B)` given by `P` sends the element of `b^s_{p,∞}(A)`
built from a distributional section `u` to the element of `b^t_{p,∞}(B)` built from `P u`. -/
@[simp]
theorem littleBesovSectionPseudodifferentialEquiv_ofMemLittleBesov
    {u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E} (hu : A.MemLittleBesov φ s p u) :
    A.littleBesovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ (A.ofMemLittleBesov φ hu) =
      B.ofMemLittleBesov φ ((hu.extendBundleDistributionCLM_sectionPseudodifferentialCLM B hP).mono
        (sub_sub_cancel s t).ge) :=
  Subtype.ext <| by
    rw [coe_littleBesovSectionPseudodifferentialEquiv_apply, coe_ofMemLittleBesov,
      coe_ofMemLittleBesov, besovSectionPseudodifferentialEquiv_ofMemBesov]

/-- The inverse of the isomorphism `b^s_{p,∞}(A) ≃ b^t_{p,∞}(B)` given by `P` is the isomorphism
given by the inverse `Q` of `P`. -/
@[simp]
theorem littleBesovSectionPseudodifferentialEquiv_symm :
    (A.littleBesovSectionPseudodifferentialEquiv B hP hQ hQP hPQ φ (p := p)).symm =
      B.littleBesovSectionPseudodifferentialEquiv A hQ hP hPQ hQP φ :=
  ContinuousLinearEquiv.ext <| funext fun u ↦ Subtype.ext <| by
    rw [coe_littleBesovSectionPseudodifferentialEquiv_apply,
      ← besovSectionPseudodifferentialEquiv_symm]
    exact ContinuousLinearEquiv.ofSubmodules_symm_apply _ _ u

end Besov

end SquareChartPartition

end TauCeti
