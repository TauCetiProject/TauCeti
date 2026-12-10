/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LowerExponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Pseudodifferential operators between vector bundles on the `H^{s,p}` scale

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be a classical
pseudodifferential operator of order `m` (`TauCeti.sectionClassicalPseudodifferentialOperators`).
Its transpose `T ↦ T ∘ P` (`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`) acts on the real
functionals `T` on the bundle tests of `F`, for instance on distributional sections of a bundle.

On a compact manifold the `Lᵖ` Bessel-potential spaces `H^{s,p}` of such functionals are those of
square chart partitions (`TauCeti.SquareChartPartition.besselPotentialSpace`): a functional is
`H^{s,p}` with respect to a square chart partition when its localizations in the charts of the
partition, along a basis of the model fibre, lie in the Euclidean spaces `H^{s,p}(ℝⁿ, ℂ)`. For
`1 < p < ∞` this does not depend on the partition. This file proves that the transpose loses `m`
orders on this scale, for every real `s` and `1 < p < ∞`:

* `TauCeti.SquareChartPartition.MemBesselPotential.sectionPseudodifferentialDualCLM`: if `T` is
  `H^{s,p}` with respect to a square chart partition `A` of `F`, then `T ∘ P` is `H^{s - m,p}`
  with respect to any square chart partition `B` of `E`;
* `TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialDualCLM`: the transpose as
  a bounded operator `H^{s,p}(A) → H^{s - m,p}(B)` between the Bessel-potential spaces of the two
  partitions;
* `TauCeti.SquareChartPartition.MemSobolev.sectionPseudodifferentialDualCLM`: the case `p = 2`, on
  the Sobolev scale `H^s` of square chart partitions.

Membership in `H^{s,p}` with respect to a square chart partition is local `H^{s,p}` regularity at
every point (`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`),
and the transpose shifts local regularity point by point
(`TauCeti.BundleTest.IsLocallyMemSobolevAt.sectionPseudodifferentialDualCLM`). The transpose is a
bounded operator by the closed graph theorem, since the represented functional, tested on each
bundle test, depends continuously on an element of either Bessel-potential space. For `1 ≤ p ≤ ∞`
and the Besov scale `B^s_{p,q}` this is
`TauCeti.SquareChartPartition.besovSectionPseudodifferentialDualCLM`.

If `P` is elliptic, the order shift is exact. On a σ-compact manifold, for instance a compact one,
`P` has a parametrix `Q` of order `-m` with `P ∘ Q - 1` of every order `-N`
(`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`),
so `T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`. Since every functional has some finite `H^{r,p}` order near
each point (`TauCeti.BundleTest.exists_forall_isLocallyMemSobolevAt`), the second term is as
regular as needed there, and:

* `TauCeti.IsSectionClassicalElliptic.isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM`:
  if `T ∘ P` is `H^{s - m,p}` near a point, then `T` is `H^{s,p}` near that point.

On a compact manifold, where square chart partitions exist (a finite family of compactly supported
cutoffs whose squares sum to `1` forces the manifold to be compact), this gives:

* `TauCeti.SquareChartPartition.memBesselPotential_sectionPseudodifferentialDualCLM_iff`: `T` is
  `H^{s,p}` with respect to `A` exactly when `T ∘ P` is `H^{s - m,p}` with respect to `B`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (3.1)–(3.8) (the `H^{s,p}` estimates and elliptic regularity), and Lecture I, §8 (operators on
  manifolds).
* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, §7.2 (function spaces on
  manifolds, defined through charts and a partition of unity).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions ENNReal CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

open BundleTest

/-! ### Elliptic regularity -/

namespace IsSectionClassicalElliptic

variable [SigmaCompactSpace M] {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Local `H^{s,p}` elliptic regularity between bundles.** On a σ-compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`1 < p < ∞`. If the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is
`H^{s - m,p}` near a point `x`, then `T` is `H^{s,p}` near `x`. -/
theorem isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M}
    (h : IsLocallyMemSobolevAt (s - m) p (sectionPseudodifferentialDualCLM P hP T) x) :
    IsLocallyMemSobolevAt s p T x := by
  obtain ⟨Q, hQ, hQN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  -- `T` has a finite `H^{r,p}` order `r` near `x`.
  obtain ⟨r, hr⟩ := exists_forall_isLocallyMemSobolevAt hp hp_top T (isCompact_singleton (x := x))
  have hR := (hQN ⌈s - r⌉₊).1
  -- `T = (T ∘ P) ∘ Q - T ∘ (P ∘ Q - 1)`.
  rw [eq_sectionPseudodifferentialDualCLM_comp_sub hP hQ hR T]
  refine .sub hp hp_top ?_ ?_
  · -- `Q` has order `-m`, so `(T ∘ P) ∘ Q` gains back the `m` orders.
    simpa using h.sectionPseudodifferentialDualCLM hQ hp hp_top
  · -- `P ∘ Q - 1` has order `-⌈s - r⌉₊`, so `T ∘ (P ∘ Q - 1)` is `H^{s,p}` near `x`.
    refine ((hr x (mem_singleton x)).sectionPseudodifferentialDualCLM hR hp hp_top).of_le ?_
    have := Nat.le_ceil (s - r)
    linarith

/-- **Elliptic operators between bundles shift local `H^{s,p}` regularity exactly.** On a
σ-compact manifold, for an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
order `m` and `1 < p < ∞`, the transpose `T ∘ P` of a functional `T` on the bundle tests of `F` is
`H^{s - m,p}` near a point exactly when `T` is `H^{s,p}` there. -/
theorem isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} {x : M} :
    IsLocallyMemSobolevAt (s - m) p (sectionPseudodifferentialDualCLM P hP T) x ↔
      IsLocallyMemSobolevAt s p T x :=
  ⟨hPe.isLocallyMemSobolevAt_of_sectionPseudodifferentialDualCLM hP hp hp_top,
    fun h ↦ h.sectionPseudodifferentialDualCLM hP hp hp_top⟩

end IsSectionClassicalElliptic

namespace SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Mapping

variable [SigmaCompactSpace M]

/-- **`H^{s,p}` mapping of pseudodifferential operators between bundles.** Let `A` and `B` be
square chart partitions of `F` and `E`, which exist on every compact manifold, and let
`1 < p < ∞`. If a functional `T` on the bundle tests of `F` is `H^{s,p}` with respect to `A`, then
its transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is
`H^{s - m,p}` with respect to `B`. -/
theorem MemBesselPotential.sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential (s - m) p (sectionPseudodifferentialDualCLM P hP T) :=
  (B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).2 fun x ↦
    ((A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).1 hT x
      ).sectionPseudodifferentialDualCLM hP hp hp_top

/-- **`H^s` mapping of pseudodifferential operators between bundles.** If a functional `T` on the
bundle tests of `F` is `H^s` with respect to a square chart partition `A` of `F`, then its
transpose `T ∘ P` by a classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` is
`H^{s - m}` with respect to any square chart partition `B` of `E`. -/
theorem MemSobolev.sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} (hT : A.MemSobolev s T) :
    B.MemSobolev (s - m) (sectionPseudodifferentialDualCLM P hP T) :=
  B.memBesselPotential_two_iff_memSobolev.1 <|
    (A.memBesselPotential_two_iff_memSobolev.2 hT).sectionPseudodifferentialDualCLM A B hP
      (by norm_num) (by simp)

variable (s p)

/-- The transpose by `P` of an element of the Bessel-potential space `H^{s,p}` of `A`, as an
element of the Bessel-potential space `H^{s - m,p}` of `B`, as a linear map. -/
private def besselPotentialSectionPseudodifferentialDualLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace (s - m) p :=
  (B.besselPotentialSpaceEquiv (s - m) p).symm.toLinearMap ∘ₗ LinearMap.codRestrict _
    ((sectionPseudodifferentialDualCLM P hP).toLinearMap ∘ₗ
      A.besselPotentialToDistribution s p) fun u ↦
    (B.mem_memBesselPotentialSubmodule (s - m) p).2
      ((A.memBesselPotential_besselPotentialToDistribution u).sectionPseudodifferentialDualCLM A B
        hP hp hp_top)

private theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution (s - m) p
        (besselPotentialSectionPseudodifferentialDualLinearMap A B s p hP hp hp_top u) =
      sectionPseudodifferentialDualCLM P hP (A.besselPotentialToDistribution s p u) := by
  simp [besselPotentialSectionPseudodifferentialDualLinearMap]

/-- **The transpose of a pseudodifferential operator between Bessel-potential spaces of
distributional sections.** For square chart partitions `A` of `F` and `B` of `E`, a classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` and `1 < p < ∞`, the transpose
`T ↦ T ∘ P` is a bounded operator from the Bessel-potential space `H^{s,p}` of `A` to the
Bessel-potential space `H^{s - m,p}` of `B`, for every real `s`: the element it assigns to `u`
represents the transpose by `P` of the functional represented by `u`. -/
def besselPotentialSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace (s - m) p :=
  -- The represented functional, tested on each bundle test, depends continuously on an element of
  -- either Bessel-potential space, so the graph is closed.
  ⟨besselPotentialSectionPseudodifferentialDualLinearMap A B s p hP hp hp_top,
    (besselPotentialSectionPseudodifferentialDualLinearMap A B s p hP hp hp_top
      ).continuous_of_injective_comp_eq
      (continuous_pi fun Φ ↦ A.continuous_besselPotentialToDistribution_apply s p
        (sectionPseudodifferentialCLM P hP Φ))
      (continuous_pi (B.continuous_besselPotentialToDistribution_apply (s - m) p))
      (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective) fun u ↦ by
        ext Φ
        simp [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualLinearMap]⟩

variable {s p}

/-- The element of `H^{s - m,p}` of `B` obtained from `u` represents the transpose by `P` of the
functional represented by `u`. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution (s - m) p
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u) =
      sectionPseudodifferentialDualCLM P hP (A.besselPotentialToDistribution s p u) :=
  besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualLinearMap A B s p hP
    hp hp_top u

/-- The transpose sends the tuple of localizations of `T` with respect to `A` to the tuple of
localizations of `T ∘ P` with respect to `B`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialDualCLM_ofMemBesselPotential
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ}
    (hT : A.MemBesselPotential s p T) :
    A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top
        (A.ofMemBesselPotential hT) =
      B.ofMemBesselPotential (hT.sectionPseudodifferentialDualCLM A B hP hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The transpose of a pseudodifferential operator between bundles commutes with the inclusions
`H^{s,p} ⊆ H^{r,p}`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialDualCLM_besselPotentialInclusion
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {r : ℝ} (h : r ≤ s) (u : A.besselPotentialSpace s p) :
    A.besselPotentialSectionPseudodifferentialDualCLM B r p hP hp hp_top
        (A.besselPotentialInclusion h u) =
      B.besselPotentialInclusion (sub_le_sub_right h m)
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- The transpose of a pseudodifferential operator between bundles commutes with the inclusions
`H^{s,p} ⊆ H^{s,q}`, for `1 < q ≤ p < ∞`. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialDualCLM_besselPotentialExponentInclusion
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq (ne_top_of_le_ne_top hp_top hqp)
        (A.besselPotentialExponentInclusion s hq hp_top hqp u) =
      B.besselPotentialExponentInclusion (s - m) hq hp_top hqp
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP (hq.trans_le hqp) hp_top u) :=
  B.besselPotentialToDistribution_injective (by simp)

/-- **The parametrix identity on the `H^{s,p}` scale.** Let `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` be classical pseudodifferential operators of orders `m` and `m'`. For `u` in the
Bessel-potential space `H^{s,p}` of `A`, the element `(u ∘ P) ∘ Q - u`, read in `H^{s,p}(A)`,
represents the transpose of the functional represented by `u` by `P ∘ Q - 1`. -/
theorem besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM_comp_sub
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m' r : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hR : P ∘ₗ Q - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators r) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (h : s ≤ s - m - m') (u : A.besselPotentialSpace s p) :
    A.besselPotentialToDistribution s p (A.besselPotentialInclusion h
        (B.besselPotentialSectionPseudodifferentialDualCLM A (s - m) p hQ hp hp_top
          (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u)) - u) =
      sectionPseudodifferentialDualCLM _ hR (A.besselPotentialToDistribution s p u) := by
  simpa using sub_eq_iff_eq_add'.2 (eq_sub_iff_add_eq.1
    (eq_sectionPseudodifferentialDualCLM_comp_sub hP hQ hR (A.besselPotentialToDistribution s p u))
    ).symm

section Congr

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) W F)
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) V E)

/-- The transpose of a pseudodifferential operator between bundles commutes with the
identifications `TauCeti.SquareChartPartition.besselPotentialSpaceCongr` of the `H^{s,p}` spaces
of two partitions. -/
@[simp]
theorem besselPotentialSectionPseudodifferentialDualCLM_besselPotentialSpaceCongr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hP hp hp_top
        (A.besselPotentialSpaceCongr A' s hp hp_top u) =
      B.besselPotentialSpaceCongr B' (s - m) hp hp_top
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u) :=
  B'.besselPotentialToDistribution_injective (by simp)

end Congr

end Mapping

/-- On a compact manifold, the pairing of the transpose `T ∘ P` with a smooth section `v` of `E` is
the pairing of `T` with `P v`: `(T ∘ P)(v) = T(P v)`. -/
theorem besselPotentialPairing_besselPotentialSectionPseudodifferentialDualCLM [CompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (T : A.besselPotentialSpace s p) :
    B.besselPotentialPairing (s - m) p v
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top T) =
      A.besselPotentialPairing s p (P v) T := by
  have hPv : sectionPseudodifferentialCLM P hP (ofCompactSpace _ V E v) =
      ofCompactSpace _ W F (P v) :=
    BundleTest.ext fun x ↦ by simp
  simp [hPv]

/-- **`H^{s,p}` elliptic regularity between bundles.** On a compact manifold, let `A` and `B` be
square chart partitions of `F` and `E`, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m`, and let `1 < p < ∞`. A functional `T` on the bundle tests
of `F` is `H^{s,p}` with respect to `A` exactly when its transpose `T ∘ P` is `H^{s - m,p}` with
respect to `B`.

Only σ-compactness of `M` is assumed, as for the local statement
(`IsSectionClassicalElliptic.isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff`), but a
square chart partition has finitely many compactly supported cutoffs whose squares sum to `1`, so it
exists only when `M` is compact. -/
theorem memBesselPotential_sectionPseudodifferentialDualCLM_iff [SigmaCompactSpace M]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} :
    B.MemBesselPotential (s - m) p (sectionPseudodifferentialDualCLM P hP T) ↔
      A.MemBesselPotential s p T := by
  simp only [memBesselPotential_iff_forall_isLocallyMemSobolevAt _ hp hp_top,
    hPe.isLocallyMemSobolevAt_sectionPseudodifferentialDualCLM_iff hP hp hp_top]

end SquareChartPartition

end TauCeti
