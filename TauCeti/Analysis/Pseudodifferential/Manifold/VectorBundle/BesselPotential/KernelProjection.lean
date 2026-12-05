/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Cokernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.IntegralInner
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Normed.Operator.ClosedRange
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.SquareChartPartition

/-!
# The kernel projection of an elliptic operator on the `H^{s,p}` scale

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles with
finite-dimensional model fibres whose fibres carry real inner products forming smooth Riemannian
metrics, preserved by multiplication by `i`. Let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`) and
`Q : Γ(F) → Γ(E)` a formal adjoint of `P` for `μ` and these metrics (`LinearMap.IsFormalAdjoint`).

For `1 < p < ∞` the transpose `T ↦ T ∘ P` is a Fredholm operator from the Bessel-potential space
`H^{s,p}(A)` of a square chart partition `A` of `F` to `H^{s - m,p}(B)`, for every real `s`
(`TauCeti.IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialDualCLM`).
Through `μ` and the fibre metric a smooth section `f` of `F` is the functional
`φ ↦ ∫ ⟪f, φ⟫ dμ` on the tests of `F` (`TauCeti.BundleTest.integralInnerL`), and the transpose of
`P` sends it to the functional of `Q f`
(`TauCeti.BundleTest.sectionPseudodifferentialDualCLM_integralInnerL`): the transpose of `P` is the
extension of `Q` to `H^{s,p}`. This file proves for it the results that hold for the extension of
an elliptic operator to the `L²` Sobolev scale in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection`.

* **The kernel is the smooth kernel.** An element of `H^{s,p}(A)` is annihilated by the transpose
  of `P` exactly when it is the functional of a smooth solution `v` of `Q v = 0`
  (`besselPotentialSectionPseudodifferentialDualCLM_eq_zero_iff` in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
  Conversely the functional of every such `v` lies in `H^{s,p}(A)`, for every `s`
  (`TauCeti.IsSectionClassicalElliptic.memBesselPotential_integralInnerL`), by elliptic regularity,
  since its transpose vanishes.
* **The `L²`-orthogonal complement.** On a compact manifold every smooth section `v` of `F` is a
  test, so elements `u` of `H^{s,p}(A)` pair with it, `⟨u, v⟩ = u(v)`
  (`TauCeti.SquareChartPartition.besselPotentialPairing`); on the functional of a smooth `f` this
  is `∫ ⟪f, v⟫ dμ`. The kernel of the transpose and the elements with `⟨u, v⟩ = 0` for every
  smooth solution `v` of `Q v = 0` are **topological complements** in `H^{s,p}(A)`
  (`isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM` in the namespace
  `TauCeti.IsSectionClassicalElliptic`).
* **The elliptic estimate without lower-order term.** On this complement,
  `‖u‖_{H^{s,p}} ≤ C ‖u ∘ P‖_{H^{s - m,p}}`
  (`exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_of_pairing_eq_zero` in
  the namespace `TauCeti.IsSectionClassicalElliptic`), since the transpose has closed range. On
  all of `H^{s,p}(A)` a lower-order term is needed: on the circle `d/dx` kills the constants.
* **The kernel projection.** The resulting continuous projection of `H^{s,p}(A)` onto the kernel
  (`Submodule.projectionL`) sends the functional of a smooth section `f` to the functional of its
  `L²`-orthogonal projection `w` onto the kernel of `Q`, characterized by `Q w = 0` and
  `∫ ⟪f, v⟫ dμ = ∫ ⟪w, v⟫ dμ` for every smooth solution `v` of `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_projectionL_eq_integralInnerL`), and the projections
  agree along the inclusions `H^{s,p}(A) ⊆ H^{r,p}(A)`
  (`TauCeti.IsSectionClassicalElliptic.besselPotentialInclusion_projectionL`).

## The argument

The functionals of the smooth solutions of `Q v = 0` form a finite-dimensional subspace of
`H^{s,p}(A)` (`TauCeti.IsSectionClassicalElliptic.finiteDimensional_ker_of_isFormalAdjoint`), on
which the pairing is nondegenerate, since `⟨v, v⟩ = ∫ ‖v‖² dμ`. So it is a topological complement
of the elements orthogonal to it (`TauCeti.isTopCompl_map_iInf_ker`). It lies in the kernel of the
transpose, and the kernel meets the orthogonal elements only in `0`: on smooth sections
`Γ(F) = P Γ(E) ⊕ ker Q`
(`TauCeti.IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint`), and an element of the
kernel vanishes on `P Γ(E)`, while an orthogonal element vanishes on `ker Q`. Hence it is the
kernel.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the orthogonal complement of the kernel of an elliptic operator on a compact manifold).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` estimates for elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal RealInnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [FiberBundle W F] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι : Type*} [Fintype ι]

namespace SquareChartPartition

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The pairing of `H^{s,p}` with smooth sections.** On a compact manifold every smooth section
`v` of `F` is a bundle test, and evaluating the functional represented by an element of `H^{s,p}(A)`
at `v` is a continuous linear functional on `H^{s,p}(A)`. On the element representing the `L²`
pairing with a smooth section `f` it is `∫ ⟪f, v⟫ dμ`
(`TauCeti.SquareChartPartition.besselPotentialPairing_of_eq_integralInnerL`). -/
def besselPotentialPairing (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    A.besselPotentialSpace s p →L[ℝ] ℝ where
  toFun u := A.besselPotentialToDistribution s p u (BundleTest.ofCompactSpace _ W F v)
  map_add' u u' := by simp
  map_smul' c u := by simp
  cont := A.continuous_besselPotentialToDistribution_apply s p _

variable {s p}

@[simp]
theorem besselPotentialPairing_apply (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialPairing s p v u =
      A.besselPotentialToDistribution s p u (BundleTest.ofCompactSpace _ W F v) :=
  (rfl)

/-- On the element of `H^{s,p}(A)` representing the `L²` pairing with a smooth section `f`, the
pairing with a smooth section `v` is `∫ ⟪f, v⟫ dμ`. -/
theorem besselPotentialPairing_of_eq_integralInnerL [IsContMDiffRiemannianBundle
      𝓘(ℝ, CoordinateSpace n) ∞ W F] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    [IsLocallyFiniteMeasure μ] {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {u : A.besselPotentialSpace s p}
    (hu : A.besselPotentialToDistribution s p u = BundleTest.integralInnerL μ f)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    A.besselPotentialPairing s p v u = ∫ x, ⟪f x, v x⟫ ∂μ := by
  simp [hu, BundleTest.integralInnerL_apply]

end SquareChartPartition

/-! ### Elliptic operators -/

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

/-- **The transpose of an operator extends its formal adjoint.** If `Q` is a formal adjoint of `P`
for `μ` and the fibre metrics, the transpose by `P` of the `L²` pairing with a smooth section `v`
of `F` is the `L²` pairing with `Q v`. -/
theorem BundleTest.sectionPseudodifferentialDualCLM_integralInnerL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    BundleTest.sectionPseudodifferentialDualCLM P hP (BundleTest.integralInnerL μ v) =
      BundleTest.integralInnerL μ (Q v) := by
  ext ψ
  rw [BundleTest.sectionPseudodifferentialDualCLM_apply, BundleTest.integralInnerL_apply,
    BundleTest.integralInnerL_apply]
  simp_rw [BundleTest.sectionPseudodifferentialCLM_apply]
  -- The section underlying the test `ψ` has compact support.
  refine (integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)).trans
    ((hPQ.integral_inner_eq (t := v) (.inl (ContMDiffSection.mem_compactlySupported.1
      ((BundleTest.ofCompactlySupported _ V E).symm ψ).property))).trans
    (integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)))

namespace IsSectionClassicalElliptic

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Smooth solutions of the adjoint equation lie in every `H^{s,p}`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator with formal adjoint `Q`. For
a smooth solution `v` of `Q v = 0`, the `L²` pairing with `v` is `H^{s,p}` for every real `s` and
`1 < p < ∞`: its transpose by `P` vanishes. -/
theorem memBesselPotential_integralInnerL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hv : Q v = 0) :
    A.MemBesselPotential s p (BundleTest.integralInnerL μ v) := by
  obtain ⟨N, ⟨B⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, CoordinateSpace n))
    (F := V) (V := E)
  refine (SquareChartPartition.memBesselPotential_sectionPseudodifferentialDualCLM_iff A B hP hPe
    hp hp_top).1 ?_
  rw [BundleTest.sectionPseudodifferentialDualCLM_integralInnerL hP hPQ, hv,
    BundleTest.integralInnerL_zero]
  exact .zero

section Kernel

variable {κ : Type*} [Fintype κ] (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (hp : 1 < p)
  (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ)

/-- The `L²` pairings with the smooth solutions of `Q v = 0`, as elements of `H^{s,p}(A)`. -/
private def kerPairing : LinearMap.ker Q →ₗ[ℝ] A.besselPotentialSpace s p where
  toFun v := A.ofMemBesselPotential
    (memBesselPotential_integralInnerL A hP hPe hPQ hp hp_top s (LinearMap.mem_ker.1 v.property))
  map_add' v w := A.besselPotentialToDistribution_injective (by
    simp [BundleTest.integralInnerL_add])
  map_smul' c v := A.besselPotentialToDistribution_injective (by
    simp [BundleTest.integralInnerL_smul])

private theorem besselPotentialToDistribution_kerPairing (v : LinearMap.ker Q) :
    A.besselPotentialToDistribution s p (kerPairing A hP hPe hPQ hp hp_top s v) =
      BundleTest.integralInnerL μ (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) := by
  simp [kerPairing]

/-- The pairings of `H^{s,p}(A)` with the smooth solutions of `Q v = 0`. -/
private def kerPairingFunctional : LinearMap.ker Q →ₗ[ℝ] A.besselPotentialSpace s p →L[ℝ] ℝ where
  toFun v := A.besselPotentialPairing s p v
  map_add' v w := by ext u; simp
  map_smul' c v := by ext u; simp

include hμ hE hF in
/-- The `L²` pairings with the smooth kernel of `Q` and the elements `L²`-orthogonal to it are
topological complements in `H^{s,p}(A)`. -/
private theorem isTopCompl_range_kerPairing :
    (LinearMap.range (kerPairing A hP hPe hPQ hp hp_top s)).IsTopCompl
      (⨅ v : LinearMap.ker Q, (A.besselPotentialPairing s p v).ker) := by
  have := hPe.finiteDimensional_ker_of_isFormalAdjoint hμ hE hF hP hPQ
  have : FiniteDimensional ℝ (LinearMap.ker Q) := Module.Finite.trans ℂ _
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  -- The pairing of a solution of `Q v = 0` with itself is `∫ ‖v‖² dμ`, which vanishes only at `0`.
  have h := isTopCompl_map_iInf_ker (D := kerPairing A hP hPe hPQ hp hp_top s)
    (B := kerPairingFunctional A s (p := p)) (K := ⊤) fun v _ hv ↦ by
      refine Subtype.ext (ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
        (ContMDiffSection.isClosed_tsupport _).isCompact ?_)
      simpa [kerPairingFunctional, besselPotentialToDistribution_kerPairing,
        BundleTest.integralInnerL_apply] using hv
  rw [Submodule.map_top] at h
  convert h using 1
  ext u
  simp only [Submodule.mem_iInf]
  exact ⟨fun h v ↦ h v, fun h v ↦ h ⟨v, trivial⟩⟩

include hμ hE hF hPe hPQ in
/-- An element of `H^{s,p}(A)` whose transpose by `P` vanishes and which is `L²`-orthogonal to the
smooth kernel of `Q` is zero: on smooth sections `Γ(F) = P Γ(E) ⊕ ker Q`. -/
private theorem eq_zero_of_mem_ker_of_mem_iInf {u : A.besselPotentialSpace s p}
    (hu : A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u = 0)
    (hv : u ∈ ⨅ v : LinearMap.ker Q, (A.besselPotentialPairing s p v).ker) : u = 0 := by
  have hT : BundleTest.sectionPseudodifferentialDualCLM P hP
      (A.besselPotentialToDistribution s p u) = 0 := by
    simpa using congrArg (B.besselPotentialToDistribution (s - m) p) hu
  refine A.besselPotentialToDistribution_injective ?_
  rw [map_zero]
  ext φ
  -- The section underlying `φ` is `P g + w` with `Q w = 0`.
  set f := ((BundleTest.ofCompactlySupported _ W F).symm φ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
  have hf : φ = BundleTest.ofCompactSpace _ W F f := BundleTest.ext fun x ↦ by simp [f]
  obtain ⟨_, ⟨g, rfl⟩, w, hw, hgw⟩ := Submodule.mem_sup.1
    ((IsSectionClassicalElliptic.isCompl_range_ker_of_isFormalAdjoint hμ hE hF hP hPe
      hPQ).sup_eq_top ▸
      Submodule.mem_top (x := f))
  have hPg : BundleTest.ofCompactSpace _ W F (P g) =
      BundleTest.sectionPseudodifferentialCLM P hP (BundleTest.ofCompactSpace _ V E g) :=
    BundleTest.ext fun x ↦ by simp
  have hw' : A.besselPotentialPairing s p w u = 0 := (Submodule.mem_iInf _).1 hv ⟨w, hw⟩
  rw [SquareChartPartition.besselPotentialPairing_apply] at hw'
  rw [hf, ← hgw, map_add, map_add, hPg, ← BundleTest.sectionPseudodifferentialDualCLM_apply, hT]
  simp [hw']

include hμ hE hF in
/-- The transpose by `P` vanishes exactly on the `L²` pairings with the smooth kernel of `Q`. -/
private theorem ker_eq_range_kerPairing :
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker =
      LinearMap.range (kerPairing A hP hPe hPQ hp hp_top s) := by
  have hc := isTopCompl_range_kerPairing A hμ hE hF hP hPe hPQ hp hp_top s
  -- The pairings with the kernel of `Q` are annihilated by the transpose of `P`.
  have hle : LinearMap.range (kerPairing A hP hPe hPQ hp hp_top s) ≤
      (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker := by
    rintro _ ⟨v, rfl⟩
    refine B.besselPotentialToDistribution_injective ?_
    simp [besselPotentialToDistribution_kerPairing,
      BundleTest.sectionPseudodifferentialDualCLM_integralInnerL hP hPQ,
      LinearMap.mem_ker.1 v.property]
  refine le_antisymm (fun u hu ↦ ?_) hle
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (hc.isCompl.sup_eq_top ▸ Submodule.mem_top (x := u))
  have hb0 : b = 0 := eq_zero_of_mem_ker_of_mem_iInf A B hμ hE hF hP hPe hPQ hp hp_top s
    (by simpa [map_add, LinearMap.mem_ker.1 (hle ha)] using hu) hb
  simpa [hb0] using ha

include hμ hE hF hPe hPQ in
/-- **The kernel of the transpose of an elliptic operator on `H^{s,p}`.** On a compact manifold
with a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` and `Q` a formal adjoint of `P` for `μ` and
Hermitian fibre metrics. For `1 < p < ∞` and real `s`, an element of `H^{s,p}(A)` is annihilated by
the transpose `T ↦ T ∘ P` exactly when it represents the `L²` pairing with a smooth solution `v` of
`Q v = 0`. -/
theorem besselPotentialSectionPseudodifferentialDualCLM_eq_zero_iff
    {u : A.besselPotentialSpace s p} :
    A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u = 0 ↔
      ∃ v, Q v = 0 ∧ A.besselPotentialToDistribution s p u = BundleTest.integralInnerL μ v := by
  have h := ker_eq_range_kerPairing A B hμ hE hF hP hPe hPQ hp hp_top s
  refine ⟨fun hu ↦ ?_, fun ⟨v, hv, huv⟩ ↦ ?_⟩
  · obtain ⟨v, rfl⟩ : u ∈ LinearMap.range (kerPairing A hP hPe hPQ hp hp_top s) := h ▸ hu
    exact ⟨v, v.property, besselPotentialToDistribution_kerPairing A hP hPe hPQ hp hp_top s v⟩
  · have hu : u = kerPairing A hP hPe hPQ hp hp_top s ⟨v, hv⟩ :=
      A.besselPotentialToDistribution_injective (by
        rw [huv, besselPotentialToDistribution_kerPairing])
    exact (h ▸ hu ▸ LinearMap.mem_range_self _ _ :
      u ∈ (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker)

include hμ hE hF hPe hPQ in
/-- **The kernel of an elliptic operator and its orthogonal complement in `H^{s,p}`.** On a compact
manifold with a finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` and `Q` a formal adjoint of `P` for `μ`
and Hermitian fibre metrics. For `1 < p < ∞` and real `s`, the kernel of the transpose
`T ↦ T ∘ P` on `H^{s,p}(A)` and the elements `u` with `⟨u, v⟩ = 0` for every smooth solution `v` of
`Q v = 0` are topological complements. -/
theorem isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM :
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker.IsTopCompl
      (⨅ v : LinearMap.ker Q, (A.besselPotentialPairing s p v).ker) := by
  rw [ker_eq_range_kerPairing A B hμ hE hF hP hPe hPQ hp hp_top s]
  exact isTopCompl_range_kerPairing A hμ hE hF hP hPe hPQ hp hp_top s

include hμ hE hF hPe hPQ in
/-- **The elliptic estimate on `H^{s,p}` without lower-order term.** On a compact manifold with a
finite measure `μ` having a smooth positive density, let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` and `Q` a formal adjoint of `P` for `μ` and Hermitian
fibre metrics. For `1 < p < ∞` and real `s` there is `C > 0` with
`‖u‖_{H^{s,p}} ≤ C ‖u ∘ P‖_{H^{s - m,p}}` for every `u ∈ H^{s,p}(A)` with `⟨u, v⟩ = 0` for every
smooth solution `v` of `Q v = 0`. -/
theorem exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_of_pairing_eq_zero :
    ∃ C > 0, ∀ u : A.besselPotentialSpace s p,
      (∀ v, Q v = 0 → A.besselPotentialPairing s p v u = 0) →
        ‖u‖ ≤ C * ‖A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u‖ := by
  obtain ⟨C, hC, h⟩ := ContinuousLinearMap.exists_norm_le_mul_norm_of_mem _
    (IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialDualCLM A B hP
      hPe hp hp_top s).isClosed_range
    (isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ hp
      hp_top s)
  exact ⟨C, hC, fun u hu ↦ h u (Submodule.mem_iInf _ |>.2 fun v ↦ hu v v.property)⟩

/-- **The kernel projection on `H^{s,p}` extends the `L²`-orthogonal projection.** In the setting of
`isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM`,
the projection of `H^{s,p}(A)` onto the kernel of the transpose of `P`, along the elements
`L²`-orthogonal to the smooth kernel of `Q`, sends the element representing the `L²` pairing with a
smooth section `f` to the `L²` pairing with the smooth `w` with `Q w = 0` and
`∫ ⟪f, v⟫ dμ = ∫ ⟪w, v⟫ dμ` for every smooth solution `v` of `Q v = 0`. -/
theorem exists_projectionL_eq_integralInnerL {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {u : A.besselPotentialSpace s p}
    (hu : A.besselPotentialToDistribution s p u = BundleTest.integralInnerL μ f) :
    ∃ w, Q w = 0 ∧ (∀ v, Q v = 0 → ∫ x, ⟪f x, v x⟫ ∂μ = ∫ x, ⟪w x, v x⟫ ∂μ) ∧
      A.besselPotentialToDistribution s p
          ((A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker.projectionL _
            (isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
              hp hp_top s) u) =
        BundleTest.integralInnerL μ w := by
  set h := isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
    hp hp_top s
  set pr :=
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker.projectionL _ h
  obtain ⟨w, hw, hπ⟩ := (besselPotentialSectionPseudodifferentialDualCLM_eq_zero_iff A B hμ hE hF
    hP hPe hPQ hp hp_top s).1 (Submodule.projectionL_apply_mem h u)
  refine ⟨w, hw, fun v hv ↦ ?_, hπ⟩
  -- `u` minus its projection is orthogonal to the kernel of `Q`.
  have hq : u - pr u ∈ ⨅ v : LinearMap.ker Q, (A.besselPotentialPairing s p v).ker := by
    have hq := Submodule.projectionL_apply_mem h.symm u
    rwa [Submodule.projectionL_eq_self_sub_projectionL h] at hq
  have hv' : A.besselPotentialPairing s p v (u - _) = 0 := (Submodule.mem_iInf _).1 hq ⟨v, hv⟩
  rw [map_sub, sub_eq_zero, A.besselPotentialPairing_of_eq_integralInnerL hu,
    A.besselPotentialPairing_of_eq_integralInnerL hπ] at hv'
  exact hv'

/-- **The kernel projections on `H^{s,p}` agree along the inclusions `H^{s,p} ⊆ H^{r,p}`.** -/
theorem besselPotentialInclusion_projectionL {r : ℝ} (hrs : r ≤ s)
    (u : A.besselPotentialSpace s p) :
    A.besselPotentialInclusion hrs
        ((A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker.projectionL _
          (isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
            hp hp_top s) u) =
      (A.besselPotentialSectionPseudodifferentialDualCLM B r p hP hp hp_top).ker.projectionL _
        (isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ hp
          hp_top r) (A.besselPotentialInclusion hrs u) := by
  set hs := isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
    hp hp_top s
  set hr := isTopCompl_ker_besselPotentialSectionPseudodifferentialDualCLM A B hμ hE hF hP hPe hPQ
    hp hp_top r
  set pr :=
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).ker.projectionL _ hs
  -- The inclusion maps the kernel into the kernel and the orthogonal complement into the
  -- orthogonal complement, since it does not change the represented functional.
  have h₁ : A.besselPotentialInclusion hrs (pr u) ∈
      (A.besselPotentialSectionPseudodifferentialDualCLM B r p hP hp hp_top).ker := by
    have hπ : A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top (pr u) = 0 :=
      Submodule.projectionL_apply_mem hs u
    refine LinearMap.mem_ker.2 ?_
    rw [ContinuousLinearMap.coe_coe,
      A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialInclusion B hP hp hp_top hrs,
      hπ, map_zero]
  have h₂ : A.besselPotentialInclusion hrs (u - pr u) ∈
      ⨅ v : LinearMap.ker Q, (A.besselPotentialPairing r p v).ker := by
    have hq : u - pr u ∈ ⨅ v : LinearMap.ker Q, (A.besselPotentialPairing s p v).ker := by
      have hq := Submodule.projectionL_apply_mem hs.symm u
      rwa [Submodule.projectionL_eq_self_sub_projectionL hs] at hq
    refine (Submodule.mem_iInf _).2 fun v ↦ ?_
    have hv : A.besselPotentialPairing s p v (u - pr u) = 0 := (Submodule.mem_iInf _).1 hq v
    simpa using hv
  have hu : A.besselPotentialInclusion hrs u =
      A.besselPotentialInclusion hrs (pr u) + A.besselPotentialInclusion hrs (u - pr u) := by
    rw [← map_add, add_sub_cancel]
  rw [hu, map_add, Submodule.projectionL_apply_left hr ⟨_, h₁⟩,
    Submodule.projectionL_apply_right hr ⟨_, h₂⟩, add_zero]

end Kernel

end IsSectionClassicalElliptic

end TauCeti
