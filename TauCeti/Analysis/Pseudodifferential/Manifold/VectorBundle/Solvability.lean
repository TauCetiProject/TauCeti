/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Pairing
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Rellich
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Smooth

/-!
# Solvability of elliptic equations between vector bundles on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles of
finite rank over `M` whose fibres carry smooth real inner products invariant under multiplication
by `i`, the real parts of Hermitian metrics `⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫`
(`ContMDiffSection.complexInnerSection`), and let `μ` be a finite measure on `M` with a smooth
positive density (`TauCeti.HasSmoothPositiveDensity`), such as a Riemannian volume. Let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` and
`Q : Γ(F) → Γ(E)` a formal adjoint of `P` for `μ` and the fibre inner products
(`LinearMap.IsFormalAdjoint`). This file proves that the equation `P u = f` is solvable exactly
when `f` satisfies the finitely many **compatibility conditions** given by the smooth solutions of
`Q v = 0`:

* for a smooth section `f` of `F`, there is a smooth `u` with `P u = f` exactly when
  `∫ ⟪v, f⟫_ℂ dμ = 0` for every smooth `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero`);
* for every real `s` and every `f` in the Sobolev space `H^{s - m}(M; F)`, there is
  `u ∈ H^s(M; E)` with `P u = f` exactly when the pairing `⟨v, f⟩` of `f` with `v`
  (`TauCeti.sectionChartSobolevPairing`) vanishes for every smooth `v` with `Q v = 0`
  (`TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff`), also when
  `s - m` is negative and `f` is not a section.

So the cokernel of `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the kernel of `Q`
(`TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension`), and the
index of `P` is `dim ker P - dim ker Q`
(`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`).
This is the bundle form of `TauCeti.IsClassicalElliptic.mem_range_chartSobolevExtension_iff` for
operators on functions.

## The argument

That the conditions are necessary is
`TauCeti.sectionChartSobolevPairing_apply_eq_zero_of_mem_range`. For the converse, let
`v₁, …, v_d` be a basis of the kernel of `Q`, and `Ψ f = (⟨vᵢ, f⟩)ᵢ`. The map `v ↦ Ψ v` on the
kernel of `Q` is injective, since `⟨v, v⟩ = ∫ ‖v‖² dμ` and `μ` is positive on
nonempty open sets, so it is bijective and `Ψ` is onto `ℂᵈ`. As `Ψ` vanishes on the range of any
extension of `P`, the cokernel of `P` has dimension at least `d = dim ker Q`. With the roles of `P`
and `Q` exchanged, the cokernel of `Q` has dimension at least `dim ker P`. The kernels of the
extensions are the smooth kernels
(`TauCeti.IsSectionClassicalElliptic.finrank_ker_sectionChartSobolevExtension`), and the index of
`Q` is minus that of `P`
(`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint`):

`dim ker Q - dim coker Q = dim coker P - dim ker P`.

So both inequalities are equalities. Then `Ψ` induces a surjection from the cokernel of `P` onto
`ℂᵈ` between spaces of the same dimension, which is injective: the range of `P` is the kernel of
`Ψ`. In the smooth case a solution `u ∈ H^m(M; E)` lies in every `H^a(M; E)` by elliptic regularity
(`TauCeti.IsSectionClassicalElliptic.exists_sectionChartSobolevInclusion_eq`), hence is a smooth
section (`TauCeti.mem_range_toSectionChartSobolevSpace_iff`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension`: the
  cokernel of `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the kernel of the formal
  adjoint.
* `TauCeti.IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff`: solvability on
  the Sobolev scale, with the compatibility conditions read through the pairings with smooth
  sections.
* `TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank`:
  the index of `P` is `dim ker P - dim ker Q`.
* `TauCeti.IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero`:
  `P u = f` has a smooth solution exactly when `f` is `L²`-orthogonal to the kernel of the formal
  adjoint.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the cokernel of an elliptic operator as the kernel of its adjoint).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §11
  (solvability of elliptic equations on compact manifolds).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Theorem 19.2.1.
-/

public section

noncomputable section

open Bundle Set MeasureTheory OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}
  {κ ι ν ϖ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype ϖ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis ϖ ℂ W}

variable (μ) in
/-- The compatibility functionals `f ↦ (⟨vᵢ, f⟩)ᵢ` on `H^r(M; F)`, for a basis `vᵢ` of the smooth
solutions of `Q v = 0`. -/
private def compatibilityCLM {d : Type*} (c : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    sectionChartSobolevSpace he' φ t' χ hχ b' r →L[ℂ] (d → ℂ) :=
  ContinuousLinearMap.pi fun i ↦ sectionChartSobolevPairing μ he' φ t' χ hχ b' (c i) r

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
private theorem compatibilityCLM_apply {d : Type*} (c : Module.Basis d ℂ (LinearMap.ker Q))
    {r : ℝ} (f : sectionChartSobolevSpace he' φ t' χ hχ b' r) (i : d) :
    compatibilityCLM μ c r f i = sectionChartSobolevPairing μ he' φ t' χ hχ b' (c i) r f :=
  rfl

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- The compatibility functionals of `f` vanish exactly when the pairing of `f` with every smooth
solution of `Q v = 0` vanishes. -/
private theorem compatibilityCLM_eq_zero_iff {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {f : sectionChartSobolevSpace he' φ t' χ hχ b' r} :
    compatibilityCLM μ c r f = 0 ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v r f = 0 := by
  refine ⟨fun hf v hv ↦ ?_, fun hf ↦ funext fun i ↦ ?_⟩
  · -- The conjugate-linear functional `w ↦ ⟨w, f⟩` on the kernel of `Q` vanishes on the basis.
    have h : (ContinuousLinearMap.apply ℂ ℂ f).toLinearMap ∘ₛₗ
        sectionChartSobolevPairingₛₗ hμ hφ hχφ hF r ∘ₛₗ (LinearMap.ker Q).subtype = 0 :=
      c.ext fun i ↦ by simpa [compatibilityCLM_apply] using congr_fun hf i
    simpa using LinearMap.congr_fun h ⟨v, hv⟩
  · rw [compatibilityCLM_apply, Pi.zero_apply]
    exact hf _ (c i).property

omit [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- The compatibility functionals restricted to the smooth solutions of `Q v = 0` form an
isomorphism onto `ℂᵈ`, as `μ` is positive on nonempty open sets. -/
private theorem bijective_compatibilityCLM_toSectionChartSobolevSpace {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) (r : ℝ) :
    Function.Bijective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b')
      c r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
  have := Fintype.ofFinite d
  have : FiniteDimensional ℂ (LinearMap.ker Q) := c.finiteDimensional_of_finite
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have hinj : Function.Injective ((compatibilityCLM μ (he' := he') (φ := φ) (t' := t') (hχ := hχ)
      (b' := b') c r).toLinearMap ∘ₗ toSectionChartSobolevSpace he' φ t' χ hχ b' r ∘ₗ
        (LinearMap.ker Q).subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Submodule.subtype_apply] at hv
    -- `v` is orthogonal to the kernel of `Q`, in particular to itself.
    have h := (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).1 hv _ v.property
    rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ] at h
    have hv0 : (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) = 0 := by
      have hc := (ContMDiffSection.isClosed_tsupport
        (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)).isCompact
      refine ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ) hc ?_
      have h' := congrArg Complex.re h
      rw [← RCLike.re_to_complex, ← integral_re
        (ContMDiffSection.integrable_complexInnerSection (μ := μ) (Or.inl hc))] at h'
      simpa [ContMDiffSection.complexInnerSection_apply, extendRCLike_innerₗ_apply,
        ← Complex.ofReal_pow] using h'
    exact Subtype.ext hv0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_eq_card_basis c])).1 hinj⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- The compatibility functionals vanish on the range of any continuous extension
`L : H^s(M; E) → H^r(M; F)` of `P`. -/
private theorem range_le_ker_compatibilityCLM {d : Type*}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {s r : ℝ}
    {L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u)) :
    LinearMap.range L.toLinearMap ≤ LinearMap.ker (compatibilityCLM μ c r).toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).2 fun v hv ↦
    sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ hPQ hL ⟨x, rfl⟩ hv

omit [FiniteDimensional ℂ V] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- On the quotient by a subspace on which they vanish, the compatibility functionals are onto
`ℂᵈ`. -/
private theorem surjective_liftQ_compatibilityCLM {d : Type*} [Finite d]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (c : Module.Basis d ℂ (LinearMap.ker Q)) {r : ℝ}
    {R : Submodule ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' r)}
    (hle : R ≤ LinearMap.ker (compatibilityCLM μ c r).toLinearMap) :
    Function.Surjective (R.liftQ (compatibilityCLM μ c r).toLinearMap hle) := fun z ↦
  have ⟨_, hw⟩ := (bijective_compatibilityCLM_toSectionChartSobolevSpace hμ hF hφ hχφ c r).2 z
  ⟨Submodule.Quotient.mk _, hw⟩

/-- **The cokernel is at least as large as the kernel of the formal adjoint.** Let `Q : Γ(F) → Γ(E)`
be a formal adjoint of `P : Γ(E) → Γ(F)` with a finite-dimensional kernel, and
`L : H^s(M; E) → H^r(M; F)` a continuous extension of `P` whose range has finite codimension. Then
the smooth solutions of `Q v = 0` give independent linear conditions on the range of `L`, so its
codimension is at least the dimension of the kernel of `Q`. -/
private theorem finrank_ker_le_finrank_quotient_range
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    [FiniteDimensional ℂ (LinearMap.ker Q)] {s r : ℝ}
    {L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' r}
    (hL : ∀ u, L (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' r (P u))
    [FiniteDimensional ℂ
      (sectionChartSobolevSpace he' φ t' χ hχ b' r ⧸ LinearMap.range L.toLinearMap)] :
    Module.finrank ℂ (LinearMap.ker Q) ≤ Module.finrank ℂ
      (sectionChartSobolevSpace he' φ t' χ hχ b' r ⧸ LinearMap.range L.toLinearMap) := by
  simpa using LinearMap.finrank_le_finrank_of_surjective (surjective_liftQ_compatibilityCLM hμ hF
    hφ hχφ (Module.finBasis ℂ (LinearMap.ker Q))
    (range_le_ker_compatibilityCLM hμ hF hPQ hψ hρψ hφ hχφ _ hL))

/-- **The cokernel of an elliptic operator between bundles is the kernel of its formal adjoint.**
On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator
of order `m` with a formal adjoint `Q` for a measure `μ` with a smooth positive density and fibre
inner products invariant under multiplication by `i`. For every real `s`, the cokernel of the
extension `P : H^s(M; E) → H^{s - m}(M; F)` has the dimension of the space of smooth solutions of
`Q v = 0`. -/
theorem IsSectionClassicalElliptic.finrank_quotient_range_sectionChartSobolevExtension
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    Module.finrank ℂ (sectionChartSobolevSpace he' φ t' χ hχ b' (s - m) ⧸
      LinearMap.range (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).toLinearMap) = Module.finrank ℂ (LinearMap.ker Q) := by
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  -- The extensions `P : H^s(M; E) → H^{s - m}(M; F)` and `Q : H^s(M; F) → H^{s - m}(M; E)`.
  have hLP : (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).IsFredholm :=
    hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  have hLQ : (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m)).IsFredholm :=
    hQe.isFredholm_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ s
  have := hLP.finite_coker
  have := hLQ.finite_coker
  have := hPe.finiteDimensional_ker hP
  have := hQe.finiteDimensional_ker hQ
  -- Each kernel bounds the cokernel of the other operator from below.
  have h₁ := finrank_ker_le_finrank_quotient_range hμ hF hPQ hψ hρψ hφ hχφ
    (L := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ le_rfl)
  have h₂ := finrank_ker_le_finrank_quotient_range hμ hE hPQ.symm hφ hχφ hψ hρψ
    (L := sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q s (s - m))
    (sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hφ hχφ le_rfl)
  -- Their indices are opposite, so both bounds are equalities.
  have hind := hPe.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint (t := t)
    (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') (t₂ := t') (hρ₂ := hχ) (b₂ := b')
    (t₂' := t) (hχ₂ := hρ) (b₂' := b) hμ hE hF hP hPQ hψ hρψ hφ hχφ hφ hχφ hψ hρψ s s
  rw [ContinuousLinearMap.index_eq_finrank_sub, ContinuousLinearMap.index_eq_finrank_sub,
    hQe.finrank_ker_sectionChartSobolevExtension hQ hφ hχφ hψ hρψ s,
    hPe.finrank_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s] at hind
  omega

/-- **Solvability on the Sobolev scale.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m` with a formal adjoint `Q` for a measure
`μ` with a smooth positive density and fibre inner products invariant under multiplication by `i`.
For every real `s`, an element `f` of `H^{s - m}(M; F)` is `P u` for some `u ∈ H^s(M; E)` exactly
when its pairing `⟨v, f⟩` with every smooth solution `v` of `Q v = 0` vanishes. -/
theorem IsSectionClassicalElliptic.mem_range_sectionChartSobolevExtension_iff
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ)
    (f : sectionChartSobolevSpace he' φ t' χ hχ b' (s - m)) :
    f ∈ LinearMap.range (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s
        (s - m)).toLinearMap ↔
      ∀ v, Q v = 0 → sectionChartSobolevPairing μ he' φ t' χ hχ b' v (s - m) f = 0 := by
  set LP := sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
    (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ (le_refl (s - m))
  refine ⟨fun ⟨x, hx⟩ v hv ↦ sectionChartSobolevPairing_apply_eq_zero_of_mem_range hμ hψ hρψ hφ hχφ
    hPQ hT ⟨x, hx⟩ hv, fun hf ↦ ?_⟩
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ
  have hQe : IsSectionClassicalElliptic m Q :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe
  have := hQe.finiteDimensional_ker hQ
  have hLP : LP.IsFredholm := hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s
  have := hLP.finite_coker
  set c := Module.finBasis ℂ (LinearMap.ker Q)
  set R := LinearMap.range LP.toLinearMap
  -- The compatibility functionals vanish on the range `R` of `P`, so they factor through the
  -- cokernel `H^{s - m}(M; F) ⧸ R`. That factorization is onto `ℂᵈ`, and the cokernel has dimension
  -- `d`, so it is injective: an `f` satisfying the compatibility conditions lies in `R`.
  have hle := range_le_ker_compatibilityCLM hμ hF hPQ hψ hρψ hφ hχφ c hT
  have hsurj := surjective_liftQ_compatibilityCLM hμ hF hφ hχφ c hle
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [hPe.finrank_quotient_range_sectionChartSobolevExtension hμ hE hF hP hPQ hψ hρψ hφ hχφ s,
      Module.finrank_fin_fun])).2 hsurj
  have hΨf : R.liftQ _ hle (Submodule.Quotient.mk f) = 0 := by
    simpa using (compatibilityCLM_eq_zero_iff hμ hF hφ hχφ c).2 hf
  exact (Submodule.Quotient.mk_eq_zero R).1 (hinj (hΨf.trans (map_zero _).symm))

/-- **The index of an elliptic operator between bundles is `dim ker P - dim ker Q`.** On a compact
manifold, let `P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`
with a formal adjoint `Q` for a measure `μ` with a smooth positive density and fibre inner products
invariant under multiplication by `i`. For every real `s`, the index of the extension
`P : H^s(M; E) → H^{s - m}(M; F)` is the dimension of the space of smooth solutions of `P u = 0`
minus that of the smooth solutions of `Q v = 0`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_finrank_sub_finrank
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index =
      Module.finrank ℂ (LinearMap.ker P) - Module.finrank ℂ (LinearMap.ker Q) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    hPe.finrank_quotient_range_sectionChartSobolevExtension hμ hE hF hP hPQ hψ hρψ hφ hχφ s,
    hPe.finrank_ker_sectionChartSobolevExtension hP hψ hρψ hφ hχφ s]

/-- **Solvability in smooth sections.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` with a formal adjoint `Q` for a measure `μ` with
a smooth positive density and fibre inner products invariant under multiplication by `i`. For a
smooth section `f` of `F`, the equation `P u = f` has a smooth solution `u` exactly when
`∫ ⟪v, f⟫_ℂ dμ = 0` for every smooth solution `v` of `Q v = 0`, for the Hermitian metric
`⟪v, f⟫_ℂ = ⟪v, f⟫ - i ⟪v, i f⟫` (`ContMDiffSection.complexInnerSection`). -/
theorem IsSectionClassicalElliptic.exists_eq_iff_forall_integral_complexInnerSection_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    (∃ u, P u = f) ↔ ∀ v, Q v = 0 → ∫ x, ContMDiffSection.complexInnerSection v f x ∂μ = 0 := by
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨u, rfl⟩ v hv
    rw [← hPQ.symm.integral_complexInnerSection_eq (ContMDiffSection.isClosed_tsupport v).isCompact
      (ContMDiffSection.isClosed_tsupport u).isCompact, hv]
    simp [ContMDiffSection.complexInnerSection_apply, Module.Dual.extendRCLike_apply]
  -- Read the equation through chart and frame data of `E` and `F`.
  obtain ⟨N, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨N', c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have he (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c i)
  have he' (j : Fin N') := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (c' j)
  set t : Fin N → Trivialization V (π V E) := fun i ↦ trivializationAt V E (c i)
  set t' : Fin N' → Trivialization W (π W F) := fun j ↦ trivializationAt W F (c' j)
  set b := Module.finBasis ℂ V
  set b' := Module.finBasis ℂ W
  have hT := sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he := he)
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ
    (le_refl (m - m))
  -- A solution `x ∈ H^m(M; E)` of `P x = f`.
  obtain ⟨x, hx⟩ := (hPe.mem_range_sectionChartSobolevExtension_iff (t := t) (hρ := hρ) (b := b) hμ
    hE hF hP hPQ hψ hρψ hφ hχφ m (toSectionChartSobolevSpace he' φ t' χ hχ b' (m - m) f)).2
      fun v hv ↦ by
      rw [sectionChartSobolevPairing_toSectionChartSobolevSpace hμ hφ hχφ]
      exact hf v hv
  rw [ContinuousLinearMap.coe_coe] at hx
  -- By elliptic regularity `x` lies in every `H^a(M; E)`, so it is smooth.
  obtain ⟨u, rfl⟩ := (mem_range_toSectionChartSobolevSpace_iff hψ hρψ x).2 fun a ha ↦
    hPe.exists_sectionChartSobolevInclusion_eq hP hψ hρψ hφ hχφ ha
      (y := toSectionChartSobolevSpace he' φ t' χ hχ b' (a - m) f)
      (by rw [LinearMap.rangeClosureMap_toRangeClosure]; exact hx)
  refine ⟨u, toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ (m - m) ?_⟩
  rw [← hT]
  exact hx

end TauCeti
