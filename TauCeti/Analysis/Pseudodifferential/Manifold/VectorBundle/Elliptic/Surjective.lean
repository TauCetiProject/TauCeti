/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.SmoothDensity
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Surjectivity of real elliptic operators and spaces containing their range

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `D : Γ(V) → Γ(W)` a real elliptic differential operator between smooth vector bundles, and
`g` a smooth Riemannian metric on `W`. The cokernel of `D` is finite-dimensional and is represented
by the smooth sections `L²`-orthogonal to the range. Hence every linear functional on `Γ(W)` which
vanishes on the range of `D`, continuous or not, is the `L²` pairing

`f ↦ ∫ g(f, w) dμ`

with a smooth section `w`
(`TauCeti.IsSectionElliptic.exists_forall_eq_integral_inner_of_forall_apply_eq_zero`).

It follows that a linear subspace `S` of `Γ(W)` which contains the range of `D` is determined by the
smooth sections orthogonal to it, without taking a closure: `f ∈ S` as soon as `f` is orthogonal to
every smooth section orthogonal to `S`, and `S = Γ(W)` as soon as only `0` is orthogonal to `S`.
This applies to an equation with parameters: there `S` is spanned by the range of the linearized
operator `D` and by the derivatives of the equation in the parameters.

For `S` the range of `D`, this is a criterion for surjectivity: `D` is surjective on smooth sections
exactly when the only smooth section `w` of `W` with

`∫ g(D u, w) dμ = 0` for every smooth section `u` of `V`

is `w = 0` (`TauCeti.IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero`). The criterion
involves neither a formal adjoint of `D` nor a metric on `V`. In applications the orthogonality
condition is used directly, by testing it on well-chosen sections `u`.

## Main results

* `TauCeti.IsSectionElliptic.exists_forall_eq_integral_inner_of_forall_apply_eq_zero`: functionals
  vanishing on the range of `D` are pairings with smooth sections.
* `TauCeti.IsSectionElliptic.mem_iff_forall_integral_inner_eq_zero`: a space `S` containing the
  range of `D` is the orthogonal complement of its smooth orthogonal complement.
* `TauCeti.IsSectionElliptic.eq_top_iff_forall_integral_inner_eq_zero`: the criterion for
  `S = Γ(W)`.
* `TauCeti.IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero`: the criterion for
  surjectivity of `D`.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§9 and 11
  (the range of an elliptic operator on a compact manifold and its orthogonal complement).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The representation of functionals below for bundles whose fibres carry the metrics as inner
products. -/
private theorem IsSectionElliptic.exists_forall_eq_integral_inner_of_innerProductSpace
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I₀] [IsContMDiffRiemannianBundle I₀ ∞ F V]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W I₀] [IsContMDiffRiemannianBundle I₀ ∞ G W]
    {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯} (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (ℓ : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] ℝ) (hℓ : ∀ u, ℓ (D u) = 0) :
    ∃ w : Cₛ^∞⟮I₀; G, W⟯, ∀ f, ℓ f = ∫ x, ⟪f x, w x⟫ ∂μ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have hadj := D.isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity hμ hD
  set K := LinearMap.ker (D.formalAdjoint μ)
  have : FiniteDimensional ℝ K :=
    IsSectionElliptic.finiteDimensional_ker_of_isFormalAdjoint hμ hD hDe hadj
  have hint (f w : Cₛ^∞⟮I₀; G, W⟯) : Integrable (fun x ↦ ⟪f x, w x⟫) μ :=
    ContMDiffSection.integrable_inner (.inl f.isClosed_tsupport.isCompact)
  let B : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun w f ↦ ∫ x, ⟪f x, w x⟫ ∂μ)
      (fun w w' f ↦ by simp [inner_add_right, integral_add (hint f w) (hint f w')])
      (fun c w f ↦ by simp [inner_smul_right, integral_const_mul])
      (fun w f f' ↦ by simp [inner_add_left, integral_add (hint f w) (hint f' w)])
      (fun c w f ↦ by simp [inner_smul_left, integral_const_mul])
  have hB (w f : Cₛ^∞⟮I₀; G, W⟯) : B w f = ∫ x, ⟪f x, w x⟫ ∂μ := LinearMap.mk₂_apply ..
  -- The pairing is definite, hence perfect on the finite-dimensional space `ker D*`.
  let T : K →ₗ[ℝ] Module.Dual ℝ K := K.subtype.dualMap ∘ₗ B ∘ₗ K.subtype
  have hTB (w v : K) : T w v = ∫ x, ⟪(v : Cₛ^∞⟮I₀; G, W⟯) x, (w : Cₛ^∞⟮I₀; G, W⟯) x⟫ ∂μ := by
    simp only [T, LinearMap.comp_apply, LinearMap.dualMap_apply, Submodule.subtype_apply, hB]
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun w hw ↦ Subtype.ext <|
    ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ)
      (ContMDiffSection.isClosed_tsupport _).isCompact (by rw [← hTB, hw, LinearMap.zero_apply])
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := K)).symm).1 hT (ℓ ∘ₗ K.subtype)
  refine ⟨w, fun f ↦ ?_⟩
  -- Write `f = D u + v` with `v ∈ ker D*`; both sides vanish on `D u` and agree on `v`.
  obtain ⟨_, ⟨u, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.1
    ((IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint hμ hD hDe hadj).sup_eq_top ▸
      Submodule.mem_top (x := f))
  have hDu : ∫ x, ⟪D u x, (w : Cₛ^∞⟮I₀; G, W⟯) x⟫ ∂μ = 0 :=
    (IsSectionElliptic.exists_eq_iff_forall_integral_inner_eq_zero hμ hD hDe hadj (D u)).1 ⟨u, rfl⟩
      w w.property
  have hℓv : ℓ v = ∫ x, ⟪v x, (w : Cₛ^∞⟮I₀; G, W⟯) x⟫ ∂μ := by
    rw [← hTB w ⟨v, hv⟩, hw, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [map_add, hℓ, hℓv, ← hB w (D u + v), map_add, hB, hB, hDu]

namespace IsSectionElliptic

/-- **Functionals vanishing on the range of an elliptic operator are pairings with smooth
sections.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`D : Γ(V) → Γ(W)` be a real elliptic differential operator and `g` a smooth Riemannian metric on
`W`. Every linear functional `ℓ` on `Γ(W)` with `ℓ ∘ D = 0` is `f ↦ ∫ g(f, w) dμ` for a smooth
section `w` of `W`. No continuity of `ℓ` is assumed. -/
theorem exists_forall_eq_integral_inner_of_forall_apply_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (g : ContMDiffRiemannianMetric I₀ ∞ G W)
    (ℓ : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] ℝ) (hℓ : ∀ u, ℓ (D u) = 0) :
    ∃ w : Cₛ^∞⟮I₀; G, W⟯, ∀ f, ℓ f = ∫ x, g.inner x (f x) (w x) ∂μ := by
  have (x : M) : ContinuousConstSMul ℝ (V x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F V x).toHomeomorph.isInducing.continuousConstSMul id
      (by simp)
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := F) (E := V)
  let eW := WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
    g.toContinuousRiemannianMetric
  -- Read `D` between the copies of `V` and `W` carrying the metrics.
  obtain ⟨w, hw⟩ := (((WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv
    g.toContinuousRiemannianMetric).comp hDe).comp
      (WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv_symm
        gV.toContinuousRiemannianMetric)).exists_forall_eq_integral_inner_of_innerProductSpace hμ _
          (ℓ ∘ₗ eW.symm.toLinearMap) fun u ↦ by simp [eW, hℓ]
  obtain ⟨w, rfl⟩ := eW.surjective w
  exact ⟨w, fun f ↦ by simpa [eW] using hw (eW f)⟩

/-- **A space of smooth sections containing the range of an elliptic operator is determined by its
smooth orthogonal complement.** On a compact manifold with a finite measure `μ` having a smooth
positive density, let `S` be a linear subspace of `Γ(W)` which contains the range of a real elliptic
differential operator `D : Γ(V) → Γ(W)`. A smooth section `f` belongs to `S` exactly when
`∫ g(f, w) dμ = 0` for every smooth section `w` orthogonal to `S`. -/
theorem mem_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (g : ContMDiffRiemannianMetric I₀ ∞ G W)
    {S : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯} (hS : LinearMap.range D ≤ S) {f : Cₛ^∞⟮I₀; G, W⟯} :
    f ∈ S ↔ ∀ w : Cₛ^∞⟮I₀; G, W⟯, (∀ u ∈ S, ∫ x, g.inner x (u x) (w x) ∂μ = 0) →
      ∫ x, g.inner x (f x) (w x) ∂μ = 0 := by
  refine ⟨fun hf w hw ↦ hw f hf, fun h ↦ by_contra fun hf ↦ ?_⟩
  obtain ⟨ℓ, hℓf, hℓS⟩ := S.exists_le_ker_of_notMem hf
  obtain ⟨w, hw⟩ := hDe.exists_forall_eq_integral_inner_of_forall_apply_eq_zero hμ hD g ℓ
    fun u ↦ hℓS (hS ⟨u, rfl⟩)
  exact hℓf ((hw f).trans (h w fun u hu ↦ (hw u).symm.trans (hℓS hu)))

/-- **A space of smooth sections containing the range of an elliptic operator is everything as soon
as only `0` is orthogonal to it.** On a compact manifold with a finite measure `μ` having a smooth
positive density, let `S` be a linear subspace of `Γ(W)` which contains the range of a real elliptic
differential operator `D : Γ(V) → Γ(W)`. Then `S = Γ(W)` exactly when no nonzero smooth section `w`
of `W` satisfies `∫ g(u, w) dμ = 0` for all `u ∈ S`. -/
theorem eq_top_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (g : ContMDiffRiemannianMetric I₀ ∞ G W)
    {S : Submodule ℝ Cₛ^∞⟮I₀; G, W⟯} (hS : LinearMap.range D ≤ S) :
    S = ⊤ ↔ ∀ w : Cₛ^∞⟮I₀; G, W⟯, (∀ u ∈ S, ∫ x, g.inner x (u x) (w x) ∂μ = 0) → w = 0 := by
  refine ⟨?_, fun h ↦ eq_top_iff.2 fun f _ ↦
    (mem_iff_forall_integral_inner_eq_zero hμ hD hDe g hS).2 fun w hw ↦ by simp [h w hw]⟩
  rintro rfl w hw
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  let e := WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞) g.toContinuousRiemannianMetric
  have h (u : Cₛ^∞⟮I₀; G, W⟯) :
      ∫ x, ⟪e u x, e w x⟫ ∂μ = ∫ x, g.inner x (u x) (w x) ∂μ := by simp [e]
  exact (LinearEquiv.map_eq_zero_iff e).1 (ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero
    (μ := μ) (ContMDiffSection.isClosed_tsupport _).isCompact ((h w).trans (hw w trivial)))

/-- **Surjectivity of a real elliptic operator.** On a compact manifold with a finite measure `μ`
having a smooth positive density, a real elliptic differential operator `D : Γ(V) → Γ(W)` is
surjective on smooth sections exactly when no nonzero smooth section `w` of `W` satisfies
`∫ g(D u, w) dμ = 0` for all smooth `u`. Here `g` is any smooth Riemannian metric on `W`. -/
theorem surjective_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (g : ContMDiffRiemannianMetric I₀ ∞ G W) :
    Function.Surjective D ↔
      ∀ w : Cₛ^∞⟮I₀; G, W⟯, (∀ u, ∫ x, g.inner x (D u x) (w x) ∂μ = 0) → w = 0 := by
  rw [← LinearMap.range_eq_top, hDe.eq_top_iff_forall_integral_inner_eq_zero hμ hD g le_rfl]
  simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

end IsSectionElliptic

end TauCeti
