/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.DifferentialOperator.Section
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Density
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Inner
import TauCeti.Geometry.Manifold.VectorBundle.Trivial

/-!
# The dual-density bundle of a bundle with a fibre metric

Let `V` be a smooth real vector bundle of finite rank over a manifold `M`, and let `|Λ|` be the
density line of `M` (`TauCeti.DensityBundle`). A smooth fibre metric `g` on `V` and a smooth density
`μ` without zeros identify `V` with its dual-density bundle `Hom(V, |Λ|)` by
`v ↦ (w ↦ g(v, w) μ)` (`TauCeti.dualDensityEquiv g hμ`): the map is injective since `g` is positive
definite, between fibres of the same dimension. This is the metric generalization of the scalar
identification `TauCeti.scalarDualDensityEquiv`, and it is smooth on total spaces
(`TauCeti.contMDiff_dualDensityEquiv`): it is `v ↦ g(v, ·)`, a smooth map into the dual bundle,
followed by the smooth family `t ↦ t μ` of maps from the trivial line to the density line.

On smooth sections it gives an isomorphism `Γ(V) ≃ Γ(Hom(V, |Λ|))`
(`TauCeti.dualDensitySectionEquiv g hμ`) which, with its inverse, is a differential operator of
order `0` (`TauCeti.dualDensitySectionEquiv_mem_differentialOperators`) and preserves closed
supports (`TauCeti.tsupport_dualDensitySectionEquiv`). This is how smooth sections of `V` are read
as test sections of the dual-density bundle, on which distributional sections of `V` act. For the
Riemannian density `ρ` of a smooth metric on `M`, the pairing of `t ↦ g(t, ·) ρ` with a section `s`
integrates to `∫ g(t, s) dV` against the Riemannian volume
(`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`).

When the fibres of `V` are themselves inner product spaces, forming a smooth Riemannian bundle,
`IsContMDiffRiemannianBundle.contMDiffRiemannianMetric` packages their inner products as a smooth
fibre metric, to which these identifications apply.

## Main definitions

* `TauCeti.dualDensityEquiv g hμ x`: the fibre isomorphism `v ↦ (w ↦ g(v, w) μ_x)`.
* `TauCeti.dualDensitySectionEquiv g hμ`: the induced isomorphism of smooth sections.
* `IsContMDiffRiemannianBundle.contMDiffRiemannianMetric`: the fibre inner products of a smooth
  Riemannian bundle with inner product space fibres, as a smooth fibre metric.

## Main results

* `TauCeti.inner_dualDensityEquiv_symm_apply_smul`,
  `TauCeti.inner_dualDensitySectionEquiv_symm_apply_smul`: the inverses send `φ` to the `v` with
  `g(v, ·) μ = φ`.
* `TauCeti.contMDiff_dualDensityEquiv`: the fibre isomorphisms are smooth on total spaces.
* `TauCeti.dualDensitySectionEquiv_mem_differentialOperators`,
  `TauCeti.dualDensitySectionEquiv_symm_mem_differentialOperators`: the isomorphism of sections
  and its inverse are differential operators of order `0`.
* `TauCeti.tsupport_dualDensitySectionEquiv`, `TauCeti.tsupport_dualDensitySectionEquiv_symm`: they
  preserve closed supports.
* `TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`: for the Riemannian
  density, the pairing of `g(t, ·) ρ` with `s` integrates to `∫ g(t, s) dV`.
* `TauCeti.integralDensity_inner_smul_riemannianDensitySection`: the same for fibres carrying
  their own inner products, `∫ ⟪s, t⟫ ρ = ∫ ⟪s, t⟫ dV`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.3 (distribution densities on manifolds).
* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer, 2013, Chapter 16
  (densities).
-/

public noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {μ : Cₛ^∞⟮I; ℝ, DensityBundle I M⟯}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The fibre map `v ↦ (w ↦ g(v, w) μ)` from `V` to its dual-density bundle. -/
private def dualDensityMap (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) (x : M) :
    V x →ₗ[ℝ] (V x →L[ℝ] DensityBundle I M x) where
  toFun v := (scalarDualDensityEquiv μ hμ x 1).comp (g.inner x v)
  map_add' v w := by rw [map_add, ContinuousLinearMap.comp_add]
  map_smul' c v := by rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply]

omit [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
private theorem dualDensityMap_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityMap g hμ x v w = g.inner x v w • μ x := by
  simp [dualDensityMap, scalarDualDensityEquiv_apply_apply]

/-- A fibre metric and a density without zeros identify each fibre of `V` with its dual densities:
the map is injective, since `g(v, v) > 0` for `v ≠ 0`, between spaces of the same dimension. -/
private theorem bijective_dualDensityMap (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) : Function.Bijective (dualDensityMap g hμ x) := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  have := VectorBundle.finiteDimensional ℝ ℝ (DensityBundle I M) x
  have : FiniteDimensional ℝ (V x →L[ℝ] DensityBundle I M x) :=
    (LinearMap.toContinuousLinearMap :
      (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finiteDimensional
  have hinj : Function.Injective (dualDensityMap g hμ x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv₀ ↦ ?_
    have h : g.inner x v v = 0 := by
      simpa [dualDensityMap_apply_apply, hμ x] using DFunLike.congr_fun hv v
    exact (g.pos x v hv₀).ne' h
  have hrank : Module.finrank ℝ (V x) = Module.finrank ℝ (V x →L[ℝ] DensityBundle I M x) := by
    rw [← (LinearMap.toContinuousLinearMap :
        (V x →ₗ[ℝ] DensityBundle I M x) ≃ₗ[ℝ] _).finrank_eq]
    simp [Module.finrank_linearMap, VectorBundle.finrank_eq ℝ ℝ (DensityBundle I M) x]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1 hinj⟩

/-- A fibre metric `g` and a density `μ` without zeros identify `V` with its dual-density bundle:
`v ↦ (w ↦ g(v, w) μ)`. -/
def dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0)
    (x : M) : V x ≃L[ℝ] (V x →L[ℝ] DensityBundle I M x) :=
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  (LinearEquiv.ofBijective _ (bijective_dualDensityMap g hμ x)).toContinuousLinearEquiv

@[simp]
theorem dualDensityEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (v w : V x) :
    dualDensityEquiv g hμ x v w = g.inner x v w • μ x := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have := FiberBundle.t2Space F V x
  rw [dualDensityEquiv, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply,
    dualDensityMap_apply_apply]

/-- The inverse fibre isomorphism sends a dual density `φ` to the vector `v` with
`g(v, w) μ_x = φ w` for every `w`. -/
@[simp]
theorem inner_dualDensityEquiv_symm_apply_smul (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (x : M) (φ : V x →L[ℝ] DensityBundle I M x) (w : V x) :
    g.inner x ((dualDensityEquiv g hμ x).symm φ) w • μ x = φ w := by
  rw [← dualDensityEquiv_apply_apply g hμ, ContinuousLinearEquiv.apply_symm_apply]

/-- The identification of `V` with its dual-density bundle is smooth on total spaces. -/
theorem contMDiff_dualDensityEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ fun p : TotalSpace F V ↦
      TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] DensityBundle I M x) p.proj
        (dualDensityEquiv g hμ p.proj p.snd) := by
  -- `v ↦ g(v, ·)` is a smooth bundle map into the dual bundle, and post-composing with the
  -- smooth family of maps `t ↦ t μ` from the trivial line to the density line is smooth.
  have hg := (TauCeti.contMDiff_hom_bundle_iff (fun x ↦ g.inner x)).1 g.contMDiff
  have hψ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ fun p : TotalSpace ℝ (Trivial M ℝ) ↦
      TotalSpace.mk' ℝ (E := DensityBundle I M) p.proj
        (scalarDualDensityEquiv μ hμ p.proj 1 p.snd) :=
    (TauCeti.contMDiff_hom_bundle_iff (fun x ↦ scalarDualDensityEquiv μ hμ x 1)).1
      ((contMDiff_scalarDualDensityEquiv hμ).comp
        (Bundle.Trivial.contMDiff_mk_iff.2 ⟨contMDiff_id, contMDiff_const⟩))
  refine ((TauCeti.contMDiff_clm_bundle_postcomp (fun x ↦ scalarDualDensityEquiv μ hμ x 1)
    hψ).comp hg).congr fun p ↦ ?_
  have h : dualDensityEquiv g hμ p.proj p.snd =
      (scalarDualDensityEquiv μ hμ p.proj 1).comp (g.inner p.proj p.snd) := by
    ext w
    simp [dualDensityEquiv_apply_apply]
  simp only [Function.comp_apply, h]

/-- A fibre metric `g` and a density `μ` without zeros identify the smooth sections of `V` with
those of its dual-density bundle: `t ↦ (x ↦ (v ↦ g(t x, v) μ x))`. -/
def dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) :
    Cₛ^∞⟮I; F, V⟯ ≃ₗ[ℝ] Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ :=
  ContMDiffSection.mapEquiv (fun x ↦ (dualDensityEquiv g hμ x).toLinearEquiv)
    (contMDiff_dualDensityEquiv g hμ) (by
      simpa only [ContinuousLinearEquiv.coe_symm_toLinearEquiv] using
        contMDiff_bundle_symm _ (contMDiff_dualDensityEquiv g hμ))

@[simp]
theorem dualDensitySectionEquiv_apply_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) (x : M) (v : V x) :
    dualDensitySectionEquiv g hμ t x v = g.inner x (t x) v • μ x := by
  simp [dualDensitySectionEquiv, dualDensityEquiv_apply_apply]

/-- The inverse isomorphism of sections sends a dual-density section `σ` to the section `t` with
`g(t x, v) μ x = σ x v` for every `x` and `v`. -/
@[simp]
theorem inner_dualDensitySectionEquiv_symm_apply_smul (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0)
    (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) (x : M) (v : V x) :
    g.inner x ((dualDensitySectionEquiv g hμ).symm σ x) v • μ x = σ x v := by
  rw [← dualDensitySectionEquiv_apply_apply g hμ, LinearEquiv.apply_symm_apply]

/-- The identification of the smooth sections of `V` with those of its dual-density bundle is a
differential operator of order `0`. -/
theorem dualDensitySectionEquiv_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ 0 := by
  rw [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

/-- The inverse identification of the smooth sections of the dual-density bundle of `V` with those
of `V` is a differential operator of order `0`. -/
theorem dualDensitySectionEquiv_symm_mem_differentialOperators
    (g : ContMDiffRiemannianMetric I ∞ F V) (hμ : ∀ x, μ x ≠ 0) :
    (dualDensitySectionEquiv g hμ).symm.toLinearMap ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯
      Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯ Cₛ^∞⟮I; F, V⟯ 0 := by
  simp only [dualDensitySectionEquiv, ContMDiffSection.mapEquiv_symm,
    ContMDiffSection.mapEquiv_toLinearMap]
  exact mapLinearMap_mem_differentialOperators_zero _ _

/-- The identification of the smooth sections of `V` with those of its dual-density bundle
preserves closed supports. -/
@[simp]
theorem tsupport_dualDensitySectionEquiv (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0) (t : Cₛ^∞⟮I; F, V⟯) :
    (dualDensitySectionEquiv g hμ t).tsupport = t.tsupport := by
  simp [dualDensitySectionEquiv]

/-- The inverse identification of the smooth sections of the dual-density bundle of `V` with those
of `V` preserves closed supports. -/
@[simp]
theorem tsupport_dualDensitySectionEquiv_symm (g : ContMDiffRiemannianMetric I ∞ F V)
    (hμ : ∀ x, μ x ≠ 0)
    (σ : Cₛ^∞⟮I; F →L[ℝ] ℝ, fun x ↦ V x →L[ℝ] DensityBundle I M x⟯) :
    ((dualDensitySectionEquiv g hμ).symm σ).tsupport = σ.tsupport := by
  rw [← tsupport_dualDensitySectionEquiv g hμ, LinearEquiv.apply_symm_apply]

section Riemannian

open MeasureTheory Module
open scoped RealInnerProductSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instIsContinuousRiemannianBundleTangentSpaceDualDensity :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- Writing a section of the dual-density bundle as `g(t, ·) ρ`, for the Riemannian density `ρ`,
its pairing with `s` integrates to `∫ g(t, s) dV` against the Riemannian volume, provided `t` or
`s` has compact support. -/
theorem integralDensity_dualDensitySectionEquiv_riemannianDensitySection
    (g : ContMDiffRiemannianMetric I ∞ F V) {t s : Cₛ^∞⟮I; F, V⟯}
    (h : IsCompact t.tsupport ∨ IsCompact s.tsupport) :
    integralDensity (fun x ↦ dualDensitySectionEquiv g riemannianDensitySection_ne_zero t x (s x)) =
      ∫ x, ⟪WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric t x,
        WithFiberMetric.contMDiffSectionEquiv g.toContinuousRiemannianMetric s x⟫
        ∂riemannianVolume I M := by
  -- The Riemannian density of degree `dim M` is the one compared with the volume measure.
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  set e := WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞) g.toContinuousRiemannianMetric
  have hc : IsCompact (e t).tsupport ∨ IsCompact (e s).tsupport := by
    simpa [e, WithFiberMetric.tsupport_contMDiffSectionEquiv] using h
  rw [integral_riemannianVolume_eq_integralDensity (m := finrank ℝ E)
    (ContMDiffSection.continuous_inner (e t) (e s)) (ContMDiffSection.hasCompactSupport_inner hc)]
  congr 1
  funext x
  simp [e]

end Riemannian

end TauCeti

/-! ### Bundles with inner product space fibres -/

namespace IsContMDiffRiemannianBundle

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, NormedAddCommGroup (V b)] [∀ b, InnerProductSpace ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The fibre inner products of a `C^n` Riemannian bundle whose fibres are inner product spaces,
packaged as a `C^n` Riemannian metric, so that the identification `TauCeti.dualDensityEquiv` of a
bundle with its dual-density bundle applies to them. It is the analogue of
`Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle` for fibres carrying their own
inner product space instances rather than a `RiemannianBundle` instance. -/
noncomputable def contMDiffRiemannianMetric [IsContMDiffRiemannianBundle IB n F V] :
    ContMDiffRiemannianMetric IB n F V where
  inner _ := innerSL ℝ
  symm _ v w := real_inner_comm w v
  pos _ _ hv := real_inner_self_pos.2 hv
  isVonNBounded b := (NormedSpace.isVonNBounded_ball ℝ (V b) 1).subset fun v hv ↦ by
    have hv : ‖v‖ ^ 2 < 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hv
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg v]
  contMDiff := by
    obtain ⟨g, hg, hinner⟩ :=
      IsContMDiffRiemannianBundle.exists_contMDiff (IB := IB) (n := n) (F := F) (E := V)
    convert hg using 1
    funext x
    congr 1
    ext v w
    exact hinner x v w

/-- The metric packaged from a `C^n` Riemannian bundle with inner product space fibres is the
fibre inner product. -/
@[simp]
theorem contMDiffRiemannianMetric_inner [IsContMDiffRiemannianBundle IB n F V] (x : B)
    (v w : V x) :
    (contMDiffRiemannianMetric (IB := IB) (n := n) (F := F) (V := V)).inner x v w = inner ℝ v w :=
  (rfl)

end IsContMDiffRiemannianBundle

namespace TauCeti

open MeasureTheory Module
open scoped RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [IsContinuousRiemannianBundle F V]

local instance instIsContinuousRiemannianBundleTangentSpaceInner :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- For a bundle whose fibres are inner product spaces, forming a continuous Riemannian bundle,
the pairing of smooth sections `s` and `t` integrates the same against the Riemannian density `ρ`
as against the Riemannian volume, `∫ ⟪s, t⟫ ρ = ∫ ⟪s, t⟫ dV`, provided `s` or `t` has compact
support. This is the form of
`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection` for fibres carrying
their own inner products. -/
theorem integralDensity_inner_smul_riemannianDensitySection {s t : Cₛ^∞⟮I; F, V⟯}
    (h : IsCompact s.tsupport ∨ IsCompact t.tsupport) :
    integralDensity (fun x ↦ ⟪s x, t x⟫ • riemannianDensitySection I M x) =
      ∫ x, ⟪s x, t x⟫ ∂riemannianVolume I M := by
  -- The Riemannian density of degree `dim M` is the one compared with the volume measure.
  have : Fact (finrank ℝ E = finrank ℝ E) := ⟨rfl⟩
  rw [integral_riemannianVolume_eq_integralDensity (m := finrank ℝ E)
    (ContMDiffSection.continuous_inner s t) (ContMDiffSection.hasCompactSupport_inner h)]
  simp

end TauCeti

