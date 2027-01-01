/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent.TopForm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.LinearAlgebra.ExteriorPower.PairingDual
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
public import TauCeti.NumberTheory.LocalField.GaugeMeasure.Basic
public import TauCeti.Topology.Algebra.PointTopology.LeftLogDeriv
public import TauCeti.Topology.Algebra.PointTopology.Smooth.Group.Manifold
public import TauCeti.Topology.Algebra.PointTopology.Separation
import Mathlib.Topology.MetricSpace.Ultra.Pi
import TauCeti.Geometry.Lie.Haar.Ultrametric
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Function.Jacobian.Ultrametric
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.LocalField.AdjointModulus.ModularCharacter
import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Algebra.ValuativeRel.Norm

/-!
# The Haar measure of a gauge form over a nonarchimedean local field

Let `K` be a nonarchimedean local field, `k` a field with a homomorphism to `K`, for instance `K`
itself or a number field of which `K` is a completion, and `G = Spec H` a smooth affine group over
`k` of dimension `d`. A left-invariant top form on `G` is an element `η` of the line
`TauCeti.Bialgebra.TopFormLine k H = ⋀ᵈ (𝔪 ⧸ 𝔪 ^ 2)`. It defines a measure `|η|` on
`G(K) = WithConv (H →ₐ[k] K)`, `TauCeti.GaugeMeasure.gaugeMeasure K η`: in local coordinates
`x₁, …, x_d` in which `η = f dx₁ ∧ ⋯ ∧ dx_d`, it is `|f(x)|_K dx₁ ⋯ dx_d`, where `dxᵢ` is the
additive Haar measure of `K` giving `𝒪[K]` volume one.

If `η` is a gauge form, that is `η ≠ 0`, then `|η|` is a left Haar measure. Here this is the
starting point: `|η|` is *defined* as the left Haar measure which near the identity is given by
algebraic coordinates. Write `η = c • dt₁ ∧ ⋯ ∧ dt_d` with `c ∈ k` and `t₁, …, t_d ∈ H`, where `dt`
is the class of `t - ε t`. Then

`|η|(s) = |c|_K · vol {(x(t₁), …, x(t_d)) | x ∈ s}`

for all measurable subsets `s` of some neighbourhood of `1`
(`TauCeti.GaugeMeasure.exists_mem_nhds_gaugeMeasure_apply`), and there is only one Haar measure with
this property (`TauCeti.GaugeMeasure.eq_gaugeMeasure_of_exists_mem_nhds`). The formula refers only
to the topology of `K`, and not to a norm or to an atlas of `G(K)`. That a Haar measure satisfies it
for all `t` and `c` at the same time is the change of variables formula over `K`.

The formula in arbitrary coordinates is then a theorem. Let `ψ` be a map from a subset `s` of `K^d`
to `G(K)`, analytic in the sense that `x ↦ ψ x h` is analytic for all `h ∈ H`. The coefficient `f`
of `ψ^* η = f dx₁ ∧ ⋯ ∧ dx_d` at `x` is the value of `η` on the `d` tangent vectors
`(ψ⁻¹ ∂ψ/∂xⱼ)(x)` at the identity (`TauCeti.GaugeMeasure.pullbackCoeff`), and if `ψ` is injective on
`s` and `f` does not vanish there, then `|η|` restricted to `ψ(s)` is the image of `|f| dx` on `s`
(`TauCeti.GaugeMeasure.map_restrict_chartMeasure_eq_restrict_gaugeMeasure`). Indeed `ψ` is the left
translate by `ψ x` of the map `z ↦ (ψ x)⁻¹ * ψ z`, which takes the value `1` at `x`, and `|η|` is
left-invariant. For a gauge form and the inverse of a chart in the analytic atlas of `G(K)` the
coefficient never vanishes (`TauCeti.GaugeMeasure.pullbackCoeff_symm_ne_zero`).

The characteristic of `K` is arbitrary.

## Main definitions

* `TauCeti.GaugeMeasure.gaugeMeasure K η`: the measure `|η|` on `G(K)`.
* `TauCeti.GaugeMeasure.pullbackCoeff η ψ`: the coefficient of `ψ^* η`.

## Main results

* `TauCeti.GaugeMeasure.isHaarMeasure_gaugeMeasure`: if `η ≠ 0` then `|η|` is a left Haar measure.
* `TauCeti.GaugeMeasure.gaugeMeasure_smul`: `|c η| = |c|_K |η|`.
* `TauCeti.GaugeMeasure.map_mul_right_gaugeMeasure`: the image of `|η|` under right translation by
  `g` is `|det Ad(g)|_K |η|`.
* `TauCeti.GaugeMeasure.map_baseChangePointsContinuousMulEquiv_gaugeMeasure`: `|η|` is the measure
  of the extension of `η` to `K`, under `G(K) ≃ G_K(K)`.
* `TauCeti.GaugeMeasure.map_mapDomainContinuousMulEquiv_gaugeMeasure`: compatibility with
  isomorphisms of groups.
* `TauCeti.GaugeMeasure.gaugeMeasure_image_eq_chartMeasure`,
  `TauCeti.GaugeMeasure.map_restrict_chartMeasure_eq_restrict_gaugeMeasure`,
  `TauCeti.GaugeMeasure.gaugeMeasure_image_chart_symm`: the formula in coordinates.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, pp. 192-196 and Theorem 3.71, p. 196. The source assumes characteristic zero,
  which is not needed here.
-/

public section

open MeasureTheory Measure Set Filter Topology WithConv ValuativeRel
open TauCeti.Bialgebra (CotangentSpace TopFormLine cotangentMap)
open TauCeti.PointTopology
open scoped NNReal ENNReal Pointwise TauCeti.PointTopology Manifold

namespace TauCeti.GaugeMeasure

variable {k H K : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

section Coefficient

variable [NontriviallyNormedField K] [Algebra k K]

/-- The coefficient `f` of the pullback `ψ^* η = f dx₁ ∧ ⋯ ∧ dx_d` of a left-invariant top form `η`
on `G = Spec H` along a map `ψ` from `K^d` to `G(K)`. At `x` it is the value of `η` on the tangent
vectors `(ψ⁻¹ ∂ψ/∂xⱼ)(x)` at the identity, the values of the left logarithmic derivative of `ψ` on
the standard basis. -/
noncomputable def pullbackCoeff [Module.Finite k (CotangentSpace k H)] (η : TopFormLine k H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) (x : ModelSpace k H K) : K :=
  exteriorPower.evalDet (fun j ↦ leftLogDeriv ψ x (Pi.single j 1)) η

/-- The pullback of the zero form is zero. -/
@[simp]
theorem pullbackCoeff_zero [Module.Finite k (CotangentSpace k H)]
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) :
    pullbackCoeff (0 : TopFormLine k H) ψ = 0 :=
  funext fun _ ↦ map_zero _

end Coefficient

/-- A top form is a multiple of the exterior product of the classes of elements of `H` that are a
basis of the cotangent space. -/
private theorem exists_eq_smul_ιMulti [Module.Finite k (CotangentSpace k H)]
    (η : TopFormLine k H) :
    ∃ (t : Fin (Module.finrank k (CotangentSpace k H)) → H) (c : k),
      LinearIndependent k (cotangentMap k H ∘ t) ∧
        η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) := by
  let b := Module.finBasis k (CotangentSpace k H)
  choose t ht using fun i ↦ Bialgebra.cotangentMap_surjective k H (b i)
  obtain ⟨c, hc⟩ := b.exists_smul_ιMulti_eq η
  have htb : cotangentMap k H ∘ t = b := funext ht
  exact ⟨t, c, htb ▸ b.linearIndependent, htb ▸ hc.symm⟩

section Density

variable [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Algebra k K] [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (WithConv (H →ₐ[k] K))]

/-- On small sets `s` near the identity, `μ s` is `a` times the volume of the image of `s` under the
functions `t i`. -/
private def HasDensityNearOne (μ : Measure (WithConv (H →ₐ[k] K)))
    (t : Fin (Module.finrank k (CotangentSpace k H)) → H) (a : ℝ≥0∞) : Prop :=
  ∃ U ∈ 𝓝 (1 : WithConv (H →ₐ[k] K)), ∀ s ⊆ U, MeasurableSet s →
    μ s = a * (Measure.pi fun _ ↦ localAddHaar K) ((fun x i ↦ x.ofConv (t i)) '' s)

end Density

/-- A nonzero top form written as an exterior product of `n` classes determines `n`. -/
private theorem finrank_eq_of_coe_eq_smul_ιMulti {V : Type*} [AddCommGroup V] [Module k V]
    {η : detLine k V} (h0 : η ≠ 0) {n : ℕ} {v : Fin n → V} {c : k}
    (hη : (η : ExteriorAlgebra k V) = c • ExteriorAlgebra.ιMulti k n v) :
    Module.finrank k V = n :=
  DirectSum.degree_eq_of_mem_mem (fun i : ℕ ↦ ⋀[k]^i V) η.property
    (hη ▸ Submodule.smul_mem _ c (ExteriorAlgebra.ιMulti_range k n ⟨v, rfl⟩))
    (Subtype.coe_ne_coe.2 h0)

section Normed

variable [NontriviallyNormedField K] [ValuativeRel K] [IsNonarchimedeanLocalField K] [Algebra k K]

/-- The derivative at `x` of `z ↦ (ψ x)⁻¹ * ψ z` in the coordinates `t i` of the group. -/
private noncomputable def coordDeriv (t : Fin (Module.finrank k (CotangentSpace k H)) → H)
    (ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)) (x : ModelSpace k H K) :
    ModelSpace k H K →ₗ[K] ModelSpace k H K where
  toFun v i := leftLogDeriv ψ x v (cotangentMap k H (t i))
  map_add' u v := by ext; simp
  map_smul' a v := by ext; simp

variable {t : Fin (Module.finrank k (CotangentSpace k H)) → H}
  {ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)} {x : ModelSpace k H K}
  {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K)}

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- If `η = c • dt₁ ∧ ⋯ ∧ dt_d`, the coefficient of `ψ^* η` is `c` times the Jacobian determinant in
the coordinates `t i`. -/
private theorem pullbackCoeff_eq [Module.Finite k (CotangentSpace k H)] {η : TopFormLine k H}
    {c : k} (hη : η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t)) :
    pullbackCoeff η ψ x =
      algebraMap k K c * LinearMap.det (coordDeriv t ψ x) := by
  rw [pullbackCoeff, hη, map_smul, exteriorPower.evalDet_ιMulti, Algebra.smul_def,
    ← LinearMap.det_toMatrix']
  -- both matrices have the entries `leftLogDeriv ψ x (Pi.single j 1) (cotangentMap k H (t i))`
  congr 2

/-- The map `coordDeriv t ψ x` is the derivative it is meant to be. -/
private theorem hasStrictFDerivAt_coord (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) :
    HasStrictFDerivAt (fun z i ↦ ((ψ x)⁻¹ * ψ z).ofConv (t i))
      (LinearMap.toContinuousLinearMap (coordDeriv t ψ x)) x := by
  have h := (AnalyticAt.pi fun i ↦ analyticAt_mul_ofConv_apply hψ (ψ x)⁻¹ (t i)).hasStrictFDerivAt
  refine h.congr_fderiv ?_
  ext v i
  rw [fderiv_pi fun i ↦ (analyticAt_mul_ofConv_apply hψ (ψ x)⁻¹ (t i)).differentiableAt]
  exact (leftLogDeriv_cotangentMap (fun h ↦ (hψ h).differentiableAt) _ _).symm

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- If the classes of the `t i` are a basis and the left logarithmic derivative is injective, the
coordinates have invertible derivative. -/
private theorem det_coordDeriv_ne_zero [Module.Finite k (CotangentSpace k H)]
    (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (hψ : Function.Injective (leftLogDeriv ψ x)) : LinearMap.det (coordDeriv t ψ x) ≠ 0 := by
  rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot']
  intro v hv
  refine hψ ((LinearMap.ext_on_range (ht.span_eq_top_of_card_eq_finrank' (by simp))
    fun i ↦ ?_).trans (map_zero _).symm)
  exact congrFun hv i

section Chart

variable {y : ModelSpace k H K} [CompleteSpace K] [Algebra.Smooth k H]

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The inverse of a chart in the atlas has analytic evaluations. -/
private theorem analyticAt_symm (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hy : y ∈ e.target)
    (h : H) : AnalyticAt K (fun z ↦ (e.symm z).ofConv h) y := by
  simpa using (mem_atlas_withConv_iff.1 he).analyticAt_symm_apply (w := y) (by simpa using hy) h

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- The coordinates `t i` have invertible derivative in every chart, if the classes of the `t i` are
a basis of the cotangent space. -/
private theorem det_coordDeriv_symm_ne_zero (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hy : y ∈ e.target) :
    LinearMap.det (coordDeriv t e.symm y) ≠ 0 :=
  det_coordDeriv_ne_zero ht ((mem_atlas_withConv_iff.1 he).leftLogDeriv_symm_injective hy)

omit [ValuativeRel K] [IsNonarchimedeanLocalField K] in
/-- **The coefficient of a gauge form in an analytic chart does not vanish.** -/
theorem pullbackCoeff_symm_ne_zero {η : TopFormLine k H} (hη : η ≠ 0)
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hy : y ∈ e.target) :
    pullbackCoeff η e.symm y ≠ 0 := by
  obtain ⟨t, c, ht, rfl⟩ := exists_eq_smul_ιMulti η
  rw [pullbackCoeff_eq rfl]
  refine mul_ne_zero ((map_ne_zero _).2 ?_) (det_coordDeriv_symm_ne_zero ht he hy)
  rintro rfl
  exact hη (zero_smul _ _)

end Chart

section Measure

variable [Algebra.Smooth k H] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (WithConv (H →ₐ[k] K))] [BorelSpace (WithConv (H →ₐ[k] K))]

omit [Algebra.Smooth k H] [MeasurableSpace (WithConv (H →ₐ[k] K))]
  [BorelSpace (WithConv (H →ₐ[k] K))] in
/-- The linear map `coordDeriv t ψ x` scales volume by the absolute value of its determinant. -/
private theorem addHaar_image_coordDeriv (s : Set (ModelSpace k H K)) :
    (Measure.pi fun _ ↦ localAddHaar K) (coordDeriv t ψ x '' s) =
      ((normalizedAbsoluteValue K (LinearMap.det (coordDeriv t ψ x)) : ℝ≥0) : ℝ≥0∞) *
        (Measure.pi fun _ ↦ localAddHaar K) s :=
  addHaar_image_linearMap_of_isNonarchimedeanLocalField _ _ _

open scoped ContDiff in
omit [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (WithConv (H →ₐ[k] K))]
  [BorelSpace (WithConv (H →ₐ[k] K))] in
/-- A map to `G(K)` whose evaluations are analytic at `x` is continuous near `x`. This uses the
charts of `G(K)`, since there may be infinitely many evaluations. -/
private theorem eventually_continuousAt (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) :
    ∀ᶠ z in 𝓝 x, ContinuousAt ψ z := by
  have h : ContMDiffAt 𝓘(K, ModelSpace k H K) 𝓘(K, ModelSpace k H K) ω ψ x :=
    contMDiffAt_iff_ofConv.2 fun h ↦ (hψ h).contDiffAt.contMDiffAt
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 h] with z hz using hz.continuousAt

omit [Algebra.Smooth k H] [MeasurableSpace (WithConv (H →ₐ[k] K))]
  [BorelSpace (WithConv (H →ₐ[k] K))] in
/-- Near a point where its Jacobian determinant does not vanish, the map `z ↦ (ψ x)⁻¹ * ψ z`, read
in the coordinates `t i`, is injective and scales volume by the absolute value of that
determinant. -/
private theorem exists_mem_nhds_image_coord (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x)
    (hdet : LinearMap.det (coordDeriv t ψ x) ≠ 0) :
    ∃ V ∈ 𝓝 x, InjOn (fun z i ↦ ((ψ x)⁻¹ * ψ z).ofConv (t i)) V ∧ ∀ r ⊆ V, MeasurableSet r →
      (Measure.pi fun _ ↦ localAddHaar K) ((fun z i ↦ ((ψ x)⁻¹ * ψ z).ofConv (t i)) '' r) =
        ((normalizedAbsoluteValue K (LinearMap.det (coordDeriv t ψ x)) : ℝ≥0) : ℝ≥0∞) *
          (Measure.pi fun _ ↦ localAddHaar K) r := by
  have := isUltrametricDist_of_isValuativeTopology K
  have := FiniteDimensional.proper K (ModelSpace k H K)
  let L := LinearMap.toContinuousLinearMap (coordDeriv t ψ x)
  let A := L.toContinuousLinearEquivOfDetNeZero hdet
  have hA : (A : ModelSpace k H K →L[K] ModelSpace k H K) = L :=
    L.coe_toContinuousLinearEquivOfDetNeZero hdet
  have h : HasStrictFDerivAt (fun z i ↦ ((ψ x)⁻¹ * ψ z).ofConv (t i))
      (A : ModelSpace k H K →L[K] ModelSpace k H K) x := hA ▸ hasStrictFDerivAt_coord hψ
  obtain ⟨V, hV, -, hinj, hVm⟩ := h.exists_mem_nhds_measure_image_eq_mul_of_isUltrametricDist
    (Measure.pi fun _ ↦ localAddHaar K) (Measure.pi fun _ ↦ localAddHaar K)
    fun r ↦ addHaar_image_coordDeriv r
  exact ⟨V, hV, hinj, hVm⟩

/-- **The local formula in coordinates.** If `μ` is left-invariant and `a` times the volume in the
coordinates `t i` near the identity, then near `x` its pullback along `ψ` is `a` times the absolute
value of the Jacobian determinant at `x` times the volume. -/
private theorem HasDensityNearOne.exists_mem_nhds_measure_image
    {μ : Measure (WithConv (H →ₐ[k] K))} [μ.IsMulLeftInvariant] {a : ℝ≥0∞}
    (hμ : HasDensityNearOne μ t a) (hψ : ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x)
    (hdet : LinearMap.det (coordDeriv t ψ x) ≠ 0) :
    ∃ V ∈ 𝓝 x, ∀ r ⊆ V, MeasurableSet r → μ (ψ '' r) =
      a * ((normalizedAbsoluteValue K (LinearMap.det (coordDeriv t ψ x)) : ℝ≥0) : ℝ≥0∞) *
          (Measure.pi fun _ ↦ localAddHaar K) r := by
  obtain ⟨U, hU, hμU⟩ := hμ
  obtain ⟨V, hV, hinj, hVm⟩ := exists_mem_nhds_image_coord hψ hdet
  have hcont := eventually_continuousAt hψ
  have hUψ : ∀ᶠ z in 𝓝 x, (ψ x)⁻¹ * ψ z ∈ U := by
    refine (hcont.self_of_nhds.const_mul (ψ x)⁻¹).eventually ?_
    simp only [inv_mul_cancel]
    exact hU
  refine ⟨V ∩ {z | ContinuousAt ψ z ∧ (ψ x)⁻¹ * ψ z ∈ U}, inter_mem hV (hcont.and hUψ),
    fun r hr hrm ↦ ?_⟩
  have hψinj : InjOn ψ r := fun y hy z hz hyz ↦
    hinj (hr hy).1 (hr hz).1 (by simp only [hyz])
  have hm : MeasurableSet ((ψ x)⁻¹ • (ψ '' r)) :=
    (hrm.image_of_continuousOn_injOn
      (fun z hz ↦ (hr hz).2.1.continuousWithinAt) hψinj).const_smul _
  rw [← measure_smul μ (ψ x)⁻¹, hμU _ ?_ hm, ← image_smul, image_image, image_image, mul_assoc]
  · simp only [smul_eq_mul]
    rw [hVm r (hr.trans inter_subset_left) hrm]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (hr hz).2.2

/-- The converse of `HasDensityNearOne.exists_mem_nhds_measure_image` for the inverse of a chart `e`
at the identity. If `μ` is `a` times the volume in this chart, then in the coordinates `t i` it is
`a` divided by the absolute value of the Jacobian determinant times the volume. -/
private theorem hasDensityNearOne_of_chart {μ : Measure (WithConv (H →ₐ[k] K))} {a b : ℝ≥0∞}
    (ht : LinearIndependent k (cotangentMap k H ∘ t)) (he : e ∈ atlas _ (WithConv (H →ₐ[k] K)))
    (h1 : 1 ∈ e.source)
    (hμ : ∃ V ∈ 𝓝 (e 1), ∀ r ⊆ V, MeasurableSet r →
      μ (e.symm '' r) = a * (Measure.pi fun _ ↦ localAddHaar K) r)
    (hab : a = b * ((normalizedAbsoluteValue K (LinearMap.det (coordDeriv t e.symm (e 1))) : ℝ≥0) :
      ℝ≥0∞)) : HasDensityNearOne μ t b := by
  obtain ⟨V, hV, hμV⟩ := hμ
  obtain ⟨W, hW, -, hWm⟩ := exists_mem_nhds_image_coord (analyticAt_symm he (e.map_source h1))
    (det_coordDeriv_symm_ne_zero ht he (e.map_source h1))
  refine ⟨e.source ∩ e ⁻¹' (V ∩ W), inter_mem (e.open_source.mem_nhds h1)
    ((e.continuousAt h1).preimage_mem_nhds (inter_mem hV hW)), fun s hs hsm ↦ ?_⟩
  have hsub : e '' s ⊆ V ∩ W := image_subset_iff.2 fun y hy ↦ (hs hy).2
  have hes : e.symm '' (e '' s) = s := e.symm_image_image_of_subset_source fun y hy ↦ (hs hy).1
  have hm : MeasurableSet (e '' s) :=
    e.measurableSet_image_of_subset_source hsm fun y hy ↦ (hs hy).1
  have h := hWm _ (hsub.trans inter_subset_right) hm
  simp only [e.left_inv h1, inv_one, one_mul] at h
  rw [← image_image (fun (x : WithConv (H →ₐ[k] K)) i ↦ x.ofConv (t i)) e.symm, hes] at h
  rw [h, ← mul_assoc, ← hab, ← hμV _ (hsub.trans inter_subset_left) hm, hes]

/-- A gauge form has a Haar measure, over a normed local field. Any Haar measure is a multiple of
the volume in a chart at the identity, and we rescale it by the coefficient of `η` in this chart. -/
private theorem exists_isHaarMeasure_of_normed (η : TopFormLine k H) (hη : η ≠ 0) :
    ∃ μ : Measure (WithConv (H →ₐ[k] K)), μ.IsHaarMeasure ∧
      ∀ (t : Fin (Module.finrank k (CotangentSpace k H)) → H) (c : k),
        LinearIndependent k (cotangentMap k H ∘ t) →
        η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) →
        HasDensityNearOne μ t ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) := by
  have := isUltrametricDist_of_isValuativeTopology K
  have := FiniteDimensional.proper K (ModelSpace k H K)
  obtain ⟨r, hr, -, C, hC0, hC, hCr⟩ := Lie.exists_measure_image_extChartAt_symm_eq_mul
    𝓘(K, ModelSpace k H K) (haar : Measure (WithConv (H →ₐ[k] K)))
    (Measure.pi fun _ ↦ localAddHaar K)
  have he := chart_mem_atlas (ModelSpace k H K) (1 : WithConv (H →ₐ[k] K))
  have h1 := mem_chart_source (ModelSpace k H K) (1 : WithConv (H →ₐ[k] K))
  simp only [mfld_simps] at hCr
  set e := chartAt (ModelSpace k H K) (1 : WithConv (H →ₐ[k] K))
  -- the absolute value of the coefficient of `η` in the chart at the identity
  set f : ℝ≥0∞ := ((normalizedAbsoluteValue K (pullbackCoeff η e.symm (e 1)) : ℝ≥0) : ℝ≥0∞)
  have hf0 : f ≠ 0 := ENNReal.coe_ne_zero.2
    (coe_normalizedAbsoluteValue_ne_zero (pullbackCoeff_symm_ne_zero hη he (e.map_source h1)))
  have hf : f ≠ ⊤ := ENNReal.coe_ne_top
  refine ⟨(f * C⁻¹) • haar, .smul _ (mul_ne_zero hf0 (ENNReal.inv_ne_zero.2 hC))
    (ENNReal.mul_ne_top hf (ENNReal.inv_ne_top.2 hC0)), fun t c ht hc ↦
      hasDensityNearOne_of_chart (a := f) ht he h1
        ⟨_, Metric.closedBall_mem_nhds _ hr, fun s hs hsm ↦ ?_⟩ ?_⟩
  · rw [smul_apply, hCr s hs hsm, smul_eq_mul, mul_assoc, ENNReal.inv_mul_cancel_left hC0 hC]
  · simp only [f, pullbackCoeff_eq hc, map_mul, NNRat.cast_mul, ENNReal.coe_mul]

end Measure

end Normed

section Definition

/-- A gauge form has a Haar measure which near the identity is the volume in every system of
algebraic coordinates, weighted by the coefficient of the form. -/
private theorem exists_isHaarMeasure_hasDensityNearOne [Algebra.Smooth k H] [Field K]
    [ValuativeRel K] [t : TopologicalSpace K] [IsNonarchimedeanLocalField K] [Algebra k K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (WithConv (H →ₐ[k] K))]
    [BorelSpace (WithConv (H →ₐ[k] K))] (η : TopFormLine k H) (hη : η ≠ 0) :
    ∃ μ : Measure (WithConv (H →ₐ[k] K)), μ.IsHaarMeasure ∧
      ∀ (t : Fin (Module.finrank k (CotangentSpace k H)) → H) (c : k),
        LinearIndependent k (cotangentMap k H ∘ t) →
        η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) →
        HasDensityNearOne μ t ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) := by
  -- The topology `t` is that of the normalized absolute value, for which this is known.
  have key (t' : TopologicalSpace K) (_ : IsNonarchimedeanLocalField K) (_ : BorelSpace K)
      (_ : BorelSpace (WithConv (H →ₐ[k] K))) (ht : t' = @normalizedNormedFieldTopology K _ _ t _) :
      ∃ μ : Measure (WithConv (H →ₐ[k] K)), μ.IsHaarMeasure ∧
        ∀ (t : Fin (Module.finrank k (CotangentSpace k H)) → H) (c : k),
          LinearIndependent k (cotangentMap k H ∘ t) →
          η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) →
          HasDensityNearOne μ t
            ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) := by
    subst ht
    let _ := @normalizedNontriviallyNormedField K _ _ t _
    exact exists_isHaarMeasure_of_normed η hη
  exact key t inferInstance inferInstance inferInstance (normalizedNormedField_topology_eq K).symm

variable [Algebra.Smooth k H] [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra k K]
  [MeasurableSpace K] [BorelSpace K] [MeasurableSpace (WithConv (H →ₐ[k] K))]
  [BorelSpace (WithConv (H →ₐ[k] K))]

open Classical in
variable (K) in
/-- **The Haar measure `|η|` of a gauge form.** For a left-invariant top form `η ≠ 0` on the smooth
affine group `G = Spec H` over `k`, this is the left Haar measure on `G(K)` that is
`|c|_K dt₁ ⋯ dt_d` near the identity whenever `η = c • dt₁ ∧ ⋯ ∧ dt_d`. For `η = 0` it is zero.
See `TauCeti.GaugeMeasure.exists_mem_nhds_gaugeMeasure_apply` for the formula near the identity and
`TauCeti.GaugeMeasure.gaugeMeasure_image_eq_chartMeasure` for that in arbitrary coordinates. -/
noncomputable def gaugeMeasure (η : TopFormLine k H) : Measure (WithConv (H →ₐ[k] K)) :=
  if hη : η = 0 then 0 else (exists_isHaarMeasure_hasDensityNearOne η hη).choose

/-- The zero form has measure zero. -/
@[simp]
theorem gaugeMeasure_zero : gaugeMeasure K (0 : TopFormLine k H) = 0 := by
  simp [gaugeMeasure]

/-- **The measure of a gauge form is a Haar measure.** -/
theorem isHaarMeasure_gaugeMeasure {η : TopFormLine k H} (hη : η ≠ 0) :
    (gaugeMeasure K η).IsHaarMeasure := by
  rw [gaugeMeasure, dite_eq_right hη]
  exact (exists_isHaarMeasure_hasDensityNearOne η hη).choose_spec.1

/-- The measure of a left-invariant form is left-invariant. -/
instance isMulLeftInvariant_gaugeMeasure (η : TopFormLine k H) :
    (gaugeMeasure K η).IsMulLeftInvariant := by
  rcases eq_or_ne η 0 with rfl | hη
  · exact ⟨fun g ↦ by rw [gaugeMeasure_zero, Measure.map_zero]⟩
  · have := isHaarMeasure_gaugeMeasure (K := K) hη
    infer_instance

/-- The measure of a left-invariant form is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_gaugeMeasure (η : TopFormLine k H) :
    IsFiniteMeasureOnCompacts (gaugeMeasure K η) := by
  rcases eq_or_ne η 0 with rfl | hη
  · rw [gaugeMeasure_zero]
    infer_instance
  · have := isHaarMeasure_gaugeMeasure (K := K) hη
    infer_instance

/-- **The measure of a gauge form near the identity.** Let `η = c • dt₁ ∧ ⋯ ∧ dtₙ`, where the
classes `dtᵢ` of `t₁, …, tₙ ∈ H` are a basis of the cotangent space at the identity. Then `|η|` is
`|c|_K dt₁ ⋯ dtₙ` on all measurable subsets of a neighbourhood of `1`. -/
theorem exists_mem_nhds_gaugeMeasure_apply {η : TopFormLine k H} {n : ℕ} {t : Fin n → H} {c : k}
    (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (hη : (η : ExteriorAlgebra k (CotangentSpace k H)) =
      c • ExteriorAlgebra.ιMulti k n (cotangentMap k H ∘ t)) :
    ∃ U ∈ 𝓝 (1 : WithConv (H →ₐ[k] K)), ∀ s ⊆ U, MeasurableSet s →
      gaugeMeasure K η s = ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) *
        (Measure.pi fun _ ↦ localAddHaar K) ((fun x i ↦ x.ofConv (t i)) '' s) := by
  rcases eq_or_ne η 0 with rfl | h0
  · have hc : c = 0 := (smul_eq_zero.1 hη.symm).resolve_right fun h ↦
      (exteriorPower.ιMulti_ne_zero_iff _).2 ht (Subtype.ext h)
    exact ⟨univ, univ_mem, fun s _ _ ↦ by simp [hc]⟩
  · obtain rfl := finrank_eq_of_coe_eq_smul_ιMulti h0 hη
    replace hη : η = c • exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) := Subtype.ext hη
    rw [gaugeMeasure, dite_eq_right h0]
    exact (exists_isHaarMeasure_hasDensityNearOne η h0).choose_spec.2 t c ht hη

/-- **The measure of a gauge form is determined near the identity.** Let `η = c • dt₁ ∧ ⋯ ∧ dtₙ` be
a gauge form. A left-invariant measure, finite on compact sets, that is `|c|_K dt₁ ⋯ dtₙ` near `1`
is equal to `|η|`. -/
theorem eq_gaugeMeasure_of_exists_mem_nhds {η : TopFormLine k H} (h0 : η ≠ 0)
    {n : ℕ} {t : Fin n → H} {c : k}
    (hη : (η : ExteriorAlgebra k (CotangentSpace k H)) =
      c • ExteriorAlgebra.ιMulti k n (cotangentMap k H ∘ t))
    {μ : Measure (WithConv (H →ₐ[k] K))} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hμ : ∃ U ∈ 𝓝 (1 : WithConv (H →ₐ[k] K)), ∀ s ⊆ U, MeasurableSet s →
      μ s = ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) *
        (Measure.pi fun _ ↦ localAddHaar K) ((fun x i ↦ x.ofConv (t i)) '' s)) :
    μ = gaugeMeasure K η := by
  have := isHaarMeasure_gaugeMeasure (K := K) h0
  have ht : LinearIndependent k (cotangentMap k H ∘ t) := by
    refine (exteriorPower.ιMulti_ne_zero_iff _).1 fun h ↦ h0 (Subtype.ext ?_)
    rw [hη, ← exteriorPower.ιMulti_apply_coe, h]
    simp
  obtain ⟨U, hU, hμU⟩ := hμ
  obtain ⟨V, hV, hηV⟩ := exists_mem_nhds_gaugeMeasure_apply (K := K) ht hη
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : WithConv (H →ₐ[k] K))
  have hW : interior (U ∩ V ∩ C) ∈ 𝓝 (1 : WithConv (H →ₐ[k] K)) :=
    interior_mem_nhds.2 (inter_mem (inter_mem hU hV) hC1)
  have hsub := interior_subset (s := U ∩ V ∩ C)
  refine isMulLeftInvariant_eq_of_apply_eq μ (gaugeMeasure K η)
    (measure_pos_of_mem_nhds _ hW).ne'
    ((measure_mono (hsub.trans inter_subset_right)).trans_lt hC.measure_lt_top).ne ?_
  rw [hμU _ (hsub.trans (inter_subset_left.trans inter_subset_left)) isOpen_interior.measurableSet,
    hηV _ (hsub.trans (inter_subset_left.trans inter_subset_right)) isOpen_interior.measurableSet]

/-- **Scaling a gauge form**: `|c η| = |c|_K |η|` for `c ∈ k`. -/
theorem gaugeMeasure_smul (c : k) (η : TopFormLine k H) :
    gaugeMeasure K (c • η) =
      ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) • gaugeMeasure K η := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rcases eq_or_ne η 0 with rfl | h0
  · simp
  obtain ⟨t, a, ht, hη⟩ := exists_eq_smul_ιMulti η
  have hη' := congrArg Subtype.val hη
  have := isHaarMeasure_gaugeMeasure (K := K) h0
  have : IsFiniteMeasureOnCompacts
      (((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) • gaugeMeasure K η) :=
    .smul _ ENNReal.coe_ne_top
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_gaugeMeasure_apply (K := K) ht hη'
  refine (eq_gaugeMeasure_of_exists_mem_nhds (smul_ne_zero hc h0) (c := c * a) (t := t) ?_
    ⟨U, hU, fun s hs hsm ↦ ?_⟩).symm
  · rw [hη, smul_smul, Submodule.coe_smul, exteriorPower.ιMulti_apply_coe]
  · rw [smul_apply, h s hs hsm, smul_eq_mul, ← mul_assoc, map_mul, map_mul, NNRat.cast_mul,
      ENNReal.coe_mul]

end Definition

section Transport

variable [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra k K]
  [MeasurableSpace K] [BorelSpace K] [Algebra.Smooth k H]
  [MeasurableSpace (WithConv (H →ₐ[k] K))] [BorelSpace (WithConv (H →ₐ[k] K))]

/-- The measures of two gauge forms on groups over possibly different fields correspond under an
isomorphism `Φ` of the groups of `K`-points, if the forms have the same coefficient in coordinates
`t i` and `t' i` that correspond under `Φ`. -/
private theorem map_gaugeMeasure_of_ofConv_eq {k' H' : Type*} [Field k'] [CommRing H']
    [HopfAlgebra k' H'] [Algebra.Smooth k' H'] [Algebra k' K]
    [MeasurableSpace (WithConv (H' →ₐ[k'] K))] [BorelSpace (WithConv (H' →ₐ[k'] K))]
    {η : TopFormLine k H} {η' : TopFormLine k' H'} (h0 : η ≠ 0) (h0' : η' ≠ 0)
    (Φ : WithConv (H →ₐ[k] K) ≃ₜ* WithConv (H' →ₐ[k'] K))
    {n : ℕ} {t : Fin n → H} {t' : Fin n → H'} {c : k} {c' : k'}
    (ht : LinearIndependent k (cotangentMap k H ∘ t))
    (hη : (η : ExteriorAlgebra k (CotangentSpace k H)) =
      c • ExteriorAlgebra.ιMulti k n (cotangentMap k H ∘ t))
    (hη' : (η' : ExteriorAlgebra k' (CotangentSpace k' H')) =
      c' • ExteriorAlgebra.ιMulti k' n (cotangentMap k' H' ∘ t'))
    (hc : algebraMap k' K c' = algebraMap k K c)
    (hΦ : ∀ x i, (Φ x).ofConv (t' i) = x.ofConv (t i)) :
    (gaugeMeasure K η).map Φ = gaugeMeasure K η' := by
  have := isHaarMeasure_gaugeMeasure (K := K) h0
  have : ((gaugeMeasure K η).map Φ).IsHaarMeasure := Φ.isHaarMeasure_map _
  have hΦm : Measurable Φ := (map_continuous Φ).measurable
  obtain ⟨U, hU, h⟩ := exists_mem_nhds_gaugeMeasure_apply (K := K) ht hη
  refine eq_gaugeMeasure_of_exists_mem_nhds h0' hη' ⟨Φ.symm ⁻¹' U,
    (map_continuous Φ.symm).continuousAt.preimage_mem_nhds (by rwa [map_one]), fun s hs hsm ↦ ?_⟩
  have hs' : Φ ⁻¹' s ⊆ U := fun x hx ↦ by simpa using hs hx
  rw [map_apply hΦm hsm, h _ hs' (hΦm hsm), hc]
  congr 2
  conv_rhs => rw [← image_preimage_eq s Φ.surjective, image_image]
  exact image_congr fun x _ ↦ funext fun i ↦ (hΦ x i).symm

open scoped TensorProduct in
/-- **The measure of a gauge form and extension of scalars.** The group `G(K)` is also the group of
`K`-points of the base change `G_K` of `G` to `K`, and `|η|` is the measure of the form on `G_K`
obtained from `η` by extension of scalars. For a number field `k` and a completion `K` this says
that the local measure of a form over `k` is the measure of the form it defines over `K`. -/
theorem map_baseChangePointsContinuousMulEquiv_gaugeMeasure
    [MeasurableSpace (WithConv (K ⊗[k] H →ₐ[K] K))] [BorelSpace (WithConv (K ⊗[k] H →ₐ[K] K))]
    (η : TopFormLine k H) :
    (gaugeMeasure K η).map (baseChangePointsContinuousMulEquiv (K := K)) =
      gaugeMeasure K (Bialgebra.topFormLineBaseChangeEquiv k H K (1 ⊗ₜ η)) := by
  rcases eq_or_ne η 0 with rfl | h0
  · simp
  obtain ⟨t, c, ht, hη⟩ := exists_eq_smul_ιMulti η
  have hη' : (1 : K) ⊗ₜ[k] η =
      algebraMap k K c ⊗ₜ exteriorPower.ιMulti k _ (cotangentMap k H ∘ t) := by
    rw [hη, ← TensorProduct.smul_tmul, Algebra.algebraMap_eq_smul_one]
  refine map_gaugeMeasure_of_ofConv_eq h0 ?_ _ (t' := fun i ↦ 1 ⊗ₜ t i) ht
    (congrArg Subtype.val hη) (c' := algebraMap k K c) ?_ rfl fun x i ↦ ?_
  · rw [Ne, LinearEquiv.map_eq_zero_iff]
    exact fun h ↦ h0 (Module.FaithfullyFlat.tensorProduct_mk_injective (A := k) (B := K) _
      (h.trans (TensorProduct.tmul_zero _ _).symm))
  · rw [hη']
    exact Bialgebra.coe_topFormLineBaseChangeEquiv_tmul_of_coe_eq_ιMulti _ rfl
  · simp

/-- **The measure of a gauge form and isomorphisms of groups.** An isomorphism `φ : H ≃ H'` of Hopf
algebras gives an isomorphism `Spec H' ≃ Spec H` of groups, and the measure on `G(K)` of a form `η`
on `G = Spec H` is the image of the measure of the pullback of `η` to `Spec H'`. -/
theorem map_mapDomainContinuousMulEquiv_gaugeMeasure {H' : Type*} [CommRing H']
    [HopfAlgebra k H'] [Algebra.Smooth k H']
    [MeasurableSpace (WithConv (H' →ₐ[k] K))] [BorelSpace (WithConv (H' →ₐ[k] K))]
    (φ : H ≃ₐc[k] H') (η : TopFormLine k H) :
    (gaugeMeasure K (φ.cotangentSpaceEquiv.detLineCongr η)).map
      (φ.mapDomainContinuousMulEquiv (R := K)) = gaugeMeasure K η := by
  rcases eq_or_ne η 0 with rfl | h0
  · simp
  obtain ⟨t, c, ht, hη⟩ := exists_eq_smul_ιMulti η
  have ht' : LinearIndependent k (cotangentMap k H' ∘ φ ∘ t) := by
    convert ht.map' (φ.cotangentSpaceEquiv : _ →ₗ[k] _) φ.cotangentSpaceEquiv.ker using 1
    ext i
    exact (φ.cotangentSpaceEquiv_cotangentMap (t i)).symm
  refine map_gaugeMeasure_of_ofConv_eq (by simpa using h0) h0 _ (t := φ ∘ t) ht' (c := c) ?_
    (congrArg Subtype.val hη) rfl fun x i ↦ ?_
  · rw [hη, map_smul, Submodule.coe_smul, LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ rfl]
    congr 2
    ext i
    exact φ.cotangentSpaceEquiv_cotangentMap (t i)
  · simp

end Transport

section Translation

universe u

variable {H K : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H] [Field K]
  [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra k K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (WithConv (H →ₐ[k] K))] [BorelSpace (WithConv (H →ₐ[k] K))]

/-- **Right translation of the measure of a gauge form**: the image of `|η|` under `x ↦ x * g` is
`|det Ad(g)|_K |η|`. -/
theorem map_mul_right_gaugeMeasure (η : TopFormLine k H) (g : WithConv (H →ₐ[k] K)) :
    (gaugeMeasure K η).map (· * g) =
      LocalIntegration.adjointModulus k H K g • gaugeMeasure K η := by
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  · have := isHaarMeasure_gaugeMeasure (K := K) hη
    exact LocalIntegration.map_right_mul_eq_adjointModulus_smul _ g

end Translation

section Chart

variable [Algebra.Smooth k H] [NontriviallyNormedField K] [ValuativeRel K]
  [IsNonarchimedeanLocalField K] [Algebra k K] [MeasurableSpace K] [BorelSpace K]
  [MeasurableSpace (WithConv (H →ₐ[k] K))] [BorelSpace (WithConv (H →ₐ[k] K))]
  {ψ : ModelSpace k H K → WithConv (H →ₐ[k] K)} {s : Set (ModelSpace k H K)}

/-- **The measure of a gauge form in coordinates.** Let `ψ` be a map from `K^d` to `G(K)` that is
injective on the measurable set `s`, with evaluations analytic at all points of `s`, and let
`f = pullbackCoeff η ψ` be the coefficient of `ψ^* η = f dx₁ ∧ ⋯ ∧ dx_d`. If `f` does not vanish on
`s`, then `|η|(ψ(s)) = ∫_s |f(x)|_K dx`. -/
theorem gaugeMeasure_image_eq_chartMeasure (η : TopFormLine k H) (hs : MeasurableSet s)
    (hψ : ∀ x ∈ s, ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) (hinj : InjOn ψ s)
    (hη : ∀ x ∈ s, pullbackCoeff η ψ x ≠ 0) :
    gaugeMeasure K η (ψ '' s) = chartMeasure 1 (pullbackCoeff η ψ) s := by
  obtain ⟨t, c, ht, hc⟩ := exists_eq_smul_ιMulti η
  have hcont : ContinuousOn ψ s := fun x hx ↦
    (eventually_continuousAt (hψ x hx)).self_of_nhds.continuousWithinAt
  have himage (r : Set (ModelSpace k H K)) (hr : r ⊆ s) (hrm : MeasurableSet r) :
      MeasurableSet (ψ '' r) :=
    hrm.image_of_continuousOn_injOn (hcont.mono hr) (hinj.mono hr)
  have hnear : HasDensityNearOne (gaugeMeasure K η) t
      ((normalizedAbsoluteValue K (algebraMap k K c) : ℝ≥0) : ℝ≥0∞) :=
    exists_mem_nhds_gaugeMeasure_apply ht (congrArg Subtype.val hc)
  rw [chartMeasure_apply]
  simp only [PNat.val_ofNat, Nat.cast_one, div_one, ENNReal.rpow_one]
  refine (lintegral_eq_measure_image_of_forall_exists_mem_nhdsWithin _ _ hs hinj himage
    fun x hx ↦ ?_).symm
  have hdet : LinearMap.det (coordDeriv t ψ x) ≠ 0 := fun h ↦ hη x hx (by
    rw [pullbackCoeff_eq hc, h, mul_zero])
  obtain ⟨V, hV, h⟩ := hnear.exists_mem_nhds_measure_image (hψ x hx) hdet
  refine ⟨V, mem_nhdsWithin_of_mem_nhds hV, fun r hr hrm ↦ ?_⟩
  rw [h r hr hrm, pullbackCoeff_eq hc, map_mul, NNRat.cast_mul, ENNReal.coe_mul]

/-- **The measure of a gauge form in coordinates**, as an equality of measures: in the setting of
`TauCeti.GaugeMeasure.gaugeMeasure_image_eq_chartMeasure`, the restriction of `|η|` to `ψ(s)` is the
image under `ψ` of the measure `|f(x)|_K dx` on `s`. -/
theorem map_restrict_chartMeasure_eq_restrict_gaugeMeasure (η : TopFormLine k H)
    (hs : MeasurableSet s)
    (hψ : ∀ x ∈ s, ∀ h, AnalyticAt K (fun z ↦ (ψ z).ofConv h) x) (hinj : InjOn ψ s)
    (hη : ∀ x ∈ s, pullbackCoeff η ψ x ≠ 0) :
    ((chartMeasure 1 (pullbackCoeff η ψ)).restrict s).map ψ =
      (gaugeMeasure K η).restrict (ψ '' s) := by
  have hcont : ContinuousOn ψ s := fun x hx ↦
    (eventually_continuousAt (hψ x hx)).self_of_nhds.continuousWithinAt
  rw [chartMeasure_eq_withDensity, restrict_withDensity hs]
  refine map_withDensity_eq_restrict_image _ _ hs
    (continuousOn_iff_continuous_domRestrict.1 hcont).measurable fun r hr hrs ↦ ?_
  rw [gaugeMeasure_image_eq_chartMeasure η hr (fun x hx ↦ hψ x (hrs hx)) (hinj.mono hrs)
    fun x hx ↦ hη x (hrs hx), chartMeasure_apply]

/-- **The measure of a gauge form in a chart.** If `e` is a chart in the analytic atlas of `G(K)`
and `η = f dx₁ ∧ ⋯ ∧ dx_d` in this chart, then `|η|(e⁻¹(s)) = ∫_s |f(x)|_K dx` for every subset `s`
of the target of `e`. -/
theorem gaugeMeasure_image_chart_symm (η : TopFormLine k H)
    {e : OpenPartialHomeomorph (WithConv (H →ₐ[k] K)) (ModelSpace k H K)}
    (he : e ∈ atlas _ (WithConv (H →ₐ[k] K))) (hse : s ⊆ e.target) :
    gaugeMeasure K η (e.symm '' s) = chartMeasure 1 (pullbackCoeff η e.symm) s := by
  -- for measurable sets this is the formula in coordinates
  have key (r : Set (ModelSpace k H K)) (hr : MeasurableSet r) (hre : r ⊆ e.target) :
      gaugeMeasure K η (e.symm '' r) = chartMeasure 1 (pullbackCoeff η e.symm) r := by
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    · exact gaugeMeasure_image_eq_chartMeasure η hr (fun x hx ↦ analyticAt_symm he (hre hx))
        (e.symm.injOn.mono hre) fun x hx ↦ pullbackCoeff_symm_ne_zero hη he (hre hx)
  -- in general both sides are the infimum over the measurable sets containing `s`
  apply le_antisymm
  · set r := toMeasurable (chartMeasure 1 (pullbackCoeff η e.symm)) s ∩ e.target
    calc gaugeMeasure K η (e.symm '' s) ≤ gaugeMeasure K η (e.symm '' r) :=
          measure_mono (image_mono (subset_inter (subset_toMeasurable _ _) hse))
      _ = chartMeasure 1 (pullbackCoeff η e.symm) r :=
          key r ((measurableSet_toMeasurable _ _).inter e.open_target.measurableSet)
            inter_subset_right
      _ ≤ _ := (measure_mono inter_subset_left).trans (measure_toMeasurable s).le
  · set q := toMeasurable (gaugeMeasure K η) (e.symm '' s) ∩ e.source
    have hq : MeasurableSet q := (measurableSet_toMeasurable _ _).inter e.open_source.measurableSet
    have hsq : s ⊆ e '' q := fun x hx ↦ ⟨e.symm x, ⟨subset_toMeasurable _ _ (mem_image_of_mem _ hx),
      e.map_target (hse hx)⟩, e.right_inv (hse hx)⟩
    have hqe : e '' q ⊆ e.target := image_subset_iff.2 fun y hy ↦ e.map_source hy.2
    calc chartMeasure 1 (pullbackCoeff η e.symm) s
        ≤ chartMeasure 1 (pullbackCoeff η e.symm) (e '' q) := measure_mono hsq
      _ = gaugeMeasure K η (e.symm '' (e '' q)) :=
          (key _ (e.measurableSet_image_of_subset_source hq inter_subset_right) hqe).symm
      _ = gaugeMeasure K η q := by
          congr 1
          exact e.toPartialEquiv.symm_image_image_of_subset_source inter_subset_right
      _ ≤ _ := (measure_mono inter_subset_left).trans (measure_toMeasurable _).le

end Chart

end TauCeti.GaugeMeasure
