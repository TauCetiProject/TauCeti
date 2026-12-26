/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.SecondFundamentalForm.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Gradient

/-!
# The expansion of light cones and null planes in Minkowski space

Let `F` be a null hypersurface of Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`.

* If `t - ‖x‖` is locally constant along `F` and `x ≠ 0` on `F`, so that `F` lies in the light cones
  without their vertices, then the null second fundamental form for the null normal
  `L = -grad (t - ‖x‖) = (1, x / ‖x‖)` is `B = ‖x‖⁻¹ h`, for the screen form `h`. So the shear is
  zero, and the expansion is `θ = (n - 1) / ‖x‖` with `n = dim E`. In `ℝ^{1,3}` it is `2 / ‖x‖`.
* If `t - ⟪e, x⟫` is locally constant along `F`, for a unit vector `e`, so that `F` lies in the null
  planes, then for `L = (1, e)` the null second fundamental form, the expansion and the shear are
  zero.

The light cone with vertex `(c, 0)` is parametrized by `x ↦ (c + ‖x‖, x)` on `E \ {0}`
(`TauCeti.Manifold.lightCone`).

## Main results

* `TauCeti.Manifold.nullSecondFundamentalForm_neg_gradient_fst_sub_norm`,
  `TauCeti.Manifold.nullExpansion_neg_gradient_fst_sub_norm` and
  `TauCeti.Manifold.nullShear_neg_gradient_fst_sub_norm`: light cones.
* `TauCeti.Manifold.nullExpansion_lightCone`: the parametrized light cone.
* `TauCeti.Manifold.nullSecondFundamentalForm_neg_gradient_fst_sub_inner`,
  `TauCeti.Manifold.nullExpansion_neg_gradient_fst_sub_inner` and
  `TauCeti.Manifold.nullShear_neg_gradient_fst_sub_inner`: null planes.
-/

public section

noncomputable section

open Bundle Function Module Set Topology TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}
  {cov : CovariantDerivative 𝓘(ℝ, ℝ × E) (ℝ × E) (fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H' S] {F : S → ℝ × E} {y : S}

/-- The null second fundamental form of a null hypersurface of Minkowski space along which an
optical function `u` is locally constant, for the null normal `-grad u`: if `-grad u` is the field
`W` near `F y`, with Fréchet derivative `W'` at `F y`, then it is
`B([v], [w]) = g(W' (dF v), dF w)`. -/
private theorem nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt [IsManifold J 2 S]
    {u : ℝ × E → ℝ} {U : Set (ℝ × E)} (hu : (minkowskiMetric E k).val.IsOpticalFunctionOn u U)
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) (hFU : ∀ y, F y ∈ U)
    (hconst : ∀ y, ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hu2 : ContDiffAt ℝ 2 u (F y))
    (hF2 : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y) {W : ℝ × E → ℝ × E} {W' : ℝ × E →L[ℝ] ℝ × E}
    (hW : ∀ᶠ p in 𝓝 (F y), (minkowskiMetric E k).val.gradient u p = -W p)
    (hW' : HasFDerivAt W W' (F y)) (v w : TangentSpace J y) :
    (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F
        (fun z ↦ -(minkowskiMetric E k).val.gradient u (F z)) y
        (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) =
      minkowskiForm E (W' (mfderiv J 𝓘(ℝ, ℝ × E) F y v)) (mfderiv J 𝓘(ℝ, ℝ × E) F y w) := by
  -- The gradient is a map `ℝ × E → ℝ × E`, and its Fréchet derivative at `F y` is `-W'`.
  have hG : HasFDerivAt (fun p ↦ ((minkowskiMetric E k).val.gradient u p : ℝ × E)) (-W') (F y) :=
    hW'.neg.congr_of_eventuallyEq hW
  have h1 (a : ℝ × E) : cov ((minkowskiMetric E k).val.gradient u) (F y) a = (-W' a : ℝ × E) :=
    (leviCivita_minkowskiMetric_eq_fderiv hcov hG.differentiableAt a).trans
      (DFunLike.congr_fun hG.fderiv a)
  have h2 (a b : ℝ × E) : -minkowskiForm E (-W' a) b = minkowskiForm E (W' a) b := by
    rw [map_neg, LinearMap.neg_apply, neg_neg]
  rw [hu.nullSecondFundamentalForm_neg_gradient_mk_mk hcov hk hF hFU hconst hu2.contMDiffAt hF2,
    val_apply]
  -- The tangent spaces of `ℝ × E` are `ℝ × E` by definition.
  refine (congrArg (fun a : ℝ × E ↦ -minkowskiMetric E k (F y) a _) (h1 _)).trans ?_
  exact (congrArg Neg.neg (minkowskiMetric_apply _ _ _)).trans (h2 _ _)

/-- The model space of a null hypersurface of `ℝ × E` has the dimension of `E`, so its screen spaces
have dimension `dim E - 1`. -/
theorem finrank_screenSpace_minkowskiMetric_add_one
    (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) (y : S) :
    finrank ℝ ((minkowskiMetric E k).val.ScreenSpace J F y) + 1 = finrank ℝ E := by
  have h1 := hF.finrank_screenSpace_add_one y
  have h2 := hF.finrank_add_one
  rw [finrank_prod, finrank_self] at h2
  lia

/-! ### Light cones -/

omit [FiniteDimensional ℝ E] in
/-- The derivative of the field `(1, x / ‖x‖)` on `ℝ × E` away from `x = 0`. -/
private theorem hasFDerivAt_one_inv_norm_smul {p : ℝ × E} (hp : p.2 ≠ 0) :
    HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × E ↦ ((1, ‖q.2‖⁻¹ • q.2) : ℝ × E))
      ((0 : ℝ × E →L[ℝ] ℝ).prod ((‖p.2‖⁻¹ • ContinuousLinearMap.id ℝ E -
        (‖p.2‖ ^ 3)⁻¹ • (innerSL ℝ p.2).smulRight p.2) ∘SL ContinuousLinearMap.snd ℝ ℝ E)) p := by
  have hr := hasFDerivAt_norm_rpow_smul_self_of_ne (-1) hp
  simp only [Real.rpow_neg_one] at hr
  have h3 : ‖p.2‖ ^ (-1 - 2 : ℝ) = (‖p.2‖ ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (norm_nonneg _)]
    norm_num
  rw [h3] at hr
  refine ((hasFDerivAt_const (1 : ℝ) p).prodMk (hr.comp p hasFDerivAt_snd)).congr_fderiv
    (ContinuousLinearMap.ext fun a ↦ ?_)
  simp [sub_eq_add_neg, smul_smul]

omit [FiniteDimensional ℝ E] in
/-- On vectors `(s, a)` with `s = ⟪x, a⟫ / ‖x‖`, the form `g(W' a, b)` for the derivative `W'` of
the field `(1, x / ‖x‖)` is `‖x‖⁻¹ g(a, b)`. -/
private theorem minkowskiForm_fderiv_one_inv_norm_smul {x : E} (hx : x ≠ 0) {a b : ℝ × E}
    (ha : a.1 = ‖x‖⁻¹ * ⟪x, a.2⟫_ℝ) (hb : b.1 = ‖x‖⁻¹ * ⟪x, b.2⟫_ℝ) :
    minkowskiForm E ((0 : ℝ × E →L[ℝ] ℝ).prod ((‖x‖⁻¹ • ContinuousLinearMap.id ℝ E -
      (‖x‖ ^ 3)⁻¹ • (innerSL ℝ x).smulRight x) ∘SL ContinuousLinearMap.snd ℝ ℝ E) a) b =
      ‖x‖⁻¹ • minkowskiForm E a b := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [minkowskiForm_apply, minkowskiForm_apply, ha, hb]
  simp [inner_sub_left, real_inner_smul_left]
  field_simp
  ring

section LightCone

variable [IsManifold J 2 S] (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
  (hk : 1 ≤ k) (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) (hF0 : ∀ y, (F y).2 ≠ 0)
  (hconst : ∀ y, ∀ᶠ z in 𝓝 y, (F z).1 - ‖(F z).2‖ = (F y).1 - ‖(F y).2‖)
  (hF2 : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y)
include hcov hk hF hF0 hconst hF2

/-- **The null second fundamental form of a light cone** in Minkowski space, for the null normal
`L = -grad (t - ‖x‖) = (1, x / ‖x‖)`, is `‖x‖⁻¹` times the screen form. The hypersurface `F` is any
null hypersurface with `x ≠ 0` along which `t - ‖x‖` is locally constant. -/
theorem nullSecondFundamentalForm_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F
        (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y =
      ‖(F y).2‖⁻¹ • (minkowskiMetric E k).val.screenForm J F y := by
  have hx := hF0 y
  have hu := isOpticalFunctionOn_fst_sub_norm (E := E) (k := k)
  have hgrad : ∀ᶠ p in 𝓝 (F y), (minkowskiMetric E k).val.gradient
      (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p = -((1, ‖p.2‖⁻¹ • p.2) : ℝ × E) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx] with p hp
    exact (gradient_fst_sub_norm hp).trans (Prod.neg_mk _ _).symm
  have hu2 : ContDiffAt ℝ 2 (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F y) :=
    contDiffAt_fst.sub ((contDiffAt_norm ℝ hx).comp _ contDiffAt_snd)
  -- Tangent vectors `(s, a)` of the cone satisfy `s = ⟪x, a⟫ / ‖x‖`.
  have htan (v : TangentSpace J y) : (mfderiv J 𝓘(ℝ, ℝ × E) F y v : ℝ × E).1 =
      ‖(F y).2‖⁻¹ * ⟪(F y).2, (mfderiv J 𝓘(ℝ, ℝ × E) F y v : ℝ × E).2⟫_ℝ := by
    have h := (hu.isNormalOn_neg_gradient (J := J) hF0 hconst hF.continuous).apply_mfderiv y
      (mem_univ y) v
    rw [gradient_fst_sub_norm hx, val_apply] at h
    have h' := (minkowskiMetric_apply_eq_inner (F y) (-(-1, -(‖(F y).2‖⁻¹ • (F y).2)))
      (mfderiv J 𝓘(ℝ, ℝ × E) F y v)).symm.trans h
    simp only [Prod.neg_mk, neg_neg, one_mul, real_inner_smul_left] at h'
    linarith
  refine LinearMap.ext₂ fun v w ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  rw [nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt hu hcov hk hF hF0 hconst hu2 hF2
    hgrad (hasFDerivAt_one_inv_norm_smul hx), LinearMap.smul_apply, LinearMap.smul_apply,
    screenForm_mk_mk, val_apply]
  exact (minkowskiForm_fderiv_one_inv_norm_smul hx (htan v) (htan w)).trans
    (congrArg (‖(F y).2‖⁻¹ • ·) (minkowskiMetric_apply _ _ _).symm)

variable [FiniteDimensional ℝ E']

/-- **The expansion of a light cone** in Minkowski space `ℝ × E`, `n = dim E`, for the null normal
`L = (1, x / ‖x‖)`, is `(n - 1) / ‖x‖`. In `ℝ^{1,3}` this is `2 / ‖x‖`. -/
theorem nullExpansion_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullExpansion J cov F
        (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y =
      (finrank ℝ E - 1) / ‖(F y).2‖ := by
  rw [nullExpansion_eq_of_eq_smul
      (nullSecondFundamentalForm_neg_gradient_fst_sub_norm hcov hk hF hF0 hconst hF2),
    ← finrank_screenSpace_minkowskiMetric_add_one hF y]
  push_cast
  ring

/-- **Light cones are shear free.** -/
theorem nullShear_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullShear J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y = 0 :=
  nullShear_eq_zero_iff.mpr
    ⟨_, nullSecondFundamentalForm_neg_gradient_fst_sub_norm hcov hk hF hF0 hconst hF2⟩

end LightCone

/-! ### The parametrized light cone -/

/-- **The expansion of the light cone** with vertex `(c, 0)` in `ℝ × E`, `n = dim E`, at the point
`(c + ‖x‖, x)` and for the null normal `L = (1, x / ‖x‖)`, is `(n - 1) / ‖x‖`. -/
theorem nullExpansion_lightCone (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
    (hk : 1 ≤ k) (c : ℝ) (x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens E)) :
    (minkowskiMetric E k).val.nullExpansion 𝓘(ℝ, E) cov (lightCone E c)
        (fun z ↦ ((1, ‖(z : E)‖⁻¹ • (z : E)) : ℝ × E)) x = (finrank ℝ E - 1) / ‖(x : E)‖ := by
  have hL := funext fun z ↦ (neg_gradient_fst_sub_norm_lightCone (E := E) (k := k) c z).symm
  refine (congrArg (fun L ↦ (minkowskiMetric E k).val.nullExpansion 𝓘(ℝ, E) cov (lightCone E c) L x)
    hL).trans ?_
  rw [nullExpansion_neg_gradient_fst_sub_norm hcov hk (isNullHypersurface_lightCone c)
    (snd_lightCone_ne_zero c) (fun x ↦ .of_forall fun z ↦ by simp)
    ((contMDiff_lightCone c).contMDiffAt.of_le (by simp)), lightCone_apply]

/-- In Minkowski space `ℝ^{1,3}` the light cone has expansion `2 / ‖x‖` for `L = (1, x / ‖x‖)`. -/
example {cov : CovariantDerivative 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ℝ × EuclideanSpace ℝ (Fin 3)) (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) x)}
    (hcov : (minkowskiMetric (EuclideanSpace ℝ (Fin 3)) ∞).val.IsLeviCivitaConnection cov)
    (x : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens (EuclideanSpace ℝ (Fin 3)))) :
    (minkowskiMetric (EuclideanSpace ℝ (Fin 3)) ∞).val.nullExpansion
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) cov (lightCone _ 0)
        (fun z ↦ ((1, ‖(z : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (z : EuclideanSpace ℝ (Fin 3))) :
          ℝ × EuclideanSpace ℝ (Fin 3))) x = 2 / ‖(x : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [nullExpansion_lightCone hcov (by simp), finrank_euclideanSpace_fin]
  norm_num

/-! ### Null planes -/

section NullPlane

variable [IsManifold J 2 S] (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov)
  (hk : 1 ≤ k) (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) {e : E} (he : ‖e‖ = 1)
  (hconst : ∀ y, ∀ᶠ z in 𝓝 y, (F z).1 - ⟪e, (F z).2⟫_ℝ = (F y).1 - ⟪e, (F y).2⟫_ℝ)
  (hF2 : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y)
include hcov hk hF he hconst hF2

/-- **Null planes have zero null second fundamental form**, for the null normal
`L = -grad (t - ⟪e, x⟫) = (1, e)`. The hypersurface `F` is any null hypersurface along which
`t - ⟪e, x⟫` is locally constant, for a unit vector `e`. -/
theorem nullSecondFundamentalForm_neg_gradient_fst_sub_inner :
    (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (F z)) y =
      0 := by
  refine LinearMap.ext₂ fun v w ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  rw [nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt
    (isOpticalFunctionOn_fst_sub_inner he) hcov hk hF (fun _ ↦ mem_univ _) hconst
    (contDiffAt_fst.sub (contDiffAt_const.inner ℝ contDiffAt_snd)) hF2
    (W := fun _ ↦ (1, e)) (W' := 0)
    (.of_forall fun p ↦ (gradient_fst_sub_inner e p).trans (Prod.neg_mk _ _).symm)
    (hasFDerivAt_const _ _)]
  exact (minkowskiForm E).map_zero₂ _

variable [FiniteDimensional ℝ E']

/-- **Null planes have zero expansion**, for the null normal `L = (1, e)`. -/
theorem nullExpansion_neg_gradient_fst_sub_inner :
    (minkowskiMetric E k).val.nullExpansion J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (F z)) y =
      0 := by
  rw [nullExpansion_def,
    nullSecondFundamentalForm_neg_gradient_fst_sub_inner hcov hk hF he hconst hF2, map_zero]

/-- **Null planes are shear free.** -/
theorem nullShear_neg_gradient_fst_sub_inner :
    (minkowskiMetric E k).val.nullShear J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (F z)) y =
      0 := by
  rw [nullShear_def,
    nullSecondFundamentalForm_neg_gradient_fst_sub_inner hcov hk hF he hconst hF2, map_zero]

end NullPlane

end TauCeti.Manifold
