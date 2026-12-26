/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Null.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.SecondFundamentalForm.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Lorentzian.Model.Minkowski.LeviCivita

/-!
# The expansion of light cones and null planes in Minkowski space

Let `F` be a null hypersurface of Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, and let
`F` be `C²` at the point `y` of its source. Write `(t, x) = F y`.

* If `x ≠ 0` and `t - ‖x‖` is constant along `F` near `y`, so that `F` lies near `y` in a light cone
  without its vertex, then the null second fundamental form at `y` for the null normal
  `L = -grad (t - ‖x‖) = (1, x / ‖x‖)` is `B = ‖x‖⁻¹ h`, for the screen form `h`. So the shear is
  zero, and the expansion is `θ = (n - 1) / ‖x‖` with `n = dim E`. In `ℝ^{1,3}` it is `2 / ‖x‖`.
* If `t - ⟪e, x⟫` is constant along `F` near `y`, for a unit vector `e`, so that `F` lies near `y`
  in a null plane, then for `L = (1, e)` the null second fundamental form, the expansion and the
  shear at `y` are zero.

The light cone with vertex `(c, 0)` is parametrized by `x ↦ (c + ‖x‖, x)` on `E \ {0}`
(`TauCeti.Manifold.lightCone`).

## Main results

* `TauCeti.Manifold.nullSecondFundamentalForm_neg_gradient_fst_sub_norm`,
  `TauCeti.Manifold.nullExpansion_neg_gradient_fst_sub_norm` and
  `TauCeti.Manifold.nullShear_neg_gradient_fst_sub_norm`: light cones.
* `TauCeti.Manifold.nullSecondFundamentalForm_lightCone`, `TauCeti.Manifold.nullExpansion_lightCone`
  and `TauCeti.Manifold.nullShear_lightCone`: the parametrized light cone.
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

/-- The null second fundamental form at `y` of a null hypersurface of Minkowski space along which an
optical function `u` is constant near `y`, for the null normal `-grad u`: if `-grad u` is the field
`W` near `F y`, with Fréchet derivative `W'` at `F y`, then it is
`B([v], [w]) = g(W' (dF v), dF w)`. -/
private theorem nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt [IsManifold J 2 S]
    {u : ℝ × E → ℝ} {U : Set (ℝ × E)} (hu : (minkowskiMetric E k).val.IsOpticalFunctionOn u U)
    (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : 1 ≤ k)
    (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) (hFU : F y ∈ U)
    (hconst : ∀ᶠ z in 𝓝 y, u (F z) = u (F y)) (hu2 : ContDiffAt ℝ 2 u (F y))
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

/-- If the null second fundamental form of a null hypersurface of `ℝ × E` is `c` times the screen
form, then its expansion is `(dim E - 1) c`. -/
private theorem nullExpansion_minkowskiMetric_of_eq_smul [FiniteDimensional ℝ E']
    (hF : (minkowskiMetric E k).val.IsNullHypersurface J F)
    {L : (y : S) → TangentSpace 𝓘(ℝ, ℝ × E) (F y)} {c : ℝ}
    (h : (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F L y =
      c • (minkowskiMetric E k).val.screenForm J F y) :
    (minkowskiMetric E k).val.nullExpansion J cov F L y = (finrank ℝ E - 1) * c := by
  rw [nullExpansion_eq_of_eq_smul h, ← finrank_screenSpace_minkowskiMetric_add_one hF y]
  push_cast
  ring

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
  (hk : 1 ≤ k) (hF : (minkowskiMetric E k).val.IsNullHypersurface J F) (hF0 : (F y).2 ≠ 0)
  (hconst : ∀ᶠ z in 𝓝 y, (F z).1 - ‖(F z).2‖ = (F y).1 - ‖(F y).2‖)
  (hF2 : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y)
include hcov hk hF hF0 hconst hF2

/-- **The null second fundamental form of a light cone** in Minkowski space, for the null normal
`L = -grad (t - ‖x‖) = (1, x / ‖x‖)`, is `‖x‖⁻¹` times the screen form. The hypersurface `F` is any
null hypersurface, `C²` at `y`, with `x ≠ 0` at `y`, along which `t - ‖x‖` is constant near `y`. -/
theorem nullSecondFundamentalForm_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F
        (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y =
      ‖(F y).2‖⁻¹ • (minkowskiMetric E k).val.screenForm J F y := by
  have hu := isOpticalFunctionOn_fst_sub_norm (E := E) (k := k)
  have hgrad : ∀ᶠ p in 𝓝 (F y), (minkowskiMetric E k).val.gradient
      (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p = -((1, ‖p.2‖⁻¹ • p.2) : ℝ × E) := by
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hF0] with p hp
    exact (gradient_fst_sub_norm hp).trans (Prod.neg_mk _ _).symm
  have hu2 : ContDiffAt ℝ 2 (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F y) :=
    contDiffAt_fst.sub ((contDiffAt_norm ℝ hF0).comp _ contDiffAt_snd)
  -- Tangent vectors `(s, a)` of the cone satisfy `s = ⟪x, a⟫ / ‖x‖`.
  have htan (v : TangentSpace J y) : (mfderiv J 𝓘(ℝ, ℝ × E) F y v : ℝ × E).1 =
      ‖(F y).2‖⁻¹ * ⟪(F y).2, (mfderiv J 𝓘(ℝ, ℝ × E) F y v : ℝ × E).2⟫_ℝ := by
    obtain ⟨V, hV, hL⟩ := hu.exists_isNormalOn_neg_gradient (J := J) hF.continuous hF0 hconst
    have h := hL.apply_mfderiv y (mem_of_mem_nhds hV) v
    rw [gradient_fst_sub_norm hF0, val_apply] at h
    -- `h` is stated in the tangent space at `F y`, which is `ℝ × E` by definition. So the formula
    -- for the metric on `ℝ × E` is composed with `h`, and not rewritten in it.
    have h' := (minkowskiMetric_apply_eq_inner (F y) (-(-1, -(‖(F y).2‖⁻¹ • (F y).2)))
      (mfderiv J 𝓘(ℝ, ℝ × E) F y v)).symm.trans h
    simp only [Prod.neg_mk, neg_neg, one_mul, real_inner_smul_left] at h'
    linarith
  refine LinearMap.ext₂ fun v w ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  rw [nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt hu hcov hk hF hF0 hconst hu2 hF2
    hgrad (hasFDerivAt_one_inv_norm_smul hF0), LinearMap.smul_apply, LinearMap.smul_apply,
    screenForm_mk_mk, val_apply]
  -- The left side is the form on `ℝ × E` and the right side is the metric on the tangent space at
  -- `F y`, which is `ℝ × E` by definition; `minkowskiMetric_apply` identifies the two.
  exact (minkowskiForm_fderiv_one_inv_norm_smul hF0 (htan v) (htan w)).trans
    (congrArg (‖(F y).2‖⁻¹ • ·) (minkowskiMetric_apply _ _ _).symm)

variable [FiniteDimensional ℝ E']

/-- **The expansion of a light cone** in Minkowski space `ℝ × E`, `n = dim E`, for the null normal
`L = (1, x / ‖x‖)`, is `(n - 1) / ‖x‖`. In `ℝ^{1,3}` this is `2 / ‖x‖`. -/
theorem nullExpansion_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullExpansion J cov F
        (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y =
      (finrank ℝ E - 1) / ‖(F y).2‖ :=
  nullExpansion_minkowskiMetric_of_eq_smul hF
    (nullSecondFundamentalForm_neg_gradient_fst_sub_norm hcov hk hF hF0 hconst hF2)

/-- **Light cones are shear free.** -/
theorem nullShear_neg_gradient_fst_sub_norm :
    (minkowskiMetric E k).val.nullShear J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) (F z)) y = 0 :=
  nullShear_eq_zero_iff.mpr
    ⟨_, nullSecondFundamentalForm_neg_gradient_fst_sub_norm hcov hk hF hF0 hconst hF2⟩

end LightCone

/-! ### The parametrized light cone -/

section Parametrized

variable (hcov : (minkowskiMetric E k).val.IsLeviCivitaConnection cov) (hk : 1 ≤ k) (c : ℝ)
  (x : puncturedSpace E)
include hcov hk

/-- **The null second fundamental form of the light cone** with vertex `(c, 0)` in `ℝ × E`, at the
point `(c + ‖x‖, x)` and for the null normal `L = (1, x / ‖x‖)`, is `‖x‖⁻¹` times the screen
form. -/
theorem nullSecondFundamentalForm_lightCone :
    (minkowskiMetric E k).val.nullSecondFundamentalForm 𝓘(ℝ, E) cov (lightCone E c)
        (fun z ↦ ((1, ‖(z : E)‖⁻¹ • (z : E)) : ℝ × E)) x =
      ‖(x : E)‖⁻¹ • (minkowskiMetric E k).val.screenForm 𝓘(ℝ, E) (lightCone E c) x := by
  have hL := funext fun z ↦ (neg_gradient_fst_sub_norm_lightCone (E := E) (k := k) c z).symm
  refine (congrArg (fun L ↦ (minkowskiMetric E k).val.nullSecondFundamentalForm 𝓘(ℝ, E) cov
    (lightCone E c) L x) hL).trans ?_
  rw [nullSecondFundamentalForm_neg_gradient_fst_sub_norm hcov hk (isNullHypersurface_lightCone c)
    (snd_lightCone_ne_zero c x) (.of_forall fun z ↦ by simp)
    ((contMDiff_lightCone c).contMDiffAt.of_le (by simp)), lightCone_apply]

/-- **The expansion of the light cone** with vertex `(c, 0)` in `ℝ × E`, `n = dim E`, at the point
`(c + ‖x‖, x)` and for the null normal `L = (1, x / ‖x‖)`, is `(n - 1) / ‖x‖`. -/
theorem nullExpansion_lightCone :
    (minkowskiMetric E k).val.nullExpansion 𝓘(ℝ, E) cov (lightCone E c)
        (fun z ↦ ((1, ‖(z : E)‖⁻¹ • (z : E)) : ℝ × E)) x = (finrank ℝ E - 1) / ‖(x : E)‖ :=
  nullExpansion_minkowskiMetric_of_eq_smul (isNullHypersurface_lightCone c)
    (nullSecondFundamentalForm_lightCone hcov hk c x)

/-- **The light cone is shear free**, for the null normal `L = (1, x / ‖x‖)`. -/
theorem nullShear_lightCone :
    (minkowskiMetric E k).val.nullShear 𝓘(ℝ, E) cov (lightCone E c)
      (fun z ↦ ((1, ‖(z : E)‖⁻¹ • (z : E)) : ℝ × E)) x = 0 :=
  nullShear_eq_zero_iff.mpr ⟨_, nullSecondFundamentalForm_lightCone hcov hk c x⟩

end Parametrized

/-- In Minkowski space `ℝ^{1,3}` the light cone has expansion `2 / ‖x‖` for `L = (1, x / ‖x‖)`. -/
example {cov : CovariantDerivative 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ℝ × EuclideanSpace ℝ (Fin 3)) (fun x : ℝ × EuclideanSpace ℝ (Fin 3) ↦
        TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) x)}
    (hcov : (minkowskiMetric (EuclideanSpace ℝ (Fin 3)) ∞).val.IsLeviCivitaConnection cov)
    (x : puncturedSpace (EuclideanSpace ℝ (Fin 3))) :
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
  (hconst : ∀ᶠ z in 𝓝 y, (F z).1 - ⟪e, (F z).2⟫_ℝ = (F y).1 - ⟪e, (F y).2⟫_ℝ)
  (hF2 : ContMDiffAt J 𝓘(ℝ, ℝ × E) 2 F y)
include hcov hk hF he hconst hF2

/-- **Null planes have zero null second fundamental form**, for the null normal
`L = -grad (t - ⟪e, x⟫) = (1, e)`. The hypersurface `F` is any null hypersurface, `C²` at `y`,
along which `t - ⟪e, x⟫` is constant near `y`, for a unit vector `e`. -/
theorem nullSecondFundamentalForm_neg_gradient_fst_sub_inner :
    (minkowskiMetric E k).val.nullSecondFundamentalForm J cov F
      (fun z ↦ -(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) (F z)) y =
      0 := by
  refine LinearMap.ext₂ fun v w ↦ ?_
  induction v using Submodule.Quotient.induction_on with | H v => ?_
  induction w using Submodule.Quotient.induction_on with | H w => ?_
  rw [nullSecondFundamentalForm_neg_gradient_mk_mk_of_hasFDerivAt
    (isOpticalFunctionOn_fst_sub_inner he) hcov hk hF (mem_univ _) hconst
    (contDiffAt_fst.sub (contDiffAt_const.inner ℝ contDiffAt_snd)) hF2
    (W := fun _ ↦ (1, e)) (W' := 0)
    (.of_forall fun p ↦ (gradient_fst_sub_inner e p).trans (Prod.neg_mk _ _).symm)
    (hasFDerivAt_const _ _)]
  have h0 (a b : ℝ × E) : minkowskiForm E ((0 : ℝ × E →L[ℝ] ℝ × E) a) b = 0 := by
    rw [zero_apply, map_zero, LinearMap.zero_apply]
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  -- The tangent space at `F y` is `ℝ × E` by definition.
  exact h0 _ _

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
