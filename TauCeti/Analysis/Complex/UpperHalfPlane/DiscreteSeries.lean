/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure

/-!
# The holomorphic discrete series action on weighted Bergman spaces

For a natural number `n` let `A²_n` be the weighted Bergman space of the upper half-plane for the
measure `y ^ (n - 2) dx dy`, `weightedBergmanSpace ℂ upperHalfPlaneOpens
(upperHalfPlaneWeightedMeasure (n - 2))`. With the automorphy factor `j(g, z) = c z + d`
(Mathlib's `UpperHalfPlane.denom`) of `g = [[a, b], [c, d]]`, an element `g ∈ SL(2, ℝ)` acts on
functions by the inverse-matrix convention

`(π_n(g) f)(z) = j(g⁻¹, z) ^ (-n) f(g⁻¹ • z)`

(`TauCeti.discreteSeriesFun`), which makes `π_n` a representation: `π_n(g h) = π_n(g) π_n(h)` on
the upper half-plane by the cocycle relation of `j`. Since `Im (g • z) = Im z / |j(g, z)|²`, the
weight `y ^ (n - 2) dx dy = y ^ n · (y ^ (-2) dx dy)` and Mathlib's `SL(2, ℝ)`-invariance of the
hyperbolic measure `y ^ (-2) dx dy` give `‖π_n(g) f‖ = ‖f‖`. So `π_n` is a group homomorphism
from `SL(2, ℝ)` to the linear isometric automorphisms of `A²_n`
(`TauCeti.holomorphicDiscreteSeries`). The center `{±1}` acts by `(±1) ^ n`, so for even `n` the
representation descends to `PSL(2, ℝ)` (`TauCeti.holomorphicDiscreteSeriesPSL`).

## Main results

* `TauCeti.lintegral_upperHalfPlaneWeightedMeasure`: integrals against `y ^ α dx dy` as
  integrals over `ℍ` against Mathlib's invariant measure `volume`, with the factor `y ^ (α + 2)`.
* `TauCeti.discreteSeriesFun_mul`, `TauCeti.discreteSeriesFun_one`: the action law on `ℍ`.
* `TauCeti.differentiableOn_discreteSeriesFun`: the action preserves holomorphy on `ℍ`.
* `TauCeti.eLpNorm_discreteSeriesFun`: the action preserves the norm of `L²(y ^ (n - 2) dx dy)`.
* `TauCeti.holomorphicDiscreteSeries n : SL(2, ℝ) →* (A²_n ≃ₗᵢ[ℂ] A²_n)` and its descent
  `TauCeti.holomorphicDiscreteSeriesPSL` to `PSL(2, ℝ)` for even `n`.

This is the automorphy-factor and unitarity step of the holomorphic discrete series of
VonNeumannAlgebras Layer 9.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Set UpperHalfPlane Matrix.SpecialLinearGroup
open scoped ENNReal NNReal MatrixGroups

namespace TauCeti

/-- **Weighted area integrals on the upper half-plane as hyperbolic integrals.** The integral of
any function against `y ^ α dx dy` is the integral over `ℍ`, against Mathlib's invariant measure
`y ^ (-2) dx dy`, of the function times `y ^ (α + 2)`. -/
theorem lintegral_upperHalfPlaneWeightedMeasure (α : ℝ) (h : ℂ → ℝ≥0∞) :
    ∫⁻ z, h z ∂upperHalfPlaneWeightedMeasure α =
      ∫⁻ τ : ℍ, ENNReal.ofReal (τ.im ^ (α + 2)) * h τ := by
  have hd : Measurable fun z : ℂ ↦ ENNReal.ofReal (z.im ^ α) :=
    (Complex.measurable_im.pow_const α).ennreal_ofReal
  have hdens : (fun τ : ℍ ↦ (((1 / NNReal.mk τ.im τ.im_pos.le) ^ 2 : ℝ≥0) : ℝ≥0∞)) =
      fun τ ↦ ENNReal.ofReal ((τ.im ^ 2)⁻¹) := by
    funext τ
    rw [← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp
  rw [upperHalfPlaneWeightedMeasure_def, weightedAreaMeasure_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hd
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), coe_upperHalfPlaneOpens,
    ← UpperHalfPlane.range_coe, ← measurableEmbedding_coe.map_comap,
    measurableEmbedding_coe.lintegral_map, UpperHalfPlane.volume_def, hdens,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (show Measurable fun τ : ℍ ↦ ENNReal.ofReal ((τ.im ^ 2)⁻¹) from
        (UpperHalfPlane.continuous_im.measurable.pow_const 2).inv.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun τ ↦ ?_
  simp only [Pi.mul_apply]
  rw [← mul_assoc]
  congr 1
  have hy := τ.im_pos
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 (pow_nonneg hy.le 2))]
  congr 1
  rw [UpperHalfPlane.coe_im, Real.rpow_add hy, Real.rpow_two]
  field_simp

/-- For `g ∈ SL(2, ℝ)` and `τ ∈ ℍ`, the point `g • τ` is the Möbius value
`num g τ / denom g τ` of the image of `g` in `GL(2, ℝ)`. -/
theorem coe_specialLinearGroup_smul_eq_num_div_denom (g : SL(2, ℝ)) (τ : ℍ) :
    ((g • τ : ℍ) : ℂ) = num (mapGL ℝ g) τ / denom (mapGL ℝ g) τ := by
  rw [MulAction.compHom_smul_def, coe_smul_of_det_pos (by simp [det_mapGL])]

/-- For `g ∈ SL(2, ℝ)`, `Im (g • τ) = Im τ / |j(g, τ)|²`. -/
theorem im_specialLinearGroup_smul (g : SL(2, ℝ)) (τ : ℍ) :
    (g • τ).im = τ.im / Complex.normSq (denom (mapGL ℝ g) τ) := by
  rw [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq, det_mapGL]
  simp

/-- The holomorphic discrete series action of weight `n` on functions on the upper half-plane:
`(π_n(g) f)(z) = j(g⁻¹, z) ^ (-n) f(g⁻¹ • z)`, with the automorphy factor
`j(g, z) = denom g z = c z + d` and the Möbius map `g⁻¹ • z = num g⁻¹ z / denom g⁻¹ z`, read on
all of `ℂ` (only the values on the upper half-plane matter). -/
def discreteSeriesFun (n : ℕ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (denom (mapGL ℝ g⁻¹) z ^ n)⁻¹ * f (num (mapGL ℝ g⁻¹) z / denom (mapGL ℝ g⁻¹) z)

/-- Unfolding lemma for `TauCeti.discreteSeriesFun`. -/
theorem discreteSeriesFun_def (n : ℕ) (g : SL(2, ℝ)) (f : ℂ → ℂ) (z : ℂ) :
    discreteSeriesFun n g f z =
      (denom (mapGL ℝ g⁻¹) z ^ n)⁻¹ * f (num (mapGL ℝ g⁻¹) z / denom (mapGL ℝ g⁻¹) z) :=
  (rfl)

variable {n : ℕ}

/-- On the upper half-plane, `(π_n(g) f)(τ) = j(g⁻¹, τ) ^ (-n) f(g⁻¹ • τ)`. -/
theorem discreteSeriesFun_coe (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    discreteSeriesFun n g f τ = (denom (mapGL ℝ g⁻¹) τ ^ n)⁻¹ * f ↑(g⁻¹ • τ) := by
  rw [discreteSeriesFun_def, coe_specialLinearGroup_smul_eq_num_div_denom]

/-- The identity acts trivially on the upper half-plane. -/
theorem discreteSeriesFun_one (f : ℂ → ℂ) (τ : ℍ) : discreteSeriesFun n 1 f τ = f τ := by
  rw [discreteSeriesFun_coe, inv_one, one_smul, map_one, denom_one, one_pow, inv_one, one_mul]

/-- **The action law** `π_n(g h) = π_n(g) π_n(h)` on the upper half-plane, from the cocycle
relation `j(h⁻¹ g⁻¹, τ) = j(h⁻¹, g⁻¹ • τ) j(g⁻¹, τ)`. -/
theorem discreteSeriesFun_mul (g h : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    discreteSeriesFun n (g * h) f τ = discreteSeriesFun n g (discreteSeriesFun n h f) τ := by
  rw [discreteSeriesFun_coe, discreteSeriesFun_coe, discreteSeriesFun_coe, mul_inv_rev, mul_smul,
    map_mul, denom_cocycle _ _ (ne_of_gt τ.im_pos),
    ← coe_specialLinearGroup_smul_eq_num_div_denom, mul_pow, mul_inv]
  ring

/-- The action preserves holomorphy on the upper half-plane. -/
theorem differentiableOn_discreteSeriesFun (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    DifferentiableOn ℂ (discreteSeriesFun n g f) upperHalfPlaneSet := by
  set γ := mapGL ℝ g⁻¹
  have hden : Differentiable ℂ (denom γ) := by
    rw [show denom γ = fun z : ℂ ↦ (γ 1 0 : ℂ) * z + γ 1 1 from rfl]
    fun_prop
  have hnum : Differentiable ℂ (num γ) := by
    rw [show num γ = fun z : ℂ ↦ (γ 0 0 : ℂ) * z + γ 0 1 from rfl]
    fun_prop
  have hne : ∀ z ∈ upperHalfPlaneSet, denom γ z ≠ 0 := fun z hz ↦
    denom_ne_zero_of_im γ (ne_of_gt hz)
  have hmaps : MapsTo (fun z ↦ num γ z / denom γ z) upperHalfPlaneSet upperHalfPlaneSet :=
    fun z hz ↦ by
      have : 0 < z.im := hz
      change 0 < (num γ z / denom γ z).im
      rw [moebius_im, det_mapGL]
      exact div_pos (by simpa using this) (normSq_denom_pos γ (ne_of_gt this))
  refine fun z hz ↦ DifferentiableWithinAt.mul ?_ ?_
  · exact ((hden z).pow n).differentiableWithinAt.inv (pow_ne_zero n (hne z hz))
  · exact (hf.comp (fun w hw ↦ ((hnum w).div (hden w) (hne w hw)).differentiableWithinAt)
      hmaps) z hz

/-- The pointwise form of unitarity: `y ^ n |π_n(g) f(τ)|² = Im(g⁻¹ • τ) ^ n |f(g⁻¹ • τ)|²`. -/
theorem ofReal_im_pow_mul_enorm_discreteSeriesFun_sq (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    ENNReal.ofReal (τ.im ^ n) * ‖discreteSeriesFun n g f τ‖ₑ ^ 2 =
      ENNReal.ofReal ((g⁻¹ • τ).im ^ n) * ‖f ↑(g⁻¹ • τ)‖ₑ ^ 2 := by
  have hD : denom (mapGL ℝ g⁻¹) τ ≠ 0 := denom_ne_zero _ τ
  have hy := τ.im_pos
  rw [discreteSeriesFun_coe, im_specialLinearGroup_smul, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg hy.le n),
    ← ENNReal.ofReal_mul (pow_nonneg (div_nonneg hy.le (Complex.normSq_nonneg _)) n)]
  congr 1
  rw [norm_mul, norm_inv, norm_pow, Complex.normSq_eq_norm_sq, div_pow, mul_pow, inv_pow,
    ← pow_mul, ← pow_mul]
  have : ‖denom (mapGL ℝ g⁻¹) τ‖ ≠ 0 := norm_ne_zero_iff.2 hD
  field_simp
  ring

/-- **Unitarity, integrated form**: the action preserves `∫ |f|² y ^ (n - 2) dx dy`. -/
theorem lintegral_enorm_discreteSeriesFun_sq (g : SL(2, ℝ)) (f : ℂ → ℂ) :
    ∫⁻ z, ‖discreteSeriesFun n g f z‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure (n - 2) =
      ∫⁻ z, ‖f z‖ₑ ^ 2 ∂upperHalfPlaneWeightedMeasure (n - 2) := by
  rw [lintegral_upperHalfPlaneWeightedMeasure, lintegral_upperHalfPlaneWeightedMeasure,
    sub_add_cancel]
  simp_rw [Real.rpow_natCast, ofReal_im_pow_mul_enorm_discreteSeriesFun_sq]
  exact (measurePreserving_smul g⁻¹ (volume : Measure ℍ)).lintegral_comp_emb
    (MeasurableEquiv.smul g⁻¹).measurableEmbedding
    fun τ ↦ ENNReal.ofReal (τ.im ^ n) * ‖f τ‖ₑ ^ 2

/-- A function continuous on the upper half-plane is almost everywhere strongly measurable for
`y ^ α dx dy`, which is concentrated on the upper half-plane. -/
theorem aestronglyMeasurable_upperHalfPlaneWeightedMeasure {α : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f upperHalfPlaneSet) :
    AEStronglyMeasurable f (upperHalfPlaneWeightedMeasure α) := by
  rw [upperHalfPlaneWeightedMeasure_def, weightedAreaMeasure_eq_withDensity,
    coe_upperHalfPlaneOpens]
  exact (hf.aestronglyMeasurable isOpen_upperHalfPlaneSet.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- **Unitarity**: the action preserves the norm of `L²(y ^ (n - 2) dx dy)` on functions
holomorphic on the upper half-plane. -/
theorem eLpNorm_discreteSeriesFun (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    eLpNorm (discreteSeriesFun n g f) 2 (upperHalfPlaneWeightedMeasure (n - 2)) =
      eLpNorm f 2 (upperHalfPlaneWeightedMeasure (n - 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_upperHalfPlaneWeightedMeasure
        (differentiableOn_discreteSeriesFun g hf).continuousOn),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_upperHalfPlaneWeightedMeasure hf.continuousOn)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, lintegral_enorm_discreteSeriesFun_sq]

/-- The action carries functions holomorphic on the upper half-plane and square integrable for
`y ^ (n - 2) dx dy` to square-integrable functions. -/
theorem memLp_discreteSeriesFun (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet)
    (hm : MemLp f 2 (upperHalfPlaneWeightedMeasure (n - 2))) :
    MemLp (discreteSeriesFun n g f) 2 (upperHalfPlaneWeightedMeasure (n - 2)) := by
  rw [memLp_iff, eLpNorm_discreteSeriesFun g hf]
  exact memLp_iff.1 hm

/-- The weighted Bergman space `A²_n` of the upper half-plane for `y ^ (n - 2) dx dy`, on which
the holomorphic discrete series of weight `n` acts. -/
abbrev discreteSeriesSpace (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (upperHalfPlaneWeightedMeasure (n - 2))) :=
  weightedBergmanSpace ℂ upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure (n - 2))

namespace DiscreteSeries

open WeightedBergmanSpace

/-- The holomorphic representatives of `A²_n` are holomorphic on the upper half-plane. -/
theorem differentiableOn_representative (u : discreteSeriesSpace n) :
    DifferentiableOn ℂ (representative u) upperHalfPlaneSet :=
  coe_upperHalfPlaneOpens ▸ WeightedBergmanSpace.differentiableOn_representative u

/-- The action of `g ∈ SL(2, ℝ)` on `A²_n`, as a linear map. -/
def actLinearMap (n : ℕ) (g : SL(2, ℝ)) : discreteSeriesSpace n →ₗ[ℂ] discreteSeriesSpace n where
  toFun u := of (discreteSeriesFun n g (representative u))
    (coe_upperHalfPlaneOpens ▸
      differentiableOn_discreteSeriesFun g (differentiableOn_representative u))
    (memLp_discreteSeriesFun g (differentiableOn_representative u)
      ((Lp.memLp (u : Lp ℂ 2 (upperHalfPlaneWeightedMeasure ((n : ℝ) - 2)))).ae_eq
        (coeFn_ae_eq_representative u)))
  map_add' u v := ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    have h₁ := mem_upperHalfPlaneOpens.2 z.im_pos
    have h₂ := mem_upperHalfPlaneOpens.2 (g⁻¹ • z).im_pos
    simp only [representative_add _ _ h₁, representative_of _ _ _ h₁, discreteSeriesFun_coe,
      representative_add _ _ h₂, mul_add]
  map_smul' c u := ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    have h₁ := mem_upperHalfPlaneOpens.2 z.im_pos
    have h₂ := mem_upperHalfPlaneOpens.2 (g⁻¹ • z).im_pos
    simp only [representative_smul _ _ h₁, representative_of _ _ _ h₁, discreteSeriesFun_coe,
      representative_smul _ _ h₂, RingHom.id_apply, smul_eq_mul]
    ring

/-- The holomorphic representative of `π_n(g) u` is `π_n(g)` of the representative of `u`, on the
upper half-plane. -/
theorem representative_actLinearMap (g : SL(2, ℝ)) (u : discreteSeriesSpace n) (τ : ℍ) :
    WeightedBergmanSpace.representative (actLinearMap n g u) τ =
      discreteSeriesFun n g (WeightedBergmanSpace.representative u) τ :=
  WeightedBergmanSpace.representative_of _ _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos)

/-- The action preserves norms. -/
theorem norm_actLinearMap (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    ‖actLinearMap n g u‖ = ‖u‖ := by
  rw [actLinearMap, LinearMap.coe_mk, AddHom.coe_mk, norm_of,
    eLpNorm_discreteSeriesFun g (differentiableOn_representative u), ← Submodule.norm_coe,
    Lp.norm_def, eLpNorm_congr_ae (coeFn_ae_eq_representative u)]

/-- The identity acts trivially on `A²_n`. -/
theorem actLinearMap_one (u : discreteSeriesSpace n) : actLinearMap n 1 u = u :=
  WeightedBergmanSpace.ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    rw [representative_actLinearMap, discreteSeriesFun_one]

/-- The action law on `A²_n`. -/
theorem actLinearMap_mul (g h : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    actLinearMap n (g * h) u = actLinearMap n g (actLinearMap n h u) :=
  WeightedBergmanSpace.ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    rw [representative_actLinearMap, representative_actLinearMap, discreteSeriesFun_mul,
      discreteSeriesFun_coe g, discreteSeriesFun_coe g, representative_actLinearMap]

end DiscreteSeries

open DiscreteSeries in
/-- **The holomorphic discrete series of weight `n`** as a group homomorphism from `SL(2, ℝ)` to
the linear isometric automorphisms of `A²_n`: `(π_n(g) f)(z) = j(g⁻¹, z) ^ (-n) f(g⁻¹ • z)`. -/
def holomorphicDiscreteSeries (n : ℕ) :
    SL(2, ℝ) →* (discreteSeriesSpace n ≃ₗᵢ[ℂ] discreteSeriesSpace n) where
  toFun g :=
    { toLinearEquiv :=
        { actLinearMap n g with
          invFun := actLinearMap n g⁻¹
          left_inv u := by
            change actLinearMap n g⁻¹ (actLinearMap n g u) = u
            rw [← actLinearMap_mul, inv_mul_cancel, actLinearMap_one]
          right_inv u := by
            change actLinearMap n g (actLinearMap n g⁻¹ u) = u
            rw [← actLinearMap_mul, mul_inv_cancel, actLinearMap_one] }
      norm_map' := norm_actLinearMap g }
  map_one' := LinearIsometryEquiv.ext actLinearMap_one
  map_mul' g h := LinearIsometryEquiv.ext (actLinearMap_mul g h)

/-- On the upper half-plane, the holomorphic representative of `π_n(g) u` is
`j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)`. -/
theorem representative_holomorphicDiscreteSeries (g : SL(2, ℝ)) (u : discreteSeriesSpace n)
    (τ : ℍ) :
    WeightedBergmanSpace.representative (holomorphicDiscreteSeries n g u) τ =
      (denom (mapGL ℝ g⁻¹) τ ^ n)⁻¹ * WeightedBergmanSpace.representative u ↑(g⁻¹ • τ) := by
  rw [← discreteSeriesFun_coe]
  exact DiscreteSeries.representative_actLinearMap g u τ

/-- For even `n`, the center `{±1}` of `SL(2, ℝ)` acts trivially. -/
theorem holomorphicDiscreteSeries_eq_one_of_mem_center (hn : Even n) {c : SL(2, ℝ)}
    (hc : c ∈ Subgroup.center SL(2, ℝ)) : holomorphicDiscreteSeries n c = 1 := by
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr2 : r ^ 2 = 1 := by simpa using hr
  refine LinearIsometryEquiv.ext fun u ↦ WeightedBergmanSpace.ext fun z hz ↦ ?_
  lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
  rw [representative_holomorphicDiscreteSeries, LinearIsometryEquiv.coe_one, id,
    smul_eq_self_of_mem_center _ (Subgroup.inv_mem _ hc)]
  have hden : denom (mapGL ℝ c⁻¹) (z : ℂ) = r := by
    have hinv : (c⁻¹ : SL(2, ℝ)) = c := by
      ext i j
      rw [Matrix.SpecialLinearGroup.coe_inv, ← hrc, Matrix.adjugate_fin_two]
      fin_cases i <;> fin_cases j <;> simp
    simp [hinv, denom, ← hrc, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  have hrn : (r : ℂ) ^ n = 1 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, ← two_mul, pow_mul, ← Complex.ofReal_pow, hr2, Complex.ofReal_one, one_pow]
  rw [hden, hrn, inv_one, one_mul]

/-- **The holomorphic discrete series of `PSL(2, ℝ)`** of even weight `n`: the descent of
`TauCeti.holomorphicDiscreteSeries n` along the central quotient. -/
def holomorphicDiscreteSeriesPSL (n : ℕ) (hn : Even n) :
    PSL(2, ℝ) →* (discreteSeriesSpace n ≃ₗᵢ[ℂ] discreteSeriesSpace n) :=
  QuotientGroup.lift _ (holomorphicDiscreteSeries n) fun _ hc ↦
    holomorphicDiscreteSeries_eq_one_of_mem_center hn hc

/-- The `PSL(2, ℝ)` representation agrees with the `SL(2, ℝ)` one on representatives. -/
@[simp]
theorem holomorphicDiscreteSeriesPSL_mk (hn : Even n) (g : SL(2, ℝ)) :
    holomorphicDiscreteSeriesPSL n hn (QuotientGroup.mk g) = holomorphicDiscreteSeries n g :=
  QuotientGroup.lift_mk _ _ _

end TauCeti
