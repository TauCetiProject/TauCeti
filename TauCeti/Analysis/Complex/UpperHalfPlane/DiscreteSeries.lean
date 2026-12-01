/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Bergman
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.ModularForms.SlashActions
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# The holomorphic discrete series action on weighted Bergman spaces

For a natural number `n` let `A²_n` be the weighted Bergman space of the upper half-plane for the
measure `y ^ (n - 2) dx dy`, `weightedBergmanSpace ℂ upperHalfPlaneOpens
(upperHalfPlaneWeightedMeasure (n - 2))`. With the automorphy factor `j(g, z) = c z + d`
(Mathlib's `UpperHalfPlane.denom`) of `g = [[a, b], [c, d]]`, an element `g ∈ SL(2, ℝ)` acts on
functions by the inverse-matrix convention

`(π_n(g) f)(z) = j(g⁻¹, z) ^ (-n) f(g⁻¹ • z)`

(`TauCeti.discreteSeriesFun`). On the upper half-plane this is Mathlib's weight-`n` slash action
`f ∣[n] g⁻¹`, so `π_n(g h) = π_n(g) π_n(h)` there by the slash action law, which encodes the
cocycle relation of `j`. Mathlib's `petersson_slash` gives
`y ^ n |π_n(g) f(z)|² = Im(g⁻¹ • z) ^ n |f(g⁻¹ • z)|²`, so the weight
`y ^ (n - 2) dx dy = y ^ n · (y ^ (-2) dx dy)` and the `SL(2, ℝ)`-invariance of the hyperbolic
measure `y ^ (-2) dx dy` (from `TauCeti/Analysis/Complex/UpperHalfPlane/PSL/Action.lean`, derived
from Mathlib's `GL(2, ℝ)`-invariance) give `‖π_n(g) f‖ = ‖f‖`. So, for every `n`, the weight-`n`
action `π_n` is a group homomorphism from `SL(2, ℝ)` to the linear isometric automorphisms of
`A²_n` (`TauCeti.holomorphicDiscreteSeries`). The center `{±1}` acts by `(±1) ^ n`, so for even
`n` the representation descends to `PSL(2, ℝ)` (`TauCeti.holomorphicDiscreteSeriesPSL`).

Only for `n ≥ 2` is this the holomorphic discrete series: for `n ≤ 1` the space `A²_n` is zero,
so `π_n` is the trivial action on the zero space. Neither the vanishing for `n ≤ 1` nor the
nonvanishing of `A²_n` for `n ≥ 2` is proved in this file.

## Main results

* `TauCeti.discreteSeriesFun_coe_eq_slash`: on `ℍ` the action is Mathlib's slash action of `g⁻¹`.
* `TauCeti.discreteSeriesFun_mul`, `TauCeti.discreteSeriesFun_one`: the action law on `ℍ`.
* `TauCeti.differentiableOn_discreteSeriesFun`: the action preserves holomorphy on `ℍ`.
* `TauCeti.eLpNorm_discreteSeriesFun`: the action preserves the norm of `L²(y ^ (n - 2) dx dy)`.
* `TauCeti.holomorphicDiscreteSeries n : SL(2, ℝ) →* (A²_n ≃ₗᵢ[ℂ] A²_n)` and its descent
  `TauCeti.holomorphicDiscreteSeriesPSL` to `PSL(2, ℝ)` for even `n`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Set UpperHalfPlane Matrix.SpecialLinearGroup
open scoped ENNReal NNReal MatrixGroups ModularForm Manifold

namespace TauCeti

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

/-- The image of `g ∈ SL(2, ℝ)` in `GL(2, ℝ)` has positive determinant: the hypothesis of
`coe_smul_of_det_pos` and `UpperHalfPlane.σ_apply_of_det_pos`. -/
private theorem val_det_mapGL_pos (g : SL(2, ℝ)) : 0 < (mapGL ℝ g).det.val := by
  rw [det_mapGL, Units.val_one]
  exact one_pos

/-- On the upper half-plane, `(π_n(g) f)(τ) = j(g⁻¹, τ) ^ (-n) f(g⁻¹ • τ)`. -/
theorem discreteSeriesFun_coe (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    discreteSeriesFun n g f τ = (denom (mapGL ℝ g⁻¹) τ ^ n)⁻¹ * f ↑(g⁻¹ • τ) := by
  rw [discreteSeriesFun_def, ← mapGL_smul, coe_smul_of_det_pos (val_det_mapGL_pos g⁻¹)]

/-- On the upper half-plane, `π_n(g) f` is Mathlib's weight-`n` slash action of `g⁻¹ ∈ GL(2, ℝ)`
on the restriction of `f` to `ℍ`. -/
theorem discreteSeriesFun_coe_eq_slash (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    discreteSeriesFun n g f τ = ((f ∘ ((↑) : ℍ → ℂ)) ∣[(n : ℤ)] mapGL ℝ g⁻¹) τ := by
  rw [discreteSeriesFun_coe, ModularForm.slash_apply,
    UpperHalfPlane.σ_apply_of_det_pos (val_det_mapGL_pos g⁻¹), det_mapGL, mapGL_smul]
  simp [zpow_neg, mul_comm]

/-- The identity acts trivially on the upper half-plane. -/
theorem discreteSeriesFun_one (f : ℂ → ℂ) (τ : ℍ) : discreteSeriesFun n 1 f τ = f τ := by
  rw [discreteSeriesFun_coe_eq_slash, inv_one, map_one, SlashAction.slash_one, Function.comp_apply]

/-- **The action law** `π_n(g h) = π_n(g) π_n(h)` on the upper half-plane, from the slash action
law `f ∣[n] (h⁻¹ g⁻¹) = (f ∣[n] h⁻¹) ∣[n] g⁻¹`. -/
theorem discreteSeriesFun_mul (g h : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    discreteSeriesFun n (g * h) f τ = discreteSeriesFun n g (discreteSeriesFun n h f) τ := by
  have hh : discreteSeriesFun n h f ∘ ((↑) : ℍ → ℂ) = (f ∘ (↑)) ∣[(n : ℤ)] mapGL ℝ h⁻¹ :=
    funext (discreteSeriesFun_coe_eq_slash h f)
  rw [discreteSeriesFun_coe_eq_slash, discreteSeriesFun_coe_eq_slash, hh, mul_inv_rev, map_mul,
    SlashAction.slash_mul]

/-- The action preserves holomorphy on the upper half-plane, by Mathlib's holomorphy of slashes. -/
theorem differentiableOn_discreteSeriesFun (g : SL(2, ℝ)) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f upperHalfPlaneSet) :
    DifferentiableOn ℂ (discreteSeriesFun n g f) upperHalfPlaneSet := by
  have hf' : MDiff (f ∘ ((↑) : ℍ → ℂ)) := UpperHalfPlane.mdifferentiable_iff.2 <|
    hf.congr fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]
  refine (UpperHalfPlane.mdifferentiable_iff.1 (hf'.slash (n : ℤ) (mapGL ℝ g⁻¹))).congr
    fun z hz ↦ ?_
  rw [Function.comp_apply, ofComplex_apply_of_im_pos hz]
  exact discreteSeriesFun_coe_eq_slash g f ⟨z, hz⟩

/-- The pointwise form of unitarity: `y ^ n |π_n(g) f(τ)|² = Im(g⁻¹ • τ) ^ n |f(g⁻¹ • τ)|²`,
from Mathlib's `petersson_slash`. -/
theorem ofReal_im_pow_mul_enorm_discreteSeriesFun_sq (g : SL(2, ℝ)) (f : ℂ → ℂ) (τ : ℍ) :
    ENNReal.ofReal (τ.im ^ n) * ‖discreteSeriesFun n g f τ‖ₑ ^ 2 =
      ENNReal.ofReal ((g⁻¹ • τ).im ^ n) * ‖f ↑(g⁻¹ • τ)‖ₑ ^ 2 := by
  have h' :
      τ.im ^ n * ‖discreteSeriesFun n g f τ‖ ^ 2 = (g⁻¹ • τ).im ^ n * ‖f ↑(g⁻¹ • τ)‖ ^ 2 := by
    have h := petersson_slash (n : ℤ) (f ∘ (↑)) (f ∘ (↑)) (mapGL ℝ g⁻¹) τ
    simp only [petersson, Complex.conj_mul', ← discreteSeriesFun_coe_eq_slash,
      mapGL_smul, UpperHalfPlane.σ_apply_of_det_pos (val_det_mapGL_pos g⁻¹)] at h
    simpa [mul_comm, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using h
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (pow_nonneg (UpperHalfPlane.im_pos _).le _), h']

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
`SL(2, ℝ)` acts with weight `n`; for `n ≥ 2` this is the holomorphic discrete series of weight
`n`, while for `n ≤ 1` the space is zero (neither fact is proved here). -/
abbrev discreteSeriesSpace (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (upperHalfPlaneWeightedMeasure (n - 2))) :=
  weightedBergmanSpace ℂ upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure (n - 2))

namespace DiscreteSeries

open WeightedBergmanSpace

/-- The holomorphic representatives of `A²_n` are holomorphic on the upper half-plane. -/
theorem differentiableOn_representative (u : discreteSeriesSpace n) :
    DifferentiableOn ℂ (representative u) upperHalfPlaneSet :=
  coe_upperHalfPlaneOpens ▸ WeightedBergmanSpace.differentiableOn_representative u

/-- Two elements of `A²_n` are equal when their holomorphic representatives agree on the upper
half-plane. -/
theorem ext_of_representative {u v : discreteSeriesSpace n}
    (h : ∀ τ : ℍ, representative u τ = representative v τ) : u = v :=
  WeightedBergmanSpace.ext fun z hz ↦ by
    lift z to ℍ using mem_upperHalfPlaneOpens.1 hz
    exact h z

/-- The action of `g ∈ SL(2, ℝ)` on `A²_n`, as a map of the space; a construction step for
`TauCeti.holomorphicDiscreteSeries`. -/
private def actFun (n : ℕ) (g : SL(2, ℝ)) (u : discreteSeriesSpace n) : discreteSeriesSpace n :=
  of (discreteSeriesFun n g (representative u))
    (coe_upperHalfPlaneOpens ▸
      differentiableOn_discreteSeriesFun g (differentiableOn_representative u))
    (memLp_discreteSeriesFun g (differentiableOn_representative u)
      ((Lp.memLp (u : Lp ℂ 2 (upperHalfPlaneWeightedMeasure ((n : ℝ) - 2)))).ae_eq
        (coeFn_ae_eq_representative u)))

/-- The holomorphic representative of `π_n(g) u` is `j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)` on the upper
half-plane. -/
private theorem representative_actFun (g : SL(2, ℝ)) (u : discreteSeriesSpace n) (τ : ℍ) :
    representative (actFun n g u) τ =
      (denom (mapGL ℝ g⁻¹) τ ^ n)⁻¹ * representative u ↑(g⁻¹ • τ) := by
  rw [actFun, representative_of _ _ _ (mem_upperHalfPlaneOpens.2 τ.im_pos), discreteSeriesFun_coe]

/-- The action of `g ∈ SL(2, ℝ)` on `A²_n`, as a linear map. -/
private def actLinearMap (n : ℕ) (g : SL(2, ℝ)) :
    discreteSeriesSpace n →ₗ[ℂ] discreteSeriesSpace n where
  toFun := actFun n g
  map_add' u v := ext_of_representative fun τ ↦ by
    simp [representative_actFun, representative_add, UpperHalfPlane.im_pos, mul_add]
  map_smul' c u := ext_of_representative fun τ ↦ by
    simp [representative_actFun, representative_smul, UpperHalfPlane.im_pos, mul_left_comm]

/-- `actLinearMap n g` applies `actFun n g`. -/
private theorem actLinearMap_apply (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    actLinearMap n g u = actFun n g u :=
  rfl

/-- The holomorphic representative of `π_n(g) u` is `π_n(g)` of the representative of `u`, on the
upper half-plane. -/
private theorem representative_actLinearMap (g : SL(2, ℝ)) (u : discreteSeriesSpace n) (τ : ℍ) :
    representative (actLinearMap n g u) τ = discreteSeriesFun n g (representative u) τ := by
  rw [discreteSeriesFun_coe, actLinearMap_apply, representative_actFun]

/-- The action preserves norms. -/
private theorem norm_actLinearMap (g : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    ‖actLinearMap n g u‖ = ‖u‖ := by
  rw [actLinearMap_apply, actFun, norm_of,
    eLpNorm_discreteSeriesFun g (differentiableOn_representative u), ← Submodule.norm_coe,
    Lp.norm_def, eLpNorm_congr_ae (coeFn_ae_eq_representative u)]

/-- The identity acts trivially on `A²_n`. -/
private theorem actLinearMap_one (u : discreteSeriesSpace n) : actLinearMap n 1 u = u :=
  ext_of_representative fun z ↦ by
    rw [representative_actLinearMap, discreteSeriesFun_one]

/-- The action law on `A²_n`. -/
private theorem actLinearMap_mul (g h : SL(2, ℝ)) (u : discreteSeriesSpace n) :
    actLinearMap n (g * h) u = actLinearMap n g (actLinearMap n h u) :=
  ext_of_representative fun z ↦ by
    rw [representative_actLinearMap, representative_actLinearMap, discreteSeriesFun_mul,
      discreteSeriesFun_coe g, discreteSeriesFun_coe g, representative_actLinearMap]

end DiscreteSeries

open DiscreteSeries in
/-- **The weight-`n` action of `SL(2, ℝ)` on `A²_n`** as a group homomorphism from `SL(2, ℝ)` to
the linear isometric automorphisms of `A²_n`: `(π_n(g) f)(z) = j(g⁻¹, z) ^ (-n) f(g⁻¹ • z)`.
For `n ≥ 2` this is the holomorphic discrete series of weight `n`; for `n ≤ 1` the space `A²_n`
is zero, so the action is trivial. Nonvanishing of `A²_n` for `n ≥ 2` is not proved here. -/
def holomorphicDiscreteSeries (n : ℕ) :
    SL(2, ℝ) →* (discreteSeriesSpace n ≃ₗᵢ[ℂ] discreteSeriesSpace n) where
  toFun g :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (actLinearMap n g) (actLinearMap n g⁻¹)
        (LinearMap.ext fun u ↦ by
          rw [LinearMap.comp_apply, ← actLinearMap_mul, mul_inv_cancel, actLinearMap_one,
            LinearMap.id_apply])
        (LinearMap.ext fun u ↦ by
          rw [LinearMap.comp_apply, ← actLinearMap_mul, inv_mul_cancel, actLinearMap_one,
            LinearMap.id_apply])
      norm_map' u := by rw [LinearEquiv.coe_ofLinearMap, norm_actLinearMap] }
  map_one' := LinearIsometryEquiv.ext actLinearMap_one
  map_mul' g h := LinearIsometryEquiv.ext (actLinearMap_mul g h)

/-- On the upper half-plane, the holomorphic representative of `π_n(g) u` is
`j(g⁻¹, τ) ^ (-n) u(g⁻¹ • τ)`. -/
@[simp]
theorem representative_holomorphicDiscreteSeries (g : SL(2, ℝ)) (u : discreteSeriesSpace n)
    (τ : ℍ) :
    WeightedBergmanSpace.representative (holomorphicDiscreteSeries n g u) τ =
      (denom (mapGL ℝ g⁻¹) τ ^ n)⁻¹ * WeightedBergmanSpace.representative u ↑(g⁻¹ • τ) := by
  simp only [holomorphicDiscreteSeries, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_ofLinearMap, DiscreteSeries.actLinearMap,
    LinearMap.coe_mk, AddHom.coe_mk, DiscreteSeries.representative_actFun]

/-- For even `n`, the center `{±1}` of `SL(2, ℝ)` acts trivially: `-1` acts by Mathlib's
`f ∣[n] (-1) = (-1) ^ n f`. -/
theorem holomorphicDiscreteSeries_eq_one_of_mem_center (hn : Even n) {c : SL(2, ℝ)}
    (hc : c ∈ Subgroup.center SL(2, ℝ)) : holomorphicDiscreteSeries n c = 1 := by
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  obtain rfl | rfl : r = 1 ∨ r = -1 := mul_self_eq_one_iff.mp (by simpa [sq] using hr)
  · rw [show c = 1 from Subtype.ext (by simp [← hrc]), map_one]
  have hc' : mapGL ℝ c⁻¹ = -1 := by
    rw [show c = -1 from Subtype.ext (by rw [← hrc, map_neg, map_one, coe_neg, coe_one]),
      inv_neg_one]
    ext i j
    simp
  refine LinearIsometryEquiv.ext fun u ↦ DiscreteSeries.ext_of_representative fun z ↦ ?_
  rw [representative_holomorphicDiscreteSeries, ← discreteSeriesFun_coe,
    discreteSeriesFun_coe_eq_slash, hc', ModularForm.slash_neg_one]
  simp [Even.neg_one_zpow ((Int.even_natCast n).2 hn)]

/-- **The holomorphic discrete series of `PSL(2, ℝ)`** of even weight `n` (for `n ≥ 2`; the space
is zero for `n = 0`): the descent of `TauCeti.holomorphicDiscreteSeries n` along the central
quotient. -/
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
