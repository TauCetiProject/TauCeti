/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.HahnSeries.Inverse
public import Mathlib.FieldTheory.RatFunc.Degree
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant data at the fixed points of a rational shift

For the substitution `X ↦ qX`, a gauge `G` changes the determinant by the ratio of
the shifted and original gauge determinants. At zero and infinity this ratio has order
zero. Its initial coefficient is a power of `q`, with exponent the order of `det G`
at zero or the negative of its order at infinity. The system matrix may be singular.
-/

public section

open scoped LaurentSeries Polynomial RatFunc
open TauCeti.RatFunc

variable {K : Type*} [Field K]

namespace RatFunc

/-- Rescaling at zero multiplies the initial coefficient by the shift to the local order. -/
theorem leadingCoeffAtZero_rescale (q : Kˣ) (f : RatFunc K) :
    leadingCoeffAtZero (rescale q f) =
      ↑(q ^ (algebraMap (RatFunc K) K⸨X⸩ f).order) * leadingCoeffAtZero f := by
  rw [leadingCoeffAtZero_apply, leadingCoeffAtZero_apply,
    ← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc, TauCeti.LaurentSeries.leadingCoeff_rescale]

/-- At infinity the exponent of the rescaling factor is the degree difference. -/
theorem leadingCoeffHom_rescale (q : Kˣ) (f : RatFunc K) :
    leadingCoeffHom (rescale q f) = ↑(q ^ f.intDegree) * leadingCoeffHom f := by
  have hd : (Polynomial.C (q : K) * Polynomial.X).natDegree ≠ 0 := by simp
  rw [f.rescale_eq_div_comp, leadingCoeffHom_div_algebraMap, Polynomial.leadingCoeff_comp hd,
    Polynomial.leadingCoeff_comp hd, leadingCoeffHom_apply, intDegree, zpow_sub]
  simp [Polynomial.leadingCoeff_mul, (monic_denom f).leadingCoeff]
  ring

/-- Rescaling preserves the pole order at infinity. -/
@[simp] theorem intDegree_rescale (q : Kˣ) (f : RatFunc K) :
    (rescale q f).intDegree = f.intDegree := by
  by_cases hf : f = 0
  · simp [hf]
  have hn := (map_ne_zero (rescale q)).mpr hf
  rw [f.rescale_eq_div_comp] at hn ⊢
  obtain ⟨hp, hq⟩ := div_ne_zero_iff.mp hn
  rw [intDegree_div hp hq, intDegree_polynomial, intDegree_polynomial]
  simp [Polynomial.natDegree_comp, intDegree]

end RatFunc

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem map_det_rescale_gauge (q : Kˣ) (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) (φ : RatFunc K →*₀ K) (c : K)
    (hc : φ (rescale q G.det) = c * φ G.det) :
    φ (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) = c * φ A.det := by
  rw [det_mapMatrix_mul_mul_nonsing_inv, map_div₀, map_mul]
  change φ (rescale q G.det) * φ A.det / φ G.det = _
  rw [hc, mul_right_comm, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hG)]

/-- At zero a rational gauge shifts the determinant coefficient by the power given by
the order of the gauge determinant. -/
theorem leadingCoeffAtZero_det_rescale_gauge (q : Kˣ) (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    RatFunc.leadingCoeffAtZero (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) =
      ↑(q ^ (algebraMap (RatFunc K) K⸨X⸩ G.det).order) * RatFunc.leadingCoeffAtZero A.det :=
  map_det_rescale_gauge q A G hG _ _ (RatFunc.leadingCoeffAtZero_rescale q G.det)

/-- At infinity the corresponding shift uses the degree of the gauge determinant. -/
theorem leadingCoeffHom_det_rescale_gauge (q : Kˣ) (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    RatFunc.leadingCoeffHom (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) =
      ↑(q ^ G.det.intDegree) * RatFunc.leadingCoeffHom A.det :=
  map_det_rescale_gauge q A G hG _ _ (RatFunc.leadingCoeffHom_rescale q G.det)

/-- The order at zero of the system determinant is unchanged by a rational gauge. -/
theorem order_det_rescale_gauge (q : Kˣ) (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    (algebraMap (RatFunc K) K⸨X⸩
      ((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det).order =
      (algebraMap (RatFunc K) K⸨X⸩ A.det).order := by
  rw [det_mapMatrix_mul_mul_nonsing_inv]
  change (algebraMap (RatFunc K) K⸨X⸩ (rescale q G.det * A.det / G.det)).order = _
  by_cases hA : A.det = 0
  · simp [hA]
  have hg := (map_ne_zero (algebraMap (RatFunc K) K⸨X⸩)).mpr hG
  have ha := (map_ne_zero (algebraMap (RatFunc K) K⸨X⸩)).mpr hA
  have hs := (map_ne_zero (TauCeti.LaurentSeries.rescale q)).mpr hg
  rw [div_eq_mul_inv, map_mul, map_mul, map_inv₀,
    ← TauCeti.LaurentSeries.rescale_algebraMap_ratFunc, HahnSeries.order_mul (mul_ne_zero hs ha)
      (inv_ne_zero hg), HahnSeries.order_mul hs ha, HahnSeries.order_inv,
    TauCeti.LaurentSeries.order_rescale, add_right_comm, add_neg_cancel, zero_add]

/-- The degree difference of the system determinant is unchanged by a rational gauge. -/
theorem intDegree_det_rescale_gauge (q : Kˣ) (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    ((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det.intDegree = A.det.intDegree := by
  rw [det_mapMatrix_mul_mul_nonsing_inv]
  change (rescale q G.det * A.det / G.det).intDegree = _
  by_cases hA : A.det = 0
  · simp [hA]
  have hs := (map_ne_zero (rescale q)).mpr hG
  rw [RatFunc.intDegree_div (mul_ne_zero hs hA) hG, RatFunc.intDegree_mul hs hA,
    RatFunc.intDegree_rescale, add_sub_cancel_left]

end Matrix
