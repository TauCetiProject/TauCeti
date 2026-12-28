/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.HahnSeries.Inverse
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.RatFunc.RescaleEval
public import TauCeti.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant data at the fixed points of a rational shift

For the substitution `X ↦ qX`, a gauge `G` changes the determinant by the ratio of
the shifted and original gauge determinants. At zero and infinity this ratio has order
zero. Its initial coefficient is a power of `q`, with exponent the order of `det G`
at zero or the negative of its order at infinity. The system matrix may be singular.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016**,
  6921–6954, Definition 1.7 and Remark 1.8 in arXiv:1506.06718v2.
-/

public section

open scoped LaurentSeries Polynomial RatFunc
open TauCeti.RatFunc

variable {K : Type*} [Field K]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K)) :
    ((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det =
      rescale q G.det * A.det / G.det :=
  det_mapMatrix_mul_mul_nonsing_inv A G (rescale q).toRingEquiv.toRingHom

private theorem map_det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) (φ : RatFunc K →*₀ K) (c : K)
    (hc : φ (rescale q G.det) = c * φ G.det) :
    φ (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) = c * φ A.det := by
  rw [det_mapMatrix_rescale_mul_mul_nonsing_inv, map_div₀, map_mul]
  rw [hc, mul_right_comm, mul_div_cancel_right₀ _ ((map_ne_zero _).mpr hG)]

/-- At zero a rational gauge shifts the determinant coefficient by the power given by
the order of the gauge determinant. -/
theorem leadingCoeffAtZero_det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    RatFunc.leadingCoeffAtZero (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) =
      ↑(q ^ (algebraMap (RatFunc K) K⸨X⸩ G.det).order) * RatFunc.leadingCoeffAtZero A.det :=
  map_det_mapMatrix_rescale_mul_mul_nonsing_inv q A G hG _ _
    (RatFunc.leadingCoeffAtZero_rescale q G.det)

/-- At infinity the corresponding shift uses the degree of the gauge determinant. -/
theorem leadingCoeffHom_det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    RatFunc.leadingCoeffHom (((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det) =
      ↑(q ^ G.det.intDegree) * RatFunc.leadingCoeffHom A.det :=
  map_det_mapMatrix_rescale_mul_mul_nonsing_inv q A G hG _ _
    (RatFunc.leadingCoeffHom_rescale q G.det)

/-- The order at zero of the system determinant is unchanged by a rational gauge. -/
theorem order_det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    (algebraMap (RatFunc K) K⸨X⸩
      ((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det).order =
      (algebraMap (RatFunc K) K⸨X⸩ A.det).order := by
  rw [det_mapMatrix_rescale_mul_mul_nonsing_inv]
  by_cases hA : A.det = 0
  · simp [hA]
  have hg := (map_ne_zero (algebraMap (RatFunc K) K⸨X⸩)).mpr hG
  have ha := (map_ne_zero (algebraMap (RatFunc K) K⸨X⸩)).mpr hA
  have hs := (map_ne_zero (algebraMap (RatFunc K) K⸨X⸩)).mpr ((map_ne_zero (rescale q)).mpr hG)
  simp only [div_eq_mul_inv, map_mul, map_inv₀, HahnSeries.order_mul (mul_ne_zero hs ha)
    (inv_ne_zero hg), HahnSeries.order_mul hs ha, HahnSeries.order_inv, RatFunc.order_rescale]
  abel

/-- The degree difference of the system determinant is unchanged by a rational gauge. -/
theorem intDegree_det_mapMatrix_rescale_mul_mul_nonsing_inv (q : Kˣ)
    (A G : Matrix n n (RatFunc K))
    (hG : G.det ≠ 0) :
    ((rescale q).toRingEquiv.toRingHom.mapMatrix G * A * G⁻¹).det.intDegree = A.det.intDegree := by
  rw [det_mapMatrix_rescale_mul_mul_nonsing_inv]
  by_cases hA : A.det = 0
  · simp [hA]
  have hs := (map_ne_zero (rescale q)).mpr hG
  rw [RatFunc.intDegree_div (mul_ne_zero hs hA) hG, RatFunc.intDegree_mul hs hA,
    RatFunc.intDegree_rescale, add_sub_cancel_left]

end Matrix
