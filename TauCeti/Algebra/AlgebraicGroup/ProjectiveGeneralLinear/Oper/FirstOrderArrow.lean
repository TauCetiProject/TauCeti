/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.InfinitesimalArrow
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FirstOrderPoint
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Algebroid.Commutator

/-!
# First-order arrows between `PGL₂`-opers

Let `B` be a commutative ring with a derivation `D` in which `2` is invertible, and `s ∈ B` a
constant of square zero. For the traceless matrix `x_v` with lower left entry `v` whose
infinitesimal gauge transformation preserves the canonical form of the oper with coordinate `q`
(`TauCeti.ProjectiveGeneralLinear.operGaugeGenerator`), the gauge transformation `1 - s x_v` of
`PGL₂` carries the oper with coordinate `q` to the oper with coordinate

`q + s P_q(v)`, `P_q(v) = v (D q) + 2 (D v) q - (1/2) D³ v`.

For Laurent series over a ring `R` and a scalar `e ∈ R` of square zero this gives an arrow of the
isomonodromy groupoid of opers. Over the dual numbers `R[ε]`, for `e = ε` and a label `v` with
constant coefficients, its gauge transformation is the loop
`TauCeti.ProjectiveGeneralLinear.infinitesimalOperLoop`. Several square-zero scalars can be used in
the same ring, so that arrows for different scalars can be composed.

**The commutator path.** Let `t` be a second constant of square zero. Start at `p` with the label
`v` and the scalar `s`, continue with the label `w + s w₁` and the scalar `t`, then with
`-(v + t v₁)` and `s`, and then with `-w` and `t`. The composite gauge transformation is
`1 - s t x_u` at `p`, for

`u = (D v) w - v (D w) + w₁ - v₁`,

where `w₁` and `v₁` are the first-order terms of the labels in the second and the third step
(`TauCeti.ProjectiveGeneralLinear.firstOrderOperPoint_commutator`).
In this formula the commutator of the matrices `x_v` and `x_w` is corrected by the dependence of the
matrices on the coordinate, which moves along the path.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.firstOrderOperPoint D s hs q v`: the gauge transformation
  `1 - s x_v`.
* `TauCeti.ProjectiveGeneralLinear.firstOrderOperArrow k he p v`: the arrow
  `p ⟶ p + e P_p(v)`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_firstOrderOperPoint`: the action on opers.
* `TauCeti.ProjectiveGeneralLinear.firstOrderOperPoint_commutator`: the commutator path.
* `TauCeti.ProjectiveGeneralLinear.coe_infinitesimalOperLoop`: the comparison with the loops over
  the dual numbers.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §4.2–4.3, for the Lie
  algebroid of the isomonodromy groupoid of opers and its bracket.
-/

public section

open CategoryTheory Derivation Matrix WithConv TauCeti.HopfAlgebra
open scoped DualNumber LaurentSeries

-- the commutator bracket of matrices
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.ProjectiveGeneralLinear

/-! ### Opers over a differential ring -/

section Differential

variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (D : Derivation R B B)
  [Invertible (2 : B)] (s : B) (hs : s * s = 0)

/-- **The gauge transformation `1 - s x_v`** of `PGL₂`, for `s` of square zero and the traceless
matrix `x_v` with lower left entry `v` whose infinitesimal gauge transformation preserves the
canonical form of the oper with coordinate `q`. -/
noncomputable def firstOrderOperPoint (q v : B) :
    WithConv (coordinateHopfAlgebra 2 R →ₐ[R] B) :=
  firstOrderPoint s hs (tangentOfMatrix 2 (-operGaugeGenerator D q v))

/-- The point `1 - s x_v` is the first-order point of the tangent vector `-x_v`. -/
theorem firstOrderOperPoint_def (q v : B) :
    firstOrderOperPoint D s hs q v =
      firstOrderPoint s hs (tangentOfMatrix 2 (-operGaugeGenerator D q v)) :=
  (rfl)

@[simp]
theorem firstOrderOperPoint_zero (q : B) : firstOrderOperPoint D s hs q 0 = 1 := by
  simp [firstOrderOperPoint_def]

/-- Sums of labels correspond to products. -/
@[simp]
theorem firstOrderOperPoint_add (q v w : B) :
    firstOrderOperPoint D s hs q (v + w) =
      firstOrderOperPoint D s hs q v * firstOrderOperPoint D s hs q w := by
  simp only [firstOrderOperPoint_def, operGaugeGenerator_add, neg_add, map_add, firstOrderPoint_add]

/-- The label `-v` gives the inverse. -/
@[simp]
theorem firstOrderOperPoint_neg (q v : B) :
    firstOrderOperPoint D s hs q (-v) = (firstOrderOperPoint D s hs q v)⁻¹ := by
  simp only [firstOrderOperPoint_def, operGaugeGenerator_neg, map_neg, firstOrderPoint_neg]

/-- The gauge transformations `1 - s x_v` are natural in the differential ring. -/
theorem mapValue_firstOrderOperPoint {C : Type*} [CommRing C] [Algebra R C] [Invertible (2 : C)]
    {D' : Derivation R C C} (φ : B →ₐ[R] C) (hφ : ∀ b, D' (φ b) = φ (D b)) (q v : B) :
    AlgHom.mapValue φ (firstOrderOperPoint D s hs q v) =
      firstOrderOperPoint D' (φ s) (by rw [← map_mul, hs, map_zero]) (φ q) (φ v) := by
  rw [firstOrderOperPoint_def, firstOrderOperPoint_def, mapValue_firstOrderPoint,
    mapValue_tangentOfMatrix, Matrix.map_neg _ (map_neg _), map_operGaugeGenerator D φ hφ]

/-- **The gauge transformation `1 - s x_v` moves `q` to `q + s P_q(v)`**, for a constant `s`. -/
theorem pointGauge_firstOrderOperPoint (hD : D s = 0) (q v : B) :
    D.pointGauge (firstOrderOperPoint D s hs q v) (operTangent R q) =
      operTangent R (q + s * (v * D q + 2 * (D v * q) - ⅟(2 : B) * D (D (D v)))) := by
  rw [firstOrderOperPoint_def, pointGauge_firstOrderPoint s hs D (by rw [hD, mul_zero]), hD,
    zero_smul, add_zero, operTangent_def, operTangent_def, adConnection_tangentOfMatrix, map_neg,
    matrixAdConnection_operMatrix_operGaugeGenerator, ← _root_.map_smul, ← map_sub]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

/-- `1 - s x_v` depends on `q` and `v` only up to elements killed by the constant `s`. -/
theorem firstOrderOperPoint_congr (hD : D s = 0) {q q' v v' : B} (hq : s * q = s * q')
    (hv : s * v = s * v') : firstOrderOperPoint D s hs q v = firstOrderOperPoint D s hs q' v' := by
  have hDs {b b' : B} (h : s * b = s * b') : s * D b = s * D b' := by
    simpa [hD] using congrArg D h
  rw [firstOrderOperPoint_def, firstOrderOperPoint_def, firstOrderPoint_eq_iff,
    ← _root_.map_smul, ← _root_.map_smul]
  congr 1
  have h1 := hDs hv
  have h2 := hDs h1
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination ⅟(2 : B) * h1
  · linear_combination ⅟(2 : B) * h2 - v * hq - q' * hv
  · linear_combination hv
  · linear_combination ⅟(2 : B) * h1

/-- The gauge transformation `1 - s x_v` determines `s v`. -/
theorem firstOrderOperPoint_eq_iff (hD : D s = 0) {q v v' : B} :
    firstOrderOperPoint D s hs q v = firstOrderOperPoint D s hs q v' ↔ s * v = s * v' := by
  refine ⟨fun h ↦ ?_, firstOrderOperPoint_congr D s hs hD rfl⟩
  rw [firstOrderOperPoint_def, firstOrderOperPoint_def, firstOrderPoint_eq_iff,
    ← _root_.map_smul, ← _root_.map_smul, tangentOfMatrix_eq_iff_of_trace_eq 2
      (by simpa using (isUnit_of_invertible (2 : B)).isRegular.left) (by simp)] at h
  simpa using congr($h 1 0)

variable {s} {t : B} (ht : t * t = 0)

include hs ht in
/-- **The commutator path of first-order gauge transformations between opers.** Let `s` and `t` be
constants of square zero, and let four composable steps start at `p` and have the labels `v`,
`w + s w'`, `-(v + t v')` and `-w`, with the scalars `s`, `t`, `s` and `t`. If the sources `p₁`,
`p₂` and `p₃` of the last three steps are `p + s P_p(v)`, `p + t P_p(w)` and `p`, up to elements
killed by the scalar of the step, the composite is `1 - s t x_u` at `p`, for the label
`u = (D v) w - v (D w) + w' - v'`. -/
theorem firstOrderOperPoint_commutator (hDs : D s = 0) (hDt : D t = 0) {p p₁ p₂ p₃ v w v' w' : B}
    (h₁ : t * p₁ = t * (p + s * (v * D p + 2 * (D v * p) - ⅟(2 : B) * D (D (D v)))))
    (h₂ : s * p₂ = s * (p + t * (w * D p + 2 * (D w * p) - ⅟(2 : B) * D (D (D w)))))
    (h₃ : t * p₃ = t * p) :
    (firstOrderOperPoint D t ht p₃ w)⁻¹ * (firstOrderOperPoint D s hs p₂ (v + t * v'))⁻¹ *
        firstOrderOperPoint D t ht p₁ (w + s * w') * firstOrderOperPoint D s hs p v =
      firstOrderOperPoint D (s * t) (by rw [mul_mul_mul_comm, hs, zero_mul]) p
        (D v * w - v * D w + w' - v') := by
  -- the transformation at the oper `p + d r` with the label `a + d a'`, in terms of matrices at `p`
  have key {c d : B} (hc : c * c = 0) (hd : d * d = 0) (hDc : D c = 0) (hDd : D d = 0)
      {p' r a a' : B} (h : c * p' = c * (p + d * r)) :
      firstOrderOperPoint D c hc p' (a + d * a') = firstOrderPoint (R := R) c hc
        (tangentOfMatrix 2 (-operGaugeGenerator D p a) +
          d • tangentOfMatrix 2 (-(operGaugeGenerator D p a' + !![0, r * a; 0, 0]))) := by
    rw [firstOrderOperPoint_congr D c hc hDc h rfl, firstOrderOperPoint_def,
      operGaugeGenerator_add_left, operGaugeGenerator_add, operGaugeGenerator_mul D hDd,
      ← _root_.map_smul, ← map_add]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination -(r * a') * hd
    · ring
    · ring
  rw [key hs ht hDs hDt h₂, key ht hs hDt hDs h₁, firstOrderOperPoint_congr D t ht hDt h₃ rfl,
    firstOrderOperPoint_def, firstOrderOperPoint_def, firstOrderOperPoint_def,
    inv_mul_inv_mul_firstOrderPoint_add_smul hs ht, ← LieHom.map_lie, neg_lie, lie_neg, neg_neg,
    lie_operGaugeGenerator, ← map_neg, ← map_add, ← map_sub]
  congr 2
  simp only [sub_eq_add_neg, operGaugeGenerator_add, operGaugeGenerator_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

end Differential

/-! ### Arrows on the punctured disc -/

section Laurent

-- The coefficientwise algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

variable (k : Type*) [CommRing k] {R : Type*} [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {e : R} (he : e * e = 0)

/-- **The first-order arrow** `1 - e x_v : p ⟶ p + e P_p(v)` of the isomonodromy groupoid of
`PGL₂`-opers over `R`, for a scalar `e` of square zero and a Laurent series `v`. -/
noncomputable def firstOrderOperArrow (p v : R⸨X⸩) :
    IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (operTangent k) p ⟶
      IsomonodromyGroupoid.objEquiv (relativeLaurentSeriesDerivation k R) (operTangent k)
        (p + HahnSeries.C e * operLieDeriv v p) :=
  IsomonodromyGroupoid.homMk
    (firstOrderOperPoint (relativeLaurentSeriesDerivation k R) (HahnSeries.C e)
      (by rw [← map_mul, he, map_zero]) p v) <| by
      rw [pointGauge_firstOrderOperPoint _ _ _ (by simp),
        operLieDeriv_eq_relativeLaurentSeriesDerivation k]

-- `no_index` is needed because `simp` indexes the carrier of `coordinateHopfAlgebra 2 k`, which
-- occurs in the types of arrows, differently in a lemma and in a goal.

/-- The gauge transformation of the first-order arrow with label `v` is `1 - e x_v`. -/
@[simp]
theorem gauge_firstOrderOperArrow (p v : R⸨X⸩) :
    IsomonodromyGroupoid.gauge (H := no_index _) (firstOrderOperArrow k he p v) =
      firstOrderOperPoint (relativeLaurentSeriesDerivation k R) (HahnSeries.C e)
        (by rw [← map_mul, he, map_zero]) p v :=
  IsomonodromyGroupoid.gauge_homMk _ _

/-- Over the dual numbers and for `e = ε`, the loop `1 - ε x_v` of a Laurent series `v` over `R` is
the first-order gauge transformation with the constant label `v`. -/
theorem coe_infinitesimalOperLoop [Invertible (2 : R[ε])] (p : R[ε]⸨X⸩) (v : R⸨X⸩) :
    (infinitesimalOperLoop k (HahnSeries.mapAlgHom (TrivSqZeroExt.fstHom k R R) p) v :
      WithConv (coordinateHopfAlgebra 2 k →ₐ[k] R[ε]⸨X⸩)) =
      firstOrderOperPoint (relativeLaurentSeriesDerivation k R[ε])
        (HahnSeries.C DualNumber.eps) (by rw [← map_mul, DualNumber.eps_mul_eps, map_zero]) p
          (HahnSeries.mapAlgHom (TrivSqZeroExt.inlAlgHom k R R) v) := by
  have hε : (HahnSeries.dualNumberEquiv (Γ := ℤ) (A := R) k).symm.toAlgHom DualNumber.eps =
      HahnSeries.C DualNumber.eps := by simp
  have hp : HahnSeries.C DualNumber.eps * HahnSeries.mapAlgHom (TrivSqZeroExt.inlAlgHom k R R)
      (HahnSeries.mapAlgHom (TrivSqZeroExt.fstHom k R R) p) = HahnSeries.C DualNumber.eps * p := by
    rw [HahnSeries.C_eps_mul k, HahnSeries.C_eps_mul k]
    congr 2
    ext
    simp
  rw [infinitesimalOperLoop_def, coe_derivationMulEquivLoopTangentKer_apply, toAdd_ofAdd,
    ← firstOrderPoint_eps_mapValue_inlAlgHom]
  refine (mapValue_firstOrderPoint (H := coordinateHopfAlgebra 2 k) (B := R⸨X⸩[ε])
    (C := R[ε]⸨X⸩) _ _ (HahnSeries.dualNumberEquiv k).symm.toAlgHom _).trans ?_
  rw [mapValue_mapValue, HahnSeries.dualNumberEquiv_symm_comp_inlAlgHom,
    mapValue_tangentOfMatrix (R := k) (B := R⸨X⸩) (C := R[ε]⸨X⸩)]
  simp only [hε]
  rw [← firstOrderOperPoint_congr _ _ _ (by simp) hp rfl, firstOrderOperPoint_def,
    Matrix.map_neg _ (map_neg _),
    map_operGaugeGenerator (B := R⸨X⸩) (C := R[ε]⸨X⸩) (relativeLaurentSeriesDerivation k R)
      (HahnSeries.mapAlgHom (TrivSqZeroExt.inlAlgHom k R R))
      (relativeLaurentSeriesDerivation_mapAlgHom (TrivSqZeroExt.inlAlgHom k R R))]

end Laurent

end TauCeti.ProjectiveGeneralLinear
