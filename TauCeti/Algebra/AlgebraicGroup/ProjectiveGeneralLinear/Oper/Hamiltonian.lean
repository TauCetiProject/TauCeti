/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.Coordinate
public import TauCeti.RingTheory.HahnSeries.DualNumber
public import TauCeti.RingTheory.LaurentSeries.ResiduePairing
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Invertible
import TauCeti.RingTheory.Derivation.Basic

/-!
# The Hamiltonian operator of `PGL₂`-opers and the KdV vector field

A `PGL₂`-oper has a unique canonical form `D + A_q`, `A_q = [[0, q], [1, 0]]`. This file determines
the infinitesimal gauge transformations which preserve this form, and what they do to `q`.

To first order, the gauge transformation `1 - e x`, `e² = 0`, adds `e ∇x` to the connection, where
`∇x = D x + [A_q, x]` (`Derivation.matrixAdConnection`). It preserves the canonical form when `∇x`
has only an upper right entry. The traceless matrices `x` with this property are determined by their
lower left entry `a`: they are

`x_a = [[-(1/2) a', q a - (1/2) a''], [a, (1/2) a']]`

(`TauCeti.ProjectiveGeneralLinear.operGaugeGenerator`), and the upper right entry of `∇x_a` is
`P_q(a)` for the **Hamiltonian operator**

`P_q = 2 q ∂ + q' - (1/2) ∂³`.

On the punctured formal disc, `P_q(a)` is the infinitesimal change of coordinate `δ_a q` along the
vector field `a ∂_X`, which is already available as `TauCeti.ProjectiveGeneralLinear.operLieDeriv`;
no second name is introduced for it. The operator `P_q` is skew for the residue pairing. If `x` is
traceless, and `∇x` and `∇y` are upper triangular, then `Res tr((∇x) y) = Res(b P_q(a) dX)`, where
`a` and `b` are the lower left entries of `x` and `y`: the residue does not depend on the other
entries.

The functional `Res(q² dX)` has gradient `2 q`, and `P_q(2 q) = 6 q q' - q'''` is the **KdV vector
field**. It is tangent to the gauge classes: its first-order flow is a gauge transformation.

## Main definitions

* `TauCeti.ProjectiveGeneralLinear.operGaugeGenerator D q a`: the matrix `x_a`.

## Main results

* `TauCeti.ProjectiveGeneralLinear.eq_operGaugeGenerator_iff`: the traceless matrices whose
  infinitesimal gauge transformation preserves the canonical form are the `x_a`.
* `TauCeti.ProjectiveGeneralLinear.lie_operGaugeGenerator`: the commutator of `x_a` and `x_b` is
  `x_(a' b - a b')`, up to the upper right entry.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq_add_operLieDeriv`: the gauge
  transformation `1 - e x_a` sends the oper with coordinate `q` to that with coordinate
  `q + e P_q(a)`.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq_dualNumber`: over the dual
  numbers, the oper with coordinate `q + ε P_q(a)` is gauge equivalent to the constant deformation
  of the oper with coordinate `q`.
* `TauCeti.ProjectiveGeneralLinear.residueProductPairing_operLieDeriv_eq_neg_swap`: `P_q` is skew.
* `TauCeti.ProjectiveGeneralLinear.coeff_neg_one_trace_matrixAdConnection_operMatrix_mul`: the
  residue of `tr((∇x) y)`.
* `TauCeti.ProjectiveGeneralLinear.operLieDeriv_two_mul_self`: `P_q(2 q) = 6 q q' - q'''`.
* `TauCeti.ProjectiveGeneralLinear.residueProductPairing_self_kdv`: the KdV vector field preserves
  `Res(q² dX)` to first order.
* `TauCeti.ProjectiveGeneralLinear.exists_pointGauge_operTangent_eq_kdv`: the KdV vector field is
  tangent to the gauge classes.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §3.5.7 and §4.2.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, Remark 4.2.1, for the KdV flows and gauge classes.
* V. Drinfeld and V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. 30 (1985), 1975–2036.
-/

public section

open scoped LaurentSeries PowerSeries
open Matrix

namespace TauCeti.ProjectiveGeneralLinear

/-! ### Infinitesimal gauge transformations preserving the canonical form -/

section GaugeGenerator

variable {R B : Type*} [CommSemiring R] [CommRing B] [Algebra R B] (D : Derivation R B B)

/-- The entries of the adjoint connection of `D + [[0, q], [1, 0]]`. -/
theorem matrixAdConnection_operMatrix_apply (q : B) (x : Matrix (Fin 2) (Fin 2) B) :
    D.matrixAdConnection (operMatrix q) x =
      !![D (x 0 0) + q * x 1 0 - x 0 1, D (x 0 1) + q * (x 1 1 - x 0 0);
        D (x 1 0) + x 0 0 - x 1 1, D (x 1 1) + x 0 1 - q * x 1 0] := by
  rw [D.matrixAdConnection_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

variable [Invertible (2 : B)]

/-- The matrix `x_a = [[-(1/2) a', q a - (1/2) a''], [a, (1/2) a']]`: the traceless matrix with
lower left entry `a` whose infinitesimal gauge transformation preserves the canonical form
`D + [[0, q], [1, 0]]` (`TauCeti.ProjectiveGeneralLinear.eq_operGaugeGenerator_iff`). -/
def operGaugeGenerator (q a : B) : Matrix (Fin 2) (Fin 2) B :=
  !![-(⅟(2 : B) * D a), q * a - ⅟(2 : B) * D (D a); a, ⅟(2 : B) * D a]

/-- The entries of `x_a`. -/
theorem operGaugeGenerator_def (q a : B) :
    operGaugeGenerator D q a =
      !![-(⅟(2 : B) * D a), q * a - ⅟(2 : B) * D (D a); a, ⅟(2 : B) * D a] := (rfl)

@[simp]
theorem operGaugeGenerator_apply_zero_zero (q a : B) :
    operGaugeGenerator D q a 0 0 = -(⅟(2 : B) * D a) := by simp [operGaugeGenerator_def]

@[simp]
theorem operGaugeGenerator_apply_zero_one (q a : B) :
    operGaugeGenerator D q a 0 1 = q * a - ⅟(2 : B) * D (D a) := by simp [operGaugeGenerator_def]

/-- The lower left entry of `x_a` is `a`. -/
@[simp]
theorem operGaugeGenerator_apply_one_zero (q a : B) : operGaugeGenerator D q a 1 0 = a := by
  simp [operGaugeGenerator_def]

@[simp]
theorem operGaugeGenerator_apply_one_one (q a : B) :
    operGaugeGenerator D q a 1 1 = ⅟(2 : B) * D a := by simp [operGaugeGenerator_def]

/-- `x_a` is traceless. -/
@[simp]
theorem trace_operGaugeGenerator (q a : B) : (operGaugeGenerator D q a).trace = 0 := by
  simp [operGaugeGenerator_def, Matrix.trace_fin_two]

@[simp]
theorem operGaugeGenerator_zero (q : B) : operGaugeGenerator D q 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `x_a` is additive in `a`. -/
@[simp]
theorem operGaugeGenerator_add (q a b : B) :
    operGaugeGenerator D q (a + b) = operGaugeGenerator D q a + operGaugeGenerator D q b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp]
theorem operGaugeGenerator_neg (q a : B) :
    operGaugeGenerator D q (-a) = -operGaugeGenerator D q a := by
  rw [eq_neg_iff_add_eq_zero, ← operGaugeGenerator_add, neg_add_cancel, operGaugeGenerator_zero]

/-- `x_a` is affine in the coordinate `q`, which enters the upper right entry only. -/
theorem operGaugeGenerator_add_left (q r a : B) :
    operGaugeGenerator D (q + r) a = operGaugeGenerator D q a + !![0, r * a; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_mul, sub_add_eq_add_sub]

/-- `x_a` is linear in `a` over the constants of `D`. -/
theorem operGaugeGenerator_mul {s : B} (hs : D s = 0) (q a : B) :
    operGaugeGenerator D q (s * a) = s • operGaugeGenerator D q a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs, mul_sub, mul_left_comm]

/-- `x_a` is natural in the differential ring. -/
theorem map_operGaugeGenerator {R' C F : Type*} [CommSemiring R'] [CommRing C] [Algebra R' C]
    [Invertible (2 : C)] [FunLike F B C] [RingHomClass F B C] {D' : Derivation R' C C} (φ : F)
    (hφ : ∀ b, D' (φ b) = φ (D b)) (q a : B) :
    (operGaugeGenerator D q a).map φ = operGaugeGenerator D' (φ q) (φ a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hφ, map_invOf_ofNat]

/-- **The commutator of `x_a` and `x_b`** is `x_(a' b - a b')`, up to the upper right entry
`a P_q(b) - b P_q(a)`. -/
theorem lie_operGaugeGenerator (q a b : B) :
    ⁅operGaugeGenerator D q a, operGaugeGenerator D q b⁆ =
      operGaugeGenerator D q (D a * b - a * D b) +
        !![0, a * (b * D q + 2 * (D b * q) - ⅟(2 : B) * D (D (D b))) -
          b * (a * D q + 2 * (D a * q) - ⅟(2 : B) * D (D (D a))); 0, 0] := by
  have h2 := invOf_mul_self (2 : B)
  rw [Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, operGaugeGenerator_def, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, map_sub, map_add, D.leibniz, smul_eq_mul]
  · ring
  · linear_combination
      (D b * (q * a - ⅟(2 : B) * D (D a)) - D a * (q * b - ⅟(2 : B) * D (D b))) * h2
  · linear_combination (D a * b - a * D b) * h2
  · ring

/-- **The Hamiltonian operator**: `∇x_a = D x_a + [A_q, x_a]` has only the upper right entry
`P_q(a) = 2 q a' + q' a - (1/2) a'''`. -/
theorem matrixAdConnection_operMatrix_operGaugeGenerator (q a : B) :
    D.matrixAdConnection (operMatrix q) (operGaugeGenerator D q a) =
      !![0, a * D q + 2 * (D a * q) - ⅟(2 : B) * D (D (D a)); 0, 0] := by
  have h2 := invOf_mul_self (2 : B)
  rw [matrixAdConnection_operMatrix_apply, operGaugeGenerator_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, map_neg, map_sub, D.leibniz, D.map_invOf_ofNat, smul_eq_mul, mul_zero,
      add_zero]
  · ring
  · linear_combination (D a * q) * h2
  · linear_combination -D a * h2
  · ring

/-- The traceless matrices `x` for which `∇x` has only an upper right entry are the `x_a`, where `a`
is the lower left entry of `x`. -/
theorem eq_operGaugeGenerator_iff {q : B} {x : Matrix (Fin 2) (Fin 2) B} (hx : x.trace = 0) :
    x = operGaugeGenerator D q (x 1 0) ↔
      ∃ p : B, D.matrixAdConnection (operMatrix q) x = !![0, p; 0, 0] := by
  refine ⟨fun h ↦ ⟨_, by rw [h, matrixAdConnection_operMatrix_operGaugeGenerator]⟩, ?_⟩
  rintro ⟨p, h⟩
  have h2 := invOf_mul_self (2 : B)
  rw [matrixAdConnection_operMatrix_apply] at h
  have h00 : D (x 0 0) + q * x 1 0 - x 0 1 = 0 := by simpa using congr($h 0 0)
  have h10 : D (x 1 0) + x 0 0 - x 1 1 = 0 := by simpa using congr($h 1 0)
  rw [trace_fin_two] at hx
  have h0 : x 0 0 = -(⅟(2 : B) * D (x 1 0)) := by
    linear_combination ⅟(2 : B) * (h10 + hx) - x 0 0 * h2
  have h0' : D (x 0 0) = -(⅟(2 : B) * D (D (x 1 0))) := by
    rw [h0]
    simp
  rw [operGaugeGenerator_def]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa using h0
  · simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    linear_combination h0' - h00
  · simp
  · simp only [Fin.mk_one, of_apply, cons_val', cons_val_one, cons_val_fin_one]
    linear_combination hx - h0

/-- Let `x` be traceless, and let `∇x` and `∇y` be upper triangular. If `a` and `b` are the lower
left entries of `x` and `y`, the function `tr((∇x) y)` is `b P_q(a)` up to the derivative of
`(∇x)₀₀ b`. -/
theorem trace_matrixAdConnection_operMatrix_mul (q : B) {x y : Matrix (Fin 2) (Fin 2) B}
    (hx : x.trace = 0) (hx' : D.matrixAdConnection (operMatrix q) x 1 0 = 0)
    (hy : D.matrixAdConnection (operMatrix q) y 1 0 = 0) :
    (D.matrixAdConnection (operMatrix q) x * y).trace =
      y 1 0 * (x 1 0 * D q + 2 * (D (x 1 0) * q) - ⅟(2 : B) * D (D (D (x 1 0)))) -
        D (D.matrixAdConnection (operMatrix q) x 0 0 * y 1 0) := by
  have h2 := invOf_mul_self (2 : B)
  rw [trace_fin_two] at hx
  simp only [matrixAdConnection_operMatrix_apply, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at hx' hy
  have hx1 : x 1 1 = -x 0 0 := by linear_combination hx
  have hxD : D (x 1 0) = -(2 * x 0 0) := by linear_combination hx' + hx
  have hyD : D (y 1 0) = y 1 1 - y 0 0 := by linear_combination hy
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, matrixAdConnection_operMatrix_apply,
    of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, hx1, hxD, hyD,
    D.leibniz, map_add, map_sub, map_neg, smul_eq_mul, D.map_ofNat, mul_zero, add_zero]
  linear_combination -(y 1 0 * D (D (x 0 0))) * h2

/-- The gauge transformation `1 - e x_a`, with `e² = 0` and `D e = 0`, preserves the canonical form
and moves `q` to `q + e P_q(a)`. -/
theorem matrixGauge_operMatrix_of_val_eq_one_sub_smul {e : B} (he : e ^ 2 = 0) (hD : D e = 0)
    (q a : B) {g : GL (Fin 2) B}
    (hg : (g : Matrix (Fin 2) (Fin 2) B) = 1 - e • operGaugeGenerator D q a) :
    D.matrixGauge g (operMatrix q) =
      operMatrix (q + e * (a * D q + 2 * (D a * q) - ⅟(2 : B) * D (D (D a)))) := by
  rw [D.matrixGauge_of_val_eq_one_sub_smul he hD hg,
    matrixAdConnection_operMatrix_operGaugeGenerator]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end GaugeGenerator

/-! ### The Hamiltonian operator on Laurent series -/

section Laurent

variable {R : Type*} [CommRing R] [Invertible (2 : R)]

/-- A gauge transformation of the form `1 - e x_a`, `e² = 0`, sends the oper with coordinate `q` to
the oper with coordinate `q + e P_q(a)`. -/
theorem pointGauge_operTangent_eq_add_operLieDeriv {e : R} (he : e ^ 2 = 0) (a q : R⸨X⸩)
    {g : GL (Fin 2) R⸨X⸩} (hg : (g : Matrix (Fin 2) (Fin 2) R⸨X⸩) =
      1 - (HahnSeries.C e : R⸨X⸩) • operGaugeGenerator (laurentSeriesAlgebraDerivation R) q a) :
    (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix 2 g) (operTangent R q) =
      operTangent R (q + HahnSeries.C e * operLieDeriv a q) := by
  have he' : (HahnSeries.C e : R⸨X⸩) ^ 2 = 0 := by rw [← map_pow, he, map_zero]
  rw [operTangent_def, pointGauge_pointOfMatrix_tangentOfMatrix,
    matrixGauge_operMatrix_of_val_eq_one_sub_smul _ he' (by simp) q a hg, ← operLieDeriv_eq,
    operTangent_def]

/-- **`P_q(a)` is tangent to the gauge classes**: if `e² = 0`, the matrix `1 - e x_a` is invertible,
and its gauge transformation sends the oper with coordinate `q` to the oper with coordinate
`q + e P_q(a)`. -/
theorem exists_pointGauge_operTangent_eq_add_operLieDeriv {e : R} (he : e ^ 2 = 0) (a q : R⸨X⸩) :
    ∃ g : GL (Fin 2) R⸨X⸩,
      (g : Matrix (Fin 2) (Fin 2) R⸨X⸩) = 1 - (HahnSeries.C e : R⸨X⸩) •
        operGaugeGenerator (laurentSeriesAlgebraDerivation R) q a ∧
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix 2 g) (operTangent R q) =
        operTangent R (q + HahnSeries.C e * operLieDeriv a q) := by
  have hu : IsUnit (1 - (HahnSeries.C e : R⸨X⸩) •
      operGaugeGenerator (laurentSeriesAlgebraDerivation R) q a) :=
    IsNilpotent.isUnit_one_sub ⟨2, by rw [smul_pow, ← map_pow, he, map_zero, zero_smul]⟩
  exact ⟨hu.unit, hu.unit_spec, pointGauge_operTangent_eq_add_operLieDeriv he a q hu.unit_spec⟩

open _root_.TrivSqZeroExt in
/-- **The vectors `P_q(a)` are isomonodromic.** Over the dual numbers, the oper with coordinate
`q + ε P_q(a)` is gauge equivalent to the constant deformation of the oper with coordinate `q`. -/
theorem exists_pointGauge_operTangent_eq_dualNumber (a q : R⸨X⸩) :
    ∃ g : GL (Fin 2) (DualNumber R)⸨X⸩,
      (laurentSeriesAlgebraDerivation (DualNumber R)).pointGauge (pointOfMatrix 2 g)
          (operTangent (DualNumber R) (HahnSeries.mapRingHom (inlHom R R) q)) =
        operTangent (DualNumber R)
          ((HahnSeries.dualNumberEquiv (A := R) R).symm (inl q + inr (operLieDeriv a q))) := by
  let _ : Invertible (2 : DualNumber R) :=
    (Invertible.map (inlHom R R) 2).copy _ (map_ofNat (inlHom R R) 2).symm
  obtain ⟨g, -, hg⟩ := exists_pointGauge_operTangent_eq_add_operLieDeriv
    (e := (DualNumber.eps : DualNumber R)) (by rw [pow_two, DualNumber.eps_mul_eps])
    (HahnSeries.mapRingHom (inlHom R R) a) (HahnSeries.mapRingHom (inlHom R R) q)
  refine ⟨g, hg.trans (congrArg _ ?_)⟩
  rw [← mapRingHom_operLieDeriv]
  ext j <;> simp

/-- The pairing of `P_q(a)` with `b` is
`Res(b P_q(a) dX) = Res(q (a' b - a b') dX) - (1/2) Res(b d(a''))`. The first term is linear in `q`,
and the second is the Gelfand–Fuchs cocycle. -/
theorem residueProductPairing_operLieDeriv (a b q : R⸨X⸩) :
    LaurentSeries.residueProductPairing R b (operLieDeriv a q) =
      LaurentSeries.residueProductPairing R q
          (LaurentSeries.derivative R a * b - a * LaurentSeries.derivative R b) -
        ⅟(2 : R) * LaurentSeries.residuePairing R b ((LaurentSeries.derivative R)^[2] a) := by
  have key : b * operLieDeriv a q =
      q * (LaurentSeries.derivative R a * b - a * LaurentSeries.derivative R b) -
        HahnSeries.C ⅟(2 : R) *
          (b * LaurentSeries.derivative R ((LaurentSeries.derivative R)^[2] a)) +
        LaurentSeries.derivative R (a * b * q) := by
    simp only [operLieDeriv_eq, HahnSeries.invOf_ofNat, laurentSeriesAlgebraDerivation_apply,
      ← laurentSeriesDerivation_apply, Function.iterate_succ, Function.iterate_zero,
      Function.comp_apply, id_eq, Derivation.leibniz, smul_eq_mul]
    ring
  rw [LaurentSeries.residuePairing_apply, LaurentSeries.residueProductPairing_apply,
    LaurentSeries.residueProductPairing_apply,
    LaurentSeries.coeff_neg_one_eq_of_eq_add_derivative key, HahnSeries.coeff_sub,
    HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

/-- **The Hamiltonian operator is skew**: `Res(b P_q(a) dX) = -Res(a P_q(b) dX)`. -/
theorem residueProductPairing_operLieDeriv_eq_neg_swap (a b q : R⸨X⸩) :
    LaurentSeries.residueProductPairing R b (operLieDeriv a q) =
      -LaurentSeries.residueProductPairing R a (operLieDeriv b q) := by
  let D := laurentSeriesAlgebraDerivation R
  have key : b * operLieDeriv a q = -(a * operLieDeriv b q) + LaurentSeries.derivative R
      (2 * (a * b * q) - ⅟(2 : R⸨X⸩) * (b * D (D a) - D b * D a + D (D b) * a)) := by
    rw [← laurentSeriesAlgebraDerivation_apply]
    simp only [operLieDeriv_eq, D, Derivation.leibniz, map_sub, map_add, Derivation.map_ofNat,
      Derivation.map_invOf_ofNat, smul_eq_mul]
    ring
  rw [LaurentSeries.residueProductPairing_apply, LaurentSeries.residueProductPairing_apply,
    LaurentSeries.coeff_neg_one_eq_of_eq_add_derivative key, HahnSeries.coeff_neg]

/-- If `x` is traceless, and `∇x` and `∇y` are upper triangular, the residue of `tr((∇x) y)` is
`Res(b P_q(a) dX)`, where `a` and `b` are the lower left entries of `x` and `y`. In
particular it does not depend on the other entries. -/
theorem coeff_neg_one_trace_matrixAdConnection_operMatrix_mul (q : R⸨X⸩)
    {x y : Matrix (Fin 2) (Fin 2) R⸨X⸩}
    (hx : x.trace = 0)
    (hx' : (laurentSeriesAlgebraDerivation R).matrixAdConnection (operMatrix q) x 1 0 = 0)
    (hy : (laurentSeriesAlgebraDerivation R).matrixAdConnection (operMatrix q) y 1 0 = 0) :
    ((laurentSeriesAlgebraDerivation R).matrixAdConnection (operMatrix q) x * y).trace.coeff (-1) =
      LaurentSeries.residueProductPairing R (y 1 0) (operLieDeriv (x 1 0) q) := by
  rw [trace_matrixAdConnection_operMatrix_mul _ _ hx hx' hy, ← operLieDeriv_eq,
    LaurentSeries.residueProductPairing_apply, HahnSeries.coeff_sub,
    laurentSeriesAlgebraDerivation_apply, LaurentSeries.coeff_neg_one_derivative, sub_zero]

/-- `Res(a P_q(a) dX) = 0`. -/
@[simp]
theorem residueProductPairing_operLieDeriv_self (a q : R⸨X⸩) :
    LaurentSeries.residueProductPairing R a (operLieDeriv a q) = 0 := by
  have h := residueProductPairing_operLieDeriv_eq_neg_swap a a q
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at h
  exact (isUnit_of_invertible (2 : R)).mul_right_eq_zero.mp h

/-! ### The KdV vector field -/

/-- **The KdV vector field**: `P_q(2 q) = 6 q q' - q'''`. Here `2 q` is the gradient of `Res(q² dX)`
(`LaurentSeries.residueProductPairing_add_C_mul_self`). -/
theorem operLieDeriv_two_mul_self (q : R⸨X⸩) :
    operLieDeriv (2 * q) q =
      6 * (q * LaurentSeries.derivative R q) - (LaurentSeries.derivative R)^[3] q := by
  simp only [operLieDeriv_eq, ← laurentSeriesAlgebraDerivation_apply, Derivation.leibniz,
    Derivation.map_ofNat, smul_eq_mul, mul_zero, add_zero, Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq]
  linear_combination -(laurentSeriesAlgebraDerivation R (laurentSeriesAlgebraDerivation R
    (laurentSeriesAlgebraDerivation R q))) * invOf_mul_self (2 : R⸨X⸩)

/-- **The KdV vector field preserves gauge classes to first order**: if `e² = 0`, the gauge
transformation `1 - e x_(2q)` sends the oper with coordinate `q` to the oper with coordinate
`q + e (6 q q' - q''')`. -/
theorem exists_pointGauge_operTangent_eq_kdv {e : R} (he : e ^ 2 = 0) (q : R⸨X⸩) :
    ∃ g : GL (Fin 2) R⸨X⸩,
      (g : Matrix (Fin 2) (Fin 2) R⸨X⸩) = 1 - (HahnSeries.C e : R⸨X⸩) •
        operGaugeGenerator (laurentSeriesAlgebraDerivation R) q (2 * q) ∧
      (laurentSeriesAlgebraDerivation R).pointGauge (pointOfMatrix 2 g) (operTangent R q) =
        operTangent R (q + HahnSeries.C e *
          (6 * (q * LaurentSeries.derivative R q) - (LaurentSeries.derivative R)^[3] q)) := by
  obtain ⟨g, hg, h⟩ := exists_pointGauge_operTangent_eq_add_operLieDeriv he (2 * q) q
  exact ⟨g, hg, by rw [h, operLieDeriv_two_mul_self]⟩

end Laurent

/-- `Res(q (6 q q' - q''') dX) = 0`: the functional `Res(q² dX)` is constant to first order along
the KdV vector field. No assumption on `2` is needed. -/
theorem residueProductPairing_self_kdv {R : Type*} [CommRing R] (q : R⸨X⸩) :
    LaurentSeries.residueProductPairing R q
      (6 * (q * LaurentSeries.derivative R q) - (LaurentSeries.derivative R)^[3] q) = 0 := by
  let D := laurentSeriesAlgebraDerivation R
  have key : q * (6 * (q * LaurentSeries.derivative R q) - (LaurentSeries.derivative R)^[3] q) =
      D q * LaurentSeries.derivative R (D q) +
        LaurentSeries.derivative R (2 * q ^ 3 - q * D (D q)) := by
    simp only [D, map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_ofNat,
      ← laurentSeriesAlgebraDerivation_apply, smul_eq_mul, nsmul_eq_mul, Function.iterate_succ,
      Function.iterate_zero, Function.comp_apply, id_eq]
    push_cast
    ring
  rw [LaurentSeries.residueProductPairing_apply,
    LaurentSeries.coeff_neg_one_eq_of_eq_add_derivative key, ← LaurentSeries.residuePairing_apply,
    LaurentSeries.residuePairing_self]

end TauCeti.ProjectiveGeneralLinear
