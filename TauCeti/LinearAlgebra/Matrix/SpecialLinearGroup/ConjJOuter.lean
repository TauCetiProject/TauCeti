/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.Outer
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ConjJ
public import TauCeti.LinearAlgebra.Matrix.Transvection.FinTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# When conjugation by a coordinate reflection is an inner automorphism of `SL₂`

Conjugation by the coordinate reflection `diag(-1, 1)` is an automorphism of `SL₂(R)`
(`Matrix.SpecialLinearGroup.conjJMulAut`), although `diag(-1, 1)` has determinant `-1`. It is inner
exactly when `-1` is a square in `R`
(`Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_eq_one_iff`). If `c ^ 2 = -1`, conjugation by
`diag(-c, c) ∈ SL₂(R)` has the same effect. Conversely, if conjugation by `g ∈ SL₂(R)` agrees with
it, then `diag(-1, 1) · g` commutes with the two standard transvections, so it is a scalar `c`
(`Matrix.mem_range_scalar_of_commute_transvection_and_transpose_fin_two`), and
`1 = det g = -c ^ 2`.

Over `ℤ`, where `-1` is not a square, conjugation by `diag(-1, 1)` is therefore an outer
automorphism of `SL₂(ℤ)` (`Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_int_ne_one`), of
order two in `OuterAut SL₂(ℤ)`. This is the group-theoretic part of the Check in TauCetiRoadmap's
SurfaceGroupCharacterVarieties §2.5 that an orientation-reversing change of model induces an
automorphism of `Mod_{1,0} ≅ SL₂(ℤ)` which is not inner: conjugation by `diag(1, -1)`, which is
conjugation by `diag(-1, 1)`.

## Main results

* `Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_eq_one_iff`: conjugation by `diag(-1, 1)` is
  inner on `SL₂(R)` exactly when `-1` is a square in `R`.
* `Matrix.SpecialLinearGroup.outerAut_mk_conjJMulAut_int_ne_one`: it is not inner on `SL₂(ℤ)`.
* `Matrix.SpecialLinearGroup.orderOf_outerAut_mk_conjJMulAut_int`: its outer class has order two.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The scaled reflection `diag(-c, c)`, of determinant `-c ^ 2`, as an element of `SL₂(R)` when
`c * c = -1`. -/
private def scaledReflection {c : R} (hc : c * c = -1) : SL(2, R) :=
  .mk !![-c, 0; 0, c] (by simp [det_fin_two, hc])

/-- **Conjugation by `diag(-1, 1)` is inner on `SL₂(R)` exactly when `-1` is a square in `R`.** -/
theorem outerAut_mk_conjJMulAut_eq_one_iff :
    ((conjJMulAut : MulAut (SL(2, R))) : TauCeti.OuterAut (SL(2, R))) = 1 ↔
      ∃ c : R, c * c = -1 := by
  rw [TauCeti.OuterAut.mk_eq_one_iff]
  constructor
  · rintro ⟨g, hg⟩
    -- `D g` commutes with every element of `SL₂(R)`, where `D = diag(-1, 1)`.
    let D : Matrix (Fin 2) (Fin 2) R := !![-1, 0; 0, 1]
    have hD : D * D = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D]
    have hcomm (γ : SL(2, R)) : Commute (D * (g : Matrix (Fin 2) (Fin 2) R)) γ := by
      have h := congrArg (fun γ : SL(2, R) => (γ : Matrix (Fin 2) (Fin 2) R))
        (DFunLike.congr_fun hg γ)
      simp only [MulAut.conj_apply, coe_mul, conjJMulAut_apply, coe_conjJ] at h
      have hconj : !![γ 0 0, -γ 0 1; -γ 1 0, γ 1 1] = D * (γ : Matrix (Fin 2) (Fin 2) R) * D := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [D, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
      rw [hconj] at h
      have hg' : ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * g = 1 := by
        rw [← coe_mul, inv_mul_cancel, coe_one]
      calc D * g * γ = D * (g * γ * (g⁻¹ : SL(2, R))) * g := by
            simp only [Matrix.mul_assoc, hg', Matrix.mul_one]
        _ = γ * (D * g) := by
            rw [h]
            simp only [← Matrix.mul_assoc, hD, Matrix.one_mul]
    obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_transvection_and_transpose_fin_two
      (D * (g : Matrix (Fin 2) (Fin 2) R))
      (hcomm (transvection (Fin.zero_ne_one) 1))
      (hcomm (transvection (Fin.zero_ne_one) 1)ᵀ)
    refine ⟨c, ?_⟩
    have hgD : (g : Matrix (Fin 2) (Fin 2) R) = D * scalar (Fin 2) c := by
      rw [hc, ← Matrix.mul_assoc, hD, Matrix.one_mul]
    have hdet := g.det_coe
    rw [hgD, det_mul] at hdet
    simp [D, det_fin_two] at hdet
    linear_combination -hdet
  · rintro ⟨c, hc⟩
    refine ⟨scaledReflection hc, ?_⟩
    ext γ i j
    fin_cases i <;> fin_cases j <;>
      simp [scaledReflection, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
        vecMul, dotProduct]
    · linear_combination (-(γ 0 0)) * hc
    · linear_combination (γ 0 1) * hc
    · linear_combination (γ 1 0) * hc
    · linear_combination (-(γ 1 1)) * hc

/-- **Conjugation by `diag(-1, 1)` is an outer automorphism of `SL₂(ℤ)`**, since `-1` is not a
square in `ℤ`. -/
theorem outerAut_mk_conjJMulAut_int_ne_one :
    ((conjJMulAut : MulAut (SL(2, ℤ))) : TauCeti.OuterAut (SL(2, ℤ))) ≠ 1 := by
  rw [Ne, outerAut_mk_conjJMulAut_eq_one_iff]
  rintro ⟨c, hc⟩
  linarith [mul_self_nonneg c]

/-- The outer class of conjugation by `diag(-1, 1)` has order two in `OuterAut SL₂(ℤ)`. -/
theorem orderOf_outerAut_mk_conjJMulAut_int :
    orderOf ((conjJMulAut : MulAut (SL(2, ℤ))) : TauCeti.OuterAut (SL(2, ℤ))) = 2 := by
  refine orderOf_eq_prime ?_ outerAut_mk_conjJMulAut_int_ne_one
  rw [sq, ← QuotientGroup.mk_mul, conjJMulAut_mul_self, QuotientGroup.mk_one]

end Matrix.SpecialLinearGroup
