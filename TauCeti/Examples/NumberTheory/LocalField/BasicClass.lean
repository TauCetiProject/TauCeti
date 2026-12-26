/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.BasicClass

/-!
# Examples of basic classes in Kottwitz's set `B(G)`

These examples test `TauCeti.MaxUnramifiedCompletion.KottwitzSet.IsBasic`. Let `π` be a uniformizer
of a nonarchimedean local field `E`.

* Every class of `𝔾ₘ` is basic.
* For `GL₂`, the class of `!![0, π; 1, 0]`, whose isocrystal has the slopes `(1/2, 1/2)`, is basic.
  Its Newton morphism is central although the matrix is not scalar.
* The class of `diag(π, 1)`, whose isocrystal has the slopes `(1, 0)`, is not basic.
-/

open LaurentPolynomial Matrix TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

example (x : KottwitzSet E E[T;T⁻¹]) : x.IsBasic :=
  KottwitzSet.isBasic_of_isCocomm x

variable {π : 𝒪[E]} (hπ : Irreducible π)

include hπ

-- Slopes `(1/2, 1/2)`: the square of `x ↦ b σ(x)` multiplies the standard basis vectors by `π`.
example {b : GL (Fin 2) (Breve E)} (hb : (b : Matrix (Fin 2) (Fin 2) (Breve E)) =
      !![0, algebraMap E (Breve E) π; 1, 0]) :
    KottwitzSet.IsBasic (.mk _ (GeneralLinear.generalLinearToPoint 2 b) :
      KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E 2)) := by
  refine (KottwitzSet.isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes hπ
    (s := fun _ : Fin 2 ↦ 1 / 2) ?_).mpr ⟨_, fun _ ↦ rfl⟩
  rw [GeneralLinear.pointToGeneralLinear_generalLinearToPoint, hb]
  refine LinearMap.hasNewtonSlopes_iff.mpr ⟨Pi.basisFun _ _, 2, fun _ ↦ 1, two_pos, by norm_num,
    fun i ↦ ?_⟩
  ext j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

-- Slopes `(1, 0)`: the map `x ↦ b σ(x)` is diagonal on the standard basis.
example {b : GL (Fin 2) (Breve E)} (hb : (b : Matrix (Fin 2) (Fin 2) (Breve E)) =
      !![algebraMap E (Breve E) π, 0; 0, 1]) :
    ¬KottwitzSet.IsBasic (.mk _ (GeneralLinear.generalLinearToPoint 2 b) :
      KottwitzSet E (GeneralLinear.coordinateHopfAlgebra E 2)) := by
  rw [KottwitzSet.isBasic_mk_iff_exists_forall_eq_of_hasNewtonSlopes hπ (s := ![1, 0])]
  · rintro ⟨q, hq⟩
    exact one_ne_zero ((hq 0).trans (hq 1).symm)
  · rw [GeneralLinear.pointToGeneralLinear_generalLinearToPoint, hb]
    refine LinearMap.hasNewtonSlopes_iff.mpr ⟨Pi.basisFun _ _, 1, ![1, 0], one_pos, fun i ↦ ?_,
      fun i ↦ ?_⟩
    · fin_cases i <;> simp
    · ext j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
