/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.HeckeRing.GLn.PositiveParahoric.MonoidAlgebra

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Checks: the Hecke ring of the positive parahoric monoid as a monoid algebra

For `GL₂` over the `p`-adic integers with two blocks of size one, `K` the maximal ideal and `ϖ`
the image of `p` in `ℚ_p`, the parahoric `𝒬` is the Iwahori subgroup.

* The operator `T_{(1, 0)} = [𝒬 diag(p, 1) 𝒬]` goes to the monomial `X^{(1, 0)}`.
* The monomial `X^{(0, 1)}` is not in the image: the exponents `(0, 1)` of `diag(1, p)` are not
  decreasing, and `diag(1, p)` is not in the positive parahoric monoid.
-/

public section

open Matrix IsLocalRing

namespace TauCeti.Examples.PositiveParahoricHeckeMonoidAlgebra

variable (p : ℕ) [Fact p.Prime] (ϖ : ℚ_[p]ˣ)

/-- At Iwahori level in `GL₂(ℚ_p)`, the positive parahoric monoid and the Iwahori subgroup form a
Hecke pair. -/
local instance : IsHeckeTriple (positiveParahoricMonoid (id : Fin 2 → Fin 2) (maximalIdeal ℤ_[p]) ϖ)
    ((blockCongruenceSubgroup id ⊤ (maximalIdeal ℤ_[p])).map
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p])))
    ((blockCongruenceSubgroup id ⊤ (maximalIdeal ℤ_[p])).map
      (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))) :=
  isHeckeTriple_positiveParahoricMonoid (IsDiscreteValuationRing.not_a_field ℤ_[p]) ϖ

/-- The exponent tuple `(1, 0)` is positive. -/
private theorem antitone_one_zero : Antitone ![(1 : ℤ), 0] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- At Iwahori level in `GL₂(ℚ_p)`, `T_{(1, 0)}` goes to the monomial `X^{(1, 0)}`. -/
example (hϖ : algebraMap ℤ_[p] ℚ_[p] p = ϖ) :
    positiveParahoricHeckeAlgHom id (maximalIdeal ℤ_[p]) (ringJacobson_eq_maximalIdeal ℤ_[p]).ge
        PadicInt.irreducible_p hϖ ℤ
        (positiveParahoricHeckeElem id (maximalIdeal ℤ_[p]) ℤ ϖ antitone_one_zero) =
      AddMonoidAlgebra.single ![1, 0] 1 := by
  simp

/-- At Iwahori level in `GL₂(ℚ_p)`, the monomial `X^{(0, 1)}` of `diag(1, p)` is not in the image
of the Hecke ring. -/
example (hϖ : algebraMap ℤ_[p] ℚ_[p] p = ϖ) :
    AddMonoidAlgebra.single ![0, 1] (1 : ℤ) ∉
      Subalgebra.toSubmodule (positiveParahoricHeckeAlgHom id (maximalIdeal ℤ_[p])
        (ringJacobson_eq_maximalIdeal ℤ_[p]).ge PadicInt.irreducible_p hϖ ℤ).range := by
  rw [range_positiveParahoricHeckeAlgHom, AddMonoidAlgebra.supported_eq_span_single,
    AddMonoidAlgebra.single_mem_span_single]
  rintro ⟨a, ha, hab⟩
  have h0 := congrFun hab 0
  have h1 := congrFun hab 1
  simp only [Function.comp_apply, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have := ha (Fin.zero_le 1)
  omega

end TauCeti.Examples.PositiveParahoricHeckeMonoidAlgebra
