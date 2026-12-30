/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.Basic
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# The corona algebra

A C⋆-algebra `A` is a closed two-sided ideal of its multiplier algebra `𝓜(ℂ, A)`
(`DoubleCentralizer.coeTwoSidedIdeal`). The quotient `𝓜(ℂ, A) ⧸ A` is the **corona algebra** of `A`,
and `0 → A → 𝓜(ℂ, A) → 𝓜(ℂ, A) ⧸ A → 0` is the corona extension. For the
compact operators on a Hilbert space `H` this is the Calkin extension, since `𝓜(ℂ, K(H)) ≅ B(H)`.

## Main declarations

* `TauCeti.CoronaAlgebra A`: the corona algebra, a unital C⋆-algebra.
* `TauCeti.CoronaAlgebra.exact_coeHom_mkStarAlgHom`: exactness of the corona extension.
* `TauCeti.CoronaAlgebra.mkUnitary`: the map from unitary multipliers to corona unitaries.
* `TauCeti.CoronaAlgebra.subsingleton_iff`: the corona algebra is zero exactly when `A` has a unit.

## References

* B. Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*, II.7.3.
* J. Roe, *Lectures on K-Theory and Operator Algebras*, Chapter 12.
-/

public section

noncomputable section

open scoped MultiplierAlgebra

variable (A : Type*) [NonUnitalCStarAlgebra A]

namespace TauCeti

open DoubleCentralizer TwoSidedIdeal.Quotient

/-- The **corona algebra** `𝓜(ℂ, A) ⧸ A` of a C⋆-algebra `A`: its multipliers modulo `A` itself. -/
abbrev CoronaAlgebra : Type _ :=
  𝓜(ℂ, A) ⧸ coeTwoSidedIdeal ℂ A

namespace CoronaAlgebra

/-- The corona extension `A → 𝓜(ℂ, A) → 𝓜(ℂ, A) ⧸ A` is exact. -/
theorem exact_coeHom_mkStarAlgHom :
    Function.Exact (coeHom : A →⋆ₙₐ[ℂ] 𝓜(ℂ, A)) (mkStarAlgHom (coeTwoSidedIdeal ℂ A)) :=
  fun m ↦ by simp [eq_zero_iff_mem]

/-- The homomorphism from the unitary group of the multiplier algebra to that of the corona algebra
induced by the quotient map. -/
def mkUnitary : unitary 𝓜(ℂ, A) →⋆* unitary (CoronaAlgebra A) :=
  Unitary.map (StarMonoidHom.ofClass (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ A)))

variable {A} in
@[simp]
theorem coe_mkUnitary (u : unitary 𝓜(ℂ, A)) :
    (mkUnitary A u : CoronaAlgebra A) =
      TwoSidedIdeal.Quotient.mk (coeTwoSidedIdeal ℂ A) (u : 𝓜(ℂ, A)) := by
  simp [mkUnitary]

variable {A} in
/-- The corona algebra is zero exactly when `A` has a unit. -/
theorem subsingleton_iff :
    Subsingleton (CoronaAlgebra A) ↔ ∃ e : A, ∀ a, e * a = a ∧ a * e = a := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm,
    ← map_one (mkUnitalStarAlgHom (coeTwoSidedIdeal ℂ A)), mkUnitalStarAlgHom_apply,
    eq_zero_iff_mem, mem_coeTwoSidedIdeal]
  refine exists_congr fun e ↦ ⟨fun h a ↦ ?_, fun h ↦ ext_fst fun a ↦ by simpa using (h a).1⟩
  constructor
  · simpa using congr(($h).fst a)
  · simpa using congr(($h).snd a)

end CoronaAlgebra

end TauCeti
