/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Fitting
import TauCeti.CategoryTheory.Abelian.HaradaSai

/-!
# Endomorphism rings of objects of finite length are semiprimary

Let `X` be an object of finite length in an abelian category. Its endomorphism ring is
**semiprimary**: the Jacobson radical of `End X` is nilpotent and the quotient by it is a
semisimple ring (`TauCeti.isSemiprimaryRing_end_of_length_ne_top`). For modules this is the
statement that a module of finite length has a semiprimary endomorphism ring (Anderson–Fuller,
Corollary 29.3); semiprimary rings are left and right perfect, so it is the source of perfect
endomorphism rings in the theory of Bass's Theorem P.

The radical quotient is semisimple because `End X` is semiperfect
(`TauCeti.isSemiperfectRing_end_of_length_ne_top`). For the nilpotency, write `X ≅ ⨁ Pₖ` with
local `End Pₖ`, each of length at most `b` (Atiyah's theorem,
`TauCeti.exists_iso_biproduct_of_length_ne_top`). The Harada–Sai lemma then makes the
`(2 ^ b - 1)`-th power of the radical of `End X` vanish
(`TauCeti.jacobson_end_pow_eq_bot_of_iso_biproduct`): each component `X ⟶ Pₖ` of a product of
`2 ^ b - 1` radical elements is a sum of composites of chains of `2 ^ b - 1` non-isomorphisms
between the summands, and each such composite vanishes.

## Main results

* `TauCeti.jacobson_end_pow_eq_bot_of_length_le`: the `(2 ^ b - 1)`-th power of the radical of
  `End X` vanishes when `X` has length at most `b`.
* `TauCeti.isSemiprimaryRing_end_of_length_ne_top`: the endomorphism ring of an object of finite
  length is semiprimary.

## References

* F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, 2nd ed., GTM 13, Springer
  (1992), §29, Corollary 29.3, p. 324, proved there through the Small–Fisher theorem 29.2 on nil
  one-sided ideals.
* M. Harada and Y. Sai, *On categories of indecomposable modules. I*, Osaka J. Math. 7 (1970),
  323–344.
* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Lemma VI.1.2 and Corollary VI.1.3, for the Harada–Sai bound on the
  radical.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- **The radical of the endomorphism ring of an object of length at most `b` is nilpotent of
index at most `2 ^ b - 1`**: in an abelian category, the `(2 ^ b - 1)`-th power of the Jacobson
radical of `End X` vanishes when `length X ≤ b`. -/
theorem jacobson_end_pow_eq_bot_of_length_le {X : C} {b : ℕ} (hX : length X ≤ b) :
    Ring.jacobson (End X) ^ (2 ^ b - 1) = ⊥ :=
  have ⟨_, P, hP, hPlen, ⟨φ⟩⟩ := exists_iso_biproduct_of_length_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top b) hX)
  jacobson_end_pow_eq_bot_of_iso_biproduct P
    (fun k ↦ have := hP k; indecomposable_of_isLocalRing_end) (fun k ↦ (hPlen k).trans hX) φ

/-- **The endomorphism ring of an object of finite length is semiprimary**: its radical quotient
is semisimple, `End X` being semiperfect, and its radical is nilpotent by the Harada–Sai lemma. -/
theorem isSemiprimaryRing_end_of_length_ne_top {X : C} (hX : length X ≠ ⊤) :
    IsSemiprimaryRing (End X) := by
  have := isSemiperfectRing_end_of_length_ne_top hX
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp hX
  exact ⟨inferInstance, ⟨2 ^ b - 1, jacobson_end_pow_eq_bot_of_length_le hb.ge⟩⟩

end TauCeti
