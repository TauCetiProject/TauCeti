/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.Polynomial.Laurent.Power.Basic

/-!
# Cocharacters of semisimple groups

Let `λ` be a cocharacter of a semisimple group `G` over a field. If `λ` is central, or equivalently
if its dynamic parabolic `P(λ)` is the whole group, then `λ` acts trivially on every representation
of `G`. Thus a cocharacter with a nonzero weight on some representation has a proper dynamic
parabolic. This fails for reductive groups, for instance for the scalars in `GLₙ`.

The reason is that the scheme-theoretic center of `G` is finite, in every characteristic. A central
cocharacter factors through it, so every function on `G` restricts along `λ` to an integral element
of `k[T, T⁻¹]`. A nonzero weight would give a function that restricts to a nontrivial power of `T`.

## Main results, in the namespace `TauCeti`

* `semisimpleCommHopfAlgProperty.cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal_eq_bot`:
  a central cocharacter of a semisimple group has no nonzero weights.
* the same conclusion when the dynamic parabolic is the whole group:
  `semisimpleCommHopfAlgProperty.cocharacterWeightSpace_eq_bot_of_parabolicDefiningHopfIdeal_eq_bot`.
* `semisimpleCommHopfAlgProperty.eq_trivialCocharacter_of_parabolicDefiningHopfIdeal_eq_bot`: such a
  cocharacter is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 13 and 21.
-/

public section

open WithConv BialgHom TauCeti.Cocharacter

namespace TauCeti.semisimpleCommHopfAlgProperty

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- The center of a semisimple group is finite, so the restriction of a function on the group to a
central cocharacter is integral over the base field. -/
private theorem isIntegral_apply_of_centralizerHopfIdeal_eq_bot
    (hH : semisimpleCommHopfAlgProperty k H)
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative ℤ)} (hπ : centralizerHopfIdeal π = ⊥) (x : H) :
    IsIntegral k (π x) := by
  -- The universal point `t` of the cocharacter is a central point of `G`.
  let t : WithConv (H →ₐ[k] MonoidAlgebra k (Multiplicative ℤ)) := toConv (π : H →ₐ[k] _)
  have ht : HopfAlgebra.IsCentralPoint t := by
    rw [HopfAlgebra.isCentralPoint_def]
    intro B _ _ φ u
    have h := (centralizerHopfIdeal_le_ker_iff π u).mp
      (by rw [hπ, HopfIdeal.bot_toIdeal]; exact bot_le) (AlgHom.id k B) (toConv φ)
    simpa [t, AlgHom.mapValue_apply, mapDomain_apply] using h.symm
  have := hH.moduleFinite_centerCoordinate
  -- It therefore factors through the coordinate ring of the center, which is finite over `k`.
  let q := CommHopfAlgCat.liftQuotientPoint H.obj (CommHopfAlgCat.centerDefiningIdeal H.obj)
    (.of k _) t fun y hy ↦ (CommHopfAlgCat.mem_centerDefiningIdeal_iff H.obj).mp hy (.of k _) t ht
  have hq : q.ofConv (Ideal.Quotient.mk _ x) = π x :=
    CommHopfAlgCat.liftQuotientPoint_mk H.obj _ _ _ _ x
  exact hq ▸ (Algebra.IsIntegral.isIntegral (R := k) (Ideal.Quotient.mk _ x)).map q.ofConv

/-- **A central cocharacter of a semisimple group has no nonzero weights.** -/
theorem cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal_eq_bot
    (hH : semisimpleCommHopfAlgProperty k H) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : leviDefiningHopfIdeal l = ⊥) (M : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k H M] {n : ℤ} (hn : n ≠ 0) : l.cocharacterWeightSpace M n = ⊥ := by
  rw [l.leviDefiningHopfIdeal_eq_centralizerHopfIdeal] at hl
  by_contra h
  rw [l.cocharacterWeightSpace_def] at h
  -- A power of the weight `n` extends to a character `g` of `G`.
  obtain ⟨m, hm, g, hg⟩ := exists_groupLike_map_eq_single_pow_of_weightSpace_ne_bot _ hl h
  have hint := (hH.isIntegral_apply_of_centralizerHopfIdeal_eq_bot hl (g : H)).map
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).symm
  rw [hg, ← ofAdd_nsmul] at hint
  exact LaurentPolynomial.not_isIntegral_T (smul_ne_zero hm.ne' hn) (by simpa using hint)

/-- **A cocharacter of a semisimple group whose dynamic parabolic is the whole group has no nonzero
weights.** -/
theorem cocharacterWeightSpace_eq_bot_of_parabolicDefiningHopfIdeal_eq_bot
    (hH : semisimpleCommHopfAlgProperty k H) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : parabolicDefiningHopfIdeal l = ⊥) (M : Type*) [AddCommMonoid M] [Module k M]
    [Comodule k H M] {n : ℤ} (hn : n ≠ 0) : l.cocharacterWeightSpace M n = ⊥ :=
  hH.cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal_eq_bot
    ((hH.reductive.leviDefiningHopfIdeal_eq_bot_iff l).mpr hl) M hn

/-- **A cocharacter of a semisimple group whose dynamic parabolic is the whole group is
trivial.** -/
theorem eq_trivialCocharacter_of_parabolicDefiningHopfIdeal_eq_bot
    (hH : semisimpleCommHopfAlgProperty k H) {l : H →ₐc[k] LaurentPolynomial k}
    (hl : parabolicDefiningHopfIdeal l = ⊥) : l = trivialCocharacter k H :=
  eq_trivialCocharacter_of_forall_cocharacterWeightSpace_eq_bot fun M _ hn ↦
    hH.cocharacterWeightSpace_eq_bot_of_parabolicDefiningHopfIdeal_eq_bot hl M hn

end TauCeti.semisimpleCommHopfAlgProperty
