/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Central
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Reductive
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Center.Finite
import TauCeti.Algebra.AlgebraicGroup.Semisimple.Reductive
import TauCeti.Algebra.MonoidAlgebra.Saturation

/-!
# Cocharacters of semisimple groups

Let `λ` be a cocharacter of a semisimple group `G` over a field. If `λ` is central, or equivalently
if its dynamic parabolic `P(λ)` is the whole group, then `λ` acts trivially on every representation
of `G`. Thus a cocharacter with a nonzero weight on some representation has a proper dynamic
parabolic. This fails for reductive groups, for instance for the scalars in `GLₙ`.

The reason is that the scheme-theoretic center of `G` is finite, in every characteristic. A central
cocharacter factors through it, so every function on `G` restricts along `λ` to an integral element
of `k[T, T⁻¹]`. A nonzero weight would give a function that restricts to a nontrivial power of `T`.

## Main results

* `TauCeti.semisimpleCommHopfAlgProperty.cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal`:
  a central cocharacter of a semisimple group has no nonzero weights.
* `TauCeti.semisimpleCommHopfAlgProperty.cocharacterWeightSpace_eq_bot`: the same conclusion when
  the dynamic parabolic is the whole group.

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
  let q : CommHopfAlgCat.centerCoordinateHopfAlgebra H.obj →ₐ[k]
      MonoidAlgebra k (Multiplicative ℤ) :=
    Ideal.Quotient.liftₐ _ t.ofConv fun y hy ↦
      (CommHopfAlgCat.mem_centerDefiningIdeal_iff H.obj).mp hy (.of k _) t ht
  exact (Algebra.IsIntegral.isIntegral (R := k) (Ideal.Quotient.mk _ x)).map q

/-- A Laurent monomial that is integral over the base field has degree zero. -/
private theorem eq_zero_of_isIntegral_T {n : ℤ}
    (h : IsIntegral k (LaurentPolynomial.T n : LaurentPolynomial k)) : n = 0 := by
  let f : PUnit.{1} →+ ℤ := 0
  have hf : (AddMonoidAlgebra.mapDomainRingHom k f).comp (algebraMap k _) =
      algebraMap k (LaurentPolynomial k) := by
    ext
    simp [f]
  have h' : (AddMonoidAlgebra.mapDomainRingHom k f).IsIntegralElem (LaurentPolynomial.T n) :=
    RingHom.IsIntegralElem.of_comp (f := algebraMap k _) (by rwa [hf])
  obtain ⟨j, hj, _, h0⟩ := AddSubmonoid.mem_nsmulSaturation.mp
    ((f.isIntegralElem_mapDomainRingHom_single_iff not_isNilpotent_one).mp h')
  exact (smul_eq_zero.mp h0.symm).resolve_left hj.ne'

/-- **A central cocharacter of a semisimple group has no nonzero weights.** -/
theorem cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal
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
  have h0 := eq_zero_of_isIntegral_T (k := k) (n := m • n) (by simpa using hint)
  exact hn ((smul_eq_zero.mp h0).resolve_left hm.ne')

/-- **A cocharacter of a semisimple group whose dynamic parabolic is the whole group has no nonzero
weights.** -/
theorem cocharacterWeightSpace_eq_bot (hH : semisimpleCommHopfAlgProperty k H)
    {l : H →ₐc[k] LaurentPolynomial k} (hl : parabolicDefiningHopfIdeal l = ⊥) (M : Type*)
    [AddCommMonoid M] [Module k M] [Comodule k H M] {n : ℤ} (hn : n ≠ 0) :
    l.cocharacterWeightSpace M n = ⊥ :=
  hH.cocharacterWeightSpace_eq_bot_of_leviDefiningHopfIdeal
    ((hH.reductive.leviDefiningHopfIdeal_eq_bot_iff l).mpr hl) M hn

end TauCeti.semisimpleCommHopfAlgProperty
