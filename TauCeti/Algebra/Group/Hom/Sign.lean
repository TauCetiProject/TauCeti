/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Subgroup.Order
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Integer characters with the signs of an ordered character

A character `f : A →+ R` of a finitely generated abelian group with values in a linearly ordered
abelian group, for example in `ℝ`, need not have an integer-valued multiple. On a finite set,
however, its signs are those of an integer-valued character
(`AddMonoidHom.exists_int_sign_apply_eq`). This is a theorem of the alternative: by Tucker's
theorem over `ℤ`, the obstruction would be a nontrivial relation with natural-number coefficients
among positive elements of `R`.

## References

* A. W. Tucker, *Dual systems of homogeneous linear relations*, in *Linear Inequalities and
  Related Systems*, Annals of Mathematics Studies 38, 1956.
-/

public section

namespace AddMonoidHom

/-- **Integer characters with prescribed signs.** On a finite set, a character of a finitely
generated abelian group with values in a linearly ordered abelian group has the signs of some
integer-valued character. -/
theorem exists_int_sign_apply_eq {A R : Type*} [AddCommGroup A] [IsAddFG A] [AddCommGroup R]
    [LinearOrder R] [IsOrderedAddMonoid R] (f : A →+ R) {S : Set A} (hS : S.Finite) :
    ∃ g : A →+ ℤ, ∀ a ∈ S, SignType.sign (g a) = SignType.sign (f a) := by
  classical
  have := hS.to_subtype
  cases nonempty_fintype S
  -- The inclusion of the range of `f` preserves signs, so we may argue in the range.
  have hsign (a : A) : SignType.sign (f a) = SignType.sign (f.rangeRestrict a) := by
    simpa using StrictMono.sign_comp (f := f.range.subtype) (Subtype.val_strictMono _)
      (f.rangeRestrict a)
  -- Apply Tucker's theorem to the absolute values of the nonzero values of `f` on `S`.
  let v (a : {a : S // f.rangeRestrict a ≠ 0}) : f.range := |f.rangeRestrict a.val|
  have hv (a) : 0 < v a := abs_pos.mpr a.property
  obtain ⟨x, μ, hsum, -, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos v
  -- Positive elements satisfy no nontrivial relation with natural-number coefficients.
  have hx (a) : x a = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ nsmul_nonneg (hv a).le (x a)).mp hsum a
      (Finset.mem_univ a)
    exact (smul_eq_zero.mp h).resolve_right (hv a).ne'
  have hμ (a : A) (ha : a ∈ S) (h0 : f.rangeRestrict a ≠ 0) : 0 < μ |f.rangeRestrict a| := by
    simpa [hx, v] using hpos ⟨⟨a, ha⟩, h0⟩
  refine ⟨μ.comp f.rangeRestrict, fun a ha ↦ ?_⟩
  rw [comp_apply, hsign]
  rcases lt_trichotomy (f.rangeRestrict a) 0 with h | h | h
  · have hpos := hμ a ha h.ne
    rw [abs_of_neg h, map_neg, neg_pos] at hpos
    rw [sign_neg h, sign_neg hpos]
  · rw [h, map_zero, sign_zero, sign_zero]
  · have hpos := hμ a ha h.ne'
    rw [abs_of_pos h] at hpos
    rw [sign_pos h, sign_pos hpos]

end AddMonoidHom
