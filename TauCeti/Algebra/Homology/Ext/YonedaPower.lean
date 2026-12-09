/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total

/-!
# Yoneda powers in total Ext groups

Using the graded Yoneda `Ring` structure on `TotalExt.{w} X X` induced by
`CategoryTheory.Abelian.Ext.gRing` in `TauCeti.Algebra.Homology.Ext.Total`, this file proves
intertwining, weighted-commutation, exact-functor compatibility, and homogeneous-composition
formulas for Yoneda powers `x ^ n`.

## Main results

* `CategoryTheory.Abelian.TotalExt.mk₀_pow`: powers of degree-zero endomorphism classes.
* `CategoryTheory.Abelian.TotalExt.pow_comp_eq_comp_pow`: intertwining of Yoneda powers across
  possibly distinct objects `X, Y`.
* `CategoryTheory.Abelian.TotalExt.comp_pow_eq_pow_comp_comp_pow`,
  `CategoryTheory.Abelian.TotalExt.comp_pow_comp_eq_pow_comp_comp_pow`,
  `CategoryTheory.Abelian.TotalExt.comp_mk₀_comp_pow_comp_mk₀_of_anticomm`: weight-`n` commutation
  when `comp s y = comp (comp x s) m` and `Commute y m`, its postcomposed form, and the
  anticommuting sign-weight specialization.
* `CategoryTheory.Abelian.TotalExt.comp_map_comp_pow_eq`: intertwining of projected Yoneda powers
  under an exact functor `G : C ⥤ D`.
* `CategoryTheory.Abelian.TotalExt.comp_of_pow_of`: composing `(DirectSum.of _ d e) ^ n` with a
  homogeneous class `of _ k π` yields
  `of _ (n • d + k) ((GradedMonoid.GMonoid.gnpow n e).comp π rfl)`.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, §3.4 (Yoneda Ext and its products).

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicComparison/HodgeTate/Map.lean` (`New.Variety.HodgeTatePair.contractionPow`,
`act_comp_contractionPow`, `scaleModule_comp_contractionPow`,
`exists_contractionPow_eq_directSum_of`) and `src/Lib/PadicComparison/HodgeTate/GaloisWeight.lean`
(`New.Variety.HodgeTatePair.contractionPow_galTwist`).
-/

public section

open CategoryTheory Limits DirectSum

universe w w' v u v' u'

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

namespace TotalExt

/-- The `n`-th Yoneda power of `mk₀ f.asHom` for `f : End X` is `mk₀ (f ^ n).asHom`. -/
theorem mk₀_pow {X : C} (f : End X) (n : ℕ) :
    (mk₀ f.asHom : TotalExt.{w} X X) ^ n = mk₀ (f ^ n).asHom := by
  simpa [mk₀RingHom_apply, ← MulOpposite.op_pow] using
    (_root_.map_pow (mk₀RingHom X) (.op f) n).symm

/-- **Intertwining of Yoneda powers.** If `comp x u = comp u y` across possibly distinct objects
`X, Y`, then `comp (x ^ n) u = comp u (y ^ n)` for every `n`. For `X = Y`, this reduces to
`SemiconjBy.pow_right`. -/
theorem pow_comp_eq_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {u : TotalExt.{w} X Y} (h : comp x u = comp u y) (n : ℕ) :
    comp (x ^ n) u = comp u (y ^ n) := by
  induction n with
  | zero => simp [one_eq_mk₀_id]
  | succ n ih =>
    calc comp (x ^ (n + 1)) u
        = comp x (comp (x ^ n) u) := by simp only [pow_succ', mul_eq_comp, comp_assoc]
      _ = comp x (comp u (y ^ n)) := by rw [ih]
      _ = comp (comp x u) (y ^ n) := by simp only [comp_assoc]
      _ = comp (comp u y) (y ^ n) := by rw [h]
      _ = comp u (y ^ (n + 1)) := by simp only [pow_succ', mul_eq_comp, comp_assoc]

/-- **Weighted commutation for Yoneda powers.** If `comp s y = comp (comp x s) m` and
`Commute y m`, then `comp s (y ^ n) = comp (comp (x ^ n) s) (m ^ n)`. -/
theorem comp_pow_eq_pow_comp_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {s : TotalExt.{w} X Y} {m : TotalExt.{w} Y Y}
    (hs : comp s y = comp (comp x s) m) (hm : Commute y m) (n : ℕ) :
    comp s (y ^ n) = comp (comp (x ^ n) s) (m ^ n) := by
  induction n with
  | zero => simp [one_eq_mk₀_id]
  | succ n ih =>
    have hmy : comp m (y ^ n) = comp (y ^ n) m := by
      simpa only [mul_eq_comp] using (hm.pow_left n).eq.symm
    calc comp s (y ^ (n + 1))
        = comp (comp s y) (y ^ n) := by simp only [pow_succ', mul_eq_comp, comp_assoc]
      _ = comp (comp (comp x s) m) (y ^ n) := by rw [hs]
      _ = comp x (comp s (comp m (y ^ n))) := by simp only [comp_assoc]
      _ = comp x (comp s (comp (y ^ n) m)) := by rw [hmy]
      _ = comp x (comp (comp s (y ^ n)) m) := by simp only [comp_assoc]
      _ = comp x (comp (comp (comp (x ^ n) s) (m ^ n)) m) := by rw [ih]
      _ = comp (comp (x ^ (n + 1)) s) (m ^ (n + 1)) := by
          rw [pow_succ' x n, pow_succ m n]
          simp only [mul_eq_comp, comp_assoc]

/-- **Weight-`n` scaling for projected Yoneda powers.** If `comp s y = comp (comp x s) m`,
`Commute y m`, `comp s π = π'`, and `comp m π = comp π m'`, then
`comp s (comp (y ^ n) π) = comp (comp (x ^ n) π') (m' ^ n)`. -/
theorem comp_pow_comp_eq_pow_comp_comp_pow {X Y Z : C} {x : TotalExt.{w} X X}
    {y m : TotalExt.{w} Y Y} {s : TotalExt.{w} X Y} {π : TotalExt.{w} Y Z}
    {π' : TotalExt.{w} X Z} {m' : TotalExt.{w} Z Z}
    (hs : comp s y = comp (comp x s) m) (hm : Commute y m)
    (hsπ : comp s π = π') (hmπ : comp m π = comp π m') (n : ℕ) :
    comp s (comp (y ^ n) π) = comp (comp (x ^ n) π') (m' ^ n) := by
  calc comp s (comp (y ^ n) π)
      = comp (comp s (y ^ n)) π := by simp only [comp_assoc]
    _ = comp (comp (comp (x ^ n) s) (m ^ n)) π := by rw [comp_pow_eq_pow_comp_comp_pow hs hm n]
    _ = comp (x ^ n) (comp s (comp (m ^ n) π)) := by simp only [comp_assoc]
    _ = comp (x ^ n) (comp s (comp π (m' ^ n))) := by rw [pow_comp_eq_comp_pow hmπ n]
    _ = comp (x ^ n) (comp (comp s π) (m' ^ n)) := by simp only [comp_assoc]
    _ = comp (x ^ n) (comp π' (m' ^ n)) := by rw [hsπ]
    _ = comp (comp (x ^ n) π') (m' ^ n) := by simp only [comp_assoc]

/-- If `mk₀ σ` anticommutes with `κ : TotalExt Λ Λ` and `σ ≫ ε = ε`, then precomposing
`comp (κ ^ h) (mk₀ ε)` with `mk₀ σ` multiplies it by `(-1 : ℤ) ^ h`. -/
theorem comp_mk₀_comp_pow_comp_mk₀_of_anticomm {Λ S : C} {κ : TotalExt.{w} Λ Λ}
    {σ : Λ ⟶ Λ} {ε : Λ ⟶ S}
    (hσκ : comp (mk₀ σ) κ = -comp κ (mk₀ σ)) (hσε : σ ≫ ε = ε) (h : ℕ) :
    comp (mk₀ σ) (comp (κ ^ h) (mk₀ ε)) = (-1 : ℤ) ^ h • comp (κ ^ h) (mk₀ ε) := by
  have h1 : comp (mk₀ σ) κ = comp (comp κ (mk₀ σ)) (-1 : TotalExt.{w} Λ Λ) := by
    rw [hσκ, map_neg, one_eq_mk₀_id, comp_mk₀_id]
  have h2 : comp (-1 : TotalExt.{w} Λ Λ) (mk₀ ε) = comp (mk₀ ε) (-1 : TotalExt.{w} S S) := by
    rw [map_neg, AddMonoidHom.neg_apply, map_neg, one_eq_mk₀_id, one_eq_mk₀_id, mk₀_id_comp,
      comp_mk₀_id]
  have h3 := comp_pow_comp_eq_pow_comp_comp_pow h1 (Commute.neg_right (Commute.one_right κ))
    (by rw [mk₀_comp_mk₀, hσε]) h2 h
  rw [h3]
  have hpow : (-1 : TotalExt.{w} S S) ^ h = (-1 : ℤ) ^ h • (1 : TotalExt.{w} S S) := by
    rw [zsmul_eq_mul, mul_one, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hpow, map_zsmul, one_eq_mk₀_id, comp_mk₀_id]

/-- **Exact-functor intertwining of projected Yoneda powers.** For an exact functor `G : C ⥤ D`,
if `comp x' α = comp α (map G x)` and `comp α (comp (map G π) β) = π'`, then
`comp α (comp (map G (comp (x ^ n) π)) β) = comp (x' ^ n) π'`. -/
theorem comp_map_comp_pow_eq {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {X Y : C} {X' Y' : D} {x : TotalExt.{w} X X} {x' : TotalExt.{w'} X' X'}
    {π : TotalExt.{w} X Y} {π' : TotalExt.{w'} X' Y'} {α : TotalExt.{w'} X' (G.obj X)}
    {β : TotalExt.{w'} (G.obj Y) Y'} (hα : comp x' α = comp α (map G x))
    (hπ : comp α (comp (map G π) β) = π') (n : ℕ) :
    comp α (comp (map G (comp (x ^ n) π)) β) = comp (x' ^ n) π' := by
  calc comp α (comp (map G (comp (x ^ n) π)) β)
      = comp α (comp (comp (map G (x ^ n)) (map G π)) β) := by rw [map_comp]
    _ = comp (comp α (map G x ^ n)) (comp (map G π) β) := by
        rw [map_pow]
        simp only [comp_assoc]
    _ = comp (comp (x' ^ n) α) (comp (map G π) β) := by rw [← pow_comp_eq_comp_pow hα n]
    _ = comp (x' ^ n) (comp α (comp (map G π) β)) := by simp only [comp_assoc]
    _ = comp (x' ^ n) π' := by rw [hπ]

/-- Composing `(of _ d e) ^ n` with a homogeneous degree-`k` class yields the homogeneous class
`of _ (n • d + k) ((GradedMonoid.GMonoid.gnpow n e).comp π rfl)`. -/
theorem comp_of_pow_of {X Y : C} {d k : ℕ} (e : Ext.{w} X X d) (π : Ext.{w} X Y k) (n : ℕ) :
    comp ((of _ d e : TotalExt.{w} X X) ^ n) (of _ k π) =
      of _ (n • d + k) ((GradedMonoid.GMonoid.gnpow n e).comp π rfl) := by
  rw [DirectSum.ofPow, comp_of_of]

end TotalExt

end CategoryTheory.Abelian
