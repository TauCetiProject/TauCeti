/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total

/-!
# Yoneda ring structure and powers in total Ext groups

For an object `X` of an abelian category `C` with `[HasExt.{w} C]`, `TotalExt.{w} X X` carries
the associative, unital, biadditive Yoneda product `TotalExt.comp`. This file equips
`TotalExt.{w} X X` with its `Ring` structure (so that Yoneda powers are `x ^ n` with all of
Mathlib's `Monoid`/`Ring`/`Commute`/`SemiconjBy` API), bundles `TotalExt.mk₀` on `(End X)ᵐᵒᵖ`
and `TotalExt.map G` on `TotalExt.{w} X X` as ring homomorphisms, and proves intertwining,
weighted-commutation, exact-functor compatibility, and explicit degree-homogeneity formulas for
Yoneda powers.

## Main definitions and results

* `CategoryTheory.Abelian.TotalExt.instRing`: the Yoneda `Ring` structure on `TotalExt.{w} X X`,
  with multiplication `TotalExt.comp` and unit `TotalExt.mk₀ (𝟙 X)`.
* `CategoryTheory.Abelian.TotalExt.mk₀RingHom`: `TotalExt.mk₀` as a ring homomorphism
  `(End X)ᵐᵒᵖ →+* TotalExt.{w} X X`, yielding `pow_mk₀`.
* `CategoryTheory.Abelian.TotalExt.mapRingHom`: an exact functor `G : C ⥤ D` induces a ring
  homomorphism `TotalExt.{w} X X →+* TotalExt.{w'} (G.obj X) (G.obj X)`.
* `pow_comp_eq_comp_pow`: intertwining of Yoneda powers across possibly distinct objects `X, Y`.
* `comp_pow_eq_comp_pow_comp_pow`, `comp_pow_comp_eq_comp_pow_comp_pow`: weight-`n` commutation
  when `comp s y = comp (comp x s) m` and `Commute y m`, and its postcomposed form.
* `comp_map_comp_pow_eq`: intertwining of projected Yoneda powers under an exact functor
  `G : C ⥤ D`.
* `CategoryTheory.Abelian.TotalExt.extPow`, `pow_of`, `comp_pow_of`: explicit iterated
  homogeneous Yoneda power `extPow e n : Ext.{w} X X (d * n)` and its identification with
  `(DirectSum.of _ d e) ^ n` and `comp ((DirectSum.of _ d e) ^ n) (DirectSum.of _ k π)`.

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

namespace CategoryTheory.Abelian.TotalExt

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The Yoneda ring structure on `TotalExt.{w} X X`, with multiplication `TotalExt.comp`
and multiplicative identity `mk₀ (𝟙 X)`. -/
noncomputable instance instRing {X : C} : Ring (TotalExt.{w} X X) where
  mul x y := comp x y
  one := mk₀ (𝟙 X)
  left_distrib x y z := map_add (comp x) y z
  right_distrib x y z := DFunLike.congr_fun (map_add comp x y) z
  zero_mul x := DFunLike.congr_fun (map_zero comp) x
  mul_zero x := map_zero (comp x)
  mul_assoc := comp_assoc
  one_mul := mk₀_id_comp
  mul_one := comp_mk₀_id

/-- Multiplication in `TotalExt.{w} X X` is Yoneda composition `TotalExt.comp`. -/
theorem mul_eq_comp {X : C} (x y : TotalExt.{w} X X) : x * y = comp x y := by rfl

/-- The multiplicative identity in `TotalExt.{w} X X` is `mk₀ (𝟙 X)`. -/
theorem one_eq_mk₀_id {X : C} : (1 : TotalExt.{w} X X) = mk₀ (𝟙 X) := by rfl

/-- The degree-zero inclusion `(End X)ᵐᵒᵖ →+* TotalExt.{w} X X` sending `op f` to `mk₀ f.asHom`.
The opposite ring appears because `TotalExt.comp` composes in diagram order whereas multiplication
in `End X` composes in functional order. -/
noncomputable def mk₀RingHom (X : C) : (End X)ᵐᵒᵖ →+* TotalExt.{w} X X where
  toFun f := mk₀ f.unop.asHom
  map_one' := by simp [one_eq_mk₀_id]
  map_mul' f g := by simp [mul_eq_comp, End.mul_asHom]
  map_zero' := by simp [mk₀]
  map_add' f g := by simp [mk₀, Ext.mk₀_add]

@[simp]
theorem mk₀RingHom_apply {X : C} (f : (End X)ᵐᵒᵖ) : mk₀RingHom X f = mk₀ f.unop.asHom := by rfl

/-- The `n`-th Yoneda power of `mk₀ f.asHom` for `f : End X` is `mk₀ (f ^ n).asHom`. -/
theorem pow_mk₀ {X : C} (f : End X) (n : ℕ) :
    (mk₀ f.asHom : TotalExt.{w} X X) ^ n = mk₀ (f ^ n).asHom := by
  simpa [mk₀RingHom_apply, ← MulOpposite.op_pow] using (map_pow (mk₀RingHom X) (.op f) n).symm

/-- An exact functor `G : C ⥤ D` induces a ring homomorphism on Yoneda endomorphism rings
`TotalExt.{w} X X →+* TotalExt.{w'} (G.obj X) (G.obj X)`. -/
noncomputable def mapRingHom {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : C) :
    TotalExt.{w} X X →+* TotalExt.{w'} (G.obj X) (G.obj X) where
  toFun := map G
  map_one' := by rw [one_eq_mk₀_id, one_eq_mk₀_id, map_mk₀, G.map_id]
  map_mul' := map_comp G
  map_zero' := map_zero (map G)
  map_add' := map_add (map G)

@[simp]
theorem mapRingHom_apply {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X : C}
    (x : TotalExt.{w} X X) : mapRingHom G X x = map G x := by rfl

/-- **Intertwining of Yoneda powers.** If `comp x u = comp u y` across possibly distinct objects
`X, Y`, then `comp (x ^ n) u = comp u (y ^ n)` for every `n`. For `X = Y`, this reduces to
`SemiconjBy.pow_right`. -/
theorem pow_comp_eq_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {u : TotalExt.{w} X Y} (h : comp x u = comp u y) (n : ℕ) :
    comp (x ^ n) u = comp u (y ^ n) := by
  induction n with
  | zero => simp [one_eq_mk₀_id]
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_eq_comp, mul_eq_comp, comp_assoc, ih, ← comp_assoc, h, comp_assoc]

/-- **Weighted commutation for Yoneda powers.** If `comp s y = comp (comp x s) m` and
`Commute y m`, then `comp s (y ^ n) = comp (comp (x ^ n) s) (m ^ n)`. -/
theorem comp_pow_eq_comp_pow_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {s : TotalExt.{w} X Y} {m : TotalExt.{w} Y Y}
    (hs : comp s y = comp (comp x s) m) (hm : Commute y m) (n : ℕ) :
    comp s (y ^ n) = comp (comp (x ^ n) s) (m ^ n) := by
  induction n with
  | zero => simp [one_eq_mk₀_id]
  | succ n ih =>
    calc comp s (y ^ (n + 1))
        = comp (comp (comp x s) m) (y ^ n) := by rw [pow_succ', mul_eq_comp, ← comp_assoc, hs]
      _ = comp (comp x s) (comp (y ^ n) m) := by
          rw [comp_assoc, ← mul_eq_comp, ← (hm.pow_left n).eq, mul_eq_comp]
      _ = comp x (comp (comp (comp (x ^ n) s) (m ^ n)) m) := by
          rw [comp_assoc, ← comp_assoc s (y ^ n) m, ih]
      _ = comp (comp (x ^ (n + 1)) s) (m ^ (n + 1)) := by
          rw [← comp_assoc, ← comp_assoc, ← comp_assoc, ← mul_eq_comp, ← pow_succ',
            comp_assoc _ (m ^ n) m, ← mul_eq_comp, ← pow_succ]

/-- **Weight-`n` scaling for projected Yoneda powers.** If `comp s y = comp (comp x s) m`,
`Commute y m`, `comp s π = π'`, and `comp m π = comp π m'`, then
`comp s (comp (y ^ n) π) = comp (comp (x ^ n) π') (m' ^ n)`. -/
theorem comp_pow_comp_eq_comp_pow_comp_pow {X Y Z : C} {x : TotalExt.{w} X X}
    {y m : TotalExt.{w} Y Y} {s : TotalExt.{w} X Y} {π : TotalExt.{w} Y Z}
    {π' : TotalExt.{w} X Z} {m' : TotalExt.{w} Z Z}
    (hs : comp s y = comp (comp x s) m) (hm : Commute y m)
    (hsπ : comp s π = π') (hmπ : comp m π = comp π m') (n : ℕ) :
    comp s (comp (y ^ n) π) = comp (comp (x ^ n) π') (m' ^ n) := by
  rw [← comp_assoc, comp_pow_eq_comp_pow_comp_pow hs hm n, comp_assoc,
    pow_comp_eq_comp_pow hmπ n, ← comp_assoc, comp_assoc (x ^ n) s π, hsπ]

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
  have hpow : map G (x ^ n) = map G x ^ n := map_pow (mapRingHom G X) x n
  rw [map_comp, hpow, ← comp_assoc, ← comp_assoc, ← pow_comp_eq_comp_pow hα n,
    comp_assoc, comp_assoc, hπ]

/-- The explicit `n`-th Yoneda power of a homogeneous class `e : Ext.{w} X X d`, living in
degree `d * n`. -/
noncomputable def extPow {X : C} {d : ℕ} (e : Ext.{w} X X d) : (n : ℕ) → Ext.{w} X X (d * n)
  | 0 => Ext.mk₀ (𝟙 X)
  | n + 1 => (extPow e n).comp e rfl

@[simp]
theorem extPow_zero {X : C} {d : ℕ} (e : Ext.{w} X X d) : extPow e 0 = Ext.mk₀ (𝟙 X) := by rfl

@[simp]
theorem extPow_succ {X : C} {d : ℕ} (e : Ext.{w} X X d) (n : ℕ) :
    extPow e (n + 1) = (extPow e n).comp e rfl := by rfl

/-- The `n`-th Yoneda power of a homogeneous degree-`d` class is homogeneous of degree `d * n`,
equal to `DirectSum.of _ (d * n) (extPow e n)`. -/
@[simp]
theorem pow_of {X : C} {d : ℕ} (e : Ext.{w} X X d) (n : ℕ) :
    (of _ d e : TotalExt.{w} X X) ^ n = of _ (d * n) (extPow e n) := by
  induction n with
  | zero => rw [pow_zero, one_eq_mk₀_id]; rfl
  | succ n ih => rw [pow_succ, ih, mul_eq_comp, comp_of_of _ _ rfl]; rfl

/-- Composing `(of _ d e) ^ n` with a homogeneous degree-`k` class yields the homogeneous class
`of _ (d * n + k) ((extPow e n).comp π rfl)`. -/
theorem comp_pow_of {X Y : C} {d k : ℕ} (e : Ext.{w} X X d) (π : Ext.{w} X Y k) (n : ℕ) :
    comp ((of _ d e : TotalExt.{w} X X) ^ n) (of _ k π) =
      of _ (d * n + k) ((extPow e n).comp π rfl) := by
  rw [pow_of, comp_of_of]

end CategoryTheory.Abelian.TotalExt
