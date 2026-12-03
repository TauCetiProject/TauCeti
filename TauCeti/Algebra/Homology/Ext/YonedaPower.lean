/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.Total

/-!
# Yoneda powers in total Ext groups

For an object `X` of an abelian category `C` with `[HasExt.{w} C]`, `TotalExt.{w} X X` carries
the associative, unital Yoneda product `TotalExt.comp`. This file defines the `n`-th Yoneda power
`TotalExt.pow x n` of `x : TotalExt.{w} X X` and proves its algebraic, intertwining,
weighted-commutation, functoriality, and homogeneity properties.

## Main definitions and results

* `CategoryTheory.Abelian.TotalExt.pow`: the `n`-th Yoneda power `x.pow n` in `TotalExt.{w} X X`.
* `pow_zero`, `pow_succ'`, `pow_one`, `pow_succ`, `pow_add`, `pow_mul`, `pow_mk₀`: power laws
  and compatibility with degree-zero classes of endomorphisms.
* `pow_comp_eq_comp_pow`: intertwining of Yoneda powers along any `u` with `comp x u = comp u y`.
* `comp_pow_eq_comp_pow_comp_pow`, `comp_pow_comp_eq_comp_pow_comp_pow`: weight-`n` commutation
  when `comp s y = comp (comp x s) m` and `comp y m = comp m y`, and its postcomposed form.
* `map_pow`, `comp_map_comp_pow_eq`: preservation of Yoneda powers under exact functors and
  intertwining of projected Yoneda powers under exact endofunctors.
* `exists_pow_of_eq_of`, `exists_comp_pow_of_eq_of`: homogeneity of `pow (DirectSum.of _ d e) n`
  in degree `n * d` and of its composite with a degree-`k` class in degree `n * d + k`.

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

/-- The `n`-th Yoneda power of `x : TotalExt.{w} X X`: `x.pow 0 = mk₀ (𝟙 X)` and
`x.pow (n + 1) = comp x (x.pow n)`. -/
noncomputable def pow {X : C} (x : TotalExt.{w} X X) : ℕ → TotalExt.{w} X X
  | 0 => mk₀ (𝟙 X)
  | n + 1 => comp x (pow x n)

/-- The zeroth Yoneda power is the identity class `mk₀ (𝟙 X)`. -/
@[simp] theorem pow_zero {X : C} (x : TotalExt.{w} X X) : x.pow 0 = mk₀ (𝟙 X) := by simp [pow]

/-- Unfolding `x.pow (n + 1)` on the left. -/
theorem pow_succ' {X : C} (x : TotalExt.{w} X X) (n : ℕ) : x.pow (n + 1) = comp x (x.pow n) := by
  simp [pow]

/-- The first Yoneda power is `x` itself. -/
@[simp] theorem pow_one {X : C} (x : TotalExt.{w} X X) : x.pow 1 = x := by
  rw [pow_succ', pow_zero, comp_mk₀_id]

/-- Unfolding `x.pow (n + 1)` on the right. -/
theorem pow_succ {X : C} (x : TotalExt.{w} X X) (n : ℕ) : x.pow (n + 1) = comp (x.pow n) x := by
  induction n with
  | zero => rw [pow_one, pow_zero, mk₀_id_comp]
  | succ n ih =>
    calc x.pow (n + 2)
        = comp x (x.pow (n + 1)) := pow_succ' x (n + 1)
      _ = comp x (comp (x.pow n) x) := by rw [ih]
      _ = comp (comp x (x.pow n)) x := (comp_assoc x (x.pow n) x).symm
      _ = comp (x.pow (n + 1)) x := by rw [← pow_succ']

/-- Additivity of exponents for Yoneda powers. -/
theorem pow_add {X : C} (x : TotalExt.{w} X X) (m n : ℕ) :
    x.pow (m + n) = comp (x.pow m) (x.pow n) := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, mk₀_id_comp]
  | succ m ih => rw [Nat.succ_add, pow_succ', ih, ← comp_assoc, ← pow_succ']

/-- Multiplicativity of exponents for Yoneda powers. -/
theorem pow_mul {X : C} (x : TotalExt.{w} X X) (m n : ℕ) : x.pow (m * n) = (x.pow m).pow n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero, pow_zero]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow_succ]

/-- The `n`-th Yoneda power of `mk₀ f.asHom` for `f : End X` is `mk₀ (f ^ n).asHom`. -/
@[simp] theorem pow_mk₀ {X : C} (f : End X) (n : ℕ) :
    pow (mk₀ f.asHom) n = mk₀ (f ^ n).asHom := by
  induction n with
  | zero => rw [pow_zero, _root_.pow_zero, End.one_asHom]
  | succ n ih => rw [pow_succ', ih, mk₀_comp_mk₀, _root_.pow_succ, End.mul_asHom]

/-- **Intertwining of Yoneda powers.** If `comp x u = comp u y`, then
`comp (x.pow n) u = comp u (y.pow n)` for every `n`. -/
theorem pow_comp_eq_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {u : TotalExt.{w} X Y} (h : comp x u = comp u y) (n : ℕ) :
    comp (x.pow n) u = comp u (y.pow n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mk₀_id_comp, comp_mk₀_id]
  | succ n ih => rw [pow_succ', pow_succ', comp_assoc, ih, ← comp_assoc, h, comp_assoc]

/-- **Weighted commutation for Yoneda powers.** If `comp s y = comp (comp x s) m` and
`comp y m = comp m y`, then `comp s (y.pow n) = comp (comp (x.pow n) s) (m.pow n)`. -/
theorem comp_pow_eq_comp_pow_comp_pow {X Y : C} {x : TotalExt.{w} X X} {y : TotalExt.{w} Y Y}
    {s : TotalExt.{w} X Y} {m : TotalExt.{w} Y Y}
    (hs : comp s y = comp (comp x s) m) (hm : comp y m = comp m y) (n : ℕ) :
    comp s (y.pow n) = comp (comp (x.pow n) s) (m.pow n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, comp_mk₀_id, mk₀_id_comp, comp_mk₀_id]
  | succ n ih =>
    calc comp s (y.pow (n + 1))
        = comp (comp (comp x s) m) (y.pow n) := by rw [pow_succ', ← comp_assoc, hs]
      _ = comp (comp x s) (comp (y.pow n) m) := by rw [comp_assoc, ← pow_comp_eq_comp_pow hm n]
      _ = comp x (comp (comp (comp (x.pow n) s) (m.pow n)) m) := by
          rw [comp_assoc, ← comp_assoc s (y.pow n) m, ih]
      _ = comp (comp (x.pow (n + 1)) s) (m.pow (n + 1)) := by
          rw [← comp_assoc, ← comp_assoc, ← comp_assoc, ← pow_succ', comp_assoc _ (m.pow n) m,
            ← pow_succ]

/-- **Weight-`n` scaling for projected Yoneda powers.** If `comp s y = comp (comp x s) m`,
`comp y m = comp m y`, `comp s π = π'`, and `comp m π = comp π m'`, then
`comp s (comp (y.pow n) π) = comp (comp (x.pow n) π') (m'.pow n)`. -/
theorem comp_pow_comp_eq_comp_pow_comp_pow {X Y Z : C} {x : TotalExt.{w} X X}
    {y m : TotalExt.{w} Y Y} {s : TotalExt.{w} X Y} {π : TotalExt.{w} Y Z}
    {π' : TotalExt.{w} X Z} {m' : TotalExt.{w} Z Z}
    (hs : comp s y = comp (comp x s) m) (hm : comp y m = comp m y)
    (hsπ : comp s π = π') (hmπ : comp m π = comp π m') (n : ℕ) :
    comp s (comp (y.pow n) π) = comp (comp (x.pow n) π') (m'.pow n) := by
  rw [← comp_assoc, comp_pow_eq_comp_pow_comp_pow hs hm n, comp_assoc,
    pow_comp_eq_comp_pow hmπ n, ← comp_assoc, comp_assoc (x.pow n) s π, hsπ]

/-- An exact functor preserves Yoneda powers in `TotalExt`. -/
theorem map_pow {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] (G : C ⥤ D)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X : C}
    (x : TotalExt.{w} X X) (n : ℕ) : map G (x.pow n) = (map G x).pow n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, map_mk₀, G.map_id]
  | succ n ih => rw [pow_succ', pow_succ', map_comp, ih]

/-- **Exact-endofunctor intertwining of projected Yoneda powers.** If `comp x' α = comp α (map G x)`
and `comp α (comp (map G π) β) = π'`, then
`comp α (comp (map G (comp (x.pow n) π)) β) = comp (x'.pow n) π'`. -/
theorem comp_map_comp_pow_eq (G : C ⥤ C) [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] {X X' Y Y' : C} {x : TotalExt.{w} X X} {x' : TotalExt.{w} X' X'}
    {π : TotalExt.{w} X Y} {π' : TotalExt.{w} X' Y'} {α : TotalExt.{w} X' (G.obj X)}
    {β : TotalExt.{w} (G.obj Y) Y'} (hα : comp x' α = comp α (map G x))
    (hπ : comp α (comp (map G π) β) = π') (n : ℕ) :
    comp α (comp (map G (comp (x.pow n) π)) β) = comp (x'.pow n) π' := by
  rw [map_comp, map_pow, ← comp_assoc, ← comp_assoc, ← pow_comp_eq_comp_pow hα n,
    comp_assoc, comp_assoc, hπ]

/-- The `n`-th Yoneda power of a degree-`d` class is homogeneous of degree `n * d`. -/
theorem exists_pow_of_eq_of {X : C} {d : ℕ} (e : Ext.{w} X X d) (n : ℕ) :
    ∃ y : Ext.{w} X X (n * d), pow (of _ d e) n = of _ (n * d) y := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact ⟨Ext.mk₀ (𝟙 X), pow_zero _⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨e.comp y (by rw [Nat.succ_mul, Nat.add_comm]), by rw [pow_succ', hy, comp_of_of]⟩

/-- Composing `pow (of _ d e) n` with a degree-`k` class yields a class of degree `n * d + k`. -/
theorem exists_comp_pow_of_eq_of {X Y : C} {d k : ℕ} (e : Ext.{w} X X d) (π : Ext.{w} X Y k)
    (n : ℕ) :
    ∃ y : Ext.{w} X Y (n * d + k), comp (pow (of _ d e) n) (of _ k π) = of _ (n * d + k) y := by
  obtain ⟨y, hy⟩ := exists_pow_of_eq_of e n
  exact ⟨y.comp π rfl, by rw [hy, comp_of_of]⟩

end CategoryTheory.Abelian.TotalExt
