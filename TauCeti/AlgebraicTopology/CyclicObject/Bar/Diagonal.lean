/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Cover.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Monoid
import Mathlib.Data.List.OfFn

/-!
# The diagonal into the subdivided cyclic bar construction

For a discrete monoid `M`, repeating a word `r` times gives a map of `Λ_r`-sets from
the pullback of `B^cy(M)` along the projection to its `r`-fold edgewise subdivision.
This is the unstable diagonal before realization in the construction of the Frobenius
lift for spherical monoid rings.

The key observation is that a word and its repetition have the same periodic extension
to the integers. This gives naturality for every morphism of `Λ_r`, including the faces
that multiply entries across a block boundary. The ordered product of the new word is
the `r`-th power of the original product, even for a noncommutative monoid.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018),
  203–409, §III.2, Lemma IV.3.1 and Appendix B.
-/

public section

open CategoryTheory CategoryTheory.Functor Opposite

universe u

namespace TauCeti

namespace ParacyclicCategory

variable {M : Type*} (r : ℕ) [NeZero r] (a : ParacyclicCategory)

/-- The word on a subdivided object obtained by repeating an input word `r` times. -/
def repeatTuple (x : Fin (a.len + 1) → M) :
    Fin (((subdivision r).obj a).len + 1) → M :=
  fun j ↦ periodicExtension x (j : ℕ)

lemma repeatTuple_apply (x : Fin (a.len + 1) → M)
    (j : Fin (((subdivision r).obj a).len + 1)) :
    repeatTuple r a x j = periodicExtension x (j : ℕ) := (rfl)

/-- Repetition preserves the bi-infinite sequence defined by a word. -/
@[simp]
lemma periodicExtension_repeatTuple (x : Fin (a.len + 1) → M) :
    periodicExtension (repeatTuple r a x) = periodicExtension x := by
  have h : Function.Periodic (periodicExtension x) ((((subdivision r).obj a).len + 1 : ℕ) : ℤ) := by
    rw [subdivision_obj_len_succ, Nat.cast_mul]
    exact (periodic_periodicExtension x).nat_mul r
  exact h.periodicExtension_eq

/-- A word with the shorter period is the repetition of its first block. -/
lemma repeatTuple_periodicExtension (y : Fin (((subdivision r).obj a).len + 1) → M)
    (h : Function.Periodic (periodicExtension y) ((a.len + 1 : ℕ) : ℤ)) :
    repeatTuple r a (fun i ↦ periodicExtension y (i : ℕ)) = y := by
  funext j
  rw [repeatTuple_apply, h.periodicExtension_eq, periodicExtension_natCast]

/-- The original word is determined by its repetition. -/
lemma repeatTuple_injective : Function.Injective (repeatTuple (M := M) r a) := by
  intro x y e
  have h := congrArg periodicExtension e
  rw [periodicExtension_repeatTuple, periodicExtension_repeatTuple] at h
  funext j
  simpa using congrFun h (j : ℕ)

/-- Evaluating a repeated word on the `r` consecutive blocks gives Mathlib's `Fin.repeat`. -/
lemma repeatTuple_cast (x : Fin (a.len + 1) → M) (j : Fin (r * (a.len + 1))) :
    repeatTuple r a x (Fin.cast (subdivision_obj_len_succ r a).symm j) = Fin.repeat r x j := by
  rw [repeatTuple_apply, periodicExtension_apply, Fin.repeat_apply]
  apply congrArg x
  ext
  simp only [Int.divModEquiv_apply, Int.natMod, Fin.modNat, Fin.val_ofNat, Fin.val_cast,
    ← Int.natCast_emod, Int.toNat_natCast, Nat.mod_mod]

/-- In block coordinates, every block of a repeated word is the original word. -/
@[simp]
lemma repeatTuple_block (x : Fin (a.len + 1) → M) (b : Fin r) (i : Fin (a.len + 1)) :
    repeatTuple r a x (Fin.cast (subdivision_obj_len_succ r a).symm (finProdFinEquiv (b, i))) =
      x i := by
  rw [repeatTuple_cast, Fin.repeat_apply]
  exact congrArg (fun p ↦ x p.2) (finProdFinEquiv.symm_apply_apply (b, i))

/-- Repetition raises the ordered product of the entries to the `r`-th power. -/
lemma prod_repeatTuple [Monoid M] (x : Fin (a.len + 1) → M) :
    (List.ofFn (repeatTuple r a x)).prod = (List.ofFn x).prod ^ r := by
  rw [List.ofFn_congr (subdivision_obj_len_succ r a)]
  simp only [repeatTuple_cast, List.ofFn_fin_repeat, List.prod_flatten, List.map_replicate,
    List.prod_replicate]

variable {a} [Monoid M]

/-- Repetition intertwines a bar map with the bar map of its subdivision. -/
lemma repeatTuple_barMap {b : ParacyclicCategory} (f : a ⟶ b) (x : Fin (b.len + 1) → M) :
    repeatTuple r a (barMap f x) = barMap ((subdivision r).map f) (repeatTuple r b x) := by
  funext j
  rw [repeatTuple_apply, periodicExtension_barMap, barMap_apply, periodicExtension_repeatTuple,
    subdivision_map_apply, subdivision_map_apply]

end ParacyclicCategory

namespace cyclicBar

open ParacyclicCategory

variable (r : ℕ) [NeZero r] (M : Type u) [Monoid M]

/-- The unstable diagonal of the cyclic bar construction as a morphism of `Λ_r`-sets. -/
@[expose]
def diagonal :
    (CyclicCover.projection r).op ⋙ cyclicBar M ⟶ (CyclicCover.subdivision r).op ⋙ cyclicBar M where
  app a := TypeCat.ofHom (repeatTuple r a.unop.as)
  naturality a b f := by
    obtain ⟨f, rfl⟩ : ∃ g, f = Quiver.Hom.op g := ⟨f.unop, rfl⟩
    induction f using CategoryTheory.Quotient.induction with
    | h f => exact ConcreteCategory.hom_ext _ _ fun x ↦ repeatTuple_barMap r f x

variable {M} {N : Type u} [Monoid N]

/-- In each degree the diagonal repeats the tuple of entries. -/
@[simp↓]
lemma diagonal_app_apply (a : (CyclicCover r)ᵒᵖ) (x : Fin (a.unop.as.len + 1) → M) :
    (diagonal r M).app a x = repeatTuple r a.unop.as x :=
  rfl

/-- The diagonal commutes with the cyclic bar map induced by any monoid homomorphism. -/
@[reassoc]
lemma diagonal_naturality (φ : M →* N) :
    whiskerLeft (CyclicCover.projection r).op (cyclicBarMap φ) ≫ diagonal r N =
      diagonal r M ≫ whiskerLeft (CyclicCover.subdivision r).op (cyclicBarMap φ) := by
  refine NatTrans.ext (funext fun a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine (congrArg (repeatTuple r a.unop.as)
    (cyclicBarMap_app_apply φ ((CyclicCover.projection r).op.obj a) x)).trans <| Eq.trans ?_
      (cyclicBarMap_app_apply φ ((CyclicCover.subdivision r).op.obj a)
        (repeatTuple r a.unop.as x)).symm
  exact funext fun j ↦ (congrFun (comp_periodicExtension φ x) (j : ℕ)).symm

end cyclicBar

end TauCeti
