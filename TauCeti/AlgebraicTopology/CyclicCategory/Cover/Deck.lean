/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicCategory.Cover.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The deck action on the cyclic cover

The translation by one positive period defines an automorphism of the identity functor
of `Λ_r`. It has order exactly `r` on every object. The induced `ℤ/r`-action on each hom-set
is free, and its orbits are the fibers of the projection to Connes' cyclic category.
This describes the action used in edgewise subdivision. With the convention `τ x = x - 1`,
the positive generator at the object `[n]` is `τ ^ (-(n+1))`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Appendix B, the categories
  `Λ_p` and edgewise subdivision (Proposition B.19).
-/

public section

open CategoryTheory

namespace TauCeti.CyclicCover

open ParacyclicCategory

variable (r : ℕ)

/-- Translation by `k` periods on the objects of `Λ_r`. -/
def deckZMod (k : ZMod r) : 𝟭 (CyclicCover r) ⟶ 𝟭 (CyclicCover r) where
  app a := (toCover r).map (τZPow a.as.len (-(ZMod.cast k * ((a.as.len : ℤ) + 1))))
  naturality a b f := by
    induction f using CategoryTheory.Quotient.induction with
    | @h a b f =>
      refine congrArg (toCover r).map (hom_ext (f := f ≫ τZPow b.len _)
        (g := τZPow a.len _ ≫ f) fun x ↦ ?_)
      rw [comp_apply, comp_apply, τZPow_apply, τZPow_apply, sub_neg_eq_add, sub_neg_eq_add]
      exact (map_add_mul_len f x (ZMod.cast k)).symm

/-- Any integer lifting `k` gives the same translation on the cyclic cover. -/
lemma deckZMod_app_intCast (k : ℤ) (a : CyclicCover r) :
    (deckZMod r k).app a = (toCover r).map (τZPow a.as.len (-(k * ((a.as.len : ℤ) + 1)))) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ k r).mp
    (ZMod.intCast_zmod_cast (k : ZMod r))
  apply (toCover_map_eq_iff r _ _).2
  refine ⟨j, fun x ↦ ?_⟩
  rw [τZPow_apply, τZPow_apply, sub_neg_eq_add, sub_neg_eq_add]
  rw [mul_comm j, ← hj, sub_mul, add_assoc, add_sub_cancel]

/-- Zero translation fixes every object. -/
@[simp]
lemma deckZMod_zero : deckZMod r 0 = 𝟙 _ := by
  ext a
  rw [← Int.cast_zero, deckZMod_app_intCast, zero_mul, neg_zero, τZPow_zero]
  rfl

/-- Translations compose by addition modulo the cover degree. -/
lemma deckZMod_add (i j : ZMod r) :
    deckZMod r (i + j) = deckZMod r i ≫ deckZMod r j := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
  obtain ⟨l, rfl⟩ := ZMod.intCast_surjective j
  ext a
  rw [← Int.cast_add, NatTrans.comp_app, deckZMod_app_intCast, deckZMod_app_intCast,
    deckZMod_app_intCast, add_mul, neg_add, τZPow_add, Functor.map_comp]

instance (k : ZMod r) : IsIso (deckZMod r k) :=
  ⟨⟨deckZMod r (-k), by rw [← deckZMod_add, add_neg_cancel, deckZMod_zero],
    by rw [← deckZMod_add, neg_add_cancel, deckZMod_zero]⟩⟩

/-- The inverse of translation by `k` periods is translation by `-k` periods. -/
@[simp]
lemma inv_deckZMod (k : ZMod r) : inv (deckZMod r k) = deckZMod r (-k) :=
  IsIso.inv_eq_of_hom_inv_id (by rw [← deckZMod_add, add_neg_cancel, deckZMod_zero])

/-- Subdivision turns translation by `k` periods of `Λ_r` into the power of the cyclic operator
of the subdivided ordinal which moves every block `k` places. -/
lemma subdivision_map_deckZMod_app [NeZero r] (k : ℤ) (a : CyclicCover r) :
    (subdivision r).map ((deckZMod r k).app a) =
      toCyclic.map (τZPow (r * (a.as.len + 1) - 1) (-(k * ((a.as.len : ℤ) + 1)))) := by
  rw [deckZMod_app_intCast, subdivision_map_toCover_map]
  -- The subdivided object is `mk (r * (n + 1) - 1)` by definition.
  exact congrArg toCyclic.map (ParacyclicCategory.subdivision_map_τZPow r _ _)

/-- The positive deck transformation translates by one period. -/
def deck : 𝟭 (CyclicCover r) ⟶ 𝟭 (CyclicCover r) :=
  deckZMod r 1

/-- The residue class of one acts by the positive generator. -/
@[simp]
lemma deckZMod_one : deckZMod r 1 = deck r := (rfl)

/-- The generator is the translation by one period on every object. -/
lemma deck_app (a : CyclicCover r) :
    (deck r).app a = (toCover r).map (τZPow a.as.len (-((a.as.len : ℤ) + 1))) := by
  rw [← deckZMod_one, ← Int.cast_one, deckZMod_app_intCast, one_mul]

instance : IsIso (deck r) := by
  rw [← deckZMod_one]
  infer_instance

/-- Translation disappears upon passing to the usual cyclic category. -/
@[simp]
lemma projection_map_deckZMod_app (k : ZMod r) (a : CyclicCover r) :
    (projection r).map ((deckZMod r k).app a) = 𝟙 ((projection r).obj a) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective k
  rw [deckZMod_app_intCast]
  symm
  apply (toCyclic_map_eq_iff (𝟙 a.as) _).2
  exact ⟨j, fun x ↦ by rw [τZPow_apply, id_apply, sub_neg_eq_add]⟩

/-- The projection kills the generator. -/
@[simp]
lemma projection_map_deck_app (a : CyclicCover r) :
    (projection r).map ((deck r).app a) = 𝟙 ((projection r).obj a) := by
  rw [← deckZMod_one, projection_map_deckZMod_app]

/-- The deck action on each hom-set is free. -/
lemma comp_deckZMod_injective {a b : CyclicCover r} (f : a ⟶ b) :
    Function.Injective (fun k : ZMod r ↦ f ≫ (deckZMod r k).app b) := by
  induction f using CategoryTheory.Quotient.induction with
  | @h a b f =>
    intro i j
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective i
    obtain ⟨l, rfl⟩ := ZMod.intCast_surjective j
    intro h
    dsimp only at h
    rw [deckZMod_app_intCast, deckZMod_app_intCast, ← Functor.map_comp,
      ← Functor.map_comp, toCover_map_eq_iff] at h
    obtain ⟨m, hm⟩ := h
    have h0 := hm 0
    rw [comp_apply, comp_apply, τZPow_apply, τZPow_apply, sub_neg_eq_add, sub_neg_eq_add,
      add_assoc, add_right_inj] at h0
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub k l r).2
    refine ⟨m, mul_right_cancel₀ (show (b.len : ℤ) + 1 ≠ 0 by omega) ?_⟩
    rw [sub_mul, sub_eq_iff_eq_add', mul_comm _ m]
    exact h0

/-- The lifts of a morphism of `Λ` differ by a unique deck transformation. -/
lemma projection_map_eq_iff {a b : CyclicCover r} (f g : a ⟶ b) :
    (projection r).map f = (projection r).map g ↔
      ∃! k : ZMod r, f ≫ (deckZMod r k).app b = g := by
  constructor
  · intro h
    obtain ⟨f, rfl⟩ := (toCover r).map_surjective (X := a.as) (Y := b.as) f
    obtain ⟨g, rfl⟩ := (toCover r).map_surjective (X := a.as) (Y := b.as) g
    obtain ⟨k, hk⟩ := (toCyclic_map_eq_iff f g).1 h
    have hfg : (toCover r).map f ≫ (deckZMod r k).app b = (toCover r).map g := by
      rw [deckZMod_app_intCast, ← Functor.map_comp]
      apply congrArg (toCover r).map
      ext x
      rw [comp_apply, τZPow_apply, sub_neg_eq_add, hk]
    exact ⟨k, hfg, fun _ h' ↦ comp_deckZMod_injective r _ (h'.trans hfg.symm)⟩
  · rintro ⟨k, rfl, _⟩
    rw [Functor.map_comp, projection_map_deckZMod_app, Category.comp_id]

/-- Naturals act by powers of the positive generator. -/
lemma deckZMod_natCast (n : ℕ) : deckZMod r n = ((End.of (deck r)) ^ n).asHom := by
  induction n with
  | zero => rw [Nat.cast_zero, deckZMod_zero, pow_zero, End.one_asHom]
  | succ n ih =>
    rw [Nat.cast_succ, deckZMod_add, deckZMod_one, ih, pow_succ', End.mul_asHom]

/-- Translation by `r` periods is the identity on the cover. -/
@[simp]
lemma deck_pow : (End.of (deck r)) ^ r = 1 := by
  apply End.homEquiv.injective
  rw [End.homEquiv_apply, ← deckZMod_natCast, ZMod.natCast_self, deckZMod_zero]
  rfl

/-- Each component has order exactly `r`, including the infinite-order convention for `r = 0`. -/
lemma orderOf_deck_app (a : CyclicCover r) :
    orderOf (End.of ((deck r).app a)) = r := by
  have h (k : ℕ) :
      ((End.of ((deck r).app a)) ^ k).asHom = (deckZMod r k).app a := by
    rw [deckZMod_natCast]
    exact congrArg End.asHom (map_pow (((evaluation _ _).obj a).mapEnd _)
      (End.of (deck r)) k).symm
  have hi : Function.Injective (fun k : ZMod r ↦ (deckZMod r k).app a) := by
    simpa using comp_deckZMod_injective r (𝟙 a)
  have key (k : ℕ) : orderOf (End.of ((deck r).app a)) ∣ k ↔ r ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, ← End.homEquiv.injective.eq_iff,
      End.homEquiv_apply, End.homEquiv_apply, End.one_asHom, h, ← ZMod.natCast_eq_zero_iff,
      ← hi.eq_iff]
    rw [deckZMod_zero]
    rfl
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

/-- The positive generator has order exactly `r` as a natural automorphism. -/
lemma orderOf_deck : orderOf (End.of (deck r)) = r := by
  refine Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr (deck_pow r)) ?_
  conv_lhs => rw [← orderOf_deck_app r (mk r 0)]
  exact orderOf_map_dvd (((evaluation _ _).obj (mk r 0)).mapEnd _) (End.of (deck r))

/-- The component at any object returns to the identity after `r` translations. -/
@[simp]
lemma deck_app_pow (a : CyclicCover r) :
    (End.of ((deck r).app a)) ^ r = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_deck_app r a).dvd

/-- The deck action on the identity functor of `Λᵣᵒᵖ`.
Taking opposites reverses composition, as required by multiplication in `End`. -/
@[expose]
def indexAction (r : ℕ) :
    Action ((CyclicCover r)ᵒᵖ ⥤ (CyclicCover r)ᵒᵖ) (Multiplicative (ZMod r)) where
  V := (𝟭 (CyclicCover r)).op
  ρ :=
    { toFun k := End.of (NatTrans.op (deckZMod r k.toAdd))
      map_one' := by
        rw [toAdd_one, deckZMod_zero, NatTrans.op_id]
        rfl
      map_mul' i j := by
        rw [toAdd_mul, deckZMod_add, NatTrans.op_comp]
        rfl }

@[simp]
lemma indexAction_V : (indexAction r).V = (𝟭 (CyclicCover r)).op := rfl

@[simp↓]
lemma indexAction_ρ (k : Multiplicative (ZMod r)) :
    (indexAction r).ρ k = End.of (NatTrans.op (deckZMod r k.toAdd)) := rfl

end TauCeti.CyclicCover
