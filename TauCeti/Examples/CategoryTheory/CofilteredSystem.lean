/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.Order
public import TauCeti.CategoryTheory.Pro.Const.Limit
public import TauCeti.CategoryTheory.Pro.FiniteSystem

/-!
# Checks for towers of finite sets with finite limit

Checks of `TauCeti.CategoryTheory.CofilteredSystem`, `TauCeti.CategoryTheory.Pro.FiniteSystem` and
`TauCeti.CategoryTheory.Pro.Const.Limit` on towers `S₀ ← S₁ ← ⋯` indexed by `ℕᵒᵖ`:

* the constant tower on `Bool` has all of `Bool`, of size two, as image of its limit at every
  stage, and the comparison for any limit of the constant tower on the empty type is a
  pro-isomorphism: neither the stages nor the limit need to be nonempty;
* in the tower `{a, b} ← {a} ← {a} ← ⋯` the transition `S₁ → S₀` is not surjective, the image of
  the limit in `S₀` is the image of `S₁`, of size one, and the comparison from the limit is a
  pro-isomorphism;
* the tower `Sₙ = {0, 1}ⁿ` with deletion transitions has finite stages, but its limit has
  cardinality `2 ^ ℵ₀` and no projection from the limit is injective, so finite stages alone do
  not give eventual injectivity;
* a direct sum of copies of the comparison for a cofiltered system of finite abelian groups with
  finite limit is again a pro-isomorphism, and the limit of the levelwise direct sums is the direct
  sum of copies of the limit, for an index set of any cardinality.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Function Set

namespace TauCeti.FiniteTowerExamples

/-! ### Constant towers -/

/-- The image of the limit of the constant tower on `Bool` is all of `Bool` at every stage. -/
example (j : ℕᵒᵖ) :
    Nat.card (range fun s : ((Functor.const ℕᵒᵖ).obj Bool).sections ↦ s.val j) = 2 := by
  have : (range fun s : ((Functor.const ℕᵒᵖ).obj Bool).sections ↦ s.val j) = univ :=
    eq_univ_of_forall fun x ↦ ⟨⟨fun _ ↦ x, fun _ ↦ rfl⟩, rfl⟩
  simp [this]

/-- The comparison for a limit of the constant tower on the empty type is a pro-isomorphism. -/
example {c : Cone ((Functor.const ℕᵒᵖ).obj PEmpty.{1})} (hc : IsLimit c) :
    IsIso (Pro.lift (Pro.const.mapCone c)) :=
  have : IsEmpty c.pt := ⟨fun x ↦ PEmpty.elim (c.π.app (op 0) x)⟩
  have (j : ℕᵒᵖ) : Finite (((Functor.const ℕᵒᵖ).obj PEmpty.{1}).obj j) :=
    inferInstanceAs (Finite PEmpty)
  Pro.isIso_lift_mapCone_of_finite hc

/-! ### A tower with a transition that is not surjective -/

/-- The tower `{a, b} ← {a} ← {a} ← ⋯` with `a = true` and `b = false`: the stage `n` is `Bool` for
`n = 0` and `{true}` otherwise, and the transitions are the inclusions. -/
abbrev boolTower : ℕᵒᵖ ⥤ Type where
  obj n := {b : Bool // unop n = 0 ∨ b = true}
  map {m n} f := ↾fun (x : {b : Bool // unop m = 0 ∨ b = true}) ↦
    ⟨x.val, x.property.imp_left fun h ↦ by have := leOfHom f.unop; omega⟩

/-- Every section of `boolTower` takes the value `true` at every stage. -/
theorem val_val_boolTower (s : boolTower.sections) (j : ℕᵒᵖ) : (s.val j).val = true :=
  (congrArg Subtype.val (s.prop (homOfLE (Nat.le_succ (unop j))).op)).symm.trans
    ((s.val _).property.resolve_left (Nat.succ_ne_zero _))

instance : Subsingleton boolTower.sections :=
  ⟨fun s t ↦ Functor.sections_ext_iff.2 fun j ↦
    Subtype.ext ((val_val_boolTower s j).trans (val_val_boolTower t j).symm)⟩

/-- The limit of `boolTower` has a single point. -/
example : Nat.card boolTower.sections = 1 :=
  Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨fun _ ↦ ⟨true, .inr rfl⟩, fun _ ↦ rfl⟩⟩⟩

/-- The transition `S₁ → S₀` of `boolTower` is not surjective. -/
example : ¬Surjective (boolTower.map (homOfLE (Nat.zero_le 1)).op) := fun h ↦ by
  obtain ⟨x, hx⟩ := h ⟨false, .inl rfl⟩
  have hx' : x.val = false := congrArg Subtype.val hx
  exact Bool.noConfusion ((x.property.resolve_left one_ne_zero).symm.trans hx')

/-- The image of the limit of `boolTower` in `S₀` is the image of `S₁`. -/
example : (range fun s : boolTower.sections ↦ s.val (op 0)) =
    range (boolTower.map (homOfLE (Nat.zero_le 1)).op) := by
  refine subset_antisymm ?_ fun _ ⟨x, hx⟩ ↦ ⟨⟨fun _ ↦ ⟨true, .inr rfl⟩, fun _ ↦ rfl⟩, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨s.val (op 1), s.prop _⟩
  · exact hx ▸ Subtype.ext (x.property.resolve_left one_ne_zero).symm

/-- The comparison from the limit of `boolTower` is a pro-isomorphism. -/
example : IsIso (Pro.lift (Pro.const.mapCone (Types.limitCone boolTower))) :=
  have : Finite (Types.limitCone boolTower).pt := inferInstanceAs (Finite boolTower.sections)
  Pro.isIso_lift_mapCone_of_finite (Types.limitConeIsLimit boolTower)

/-! ### The deletion tower -/

/-- The tower `Sₙ = {0, 1}ⁿ` whose transitions forget the last coordinates. -/
abbrev deletionTower : ℕᵒᵖ ⥤ Type where
  obj n := Fin (unop n) → Bool
  map f := ↾fun x k ↦ x (Fin.castLE (leOfHom f.unop) k)

/-- The limit of `deletionTower` is the set of infinite sequences of bits. -/
def deletionTowerSectionsEquiv : deletionTower.sections ≃ (ℕ → Bool) where
  toFun s n := s.val (op (n + 1)) (Fin.last n)
  invFun x := ⟨fun _ k ↦ x k, fun _ ↦ rfl⟩
  left_inv s := Subtype.ext <| funext fun _ ↦ funext fun k ↦
    (congrFun (s.prop (homOfLE (Nat.succ_le_of_lt k.isLt)).op) (Fin.last k)).symm
  right_inv _ := rfl

open Cardinal in
/-- The limit of `deletionTower` has cardinality `2 ^ ℵ₀`. -/
example : #deletionTower.sections = 2 ^ ℵ₀ := by
  rw [mk_congr deletionTowerSectionsEquiv]
  simp

/-- No projection from the limit of `deletionTower` is injective: the sequences `0 0 0 ⋯` and
`0 ⋯ 0 1 0 ⋯`, with `1` in position `n`, have the same image in `Sₙ`. -/
theorem not_injective_eval_section_deletionTower (j : ℕᵒᵖ) :
    ¬Injective fun s : deletionTower.sections ↦ s.val j := fun h ↦ by
  have hne : (fun _ ↦ false) ≠ fun m : ℕ ↦ decide (m = unop j) := fun h' ↦ by
    simpa using congrFun h' (unop j)
  refine deletionTowerSectionsEquiv.symm.injective.ne hne (h (funext fun k ↦ ?_))
  exact (decide_eq_false k.isLt.ne).symm

/-- The limit of `deletionTower` is infinite although every stage is finite: in
`CategoryTheory.Functor.eventually_injective_eval_section` finiteness of the sections cannot be
weakened to finiteness of the stages. -/
example : ¬Finite deletionTower.sections := fun _ ↦ by
  obtain ⟨j, hj⟩ := deletionTower.eventually_injective_eval_section
  exact not_injective_eval_section_deletionTower j (hj j (𝟙 j))

/-! ### Direct sums -/

/-- A direct sum of copies of the comparison for a cofiltered system of finite abelian groups with
finite limit is again a pro-isomorphism: one stage inverts all copies at once. -/
example {I : Type} [SmallCategory I] [IsCofiltered I] {F : I ⥤ AddCommGrpCat.{0}}
    [∀ i, Finite (F.obj i)] {c : Cone F} (hc : IsLimit c) [Finite c.pt] (S : Type) :
    IsIso (Pro.lift (Pro.const.mapCone ((sigmaConst.flip.obj S).mapCone c))) :=
  have := Pro.isIso_lift_mapCone_of_finite_addCommGrpCat hc
  Pro.isIso_lift_mapCone_mapCone _ c

/-- For a cofiltered system of finite abelian groups with finite limit, the limit of the levelwise
direct sums of copies indexed by `S` is the direct sum of copies of the limit, whatever the
cardinality of `S`. -/
example {I : Type} [SmallCategory I] [IsCofiltered I] {F : I ⥤ AddCommGrpCat.{0}}
    [∀ i, Finite (F.obj i)] {c : Cone F} (hc : IsLimit c) [Finite c.pt] (S : Type) :
    IsLimit ((sigmaConst.flip.obj S).mapCone c) :=
  have := Pro.isIso_lift_mapCone_of_finite_addCommGrpCat hc
  Pro.isLimitMapConeOfIsIsoLiftMapCone c _

end TauCeti.FiniteTowerExamples
