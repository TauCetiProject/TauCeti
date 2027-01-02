/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.Minimal

/-!
# The shape of a cartesianization

For a partially ordered set with a greatest element, the nonempty upper sets
ordered by reverse inclusion form a distributive lattice. Each point defines
a principal upper set. A monotone map acts by taking the upper closure of the
image, preserving meets and, if the map preserves joins, also joins.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Cartesianization

/-- The lattice of nonempty upper sets, ordered by reverse inclusion. -/
abbrev Shape (P : Type u) [PartialOrder P] [OrderTop P] : Type u :=
  Set.Iic (UpperSet.Ici (⊤ : P))

namespace Shape

variable {P : Type u} [PartialOrder P] [OrderTop P]
  {R : Type v} [PartialOrder R] [OrderTop R] {S : Type w} [PartialOrder S] [OrderTop S]

instance [Finite P] : Finite (Shape P) :=
  Finite.of_injective (fun U : Shape P ↦ (U.val : Set P))
    (SetLike.coe_injective.comp Subtype.val_injective)

/-- Every nonempty upper set contains the greatest element. -/
@[simp]
lemma top_mem (U : Shape P) : ⊤ ∈ U.val := UpperSet.le_Ici.mp U.property

/-- Embed the indexing poset by sending each element to the upper set it generates. -/
def principal (P : Type u) [PartialOrder P] [OrderTop P] : P ↪o Shape P :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦ ⟨UpperSet.Ici x, UpperSet.le_Ici.mpr (show x ≤ ⊤ from le_top)⟩)
    (fun _ _ ↦ UpperSet.le_Ici)

lemma le_principal_iff {U : Shape P} {x : P} : U ≤ principal P x ↔ x ∈ U.val :=
  UpperSet.le_Ici

@[simp]
lemma principal_top : principal P ⊤ = ⊤ := rfl

@[simp]
lemma principal_sup {P : Type u} [SemilatticeSup P] [OrderTop P] (x y : P) :
    principal P (x ⊔ y) = principal P x ⊔ principal P y :=
  Subtype.ext (UpperSet.Ici_sup x y)

/-- The direct image on cartesianization shapes, closed upwards. -/
def map (f : P →o R) : Shape P →o Shape R where
  toFun U := ⟨upperClosure (f '' (U.val : Set P)), UpperSet.le_Ici.mpr
    (mem_upperClosure.mpr ⟨f ⊤, ⟨⊤, top_mem U, rfl⟩, le_top⟩)⟩
  monotone' _ _ h := upperClosure_anti (Set.image_mono h)

lemma mem_map_iff {f : P →o R} {U : Shape P} {y : R} :
    y ∈ (map f U).val ↔ ∃ x ∈ U.val, f x ≤ y := by
  change y ∈ upperClosure (f '' (U.val : Set P)) ↔ _
  rw [mem_upperClosure, Set.exists_mem_image]
  rfl

@[simp]
lemma map_id : map (OrderHom.id : P →o P) = OrderHom.id := by
  refine OrderHom.ext _ _ (funext fun U ↦ Subtype.ext (SetLike.ext fun x ↦ ?_))
  rw [mem_map_iff]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ U.val.upper hyx hy, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

lemma map_comp (g : R →o S) (f : P →o R) : map (g.comp f) = (map g).comp (map f) := by
  refine OrderHom.ext _ _ (funext fun U ↦ Subtype.ext (SetLike.ext fun z ↦ ?_))
  change z ∈ (map (g.comp f) U).val ↔ z ∈ (map g (map f U)).val
  rw [mem_map_iff, mem_map_iff]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨f x, mem_map_iff.mpr ⟨x, hx, le_rfl⟩, h⟩
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, hx, hxy⟩ := mem_map_iff.mp hy
    exact ⟨x, hx, (g.monotone hxy).trans h⟩

@[simp]
lemma map_principal (f : P →o R) (x : P) : map f (principal P x) = principal R (f x) := by
  refine Subtype.ext (SetLike.ext fun y ↦ ?_)
  rw [mem_map_iff]
  exact ⟨fun ⟨z, hz, h⟩ ↦ (f.monotone hz).trans h, fun h ↦ ⟨x, le_rfl, h⟩⟩

@[simp]
lemma map_inf (f : P →o R) (U V : Shape P) : map f (U ⊓ V) = map f U ⊓ map f V := by
  apply Subtype.ext
  change upperClosure (f '' ((U.val : Set P) ∪ V.val)) = _
  rw [Set.image_union, upperClosure_union]
  rfl

@[simp]
lemma map_sup {P : Type u} [SemilatticeSup P] [OrderTop P]
    {R : Type v} [SemilatticeSup R] [OrderTop R] (f : P →o R)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (U V : Shape P) :
    map f (U ⊔ V) = map f U ⊔ map f V := by
  refine le_antisymm ?_ (sup_le ((map f).monotone le_sup_left) ((map f).monotone le_sup_right))
  intro z hz
  obtain ⟨x, hx, hxz⟩ := mem_map_iff.mp hz.1
  obtain ⟨y, hy, hyz⟩ := mem_map_iff.mp hz.2
  exact mem_map_iff.mpr ⟨x ⊔ y, ⟨U.val.upper le_sup_left hx, V.val.upper le_sup_right hy⟩,
    by rw [hf]; exact sup_le hxz hyz⟩

/-- Induct on a nonempty upper set by splitting off the principal upper set of
a minimal element. The intersection of the two pieces is also available to
the induction step. -/
@[elab_as_elim]
theorem induction {M : Shape P → Prop} [Finite P] (pr : ∀ x, M (principal P x))
    (step : ∀ U V : Shape P, M U → M V → M (U ⊔ V) → M (U ⊓ V))
    (U : Shape P) : M U := by
  induction U using WellFoundedGT.induction with
  | ind U ih =>
    obtain ⟨x, hx⟩ := exists_minimal_of_wellFoundedLT (· ∈ U.val) ⟨⊤, top_mem U⟩
    by_cases h : U = principal P x
    · rw [h]
      exact pr x
    have hxt : ¬ ⊤ ≤ x := by
      intro e
      apply h
      refine le_antisymm (le_principal_iff.mpr hx.1) ?_
      exact fun y hy ↦ hx.2 hy (le_top.trans e)
    let V : Shape P := ⟨U.val.erase x, UpperSet.le_Ici.mpr ⟨top_mem U, hxt⟩⟩
    have huv : U < V := UpperSet.lt_erase.mpr hx.1
    have he : V ⊓ principal P x = U :=
      Subtype.ext (UpperSet.erase_inf_Ici hx.1 fun y hy hyx ↦ hyx.antisymm (hx.2 hy hyx))
    rw [← he]
    exact step V _ (ih V huv) (pr x) (ih _ (huv.trans_le le_sup_left))

end Shape

end CategoryTheory.Cartesianization
