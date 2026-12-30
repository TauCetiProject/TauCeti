/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
public import Mathlib.Order.Directed
import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding

/-!
# Unions of directed systems of subset-presented elementary substructures

Transfinite elementary chains constructed by well-founded recursion (`SuccOrder.limitRecOn`)
are conveniently presented as subsets of a fixed ambient type `U`, each carrying its own
`L`-structure (`FirstOrder.Language.SubModel`). Unlike `FirstOrder.Language.DirectLimit`, the
union remains a subset of `U` without changing type; unlike `aElementary_iSup`, no ambient
`L`-structure on `U` is required in advance.

## Main definitions

* `FirstOrder.Language.SubModel`: a subset of an ambient type `U` equipped with an `L`-structure.
* `FirstOrder.Language.SubModel.ElemLe`: the elementary-substructure relation between two
  subset-presented structures.
* `FirstOrder.Language.SubModel.ElemLe.toElementaryEmbedding`: the inclusion map bundled as an
  elementary embedding.
* `FirstOrder.Language.SubModel.iUnion`: the union of a nonempty family of subset-presented
  structures, with operations interpreted in any stage containing the arguments.

## Main results

* `FirstOrder.Language.SubModel.elemLe_iUnion`: every member of a nonempty directed family of
  subset-presented structures is elementary in their union.
* `FirstOrder.Language.SubModel.elemLe_iUnion_of_monotone`: the chain form for a monotone family
  indexed by a nonempty directed order.

## References

* K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  Theorem 2.1.4 (the elementary chain lemma).
-/

public section

universe u v w

namespace FirstOrder.Language

/-- A subset of an ambient type `U` equipped with an `L`-structure. -/
structure SubModel (L : Language.{u, v}) (U : Type w) where
  /-- The underlying subset of the ambient type. -/
  carrier : Set U
  /-- The `L`-structure on the underlying subset. -/
  str : L.Structure carrier

attribute [instance] SubModel.str

namespace SubModel

variable {L : Language.{u, v}} {U : Type w}

/-- `A` is an elementary substructure of `B`, both presented as subsets of the same ambient type
`U`. -/
structure ElemLe (A B : L.SubModel U) : Prop where
  /-- The underlying subset inclusion. -/
  subset : A.carrier ⊆ B.carrier
  /-- The inclusion preserves and reflects all first-order formulas. -/
  map_formula : ∀ {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → A.carrier),
    φ.Realize (M := B.carrier) (Set.inclusion subset ∘ x) ↔ φ.Realize (M := A.carrier) x

namespace ElemLe

/-- The inclusion of an elementary substructure, bundled as an elementary embedding. -/
def toElementaryEmbedding {A B : L.SubModel U} (h : A.ElemLe B) :
    A.carrier ↪ₑ[L] B.carrier where
  toFun := Set.inclusion h.subset
  map_formula' _ φ x := h.map_formula φ x

/-- The underlying function of `toElementaryEmbedding` is `Set.inclusion`. -/
@[simp]
theorem coe_toElementaryEmbedding {A B : L.SubModel U} (h : A.ElemLe B) :
    (h.toElementaryEmbedding : A.carrier → B.carrier) = Set.inclusion h.subset :=
  (rfl)

/-- Every subset-presented structure is an elementary substructure of itself. -/
protected theorem refl (A : L.SubModel U) : A.ElemLe A :=
  ⟨Set.Subset.rfl, fun _ _ => Iff.rfl⟩

/-- The elementary-substructure relation is transitive. -/
protected theorem trans {A B C : L.SubModel U} (h₁ : A.ElemLe B) (h₂ : B.ElemLe C) :
    A.ElemLe C :=
  ⟨h₁.subset.trans h₂.subset,
    fun φ x => (h₂.map_formula φ (Set.inclusion h₁.subset ∘ x)).trans (h₁.map_formula φ x)⟩

/-- If an elementary embedding `g : A.carrier ↪ₑ[L] B.carrier` acts as the subset inclusion, then
`A.ElemLe B`. -/
theorem of_inclusion {A B : L.SubModel U} (hsub : A.carrier ⊆ B.carrier)
    (g : A.carrier ↪ₑ[L] B.carrier) (hcomp : ∀ a : A.carrier, g a = Set.inclusion hsub a) :
    A.ElemLe B :=
  ⟨hsub, fun φ x => by
    have h := g.map_formula φ x
    rwa [show (⇑g ∘ x) = Set.inclusion hsub ∘ x from funext fun k => hcomp (x k)] at h⟩

end ElemLe

/-- The union of a nonempty family of subset-presented structures in an ambient type `U`, equipped
with the structure induced from stages containing the arguments. -/
noncomputable def iUnion {ι : Type*} [Nonempty ι] (S : ι → L.SubModel U) : L.SubModel U where
  carrier := ⋃ i : ι, (S i).carrier
  str :=
    { funMap := fun {n} f x =>
        open Classical in
        if h : ∃ i : ι, ∀ k : Fin n, (x k : U) ∈ (S i).carrier then
          ⟨((S h.choose).str.funMap f (fun k => ⟨(x k : U), h.choose_spec k⟩) : U),
            Set.mem_iUnion.2 ⟨h.choose, ((S h.choose).str.funMap f _).property⟩⟩
        else
          x ⟨0, Nat.pos_of_ne_zero fun hn =>
            h ⟨Classical.arbitrary ι, fun k => (hn ▸ k).elim0⟩⟩
      RelMap := fun {n} r x =>
        ∃ (i : ι) (hx : ∀ k : Fin n, (x k : U) ∈ (S i).carrier),
          (S i).str.RelMap r (fun k => ⟨(x k : U), hx k⟩) }

/-- The carrier of `SubModel.iUnion` is the set-theoretic union of the stage carriers. -/
@[simp]
theorem carrier_iUnion {ι : Type*} [Nonempty ι] (S : ι → L.SubModel U) :
    (SubModel.iUnion S).carrier = ⋃ i : ι, (S i).carrier :=
  (rfl)

/-- When all arguments lie in a common stage of `S`, `SubModel.iUnion` evaluates `funMap` in the
chosen witness stage. -/
private theorem iUnion_funMap_val {ι : Type*} [Nonempty ι] (S : ι → L.SubModel U)
    {n : ℕ} (f : L.Functions n) (x : Fin n → (SubModel.iUnion S).carrier)
    (hex : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier) :
    ((SubModel.iUnion S).str.funMap f x : U) =
      ((S hex.choose).str.funMap f (fun k => ⟨(x k : U), hex.choose_spec k⟩) : U) := by
  classical
  exact congrArg Subtype.val (dite_eq_left hex)

private theorem elemLe_iUnion_fun {ι : Type*} [Nonempty ι] {S : ι → L.SubModel U}
    (hdir : Directed ElemLe S) (i : ι) {n : ℕ} (f : L.Functions n) (x : Fin n → (S i).carrier) :
    ((S i).str.funMap f x : U) =
      ((SubModel.iUnion S).str.funMap f (Set.inclusion (Set.subset_iUnion _ i) ∘ x) : U) := by
  have hex : ∃ j : ι, ∀ k : Fin n, (x k : U) ∈ (S j).carrier := ⟨i, fun k => (x k).property⟩
  rw [iUnion_funMap_val S f _ hex]
  obtain ⟨m, him, hjm⟩ := hdir i hex.choose
  have h1 := congrArg Subtype.val (him.toElementaryEmbedding.map_fun f x)
  have h2 := congrArg Subtype.val
    (hjm.toElementaryEmbedding.map_fun f fun k => ⟨(x k : U), hex.choose_spec k⟩)
  exact h1.trans h2.symm

private theorem elemLe_iUnion_rel {ι : Type*} [Nonempty ι] {S : ι → L.SubModel U}
    (hdir : Directed ElemLe S) (i : ι) {n : ℕ} (r : L.Relations n) (x : Fin n → (S i).carrier) :
    (SubModel.iUnion S).str.RelMap r (Set.inclusion (Set.subset_iUnion _ i) ∘ x) ↔
      (S i).str.RelMap r x := by
  constructor
  · rintro ⟨j, hj, hr⟩
    obtain ⟨m, him, hjm⟩ := hdir i j
    have h1 := hjm.toElementaryEmbedding.map_rel r (fun k => ⟨(x k : U), hj k⟩)
    have h2 := him.toElementaryEmbedding.map_rel r x
    exact h2.1 (h1.2 hr)
  · intro hr
    exact ⟨i, fun k => (x k).property, hr⟩

/-- **Tarski's elementary chain lemma for directed unions of subset-presented structures**
(Tent–Ziegler, *A Course in Model Theory*, Theorem 2.1.4). Every stage of a nonempty family of
subset-presented structures directed under `ElemLe` is an elementary substructure of their union. -/
theorem elemLe_iUnion {ι : Type*} [Nonempty ι] {S : ι → L.SubModel U}
    (hdir : Directed ElemLe S) (i : ι) :
    (S i).ElemLe (SubModel.iUnion S) := by
  let _ : Preorder ι :=
    { le := fun j k => (S j).ElemLe (S k)
      le_refl := fun j => ElemLe.refl (S j)
      le_trans := fun _ _ _ => ElemLe.trans }
  have _ : IsDirectedOrder ι := ⟨hdir⟩
  let g (j : ι) : (S j).carrier ↪[L] (SubModel.iUnion S).carrier :=
    { toFun := Set.inclusion (Set.subset_iUnion (fun k => (S k).carrier) j)
      inj' := Set.inclusion_injective _
      map_fun' := fun f x => Subtype.ext (elemLe_iUnion_fun hdir j f x)
      map_rel' := fun r x => elemLe_iUnion_rel hdir j r x }
  have hElem : AElementary (Fragment.firstOrder L) (g i) :=
    aElementary_of_cocone (f := fun _ _ hjk => (ElemLe.toElementaryEmbedding hjk).toEmbedding) g
      (fun _ _ _ _ => Subtype.ext rfl)
      (fun x => let ⟨j, hj⟩ := Set.mem_iUnion.1 x.property; ⟨j, ⟨x.val, hj⟩, Subtype.ext rfl⟩)
      (fun _ _ hjk => (ElemLe.toElementaryEmbedding hjk).aElementary_firstOrder) i
  exact ⟨Set.subset_iUnion (fun k => (S k).carrier) i,
    fun φ x => aElementary_firstOrder_iff.1 hElem φ x⟩

/-- Every stage of a monotone elementary chain of subset-presented structures indexed by a
nonempty directed order is an elementary substructure of their union. -/
theorem elemLe_iUnion_of_monotone {ι : Type*} [LE ι] [IsDirectedOrder ι] [Nonempty ι]
    {S : ι → L.SubModel U} (hmono : ∀ i j, i ≤ j → (S i).ElemLe (S j)) (i : ι) :
    (S i).ElemLe (SubModel.iUnion S) :=
  elemLe_iUnion (directed_of_isDirected_le fun _ _ h => hmono _ _ h) i

end SubModel

end FirstOrder.Language
