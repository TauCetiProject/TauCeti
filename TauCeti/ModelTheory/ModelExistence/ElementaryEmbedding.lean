/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.ModelExistence.AElementary
public import TauCeti.ModelTheory.ModelExistence.DirectLimit
public import TauCeti.ModelTheory.Infinitary.FirstOrderImage
public import Mathlib.ModelTheory.ElementarySubstructures
public import Mathlib.SetTheory.Cardinal.Regular
import TauCeti.ModelTheory.ModelExistence.DirectedUnion
import TauCeti.ModelTheory.ModelExistence.LowenheimSkolem

/-!
# Elementary embeddings and the first-order image fragment

Fragment elementarity specializes to Mathlib's elementarity on the first-order image
`Fragment.firstOrder L`, the fragment of images of finitary formulas: an embedding is
`Fragment.firstOrder L`-elementary exactly when it preserves and reflects every first-order
formula, which is the condition bundled by Mathlib's `ElementaryEmbedding`. So every elementary
embedding is `A`-elementary for the first-order image, and every embedding that is `A`-elementary
for a fragment `A` containing the first-order image, such as any formation-closed fragment,
bundles as an elementary embedding.

This is how results about `A`-elementary embeddings, such as downward Löwenheim–Skolem for
fragments and the elementarity of directed unions, restrict to first-order logic, and how
Mathlib's elementary embeddings enter arguments phrased with fragments.

## Main results

* `FirstOrder.Language.ElementaryEmbedding.aElementary_firstOrder`: an elementary embedding is
  `A`-elementary for the first-order image.
* `FirstOrder.Language.AElementary.toElementaryEmbedding`: an embedding that is `A`-elementary for
  a fragment containing the first-order image, bundled as an elementary embedding.
* `FirstOrder.Language.aElementary_firstOrder_iff`: an embedding is `A`-elementary for the
  first-order image exactly when it preserves and reflects every first-order formula.
* `FirstOrder.Language.DirectLimit.elementaryOf`: **Tarski's elementary chain lemma** for
  Mathlib's direct limits. When the transition embeddings of a directed system are elementary, so
  is the canonical embedding of each stage into the direct limit.
* `FirstOrder.Language.Substructure.isElementary_iSup`: the supremum of a nonempty directed
  family of elementary substructures is elementary.
* `FirstOrder.Language.ElementarySubstructure.exists_mem_realize`,
  `FirstOrder.Language.ElementarySubstructure.mem_of_unique_realize`,
  `FirstOrder.Language.ElementarySubstructure.mem_of_unique_realize_formula`: existential and unique
  witness transfer into an elementary substructure.
* `FirstOrder.Language.ElementarySubstructure.iSup`,
  `FirstOrder.Language.ElementarySubstructure.mem_iSup`,
  `FirstOrder.Language.ElementarySubstructure.coe_iSup`,
  `FirstOrder.Language.ElementarySubstructure.le_iSup`,
  `FirstOrder.Language.ElementarySubstructure.iSup_le`,
  `FirstOrder.Language.ElementarySubstructure.iSup_le_iff`,
  `FirstOrder.Language.ElementarySubstructure.isLUB_iSup`,
  `FirstOrder.Language.ElementarySubstructure.mk_iSup_lt_iff_forall`: directed unions of
  elementary substructures, bundled as elementary substructures, with their regular-cardinal size
  characterization.
* `FirstOrder.Language.exists_elementarySubstructure_card_le`: downward Löwenheim–Skolem for
  countable languages.

## References

* D. Marker, *Lectures on Infinitary Model Theory*, Cambridge University Press, 2016, Chapter 1.
* K. Tent and M. Ziegler, *A Course in Model Theory*, Cambridge University Press, 2012,
  Theorem 2.1.4 (the elementary chain lemma).
-/

public section

universe u v w w'

namespace FirstOrder

namespace Language

open BoundedFormula

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- An elementary embedding is `A`-elementary for the first-order image fragment. -/
theorem ElementaryEmbedding.aElementary_firstOrder (f : N ↪ₑ[L] M) :
    AElementary (Fragment.firstOrder L) f.toEmbedding := by
  rw [aElementary_iff]
  rintro n _ hφ a
  obtain ⟨φ, rfl⟩ := Fragment.mem_firstOrder_iff.1 hφ
  rw [ElementaryEmbedding.coe_toEmbedding, realize_toInf, realize_toInf,
    ← f.map_boundedFormula φ Empty.elim a]
  -- the empty valuations of the free variables agree
  rw [Subsingleton.elim (f ∘ (Empty.elim : Empty → N)) Empty.elim]

namespace AElementary

variable {A : Fragment L} {f : N ↪[L] M}

/-- An embedding that is `A`-elementary for a fragment `A` containing the first-order image,
bundled as an elementary embedding. Every formation-closed fragment contains the first-order
image, by `Fragment.FormationClosed.firstOrder_le`. -/
def toElementaryEmbedding (h : AElementary A f) (hA : Fragment.firstOrder L ≤ A) :
    N ↪ₑ[L] M where
  toFun := f
  map_formula' n φ x := by
    simpa only [realize_toInf, Formula.realize_relabel_sumInr] using
      (h.mono hA).realize_iff (Fragment.toOmega_mem_firstOrder (relabel Sum.inr φ)) x

/-- The bundled elementary embedding has the same underlying function. -/
@[simp]
theorem coe_toElementaryEmbedding (h : AElementary A f) (hA : Fragment.firstOrder L ≤ A) :
    ⇑(h.toElementaryEmbedding hA) = f :=
  (rfl)

/-- The bundled elementary embedding has the same underlying embedding. -/
@[simp]
theorem toElementaryEmbedding_toEmbedding (h : AElementary A f)
    (hA : Fragment.firstOrder L ≤ A) : (h.toElementaryEmbedding hA).toEmbedding = f :=
  (rfl)

end AElementary

/-- An embedding is `A`-elementary for the first-order image fragment exactly when it preserves
and reflects every first-order formula, the condition defining Mathlib's elementary embeddings. -/
theorem aElementary_firstOrder_iff {f : N ↪[L] M} :
    AElementary (Fragment.firstOrder L) f ↔
      ∀ ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → N), φ.Realize (f ∘ x) ↔ φ.Realize x :=
  ⟨fun h _ φ x => (h.toElementaryEmbedding le_rfl).map_formula φ x,
    -- the underlying embedding of `⟨f, h⟩` is `f` by structure eta
    fun h => (ElementaryEmbedding.aElementary_firstOrder ⟨f, h⟩ :)⟩

namespace DirectLimit

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {G : ι → Type*}
  [∀ i, L.Structure (G i)] {f : ∀ i j, i ≤ j → G i ↪[L] G j}
  [DirectedSystem G fun i j h => f i j h]

/-- **Tarski's elementary chain lemma** (Tent–Ziegler, *A Course in Model Theory*,
Theorem 2.1.4). When the transition embeddings of a directed system preserve and reflect every
first-order formula, the canonical embedding of each stage into the direct limit is elementary. -/
noncomputable def elementaryOf
    (hf : ∀ i j hij ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij ∘ x) ↔ φ.Realize x) (i : ι) :
    G i ↪ₑ[L] DirectLimit G f :=
  (aElementary_directLimit_of (fun i j hij => aElementary_firstOrder_iff.2 (hf i j hij)) i
    |>.toElementaryEmbedding le_rfl)

/-- The elementary embedding of a stage into the direct limit is the canonical embedding. -/
@[simp]
theorem coe_elementaryOf
    (hf : ∀ i j hij ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij ∘ x) ↔ φ.Realize x) (i : ι) :
    ⇑(elementaryOf hf i) = DirectLimit.of L ι G f i :=
  (rfl)

/-- The underlying embedding of the elementary embedding of a stage is the canonical embedding. -/
@[simp]
theorem elementaryOf_toEmbedding
    (hf : ∀ i j hij ⦃n : ℕ⦄ (φ : L.Formula (Fin n)) (x : Fin n → G i),
      φ.Realize (f i j hij ∘ x) ↔ φ.Realize x) (i : ι) :
    (elementaryOf hf i).toEmbedding = DirectLimit.of L ι G f i :=
  (rfl)

end DirectLimit

namespace Substructure

/-- The supremum of a nonempty directed family of elementary substructures is elementary. -/
theorem isElementary_iSup {ι : Type*} [Nonempty ι] {S : ι → L.Substructure M}
    (hdir : Directed (· ≤ ·) S) (hS : ∀ i, (S i).IsElementary) :
    (⨆ i, S i).IsElementary :=
  aElementary_firstOrder_iff.1 <|
    aElementary_iSup hdir fun i ↦ aElementary_firstOrder_iff.2 (hS i)

end Substructure

namespace ElementarySubstructure

open Cardinal

/-- If a bounded formula with parameters and prior bound variables in an elementary substructure
`X` has a witness in the ambient structure `M`, then it has a witness in `X`. -/
theorem exists_mem_realize {α : Type*} {n : ℕ} (X : L.ElementarySubstructure M)
    (φ : L.BoundedFormula α (n + 1)) (v : α → X) (xs : Fin n → X)
    (h : ∃ y : M, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y)) :
    ∃ y ∈ X, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y) := by
  have hex : φ.ex.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) := realize_ex.2 h
  have hmap₁ := X.subtype.map_boundedFormula φ.ex v xs
  rw [coe_subtype] at hmap₁
  obtain ⟨z, hz⟩ := realize_ex.1 (hmap₁.1 hex)
  have hzv := (X.subtype.map_boundedFormula φ v (Fin.snoc xs z)).2 hz
  rw [coe_subtype, Fin.comp_snoc] at hzv
  exact ⟨z.val, z.prop, hzv⟩

/-- If a bounded formula with parameters and prior bound variables in an elementary substructure
`X` has a unique witness `y` in `M`, then `y ∈ X`. -/
theorem mem_of_unique_realize {α : Type*} {n : ℕ} (X : L.ElementarySubstructure M)
    (φ : L.BoundedFormula α (n + 1)) (v : α → X) (xs : Fin n → X) {y : M}
    (hy : φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) y))
    (huniq : ∀ z : M, φ.Realize (Subtype.val ∘ v) (Fin.snoc (Subtype.val ∘ xs) z) → z = y) :
    y ∈ X := by
  obtain ⟨z, hzX, hz⟩ := X.exists_mem_realize φ v xs ⟨y, hy⟩
  exact huniq z hz ▸ hzX

/-- If a parameter-free unary formula `φ` holds uniquely of `y` in `M`, then `y` belongs to every
elementary substructure `X` of `M`. -/
theorem mem_of_unique_realize_formula (X : L.ElementarySubstructure M)
    (φ : L.Formula (Fin 1)) {y : M} (hφ : ∀ z : M, φ.Realize ![z] ↔ z = y) : y ∈ X := by
  refine X.mem_of_unique_realize (BoundedFormula.relabel (k := 0) Sum.inr φ)
    Empty.elim ![] ?_ ?_
  · rw [Matrix.empty_eq (Subtype.val ∘ (![] : Fin 0 → X)), Matrix.Fin.snoc_vecEmpty,
      Formula.realize_relabel_sumInr]
    exact (hφ y).2 rfl
  · intro z hz
    rw [Matrix.empty_eq (Subtype.val ∘ (![] : Fin 0 → X)), Matrix.Fin.snoc_vecEmpty,
      Formula.realize_relabel_sumInr] at hz
    exact (hφ z).1 hz

section DirectedUnion

variable {ι : Type*} [Nonempty ι] (S : ι → L.ElementarySubstructure M)
  (hdir : Directed (· ≤ ·) S)

/-- The union of a nonempty directed family of elementary substructures, bundled as an elementary
substructure. -/
noncomputable def iSup : L.ElementarySubstructure M :=
  ⟨⨆ i, (S i : L.Substructure M),
    Substructure.isElementary_iSup (fun i j ↦ hdir i j) fun i ↦ (S i).isElementary⟩

@[simp]
theorem toSubstructure_iSup :
    (iSup S hdir : L.Substructure M) = ⨆ i, (S i : L.Substructure M) :=
  (rfl)

@[simp]
theorem mem_iSup {x : M} : x ∈ iSup S hdir ↔ ∃ i, x ∈ S i :=
  Substructure.mem_iSup_of_directed fun i j ↦ hdir i j

@[simp]
theorem coe_iSup : (iSup S hdir : Set M) = ⋃ i, (S i : Set M) := by
  ext x
  exact (mem_iSup S hdir).trans Set.mem_iUnion.symm

theorem le_iSup (i : ι) : S i ≤ iSup S hdir := fun _ hx ↦
  (mem_iSup S hdir).2 ⟨i, hx⟩

theorem iSup_le {T : L.ElementarySubstructure M} (h : ∀ i, S i ≤ T) : iSup S hdir ≤ T := by
  rintro x hx
  obtain ⟨i, hi⟩ := (mem_iSup S hdir).1 hx
  exact h i hi

/-- The directed union is bounded above by `T` if and only if every stage is. -/
@[simp]
theorem iSup_le_iff {T : L.ElementarySubstructure M} : iSup S hdir ≤ T ↔ ∀ i, S i ≤ T :=
  ⟨fun h i ↦ (le_iSup S hdir i).trans h, iSup_le S hdir⟩

theorem isLUB_iSup : IsLUB (Set.range S) (iSup S hdir) :=
  ⟨by rintro _ ⟨i, rfl⟩; exact le_iSup S hdir i,
    fun _ hT ↦ iSup_le S hdir fun i ↦ hT ⟨i, rfl⟩⟩

/-- For a regular cardinal `κ` and a nonempty directed family of elementary substructures indexed
by fewer than `κ` elements, the directed union has cardinality below `κ` if and only if every
stage does. -/
theorem mk_iSup_lt_iff_forall {ι : Type w} [Nonempty ι] {S : ι → L.ElementarySubstructure M}
    (hdir : Directed (· ≤ ·) S) {κ : Cardinal.{w}} (hκ : κ.IsRegular) (hι : #ι < κ) :
    #(iSup S hdir) < κ ↔ ∀ i, #(S i) < κ := by
  rw [← SetLike.coe_sort_coe, coe_iSup]
  exact Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hι

end DirectedUnion

end ElementarySubstructure

open Cardinal in
/-- **Downward Löwenheim–Skolem for countable languages.** Every subset `A` of a structure `M`
over a language with countably many function and relation symbols lies in an elementary
substructure of cardinality at most `max #A ℵ₀`. -/
theorem exists_elementarySubstructure_card_le [Countable (Σ l, L.Functions l)]
    [Countable (Σ l, L.Relations l)] (A : Set M) :
    ∃ X : L.ElementarySubstructure M, A ⊆ X ∧ #X ≤ max #A ℵ₀ := by
  obtain ⟨N, hAN, hN, hcard⟩ :=
    Fragment.formationClosed_firstOrder.exists_aElementary_substructure (L := L) A
  refine ⟨⟨N, aElementary_firstOrder_iff.1 hN⟩, hAN, ?_⟩
  have hA_le : #(Fragment.firstOrder L) ≤ ℵ₀ :=
    mk_le_aleph0_iff.2 Fragment.firstOrder_countable.to_subtype
  have hcard' : lift.{max u v} #N ≤ lift.{max u v} (max #A ℵ₀) := by
    rw [lift_max, lift_aleph0]
    exact hcard.trans (max_le_max_left _ ((lift_le.{w}.2 hA_le).trans_eq lift_aleph0))
  exact lift_le.1 hcard'

end Language

end FirstOrder
