/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.ModelTheory.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import TauCeti.Logic.Embedding.Finite

/-!
# Basic facts about first-order languages

Additions to Mathlib's `Mathlib.ModelTheory.Basic`.

## Main results

* `FirstOrder.Language.countable_functions_of_countable_sigma`,
  `FirstOrder.Language.countable_relations_of_countable_sigma`: a language with countably many
  function or relation symbols in total has countably many of each arity.
* `FirstOrder.Language.Countable.countable_relations`: a language with countably many symbols
  has countably many relation symbols in total, complementing Mathlib's function-symbol instance.
* `FirstOrder.Language.nonempty_structure_of_nonempty`,
  `FirstOrder.Language.nonempty_structure_of_isRelational`: a type carries some `L`-structure
  when it is nonempty, and over any type when `L` is relational. On the empty type a constant
  symbol has no interpretation, so some such hypothesis is needed.

* `FirstOrder.Language.StrongHomClass.relMap_pair_iff`: strong homomorphisms preserve and reflect
  binary relations.
* `FirstOrder.Language.Embedding.comp_comp_eq_of_comp_eq` and
  `FirstOrder.Language.Equiv.comp_toEmbedding_comp_eq_comp_toEmbedding_comp`: commuting squares
  of embeddings are preserved by postcomposition and transport across isomorphisms.
* `FirstOrder.Language.empty.exists_comp_eq_of_nonempty_embedding`: an empty-language
  embedding from a finite base extends along another if its target embeds into the first.

## Main definitions

* `FirstOrder.Language.unaryProfile`: the unary relation symbols satisfied by a point.
* `FirstOrder.Language.relStructure`: the structure interpreting one binary relation symbol by a
  given relation, every other relation symbol as empty and every function symbol as a constant.
-/

public section

namespace FirstOrder

namespace Language

variable {L : Language}

/-- A language with countably many function symbols has countably many of each arity. -/
instance countable_functions_of_countable_sigma [Countable (Σ n, L.Functions n)] (n : ℕ) :
    Countable (L.Functions n) :=
  (sigma_mk_injective (i := n)).countable

/-- The sum of two languages with countably many function symbols has countably many function
symbols. -/
instance countable_functions_sum {L' : Language} [Countable (Σ n, L.Functions n)]
    [Countable (Σ n, L'.Functions n)] : Countable (Σ n, (L.sum L').Functions n) :=
  (Equiv.sigmaSumDistrib (fun n => L.Functions n) (fun n => L'.Functions n)).injective.countable

/-- A language with countably many relation symbols has countably many of each arity. -/
instance countable_relations_of_countable_sigma [Countable (Σ n, L.Relations n)] (n : ℕ) :
    Countable (L.Relations n) :=
  (sigma_mk_injective (i := n)).countable

/-- The sum of two languages with countably many relation symbols has countably many relation
symbols. -/
instance countable_relations_sum {L' : Language} [Countable (Σ n, L.Relations n)]
    [Countable (Σ n, L'.Relations n)] : Countable (Σ n, (L.sum L').Relations n) :=
  (Equiv.sigmaSumDistrib (fun n => L.Relations n) (fun n => L'.Relations n)).injective.countable

/-- A language with countably many symbols has countably many relation symbols in total. -/
instance Countable.countable_relations [Countable L.Symbols] : Countable (Σ n, L.Relations n) :=
  Function.Injective.countable
    (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective

/-- A nonempty type carries some `L`-structure: Mathlib's `Inhabited.trivialStructure` for a
chosen element. -/
instance nonempty_structure_of_nonempty (M : Type*) [Nonempty M] : Nonempty (L.Structure M) :=
  letI := Classical.inhabited_of_nonempty' (α := M)
  ⟨Inhabited.trivialStructure L⟩

/-- Every type, including the empty one, carries some structure for a relational language: make
every relation empty. -/
instance nonempty_structure_of_isRelational [L.IsRelational] (M : Type*) :
    Nonempty (L.Structure M) :=
  ⟨⟨fun f => isEmptyElim f, fun _ _ => False⟩⟩

/-- The set of unary relation symbols true of a point. -/
def unaryProfile (L : Language) {M : Type*} [L.Structure M] (x : M) :
    Set (L.Relations 1) :=
  {R | Structure.RelMap R ![x]}

@[simp]
theorem mem_unaryProfile {M : Type*} [L.Structure M]
    {x : M} {R : L.Relations 1} :
    R ∈ L.unaryProfile x ↔ Structure.RelMap R ![x] :=
  Iff.rfl

/-- The `L`-structure on `M` interpreting the binary relation symbol `lt` by `r`, every other
relation symbol as empty and every function symbol as the constant `m`. -/
@[instance_reducible]
def relStructure (lt : L.Relations 2) {M : Type*} (r : M → M → Prop) (m : M) :
    L.Structure M where
  funMap _ _ := m
  RelMap {n} R xs := match n, R, xs with
    | 2, R, xs => R = lt ∧ r (xs 0) (xs 1)
    | _, _, _ => False

/-- In `relStructure lt r m`, a binary relation symbol holds of a pair exactly when it is `lt` and
`r` holds of the pair. -/
@[simp]
theorem relMap_relStructure (lt R : L.Relations 2) {M : Type*} (r : M → M → Prop) (m : M)
    (xs : Fin 2 → M) :
    @Structure.RelMap L M (relStructure lt r m) 2 R xs ↔ R = lt ∧ r (xs 0) (xs 1) :=
  Iff.rfl

/-- In `relStructure lt r m`, the symbol `lt` is interpreted by `r`. -/
theorem relMap_relStructure_self (lt : L.Relations 2) {M : Type*} (r : M → M → Prop) (m : M)
    (x y : M) : @Structure.RelMap L M (relStructure lt r m) 2 lt ![x, y] ↔ r x y :=
  and_iff_right rfl

/-- In `relStructure lt r m`, every function symbol is interpreted as the constant `m`. -/
@[simp]
theorem funMap_relStructure (lt : L.Relations 2) {M : Type*} (r : M → M → Prop) (m : M) {n : ℕ}
    (f : L.Functions n) (xs : Fin n → M) :
    @Structure.funMap L M (relStructure lt r m) n f xs = m :=
  (rfl)

/-- In `relStructure lt r m`, every relation symbol of arity other than `2` is empty. -/
theorem not_relMap_relStructure_of_ne (lt : L.Relations 2) {M : Type*} (r : M → M → Prop) (m : M)
    {n : ℕ} (hn : n ≠ 2) (R : L.Relations n) (xs : Fin n → M) :
    ¬ @Structure.RelMap L M (relStructure lt r m) n R xs := by
  match n, hn with
  | 0, _ | 1, _ | _ + 3, _ => exact id
  | 2, hn => exact absurd rfl hn

/-- A strong homomorphism preserves and reflects any binary relation of the language. -/
@[simp]
theorem StrongHomClass.relMap_pair_iff {F M N : Type*} [L.Structure M] [L.Structure N]
    [FunLike F M N] [L.StrongHomClass F M N] (f : F) (r : L.Relations 2) (a b : M) :
    Structure.RelMap r ![f a, f b] ↔ Structure.RelMap r ![a, b] := by
  have h : ⇑f ∘ ![a, b] = ![f a, f b] := (FinVec.map_eq f ![a, b]).symm
  rw [← h]
  exact StrongHomClass.map_rel f r ![a, b]

/-- Postcomposing both sides of a commuting square with an embedding preserves commutation. -/
theorem Embedding.comp_comp_eq_of_comp_eq {M N P Q Q' : Type*}
    [L.Structure M] [L.Structure N] [L.Structure P] [L.Structure Q] [L.Structure Q']
    {f : M ↪[L] N} {g : M ↪[L] P} {a : N ↪[L] Q} {b : P ↪[L] Q}
    (e : Q ↪[L] Q') (h : a.comp f = b.comp g) :
    (e.comp a).comp f = (e.comp b).comp g := by
  rw [Embedding.comp_assoc, h, ← Embedding.comp_assoc]

/-- A commuting square between isomorphic copies of structures pulls back along the
isomorphisms to a commuting square between the original structures. -/
theorem Equiv.comp_toEmbedding_comp_eq_comp_toEmbedding_comp
    {M N P M' N' P' Q : Type*}
    [L.Structure M] [L.Structure N] [L.Structure P] [L.Structure M'] [L.Structure N']
    [L.Structure P'] [L.Structure Q]
    (eM : M ≃[L] M') (eN : N ≃[L] N') (eP : P ≃[L] P')
    {f : M ↪[L] N} {g : M ↪[L] P} {a : N' ↪[L] Q} {b : P' ↪[L] Q}
    (h : a.comp (eN.toEmbedding.comp (f.comp eM.symm.toEmbedding)) =
      b.comp (eP.toEmbedding.comp (g.comp eM.symm.toEmbedding))) :
    (a.comp eN.toEmbedding).comp f = (b.comp eP.toEmbedding).comp g := by
  ext x
  have hx := DFunLike.congr_fun h (eM x)
  simpa only [Embedding.comp_apply, Language.Equiv.coe_toEmbedding,
    Language.Equiv.symm_apply_apply] using hx

/-- If the base `M` is finite and `P` embeds into `N`, an empty-language embedding
`f : M ↪[Language.empty] N` extends along `g : M ↪[Language.empty] P`. -/
theorem empty.exists_comp_eq_of_nonempty_embedding {M N P : Type*} [Finite M]
    [Language.empty.Structure M] [Language.empty.Structure N] [Language.empty.Structure P]
    (f : M ↪[Language.empty] N) (g : M ↪[Language.empty] P) (h : Nonempty (P ↪ N)) :
    ∃ k : P ↪[Language.empty] N, k.comp g = f := by
  obtain ⟨k, hk⟩ := f.toEmbedding.exists_trans_eq_of_nonempty_embedding g.toEmbedding h
  refine ⟨StrongHomClass.toEmbedding k, ?_⟩
  apply Embedding.ext
  intro x
  rw [Embedding.comp_apply, StrongHomClass.toEmbedding_toFun]
  -- A language embedding and its underlying function embedding act identically.
  change k (g.toEmbedding x) = f.toEmbedding x
  exact congrArg (fun e : M ↪ N => e x) hk

end Language

end FirstOrder
