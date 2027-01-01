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
* `FirstOrder.Language.countable_functions_sum`,
  `FirstOrder.Language.countable_relations_sum`: the sum of two languages with countably many
  `n`-ary function or relation symbols has countably many `n`-ary symbols of that sort.
* `FirstOrder.Language.Countable.countable_relations`: a language with countably many symbols
  has countably many relation symbols in total, complementing Mathlib's function-symbol instance.
* `FirstOrder.Language.nonempty_structure_of_nonempty`,
  `FirstOrder.Language.nonempty_structure_of_isEmpty_constants`,
  `FirstOrder.Language.nonempty_structure_iff`: a type carries an `L`-structure if and only if
  it is nonempty or `L` has no constant symbols.

* `FirstOrder.Language.StrongHomClass.relMap_pair_iff`: strong homomorphisms preserve and reflect
  binary relations.
* `FirstOrder.Language.Embedding.comp_comp_eq_of_comp_eq` and
  `FirstOrder.Language.Equiv.comp_toEmbedding_comp_eq_comp_toEmbedding_comp`: commuting squares
  of embeddings are preserved by postcomposition and transport across isomorphisms.
* `FirstOrder.Language.empty.exists_comp_eq_of_nonempty_embedding`: an empty-language
  embedding from a finite base extends along another if its target embeds into the first.

## Main definitions

* `FirstOrder.Language.unaryProfile`: the unary relation symbols satisfied by a point.
* `FirstOrder.Language.relStructure`: an `L`-structure interpreting one binary relation symbol by
  a given relation and every other relation symbol as empty.
-/

public section

namespace FirstOrder

namespace Language

variable {L : Language}

/-! ### Countability of symbols -/

/-- A language with countably many function symbols has countably many of each arity. -/
instance countable_functions_of_countable_sigma [Countable (Σ n, L.Functions n)] (n : ℕ) :
    Countable (L.Functions n) :=
  (sigma_mk_injective (i := n)).countable

/-- The sum of two languages with countably many `n`-ary function symbols has countably many
`n`-ary function symbols. -/
instance countable_functions_sum {L' : Language} (n : ℕ) [Countable (L.Functions n)]
    [Countable (L'.Functions n)] : Countable ((L.sum L').Functions n) :=
  inferInstanceAs (Countable (L.Functions n ⊕ L'.Functions n))

/-- A language with countably many relation symbols has countably many of each arity. -/
instance countable_relations_of_countable_sigma [Countable (Σ n, L.Relations n)] (n : ℕ) :
    Countable (L.Relations n) :=
  (sigma_mk_injective (i := n)).countable

/-- The sum of two languages with countably many `n`-ary relation symbols has countably many
`n`-ary relation symbols. -/
instance countable_relations_sum {L' : Language} (n : ℕ) [Countable (L.Relations n)]
    [Countable (L'.Relations n)] : Countable ((L.sum L').Relations n) :=
  inferInstanceAs (Countable (L.Relations n ⊕ L'.Relations n))

/-- A language with countably many symbols has countably many relation symbols in total. -/
instance Countable.countable_relations [Countable L.Symbols] : Countable (Σ n, L.Relations n) :=
  Function.Injective.countable
    (f := (Sum.inr : (Σ n, L.Relations n) → L.Symbols)) Sum.inr_injective

/-! ### Existence of structures -/

/-- Every nonempty type carries an `L`-structure. -/
instance nonempty_structure_of_nonempty (M : Type*) [Nonempty M] : Nonempty (L.Structure M) :=
  letI := Classical.inhabited_of_nonempty' (α := M)
  ⟨Inhabited.trivialStructure L⟩

/-- Every type, including an empty one, carries an `L`-structure when `L` has no constant
symbols. -/
instance nonempty_structure_of_isEmpty_constants [IsEmpty L.Constants] (M : Type*) :
    Nonempty (L.Structure M) :=
  ⟨{ funMap {n} f xs := match n, f, xs with
       | 0, c, _ => isEmptyElim c
       | _ + 1, _, xs => xs 0
     RelMap _ _ := False }⟩

/-- A type `M` carries an `L`-structure if and only if `M` is nonempty or `L` has no constant
symbols. -/
theorem nonempty_structure_iff {M : Type*} :
    Nonempty (L.Structure M) ↔ Nonempty M ∨ IsEmpty L.Constants := by
  refine ⟨fun ⟨_⟩ => or_iff_not_imp_right.2 fun h => ?_, ?_⟩
  · have : Nonempty L.Constants := not_isEmpty_iff.1 h
    exact nonempty_of_nonempty_constants L M
  · rintro (h | h)
    · exact nonempty_structure_of_nonempty M
    · exact nonempty_structure_of_isEmpty_constants M

/-! ### Unary profiles -/

/-- The set of unary relation symbols true of a point. -/
def unaryProfile (L : Language) {M : Type*} [L.Structure M] (x : M) :
    Set (L.Relations 1) :=
  {R | Structure.RelMap R ![x]}

@[simp]
theorem mem_unaryProfile {M : Type*} [L.Structure M]
    {x : M} {R : L.Relations 1} :
    R ∈ L.unaryProfile x ↔ Structure.RelMap R ![x] :=
  Iff.rfl

/-! ### Structures from a single binary relation -/

/-- An `L`-structure on `M` interpreting the binary relation symbol `R₀` by `r` and every other
relation symbol as empty. Function symbols are interpreted using a chosen `L`-structure on `M`,
which exists whenever `M` is nonempty or `L` has no constant symbols. -/
@[instance_reducible]
noncomputable def relStructure (R₀ : L.Relations 2) {M : Type*} [Nonempty (L.Structure M)]
    (r : M → M → Prop) : L.Structure M where
  funMap := (Classical.arbitrary (L.Structure M)).funMap
  RelMap {n} R xs := match n, R, xs with
    | 2, R, xs => R = R₀ ∧ r (xs 0) (xs 1)
    | _, _, _ => False

/-- In `relStructure R₀ r`, a binary relation symbol holds of a pair exactly when it is `R₀` and
`r` holds of the pair. -/
@[simp]
theorem relMap_relStructure (R₀ R : L.Relations 2) {M : Type*} [Nonempty (L.Structure M)]
    (r : M → M → Prop) (xs : Fin 2 → M) :
    @Structure.RelMap L M (relStructure R₀ r) 2 R xs ↔ R = R₀ ∧ r (xs 0) (xs 1) :=
  Iff.rfl

/-- In `relStructure R₀ r`, the symbol `R₀` is interpreted by `r`. -/
theorem relMap_relStructure_self (R₀ : L.Relations 2) {M : Type*} [Nonempty (L.Structure M)]
    (r : M → M → Prop) (x y : M) :
    @Structure.RelMap L M (relStructure R₀ r) 2 R₀ ![x, y] ↔ r x y := by
  simp

/-- In `relStructure R₀ r`, every relation symbol of arity other than `2` is empty. -/
@[simp]
theorem not_relMap_relStructure_of_ne (R₀ : L.Relations 2) {M : Type*} [Nonempty (L.Structure M)]
    (r : M → M → Prop) {n : ℕ} (hn : n ≠ 2) (R : L.Relations n) (xs : Fin n → M) :
    ¬ @Structure.RelMap L M (relStructure R₀ r) n R xs := by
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
