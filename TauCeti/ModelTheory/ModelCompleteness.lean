/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.TFAE
public import TauCeti.ModelTheory.QuantifierElimination.Models
import TauCeti.ModelTheory.Satisfiability
import TauCeti.ModelTheory.Semantics

/-!
# Model completeness and Robinson's test

A theory `T` is model complete (`FirstOrder.Language.Theory.IsModelComplete`) when every embedding
between nonempty models of `T` is elementary. Model completeness is the weakening of quantifier
elimination that survives in the theories of fields met in practice when the language has no
symbols beyond those of rings, such as real closed fields and `p`-adically closed fields.

The main results are the two preservation theorems and Robinson's test.

* **Preservation theorems.** A formula `φ` is equivalent over `T` to an existential formula exactly
  when it passes up along embeddings between models of `T`
  (`FirstOrder.Language.Theory.exists_isExistential_iff_realize_of_embeddings`), and to a universal
  formula exactly when it passes down
  (`FirstOrder.Language.Theory.exists_isUniversal_iff_realize_of_embeddings`, the Łoś–Tarski
  theorem relative to `T`). The proof is by compactness: if `φ` holds at `x` in a
  model `M`, then `¬φ(x)` together with `T` and the quantifier-free diagram of `M` has no model, so
  a finite part of the diagram forces `φ`; existentially quantifying the elements of `M` it
  mentions gives an existential formula that holds at `x` and implies `φ`, and a second use of
  compactness bounds the number of such formulas needed. The equivalents produced are in normal
  form: a block of quantifiers over finitely many variables (`FirstOrder.Language.Formula.iExs`,
  `FirstOrder.Language.Formula.iAlls`) in front of a quantifier-free formula. See Tent–Ziegler,
  *A Course in Model Theory*, §3.1, for these preservation theorems.
* **Robinson's test** (`FirstOrder.Language.Theory.isModelComplete_tfae`; Tent–Ziegler, *A Course
  in Model Theory*, Lemma 3.2.7; Marker, *Model Theory: An Introduction*, Exercise 3.4.12). The
  following are equivalent: `T` is model complete; existential formulas with parameters from `M`
  pass down along every embedding `M ↪ N` of models of `T`; every formula is equivalent over `T`
  to an existential formula; every formula is equivalent over `T` to a universal formula. The
  passage from the second condition to the first proves elementarity by induction on formulas: at
  a quantifier, the embedding `M ↪ N` is completed to `M ↪ N ↪ K` with `K` a model of `T` and
  `M ↪ K` elementary, which exists by compactness because `M` is existentially closed in `N`.

Model completeness does not depend on the universe in which models are taken: a model complete
theory has existential and universal equivalents of every formula
(`FirstOrder.Language.Theory.IsModelComplete.exists_isExistential`,
`FirstOrder.Language.Theory.IsModelComplete.exists_isUniversal`), and so every embedding between
models of `T`, in any universe, is elementary
(`FirstOrder.Language.Theory.IsModelComplete.realize_embedding`, bundled as
`FirstOrder.Language.Theory.IsModelComplete.toElementaryEmbedding`).

Quantifier elimination implies model completeness
(`FirstOrder.Language.Theory.HasQuantifierElimination.isModelComplete`; Marker, Proposition 3.1.14),
and a model complete theory with a model embedding into every model is complete
(`FirstOrder.Language.Theory.IsModelComplete.isComplete_of_embedding`; Marker, Proposition 3.1.15).
-/

public section

universe u v w

namespace FirstOrder.Language.Theory

open Structure BoundedFormula

variable {L : Language.{u, v}} {T : L.Theory}

/-- A theory `T` is model complete if every embedding between nonempty models of `T` is
elementary. Models are taken in `Type (max u v)`, as for `FirstOrder.Language.Theory.IsComplete`;
`FirstOrder.Language.Theory.IsModelComplete.realize_embedding` extends the conclusion to models in
every universe. -/
def IsModelComplete (T : L.Theory) : Prop :=
  ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
    [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → M),
    φ.Realize (f ∘ x) ↔ φ.Realize x

/-- A map `z : M → N` satisfying at least the quantifier-free formulas that the identity satisfies
in `M` is an embedding. -/
private theorem exists_embedding_eq_of_isQF_realize {M N : Type*} [L.Structure M] [L.Structure N]
    {z : M → N} (h : ∀ ψ : L.Formula M, ψ.IsQF → ψ.Realize id → ψ.Realize z) :
    ∃ g : M ↪[L] N, ⇑g = z := by
  obtain ⟨g, hg⟩ := Substructure.exists_embedding_closure_range_of_isAtomic_realize_iff
    (v := (id : M → M)) (w := z) fun ψ hψ => ⟨h ψ hψ.isQF, fun hz => by_contra fun hid =>
      Formula.realize_not.1 (h ψ.not hψ.isQF.not (Formula.realize_not.2 hid)) hz⟩
  have htop : ⊤ ≤ Substructure.closure L (Set.range (id : M → M)) := by
    rw [Set.range_id, Substructure.closure_univ]
  exact ⟨g.comp ((Substructure.inclusion htop).comp Substructure.topEquiv.symm.toEmbedding),
    funext hg⟩

section Preservation

/-- A formula equivalent over `T` to an existential formula passes up along embeddings between
models of `T`. -/
private theorem Iff.realize_comp_of_isExistential {α : Type*} {φ ψ : L.Formula α}
    (h : φ ⇔[T] ψ) (hψ : ψ.IsExistential) {M N : Type*} [L.Structure M] [L.Structure N] [M ⊨ T]
    [N ⊨ T] [Nonempty M] (f : M ↪[L] N) {x : α → M} (hx : φ.Realize x) :
    φ.Realize (f ∘ x) :=
  haveI : Nonempty N := .map f ‹_›
  (h.realize_iff (M := N)).2 (hψ.realize_formula_of_embedding f ((h.realize_iff (M := M)).1 hx))

/-- A formula equivalent over `T` to a universal formula passes down along embeddings between
models of `T`. -/
private theorem Iff.realize_of_realize_comp_of_isUniversal {α : Type*} {φ ψ : L.Formula α}
    (h : φ ⇔[T] ψ) (hψ : ψ.IsUniversal) {M N : Type*} [L.Structure M] [L.Structure N] [M ⊨ T]
    [N ⊨ T] [Nonempty M] (f : M ↪[L] N) {x : α → M} (hx : φ.Realize (f ∘ x)) :
    φ.Realize x :=
  haveI : Nonempty N := .map f ‹_›
  (h.realize_iff (M := M)).2 (hψ.realize_formula_of_embedding f ((h.realize_iff (M := N)).1 hx))

/-- A quantifier-free formula `θ` with parameters from `M`, true in `M`, that forces `φ` at `x` in
every model of `T` gives a formula in existential normal form that holds at `x` and implies `φ`
in every model of `T`: it existentially quantifies the parameters of `θ`, tying those that are
values of `x` at free variables of `φ` to these variables. -/
private theorem exists_iExs_imp_of_isQF {α : Type w} {φ : L.Formula α} {M : Type (max u v w)}
    [L.Structure M] {x : α → M} {θ : L.Formula M} (hθ : θ.IsQF) (hθM : θ.Realize id)
    (hθφ : ∀ (N : ModelType.{u, v, max u v w} T) (z : M → N), θ.Realize z → φ.Realize (z ∘ x)) :
    ∃ (k : ℕ) (θ' : L.Formula (α ⊕ Fin k)), θ'.IsQF ∧ (θ'.iExs (Fin k)).Realize x ∧
      ∀ (N : ModelType.{u, v, max u v w} T) (y : α → N),
        (θ'.iExs (Fin k)).Realize y → φ.Realize y := by
  classical
  let S : Finset M := θ.freeVarFinset ∪ φ.freeVarFinset.image x
  have hxS (a : φ.freeVarFinset) : x a ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem x a.property)
  let r : θ.freeVarFinset → S := fun m => ⟨m, Finset.mem_union_left _ m.property⟩
  let χ : L.Formula (α ⊕ S) := Formula.relabel Sum.inr (θ.restrictFreeVar r) ⊓
    Formula.iInf fun a : φ.freeVarFinset =>
      Term.equal (var (Sum.inl a.val)) (var (Sum.inr ⟨x a, hxS a⟩))
  have hχ : χ.IsQF := isQF_inf_iff.2 ⟨(hθ.restrictFreeVar r).relabel _,
    IsQF.iInf fun a => (Formula.isAtomic_equal _ _).isQF⟩
  have hχ_iff {K : Type (max u v w)} [L.Structure K] (y : α → K) (w : S → K) :
      χ.Realize (Sum.elim y w) ↔ Formula.Realize (θ.restrictFreeVar r) w ∧
        ∀ a : φ.freeVarFinset, y a = w ⟨x a, hxS a⟩ := by
    simp [χ, Formula.realize_relabel, Function.comp_def]
  let e : S ≃ Fin S.card := S.equivFin
  refine ⟨S.card, χ.relabel (Sum.map id e), hχ.relabel _, ?_, fun N y hy => ?_⟩
  · rw [Formula.realize_iExs]
    refine ⟨Subtype.val ∘ e.symm, ?_⟩
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, Function.comp_assoc,
      e.symm_comp_self, Function.comp_id, hχ_iff]
    exact ⟨(realize_restrictFreeVar (f := r) id fun _ => rfl).2 hθM, fun _ => rfl⟩
  · obtain ⟨i, hi⟩ := Formula.realize_iExs.1 hy
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id, hχ_iff] at hi
    -- Extend the witnesses `i ∘ e` on `S` to all of `M`.
    let z : M → N := fun m => if h : m ∈ S then i (e ⟨m, h⟩) else Classical.arbitrary N
    have hz (m : M) (h : m ∈ S) : z m = i (e ⟨m, h⟩) := by simp [z, h]
    have hθz : θ.Realize z :=
      (realize_restrictFreeVar (f := r) (v := i ∘ e) z fun m => (hz m _).symm).1 hi.1
    refine (realize_congr_freeVarFinset (fun a ha => ?_) _).2 (hθφ N z hθz)
    exact (hi.2 ⟨a, ha⟩).trans (hz _ _).symm

/-- One step of the existential preservation theorem: if `φ` passes up along embeddings between
models of `T` and holds at `x` in a model `M`, then some formula in existential normal form holds
at `x` and implies `φ` in every model of `T`. -/
private theorem exists_iExs_imp_of_realize {α : Type w} {φ : L.Formula α}
    (hφ : ∀ {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) (x : α → M), φ.Realize x → φ.Realize (f ∘ x))
    {M : Type (max u v w)} [L.Structure M] [M ⊨ T] [Nonempty M] {x : α → M} (hx : φ.Realize x) :
    ∃ (k : ℕ) (θ : L.Formula (α ⊕ Fin k)), θ.IsQF ∧ (θ.iExs (Fin k)).Realize x ∧
      ∀ (N : ModelType.{u, v, max u v w} T) (y : α → N),
        (θ.iExs (Fin k)).Realize y → φ.Realize y := by
  -- A finite part `s` of the quantifier-free diagram of `M` forces `φ` at `x`: otherwise a model
  -- of the whole diagram and of `¬φ(x)` would be an extension of `M` in which `φ(x)` fails.
  obtain ⟨s, hs, hsφ⟩ : ∃ s : Finset (L.Formula M),
      ↑s ⊆ {ψ : L.Formula M | ψ.IsQF ∧ ψ.Realize id} ∧
      ∀ (N : ModelType.{u, v, max u v w} T) (z : M → N),
        (Formula.iInf fun ψ : s => (ψ : L.Formula M)).Realize z → φ.Realize (z ∘ x) := by
    by_contra! hne
    obtain ⟨N, z, hz⟩ := exists_modelType_forall_realize_insert (T := T) (φ.relabel x).not
      {ψ | ψ.IsQF ∧ ψ.Realize id} fun s hs => by
        obtain ⟨N, z, h₁, h₂⟩ := hne s hs
        exact ⟨N, z, Formula.realize_not.2 (by rwa [Formula.realize_relabel]), h₁⟩
    obtain ⟨g, hg⟩ := exists_embedding_eq_of_isQF_realize fun ψ hψ h =>
      hz ψ (Set.mem_insert_of_mem _ ⟨hψ, h⟩)
    have hnot := Formula.realize_not.1 (hz _ (Set.mem_insert _ _))
    rw [Formula.realize_relabel, ← hg] at hnot
    exact hnot (hφ g x hx)
  exact exists_iExs_imp_of_isQF (IsQF.iInf fun ψ => (hs ψ.property).1)
    (Formula.realize_iInf.2 fun ψ => (hs ψ.property).2) hsφ

/-- **Existential normal form from preservation.** A formula that passes up along embeddings
between models of `T` is equivalent over `T` to a formula in existential normal form. Compactness
reduces the formulas of `exists_iExs_imp_of_realize` to finitely many, and their disjunction is
again in existential normal form. -/
private theorem exists_iExs_iff_of_realize {α : Type w} {φ : L.Formula α}
    (hφ : ∀ {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) (x : α → M), φ.Realize x → φ.Realize (f ∘ x)) :
    ∃ (γ : Type (max u v w)) (_ : Finite γ) (θ : L.Formula (α ⊕ γ)), θ.IsQF ∧
      (φ ⇔[T] θ.iExs γ) := by
  classical
  -- The formulas in existential normal form that imply `φ` in every model of `T`.
  let Γ : Set (L.Formula α) := {χ | ∃ (k : ℕ) (θ : L.Formula (α ⊕ Fin k)), θ.IsQF ∧
    χ = θ.iExs (Fin k) ∧
      ∀ (N : ModelType.{u, v, max u v w} T) (y : α → N), χ.Realize y → φ.Realize y}
  -- Finitely many of them cover `φ`: otherwise `φ` holds somewhere where all of them fail.
  obtain ⟨s, hs, hsφ⟩ : ∃ s : Finset (L.Formula α), ↑s ⊆ Γ ∧
      ∀ (N : ModelType.{u, v, max u v w} T) (y : α → N), φ.Realize y → ∃ χ ∈ s, χ.Realize y := by
    by_contra! hne
    obtain ⟨M, x, hx⟩ := exists_modelType_forall_realize_insert (T := T) φ (Formula.not '' Γ)
      fun s hs => by
        obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
        obtain ⟨N, y, hφy, hty⟩ := hne t ht
        refine ⟨N, y, hφy, Formula.realize_iInf.2 fun ψ => ?_⟩
        obtain ⟨χ, hχ, hχψ⟩ := Finset.mem_image.1 ψ.property
        rw [← hχψ, Formula.realize_not]
        exact hty χ hχ
    obtain ⟨k, θ, hθ, hθx, hθφ⟩ :=
      exists_iExs_imp_of_realize @hφ (hx φ (Set.mem_insert _ _))
    exact Formula.realize_not.1 (hx _ (Set.mem_insert_of_mem _ ⟨_, ⟨k, θ, hθ, rfl, hθφ⟩, rfl⟩)) hθx
  choose k θ hθ hθeq hθφ using fun χ : s => hs χ.property
  -- The disjunction of the members of `s`, with disjoint blocks of quantified variables.
  let Θ : L.Formula (α ⊕ Σ χ : s, Fin (k χ)) :=
    Formula.iSup fun χ : s => (θ χ).relabel (Sum.map id (Sigma.mk χ))
  refine ⟨Σ χ : s, Fin (k χ), inferInstance, Θ, IsQF.iSup fun χ => (hθ χ).relabel _,
    fun N y xs => ?_⟩
  rw [Subsingleton.elim xs default]
  refine Formula.realize_iff.2 ⟨fun hφy => ?_, fun hy => ?_⟩
  · obtain ⟨χ, hχs, hχ⟩ := hsφ N y hφy
    rw [show χ = _ from hθeq ⟨χ, hχs⟩, Formula.realize_iExs] at hχ
    obtain ⟨i, hi⟩ := hχ
    refine Formula.realize_iExs.2 ⟨Sigma.uncurry (Function.update (fun _ _ => Classical.arbitrary N)
      ⟨χ, hχs⟩ i), Formula.realize_iSup.2 ⟨⟨χ, hχs⟩, ?_⟩⟩
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
    convert hi
    funext j
    simp [Sigma.uncurry]
  · obtain ⟨i, hi⟩ := Formula.realize_iExs.1 hy
    obtain ⟨χ, hχ⟩ := Formula.realize_iSup.1 hi
    rw [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id] at hχ
    exact hθφ χ N y (by rw [hθeq χ, Formula.realize_iExs]; exact ⟨_, hχ⟩)

/-- **The existential preservation theorem.** A formula is equivalent over `T` to an existential
formula exactly when it passes up along embeddings between models of `T`: whenever it holds at a
tuple of a model `M`, it holds at the image of that tuple in every model into which `M` embeds. -/
theorem exists_isExistential_iff_realize_of_embeddings {α : Type w} (φ : L.Formula α) :
    (∃ ψ : L.Formula α, ψ.IsExistential ∧ (φ ⇔[T] ψ)) ↔
      ∀ {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
        [Nonempty N] (f : M ↪[L] N) (x : α → M), φ.Realize x → φ.Realize (f ∘ x) := by
  refine ⟨fun ⟨ψ, hψ, hφψ⟩ M N _ _ _ _ _ _ f x hx => ?_, fun h => ?_⟩
  · exact hφψ.realize_comp_of_isExistential hψ f hx
  · obtain ⟨γ, _, θ, hθ, hφθ⟩ := exists_iExs_iff_of_realize @h
    exact ⟨_, hθ.isExistential_iExs, hφθ⟩

/-- Negating a formula in existential normal form gives one in universal normal form. -/
private theorem iff_iAlls_not_of_not_iff_iExs {α γ : Type*} [Finite γ] {φ : L.Formula α}
    {θ : L.Formula (α ⊕ γ)} (h : φ.not ⇔[T] θ.iExs γ) : φ ⇔[T] θ.not.iAlls γ := by
  intro N y xs
  rw [Subsingleton.elim xs default]
  refine Formula.realize_iff.2 ?_
  have := h.realize_iff (M := N) (v := y)
  rw [Formula.realize_not, Formula.realize_iExs] at this
  simp only [Formula.realize_iAlls, Formula.realize_not]
  rw [← not_exists, ← this, not_not]

/-- **The Łoś–Tarski preservation theorem**, relative to a theory. A formula is equivalent over
`T` to a universal formula exactly when it passes down along embeddings between models of `T`:
whenever it holds at the image of a tuple of `M` in a model into which `M` embeds, it holds at
that tuple in `M`. -/
theorem exists_isUniversal_iff_realize_of_embeddings {α : Type w} (φ : L.Formula α) :
    (∃ ψ : L.Formula α, ψ.IsUniversal ∧ (φ ⇔[T] ψ)) ↔
      ∀ {M N : Type (max u v w)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
        [Nonempty N] (f : M ↪[L] N) (x : α → M), φ.Realize (f ∘ x) → φ.Realize x := by
  refine ⟨fun ⟨ψ, hψ, hφψ⟩ M N _ _ _ _ _ _ f x hx => ?_, fun h => ?_⟩
  · exact hφψ.realize_of_realize_comp_of_isUniversal hψ f hx
  · -- The negation of `φ` passes up, so it has an existential equivalent.
    obtain ⟨γ, _, θ, hθ, hφθ⟩ := exists_iExs_iff_of_realize (T := T) (φ := φ.not)
      @fun _ _ _ _ _ _ _ _ f x hx => Formula.realize_not.2 fun hfx =>
        Formula.realize_not.1 hx (h f x hfx)
    exact ⟨_, hθ.not.isUniversal_iAlls, iff_iAlls_not_of_not_iff_iExs hφθ⟩

end Preservation

section Robinson

/-- If `M` is existentially closed in `N` along `f`, a quantifier-free formula satisfied by the
identity of `N` is satisfied by some map `N → M` that is a left inverse of `f`. -/
private theorem exists_comp_eq_id_realize
    (hT : ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ x : Fin n → M, φ.Realize (f ∘ x) → φ.Realize x)
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
    [Nonempty N] (f : M ↪[L] N) {θ : L.Formula N} (hθ : θ.IsQF) (hθN : θ.Realize id) :
    ∃ z : N → M, z ∘ f = id ∧ θ.Realize z := by
  classical
  -- Split the free variables of `θ` into parameters from `M` and variables to be quantified.
  let S := θ.freeVarFinset
  let A := {n : N // n ∈ S ∧ n ∈ Set.range f}
  let B := {n : N // n ∈ S ∧ n ∉ Set.range f}
  have : Finite A := Finite.of_injective (fun a : A => (⟨a.val, a.property.1⟩ : S))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  have : Finite B := Finite.of_injective (fun b : B => (⟨b.val, b.property.1⟩ : S))
    fun _ _ h => Subtype.ext (Subtype.mk.inj h)
  obtain ⟨p, ⟨eA⟩⟩ := Finite.exists_equiv_fin A
  let r : S → Fin p ⊕ B := fun a =>
    if h : a.val ∈ Set.range f then .inl (eA ⟨a.val, a.property, h⟩)
    else .inr ⟨a.val, a.property, h⟩
  let θ' : L.Formula (Fin p ⊕ B) := θ.restrictFreeVar r
  let x : Fin p → M := fun i => Function.invFun f (eA.symm i).val
  have hN : (θ'.iExs B).Realize (f ∘ x) := by
    refine Formula.realize_iExs.2
      ⟨Subtype.val, (realize_restrictFreeVar (f := r) id fun a => ?_).2 hθN⟩
    by_cases h : a.val ∈ Set.range f
    · simpa [r, x, Set.mem_range.1 h] using Function.invFun_eq h
    · simp [r, Set.mem_range.not.1 h]
  obtain ⟨ys, hys⟩ := Formula.realize_iExs.1
    (hT f _ (hθ.restrictFreeVar r).isExistential_iExs x hN)
  let z : N → M := fun n => if h : n ∈ S ∧ n ∉ Set.range f then ys ⟨n, h⟩ else Function.invFun f n
  refine ⟨z, funext fun m => ?_,
    (realize_restrictFreeVar (f := r) (v := Sum.elim x ys) z fun a => ?_).1 hys⟩
  · simpa [z] using Function.leftInverse_invFun f.injective m
  · by_cases h : a.val ∈ Set.range f
    · simp [r, z, x, Set.mem_range.1 h]
    · simp [r, z, Set.mem_range.not.1 h]

/-- **Amalgamation over an existentially closed embedding.** If `M` is existentially closed in `N`
along `f`, then `f` extends to `M ↪ N ↪ K` with `K` a model of `T` and the composite elementary.
This is the compactness argument behind Robinson's test. -/
private theorem exists_embedding_realize_comp
    (hT : ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ x : Fin n → M, φ.Realize (f ∘ x) → φ.Realize x)
    {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
    [Nonempty N] (f : M ↪[L] N) :
    ∃ (K : ModelType.{u, v, max u v} T) (g : N ↪[L] K),
      ∀ χ : L.Formula M, χ.Realize id → χ.Realize (g ∘ f) := by
  classical
  -- A model of the quantifier-free diagram of `N` and of the elementary diagram of `M`.
  obtain ⟨K, z, hz⟩ := exists_modelType_forall_realize_of_finset (T := T)
    ({ψ : L.Formula N | ψ.IsQF ∧ ψ.Realize id} ∪ Formula.relabel f '' {χ | χ.Realize id})
    fun s hs => by
      let θ := Formula.iInf fun ψ : {ψ : s // ψ.val.IsQF ∧ ψ.val.Realize id} =>
        (ψ.val.val : L.Formula N)
      obtain ⟨y, hyf, hy⟩ := exists_comp_eq_id_realize @hT f (θ := θ)
        (IsQF.iInf fun ψ => ψ.property.1) (Formula.realize_iInf.2 fun ψ => ψ.property.2)
      refine ⟨ModelType.of T M, y, fun ψ hψ => ?_⟩
      rcases hs hψ with h | ⟨χ, hχ, rfl⟩
      · exact Formula.realize_iInf.1 hy ⟨⟨ψ, hψ⟩, h⟩
      · have hχy : χ.Realize (y ∘ f) := by rw [hyf]; exact hχ
        exact Formula.realize_relabel.2 hχy
  obtain ⟨g, hg⟩ := exists_embedding_eq_of_isQF_realize fun ψ hψ h => hz ψ (Or.inl ⟨hψ, h⟩)
  refine ⟨K, g, fun χ hχ => ?_⟩
  have := hz _ (Or.inr ⟨χ, hχ, rfl⟩)
  rwa [Formula.realize_relabel, ← hg] at this

/-- Under the hypothesis of Robinson's test, every embedding between models of `T` in
`Type (max u v)` preserves and reflects every bounded formula. -/
private theorem realize_embedding_of_existentiallyClosed
    (hT : ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ x : Fin n → M, φ.Realize (f ∘ x) → φ.Realize x)
    {α : Type*} {n : ℕ} (φ : L.BoundedFormula α n) :
    ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) (v : α → M) (xs : Fin n → M),
      φ.Realize (f ∘ v) (f ∘ xs) ↔ φ.Realize v xs := by
  induction φ with
  | falsum => exact fun _ _ _ => Iff.rfl
  | equal t₁ t₂ => exact fun f _ _ => (IsAtomic.equal t₁ t₂).isQF.realize_embedding f
  | rel R ts => exact fun f _ _ => (IsAtomic.rel R ts).isQF.realize_embedding f
  | imp φ ψ ihφ ihψ => exact fun f v xs => imp_congr (ihφ f v xs) (ihψ f v xs)
  | all φ ih =>
    intro M N _ _ _ _ _ _ f v xs
    simp only [realize_all]
    refine ⟨fun h a => ?_, fun h b => by_contra fun hb => ?_⟩
    · rw [← ih f, Fin.comp_snoc]
      exact h (f a)
    -- If `φ` failed at `b`, it would fail at the image of `b` in an amalgam `K` in which `M` is
    -- elementary, and so fail at some element of `M`.
    obtain ⟨K, g, hg⟩ := exists_embedding_realize_comp @hT f
    have hK := hg ((φ.all).toFormula.relabel (Sum.elim v xs)) <| by
      rw [Formula.realize_relabel, realize_toFormula]
      exact realize_all.2 h
    rw [Formula.realize_relabel, realize_toFormula, realize_all] at hK
    refine hb ((ih g _ _).1 ?_)
    rw [Fin.comp_snoc]
    simpa only [Function.comp_assoc, Sum.elim_comp_inl, Sum.elim_comp_inr] using hK (g b)

/-- **Robinson's test** (Tent–Ziegler, *A Course in Model Theory*, Lemma 3.2.7; Marker, *Model
Theory: An Introduction*, Exercise 3.4.12). The following are equivalent:
1. `T` is model complete;
2. for every embedding `f : M ↪ N` of models of `T`, an existential formula with parameters from
   `M` that holds in `N` holds in `M`;
3. every formula is equivalent over `T` to an existential formula;
4. every formula is equivalent over `T` to a universal formula. -/
theorem isModelComplete_tfae : List.TFAE [
    T.IsModelComplete,
    ∀ {M N : Type (max u v)} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]
      [Nonempty N] (f : M ↪[L] N) {n : ℕ} (φ : L.Formula (Fin n)), φ.IsExistential →
      ∀ x : Fin n → M, φ.Realize (f ∘ x) → φ.Realize x,
    ∀ {n : ℕ} (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsExistential ∧ (φ ⇔[T] ψ),
    ∀ {n : ℕ} (φ : L.Formula (Fin n)), ∃ ψ : L.Formula (Fin n), ψ.IsUniversal ∧ (φ ⇔[T] ψ)] := by
  tfae_have 1 → 2 := fun h => @fun _ _ _ _ _ _ _ _ f _ φ _ x => (h f φ x).1
  tfae_have 2 → 1 := by
    intro h M N _ _ _ _ _ _ f n φ x
    have := realize_embedding_of_existentiallyClosed @h φ f x default
    rwa [Subsingleton.elim (f ∘ default) default] at this
  tfae_have 1 → 3 := fun h _ φ => (exists_isExistential_iff_realize_of_embeddings φ).2
    @fun _ _ _ _ _ _ _ _ f x => (h f φ x).2
  tfae_have 1 → 4 := fun h _ φ => (exists_isUniversal_iff_realize_of_embeddings φ).2
    @fun _ _ _ _ _ _ _ _ f x => (h f φ x).1
  tfae_have 3 → 1 := by
    intro h M N _ _ _ _ _ _ f n φ x
    obtain ⟨ψ, hψ, hφψ⟩ := h φ
    obtain ⟨χ, hχ, hφχ⟩ := h φ.not
    exact ⟨fun hfx => by_contra fun hx => Formula.realize_not.1
      (hφχ.realize_comp_of_isExistential hχ f (Formula.realize_not.2 hx)) hfx,
      hφψ.realize_comp_of_isExistential hψ f⟩
  tfae_have 4 → 1 := by
    intro h M N _ _ _ _ _ _ f n φ x
    obtain ⟨ψ, hψ, hφψ⟩ := h φ
    obtain ⟨χ, hχ, hφχ⟩ := h φ.not
    exact ⟨hφψ.realize_of_realize_comp_of_isUniversal hψ f, fun hx => by_contra fun hfx =>
      Formula.realize_not.1 (hφχ.realize_of_realize_comp_of_isUniversal hχ f
        (Formula.realize_not.2 hfx)) hx⟩
  tfae_finish

end Robinson

namespace IsModelComplete

/-- A model complete theory is model complete for every larger theory, such as the union of `T`
with further sentences. -/
theorem mono {T' : L.Theory} (h : T.IsModelComplete) (hT : T ⊆ T') : T'.IsModelComplete :=
  by
  intro M N _ _ hM hN _ _ f n φ x
  have := hM.mono hT
  have := hN.mono hT
  exact h f φ x

/-- Over a model complete theory, every formula has an equivalent in existential normal form. The
free variables of `φ` are first restricted to the finitely many that occur, so that the
preservation theorem applies to models in `Type (max u v)`. -/
private theorem exists_iExs_iff (h : T.IsModelComplete) {α : Type w} (φ : L.Formula α) :
    ∃ (γ : Type (max u v)) (_ : Finite γ) (θ : L.Formula (α ⊕ γ)), θ.IsQF ∧
      (φ ⇔[T] θ.iExs γ) := by
  classical
  let e := φ.freeVarFinset.equivFin
  let g : Fin φ.freeVarFinset.card → α := fun i => (e.symm i).val
  let φ' : L.Formula (Fin φ.freeVarFinset.card) := φ.restrictFreeVar e
  have hφ' {K : Type (max u v w)} [L.Structure K] (y : α → K) : φ'.Realize (y ∘ g) ↔ φ.Realize y :=
    realize_restrictFreeVar y fun a => by simp [g]
  obtain ⟨γ, _, θ, hθ, hφθ⟩ := exists_iExs_iff_of_realize (T := T) (φ := φ')
    @fun _ _ _ _ _ _ _ _ f x => (h f φ' x).2
  refine ⟨γ, inferInstance, θ.relabel (Sum.map g id), hθ.relabel _, fun N y xs => ?_⟩
  rw [Subsingleton.elim xs default]
  refine Formula.realize_iff.2 ?_
  rw [← hφ', hφθ.realize_iff, Formula.realize_iExs, Formula.realize_iExs]
  simp only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]

/-- Over a model complete theory, every formula is equivalent to an existential formula. -/
theorem exists_isExistential (h : T.IsModelComplete) {α : Type w} (φ : L.Formula α) :
    ∃ ψ : L.Formula α, ψ.IsExistential ∧ (φ ⇔[T] ψ) :=
  let ⟨_, _, _, hθ, hφθ⟩ := h.exists_iExs_iff φ
  ⟨_, hθ.isExistential_iExs, hφθ⟩

/-- Over a model complete theory, every formula is equivalent to a universal formula. -/
theorem exists_isUniversal (h : T.IsModelComplete) {α : Type w} (φ : L.Formula α) :
    ∃ ψ : L.Formula α, ψ.IsUniversal ∧ (φ ⇔[T] ψ) :=
  let ⟨_, _, _, hθ, hφθ⟩ := h.exists_iExs_iff φ.not
  ⟨_, hθ.not.isUniversal_iAlls, iff_iAlls_not_of_not_iff_iExs hφθ⟩

section Embedding

variable {M N : Type*} [L.Structure M] [L.Structure N] [M ⊨ T] [N ⊨ T] [Nonempty M]

/-- Every embedding between nonempty models of a model complete theory, in any universes,
preserves and reflects every formula. -/
theorem realize_embedding (h : T.IsModelComplete) (f : M ↪[L] N) {α : Type*} (φ : L.Formula α)
    (x : α → M) : φ.Realize (f ∘ x) ↔ φ.Realize x := by
  obtain ⟨ψ, hψ, hφψ⟩ := h.exists_isExistential φ
  obtain ⟨χ, hχ, hφχ⟩ := h.exists_isUniversal φ
  exact ⟨hφχ.realize_of_realize_comp_of_isUniversal hχ f, hφψ.realize_comp_of_isExistential hψ f⟩

/-- An embedding between models of a model complete theory, as an elementary embedding. -/
def toElementaryEmbedding (h : T.IsModelComplete) (f : M ↪[L] N) : M ↪ₑ[L] N :=
  ⟨f, fun _ φ x => h.realize_embedding f φ x⟩

@[simp]
theorem coe_toElementaryEmbedding (h : T.IsModelComplete) (f : M ↪[L] N) :
    ⇑(h.toElementaryEmbedding f) = f :=
  (rfl)

@[simp]
theorem toElementaryEmbedding_toEmbedding (h : T.IsModelComplete) (f : M ↪[L] N) :
    (h.toElementaryEmbedding f).toEmbedding = f :=
  (rfl)

end Embedding

/-- **Completeness from model completeness** (Marker, *Model Theory: An Introduction*,
Proposition 3.1.15). A model complete theory is complete if it has a model `A` embedding into every
model: every model is then an elementary extension of `A`. -/
theorem isComplete_of_embedding (h : T.IsModelComplete) (A : Type*) [L.Structure A] [A ⊨ T]
    [Nonempty A]
    (hA : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M], Nonempty (A ↪[L] M)) :
    T.IsComplete := by
  refine IsComplete.isComplete_iff_models_elementarily_equivalent.2
    ⟨Model.isSatisfiable A, fun M N => ?_⟩
  obtain ⟨f⟩ := hA M
  obtain ⟨g⟩ := hA N
  exact (h.toElementaryEmbedding f).elementarilyEquivalent.symm.trans
    (h.toElementaryEmbedding g).elementarilyEquivalent

end IsModelComplete

/-- **Quantifier elimination implies model completeness** (Marker, *Model Theory: An
Introduction*, Proposition 3.1.14). -/
theorem HasQuantifierElimination.isModelComplete (h : HasQuantifierElimination.{w} T) :
    T.IsModelComplete := by
  intro M N _ _ _ _ _ _ f n φ x
  exact h.realize_embedding f φ x

end FirstOrder.Language.Theory
