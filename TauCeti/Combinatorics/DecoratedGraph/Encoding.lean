/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.DecoratedGraph.Basic
public import Mathlib.ModelTheory.Basic
import TauCeti.Data.ZMod.Cast

/-!
# Decorated graphs as relational first-order structures

A decorated graph records, at each finite vertex, its level and unit and the labels into it from
the two infinite vertices, and at each ordered pair of finite vertices a label. All of this is
finite data, so it is described by countably many relation symbols: for each level `n` and each
`a ∈ ℤ/ℓ^n`, a unary symbol for "`f(v) = n` and `g(v) = a`", and likewise for the labels. This file
makes the finite vertices of a decorated graph a structure in that countable relational language,
so that Mathlib's model theory, and in particular its back-and-forth arguments, apply to decorated
graphs.

## Main definitions

* `TauCeti.DecoratedGraph.language ℓ`: the countable relational language of decorated graphs at the
  prime `ℓ`, with relation symbols `TauCeti.DecoratedGraph.Rel ℓ`.
* `TauCeti.DecoratedGraph.toStructure Φ`: the finite vertices of `Φ` as a structure in this
  language.
* `TauCeti.DecoratedGraph.SameDecorations Φ Ψ e e'`: two maps into the vertices of `Φ` and `Ψ`
  carry the same levels, units and labels.
* `TauCeti.DecoratedGraph.Iso.toLanguageEquiv`: isomorphisms of decorated graphs are the
  equivalences of the encoded structures, by the same underlying bijection.

## Main results

* `TauCeti.DecoratedGraph.sameDecorations_iff_relMap`: two maps carry the same decorations exactly
  when they satisfy the same relations.
* `TauCeti.DecoratedGraph.sameDecorations_of_hom`: a homomorphism of encoded structures preserves
  all decorations; `TauCeti.DecoratedGraph.SameDecorations.toEmbedding` builds embeddings from
  injective maps that preserve the decorations.
* `TauCeti.DecoratedGraph.nonempty_iso_iff`: two decorated graphs are isomorphic exactly when the
  encoded structures are equivalent.

The language is relational, so every set of vertices is a substructure and the finitely generated
substructures are the finite sets of vertices
(Mathlib's `FirstOrder.Language.Substructure.fg_iff_finite`).
The finitely generated partial equivalences between encoded structures are thus the bijections
between finite sets of vertices that preserve all decorations among them.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Definitions 2.1 and 3.1, and the back-and-forth arguments of Theorems 2.6
  and 3.8, which this encoding lets Mathlib's model theory carry out.
-/

public section

namespace TauCeti

namespace DecoratedGraph

open FirstOrder Language Structure

variable (ℓ : ℕ) in
/-- The relation symbols of the language of decorated graphs, indexed by arity. A level `n` stands
for a finite level and `a ∈ ℤ/ℓ^n` for a decoration at that level. -/
inductive Rel : ℕ → Type
  /-- `f(v) = n`. -/
  | level (n : ℕ) : Rel 1
  /-- `f(v) = n` and `g(v) = a`. -/
  | gen (n : ℕ) (a : ZMod (ℓ ^ n)) : Rel 1
  /-- `f(v) = n` and `λ(v_ℓ(1), v) = a`. -/
  | labelOne (n : ℕ) (a : ZMod (ℓ ^ n)) : Rel 1
  /-- `f(v) = n` and `λ(v_ℓ(2), v) = a`. -/
  | labelTwo (n : ℕ) (a : ZMod (ℓ ^ n)) : Rel 1
  /-- `min(f(v), f(w)) = n` and `λ(v, w) = a`. -/
  | label (n : ℕ) (a : ZMod (ℓ ^ n)) : Rel 2

variable (ℓ : ℕ) in
/-- The **language of decorated graphs** at `ℓ`: relational, with the relation symbols
`TauCeti.DecoratedGraph.Rel ℓ`. -/
abbrev language : Language := ⟨fun _ => Empty, Rel ℓ⟩

variable {ℓ : ℕ}

instance : (language ℓ).IsRelational := fun _ => inferInstanceAs (IsEmpty Empty)

/-- The language of decorated graphs is countable. -/
instance : Countable (language ℓ).Symbols := by
  have (k : ℕ) : Countable (ZMod k) := ZMod.intCast_surjective.countable
  have hR : Countable (Σ n, (language ℓ).Relations n) := by
    let f : (Σ n, Rel ℓ n) → Fin 5 × Σ n, ZMod (ℓ ^ n)
      | ⟨_, .level n⟩ => (0, ⟨n, 0⟩)
      | ⟨_, .gen n a⟩ => (1, ⟨n, a⟩)
      | ⟨_, .labelOne n a⟩ => (2, ⟨n, a⟩)
      | ⟨_, .labelTwo n a⟩ => (3, ⟨n, a⟩)
      | ⟨_, .label n a⟩ => (4, ⟨n, a⟩)
    refine Function.Injective.countable (f := f) ?_
    rintro ⟨_, _ | _ | _ | _ | _⟩ ⟨_, _ | _ | _ | _ | _⟩ h <;>
      simp only [f, Prod.mk.injEq, Sigma.mk.injEq] at h <;> grind
  have hF : Countable (Σ n, (language ℓ).Functions n) :=
    inferInstanceAs (Countable (Σ _ : ℕ, Empty))
  exact inferInstanceAs
    (Countable ((Σ n, (language ℓ).Functions n) ⊕ Σ n, (language ℓ).Relations n))

variable [Fact ℓ.Prime] {L : LogNormalization ℓ} {V W : Type*} {level : V → ℕ} {level' : W → ℕ}

/-- The finite vertices of a decorated graph `Φ` as a structure in the language of decorated graphs:
each relation symbol holds of the vertices whose decorations it names. -/
@[instance_reducible]
def toStructure (Φ : DecoratedGraph ℓ L V level) : (language ℓ).Structure V where
  funMap {_} f := Empty.elim f
  RelMap {_} r x :=
    match r with
    | .level n => level (x 0) = n
    | .gen n a => level (x 0) = n ∧ ((Φ.gen (x 0) : ZMod (ℓ ^ level (x 0))).cast : ZMod (ℓ ^ n)) = a
    | .labelOne n a => level (x 0) = n ∧ ((Φ.labelOne (x 0)).cast : ZMod (ℓ ^ n)) = a
    | .labelTwo n a => level (x 0) = n ∧ ((Φ.labelTwo (x 0)).cast : ZMod (ℓ ^ n)) = a
    | .label n a => min (level (x 0)) (level (x 1)) = n ∧
        ((Φ.label (x 0) (x 1)).cast : ZMod (ℓ ^ n)) = a

section toStructure

variable (Φ : DecoratedGraph ℓ L V level)

@[simp]
theorem relMap_level (n : ℕ) (x : Fin 1 → V) :
    @RelMap (language ℓ) V Φ.toStructure 1 (Rel.level n) x ↔ level (x 0) = n :=
  Iff.rfl

@[simp]
theorem relMap_gen (n : ℕ) (a : ZMod (ℓ ^ n)) (x : Fin 1 → V) :
    @RelMap (language ℓ) V Φ.toStructure 1 (Rel.gen n a) x ↔
      level (x 0) = n ∧ ((Φ.gen (x 0) : ZMod (ℓ ^ level (x 0))).cast : ZMod (ℓ ^ n)) = a :=
  Iff.rfl

@[simp]
theorem relMap_labelOne (n : ℕ) (a : ZMod (ℓ ^ n)) (x : Fin 1 → V) :
    @RelMap (language ℓ) V Φ.toStructure 1 (Rel.labelOne n a) x ↔
      level (x 0) = n ∧ ((Φ.labelOne (x 0)).cast : ZMod (ℓ ^ n)) = a :=
  Iff.rfl

@[simp]
theorem relMap_labelTwo (n : ℕ) (a : ZMod (ℓ ^ n)) (x : Fin 1 → V) :
    @RelMap (language ℓ) V Φ.toStructure 1 (Rel.labelTwo n a) x ↔
      level (x 0) = n ∧ ((Φ.labelTwo (x 0)).cast : ZMod (ℓ ^ n)) = a :=
  Iff.rfl

@[simp]
theorem relMap_label (n : ℕ) (a : ZMod (ℓ ^ n)) (x : Fin 2 → V) :
    @RelMap (language ℓ) V Φ.toStructure 2 (Rel.label n a) x ↔
      min (level (x 0)) (level (x 1)) = n ∧ ((Φ.label (x 0) (x 1)).cast : ZMod (ℓ ^ n)) = a :=
  Iff.rfl

end toStructure

/-! ### Maps carrying the same decorations -/

/-- Two maps `e : X → V` and `e' : X → W` **carry the same decorations** from `Φ` and `Ψ`: at each
point of `X` they have the same level, unit and labels from the two infinite vertices, and at each
pair of points the same label. Values at equal levels are compared through their canonical
representatives. -/
structure SameDecorations (Φ : DecoratedGraph ℓ L V level) (Ψ : DecoratedGraph ℓ L W level')
    {X : Type*} (e : X → V) (e' : X → W) : Prop where
  level_eq (x : X) : level (e x) = level' (e' x)
  val_gen_eq (x : X) :
    (Φ.gen (e x) : ZMod (ℓ ^ level (e x))).val = (Ψ.gen (e' x) : ZMod (ℓ ^ level' (e' x))).val
  val_labelOne_eq (x : X) : (Φ.labelOne (e x)).val = (Ψ.labelOne (e' x)).val
  val_labelTwo_eq (x : X) : (Φ.labelTwo (e x)).val = (Ψ.labelTwo (e' x)).val
  val_label_eq (x y : X) : (Φ.label (e x) (e y)).val = (Ψ.label (e' x) (e' y)).val

variable {Φ : DecoratedGraph ℓ L V level} {Ψ : DecoratedGraph ℓ L W level'} {X : Type*}
  {e : X → V} {e' : X → W}

namespace SameDecorations

/-- Any map carries the same decorations as itself. -/
@[refl]
theorem refl (Φ : DecoratedGraph ℓ L V level) (e : X → V) : SameDecorations Φ Φ e e :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem symm (h : SameDecorations Φ Ψ e e') : SameDecorations Ψ Φ e' e where
  level_eq x := (h.level_eq x).symm
  val_gen_eq x := (h.val_gen_eq x).symm
  val_labelOne_eq x := (h.val_labelOne_eq x).symm
  val_labelTwo_eq x := (h.val_labelTwo_eq x).symm
  val_label_eq x y := (h.val_label_eq x y).symm

/-- Carrying the same decorations is transitive, across three decorated graphs. -/
theorem trans {U : Type*} {level'' : U → ℕ} {Ξ : DecoratedGraph ℓ L U level''} {e'' : X → U}
    (h : SameDecorations Φ Ψ e e') (h' : SameDecorations Ψ Ξ e' e'') :
    SameDecorations Φ Ξ e e'' where
  level_eq x := (h.level_eq x).trans (h'.level_eq x)
  val_gen_eq x := (h.val_gen_eq x).trans (h'.val_gen_eq x)
  val_labelOne_eq x := (h.val_labelOne_eq x).trans (h'.val_labelOne_eq x)
  val_labelTwo_eq x := (h.val_labelTwo_eq x).trans (h'.val_labelTwo_eq x)
  val_label_eq x y := (h.val_label_eq x y).trans (h'.val_label_eq x y)

/-- Maps carrying the same decorations still do so after precomposition. -/
theorem comp (h : SameDecorations Φ Ψ e e') {Y : Type*} (k : Y → X) :
    SameDecorations Φ Ψ (e ∘ k) (e' ∘ k) where
  level_eq y := h.level_eq (k y)
  val_gen_eq y := h.val_gen_eq (k y)
  val_labelOne_eq y := h.val_labelOne_eq (k y)
  val_labelTwo_eq y := h.val_labelTwo_eq (k y)
  val_label_eq y z := h.val_label_eq (k y) (k z)

/-- Maps carrying the same decorations satisfy the same relations of the encoded structures. -/
theorem relMap_iff (h : SameDecorations Φ Ψ e e') {n : ℕ} (r : (language ℓ).Relations n)
    (x : Fin n → X) :
    @RelMap (language ℓ) V Φ.toStructure n r (e ∘ x) ↔
      @RelMap (language ℓ) W Ψ.toStructure n r (e' ∘ x) := by
  cases r with
  | level m => simp only [relMap_level, Function.comp_apply, h.level_eq]
  | gen m a =>
    simp only [relMap_gen, Function.comp_apply, ZMod.cast_eq_val, h.val_gen_eq, h.level_eq]
  | labelOne m a =>
    simp only [relMap_labelOne, Function.comp_apply, ZMod.cast_eq_val, h.val_labelOne_eq,
      h.level_eq]
  | labelTwo m a =>
    simp only [relMap_labelTwo, Function.comp_apply, ZMod.cast_eq_val, h.val_labelTwo_eq,
      h.level_eq]
  | label m a =>
    simp only [relMap_label, Function.comp_apply, ZMod.cast_eq_val, h.val_label_eq, h.level_eq]

/-- Two maps carry the same decorations as soon as every relation satisfied along `e'` is
satisfied along `e`. -/
theorem of_relMap_imp
    (h : ∀ {n : ℕ} (r : (language ℓ).Relations n) (x : Fin n → X),
      @RelMap (language ℓ) W Ψ.toStructure n r (e' ∘ x) →
        @RelMap (language ℓ) V Φ.toStructure n r (e ∘ x)) :
    SameDecorations Φ Ψ e e' := by
  -- Each decoration along `e'` is named by a relation symbol.
  have hl (x : X) : level (e x) = level' (e' x) :=
    (relMap_level Φ _ _).1 (h (Rel.level (level' (e' x))) ![x] rfl)
  refine ⟨hl, fun x => ?_, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · exact ZMod.val_eq_val_of_cast_eq (by rw [hl])
      ((relMap_gen Φ _ _ _).1 (h (Rel.gen _ (Ψ.gen (e' x) : ZMod (ℓ ^ level' (e' x)))) ![x]
        ⟨rfl, ZMod.cast_id _ _⟩)).2
  · exact ZMod.val_eq_val_of_cast_eq (by rw [hl])
      ((relMap_labelOne Φ _ _ _).1 (h (Rel.labelOne _ (Ψ.labelOne (e' x))) ![x]
        ⟨rfl, ZMod.cast_id _ _⟩)).2
  · exact ZMod.val_eq_val_of_cast_eq (by rw [hl])
      ((relMap_labelTwo Φ _ _ _).1 (h (Rel.labelTwo _ (Ψ.labelTwo (e' x))) ![x]
        ⟨rfl, ZMod.cast_id _ _⟩)).2
  · exact ZMod.val_eq_val_of_cast_eq (by rw [hl, hl])
      ((relMap_label Φ _ _ _).1 (h (Rel.label _ (Ψ.label (e' x) (e' y))) ![x, y]
        ⟨rfl, ZMod.cast_id _ _⟩)).2

end SameDecorations

/-- Two maps **carry the same decorations exactly when they satisfy the same relations** of the
encoded structures. -/
theorem sameDecorations_iff_relMap :
    SameDecorations Φ Ψ e e' ↔ ∀ {n : ℕ} (r : (language ℓ).Relations n) (x : Fin n → X),
      @RelMap (language ℓ) V Φ.toStructure n r (e ∘ x) ↔
        @RelMap (language ℓ) W Ψ.toStructure n r (e' ∘ x) :=
  ⟨fun h _ r x => h.relMap_iff r x, fun h => .of_relMap_imp fun r x => (h r x).2⟩

/-- A **homomorphism `f : M → V` and an embedding `g : M → W`** from the same structure `M` into the
encodings of `Φ` and `Ψ` carry the same decorations. In particular, taking `g` to be the identity,
a homomorphism of encoded structures preserves all decorations. -/
theorem sameDecorations_of_hom {M : Type*} [(language ℓ).Structure M]
    (f : @Hom (language ℓ) M V _ Φ.toStructure) (g : @Embedding (language ℓ) M W _ Ψ.toStructure) :
    SameDecorations Φ Ψ f g :=
  -- `g` reflects the relations that `f` preserves.
  .of_relMap_imp fun r x hx =>
    @Hom.map_rel _ _ _ _ Φ.toStructure f _ r x (by
      let := Ψ.toStructure
      exact (g.map_rel r x).1 hx)

/-- An **injective map `f` carrying the same decorations as an embedding `g`** of encoded
structures is an embedding. -/
def SameDecorations.toEmbedding {M : Type*} [(language ℓ).Structure M] {f : M → V}
    {g : @Embedding (language ℓ) M W _ Ψ.toStructure} (h : SameDecorations Φ Ψ f g)
    (hf : Function.Injective f) : @Embedding (language ℓ) M V _ Φ.toStructure :=
  letI := Φ.toStructure
  letI := Ψ.toStructure
  { toFun := f
    inj' := hf
    map_fun' := fun r => Empty.elim r
    map_rel' := fun r x => (h.relMap_iff r x).trans (g.map_rel r x) }

@[simp]
theorem SameDecorations.coe_toEmbedding {M : Type*} [(language ℓ).Structure M] {f : M → V}
    {g : @Embedding (language ℓ) M W _ Ψ.toStructure} (h : SameDecorations Φ Ψ f g)
    (hf : Function.Injective f) : ⇑(h.toEmbedding hf) = f :=
  (rfl)

/-! ### Isomorphisms are equivalences of the encoded structures -/

/-- A decorated graph isomorphism `e` carries the decorations of `Ψ` back to those of `Φ`. -/
theorem Iso.sameDecorations (e : Iso Φ Ψ) : SameDecorations Ψ Φ e id where
  level_eq := e.level_apply
  val_gen_eq := e.val_gen_apply
  val_labelOne_eq := e.val_labelOne_apply
  val_labelTwo_eq := e.val_labelTwo_apply
  val_label_eq := e.val_label_apply

/-- **Isomorphisms of decorated graphs are the equivalences of the encoded structures**, by the same
underlying bijection of the finite vertices. -/
def Iso.toLanguageEquiv :
    Iso Φ Ψ ≃ @Language.Equiv (language ℓ) V W Φ.toStructure Ψ.toStructure :=
  letI := Φ.toStructure
  letI := Ψ.toStructure
  { toFun e :=
      { toEquiv := e.toEquiv
        map_fun' := fun r => Empty.elim r
        map_rel' := fun r x => e.sameDecorations.relMap_iff r x }
    invFun f :=
      have h : SameDecorations Ψ Φ f id := .of_relMap_imp fun r x hx => (f.map_rel r x).2 hx
      { toEquiv := f.toEquiv
        level_apply' := h.level_eq
        val_gen_apply' := h.val_gen_eq
        val_label_apply' := h.val_label_eq
        val_labelOne_apply' := h.val_labelOne_eq
        val_labelTwo_apply' := h.val_labelTwo_eq }
    left_inv _ := rfl
    right_inv _ := rfl }

@[simp]
theorem Iso.toLanguageEquiv_apply (e : Iso Φ Ψ) (v : V) : Iso.toLanguageEquiv e v = e v :=
  (rfl)

@[simp]
theorem Iso.toLanguageEquiv_symm_apply
    (f : @Language.Equiv (language ℓ) V W Φ.toStructure Ψ.toStructure) (v : V) :
    Iso.toLanguageEquiv.symm f v = f v :=
  (rfl)

/-- Two decorated graphs are **isomorphic exactly when the encoded structures are equivalent**. -/
theorem nonempty_iso_iff (Φ : DecoratedGraph ℓ L V level) (Ψ : DecoratedGraph ℓ L W level') :
    Nonempty (Iso Φ Ψ) ↔
      Nonempty (@Language.Equiv (language ℓ) V W Φ.toStructure Ψ.toStructure) :=
  Iso.toLanguageEquiv.nonempty_congr

/-- An equivalence of encoded structures preserves levels; in particular no equivalence exchanges
two vertices of different levels. -/
theorem level_languageEquiv_apply
    (f : @Language.Equiv (language ℓ) V W Φ.toStructure Ψ.toStructure) (v : V) :
    level' (f v) = level v :=
  (Iso.toLanguageEquiv.symm f).level_apply v

end DecoratedGraph

end TauCeti
