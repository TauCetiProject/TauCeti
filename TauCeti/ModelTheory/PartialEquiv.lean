/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Complexity
public import Mathlib.ModelTheory.PartialEquiv

/-!
# Composition of partial equivalences

Partial equivalences `f : M ≃ₚ[L] N` and `g : N ≃ₚ[L] P` compose when the codomain of `f` lies in
the domain of `g`. The composite has the domain of `f`, applies `f`, then `g`, and has as codomain
the image under `g` of the codomain of `f`. It is monotone in both partial equivalences. The file
also records the domain and codomain of the partial equivalence given by an embedding, and that
every partial equivalence preserves quantifier-free formulas.

## Main definitions

* `FirstOrder.Language.PartialEquiv.comp`: the composite of compatible partial equivalences.

## Main results

* `FirstOrder.Language.PartialEquiv.toEquiv_apply_of_le`: a larger partial equivalence agrees
  with a smaller one on the smaller domain.
* `FirstOrder.Language.PartialEquiv.domRestrict_dom`: the domain of a restriction to a substructure.
* `FirstOrder.Language.PartialEquiv.mem_cod_comp`: the codomain of a composite.
* `FirstOrder.Language.PartialEquiv.cod_comp_eq_cod_iff`: a composite has the codomain of the
  second partial equivalence exactly when the codomain of the first is the domain of the second.
* `FirstOrder.Language.PartialEquiv.comp_le_comp`: composition is monotone in both arguments.
* `FirstOrder.Language.PartialEquiv.realize_boundedFormula_of_isQF`: every partial isomorphism
  preserves quantifier-free formulas with parameters in its domain.
* `FirstOrder.Language.PartialEquiv.exists_le_and_subset_dom_of_finite`: in a family closed
  under forth extensions, every member extends to cover any finite set.
* `FirstOrder.Language.FGEquiv.exists_le_and_le_dom_of_fg`: in a family of finitely generated
  partial equivalences closed under forth extensions, every member extends to cover any finitely
  generated substructure.
* `FirstOrder.Language.FGEquiv.exists_le_le_of_mem_dom` and
  `FirstOrder.Language.FGEquiv.exists_le_le_of_mem_cod`: within a partial equivalence, a finitely
  generated restriction extends to cover any specified element of its domain or codomain.
-/

public section

universe u v w w' w''

namespace FirstOrder.Language.PartialEquiv

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} {P : Type w''}
variable [L.Structure M] [L.Structure N] [L.Structure P]

/-- The domain of a partial equivalence restricted to `A` is `A`. -/
@[simp]
theorem domRestrict_dom (f : M ≃ₚ[L] N) {A : L.Substructure M} (h : A ≤ f.dom) :
    (f.domRestrict h).dom = A :=
  rfl

/-- A larger partial equivalence takes the same values on the domain of a smaller one. -/
theorem toEquiv_apply_of_le {f g : M ≃ₚ[L] N} (h : f ≤ g) {x : M} (hx : x ∈ f.dom) :
    (g.toEquiv ⟨x, dom_le_dom h hx⟩ : N) = f.toEquiv ⟨x, hx⟩ :=
  congrArg Subtype.val (toEquiv_inclusion_apply h ⟨x, hx⟩)

section comp

variable (g : N ≃ₚ[L] P) (f : M ≃ₚ[L] N) (h : f.cod ≤ g.dom)

/-- The composite of partial equivalences `f : M ≃ₚ[L] N` and `g : N ≃ₚ[L] P` when the codomain
of `f` lies in the domain of `g`. It has the domain of `f`. -/
noncomputable def comp : M ≃ₚ[L] P where
  dom := f.dom
  cod := (g.domRestrict h).cod
  toEquiv := (g.domRestrict h).toEquiv.comp f.toEquiv

/-- The composite has the domain of the first partial equivalence. -/
@[simp]
theorem dom_comp : (g.comp f h).dom = f.dom := (rfl)

/-- The composite applies the first partial equivalence, then the second. -/
@[simp]
theorem comp_apply (x : (g.comp f h).dom) :
    ((g.comp f h).toEquiv x : P) =
      g.toEquiv
        (Substructure.inclusion h (f.toEquiv (Substructure.inclusion (dom_comp g f h).le x))) :=
  (rfl)

/-- The codomain of the composite is the image under the second partial equivalence of the
codomain of the first. -/
@[simp]
theorem mem_cod_comp {p : P} :
    p ∈ (g.comp f h).cod ↔ ∃ y : f.cod, (g.toEquiv (Substructure.inclusion h y) : P) = p :=
  Iff.rfl

/-- The codomain of the composite lies in the codomain of the second partial equivalence. -/
theorem cod_comp_le : (g.comp f h).cod ≤ g.cod :=
  -- The composite's codomain is, by definition, that of `g` restricted to `f.cod`.
  cod_le_cod (g.domRestrict_le h)

/-- The composite has the codomain of the second partial equivalence exactly when the codomain of
the first is the domain of the second. -/
@[simp]
theorem cod_comp_eq_cod_iff : (g.comp f h).cod = g.cod ↔ f.cod = g.dom := by
  refine ⟨fun he => h.antisymm fun n hn => ?_,
    fun he => (cod_comp_le g f h).antisymm fun p hp => (mem_cod_comp g f h).2 ?_⟩
  · -- `g` sends `n` into the codomain of the composite, so `n` is a value of `f`.
    obtain ⟨y, hy⟩ := (mem_cod_comp g f h).1 (he.ge (g.toEquiv ⟨n, hn⟩).property)
    have hyn : (y : N) = n := congrArg Subtype.val (g.toEquiv.injective (Subtype.ext hy))
    exact hyn ▸ y.property
  · let z := g.toEquiv.symm ⟨p, hp⟩
    exact ⟨⟨z, he.ge z.property⟩, by simp [z, Substructure.inclusion]⟩

end comp

/-- Composition of partial equivalences is monotone in both arguments. -/
theorem comp_le_comp {f f' : M ≃ₚ[L] N} {g g' : N ≃ₚ[L] P} (hf : f ≤ f') (hg : g ≤ g')
    (h : f.cod ≤ g.dom) (h' : f'.cod ≤ g'.dom) : g.comp f h ≤ g'.comp f' h' := by
  refine (le_def _ _).2 ⟨by simpa using dom_le_dom hf, ?_⟩
  ext ⟨x, hx⟩
  have hx' : x ∈ f.dom := (dom_comp g f h).le hx
  simp only [Embedding.comp_apply, Equiv.coe_toEmbedding, Substructure.coe_subtype, comp_apply]
  -- Both sides apply `g'` and `g` to the same value of `f`.
  refine (congrArg (fun y : g'.dom => (g'.toEquiv y : P)) (Subtype.ext ?_)).trans
    (toEquiv_apply_of_le hg (h (f.toEquiv ⟨x, hx'⟩).property))
  simpa using toEquiv_apply_of_le hf hx'

/-- A partial isomorphism preserves every quantifier-free bounded formula: for parameters and
bound values taken in its domain, the formula holds in `M` exactly when it holds in `N` at their
images. -/
theorem realize_boundedFormula_of_isQF (f : M ≃ₚ[L] N) {α : Type*} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (v : α → f.dom) (xs : Fin n → f.dom) :
    φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) ↔
      φ.Realize (f.toEmbedding ∘ v) (f.toEmbedding ∘ xs) :=
  (hφ.realize_embedding f.dom.subtype).trans (hφ.realize_embedding f.toEmbedding).symm

/-- In a family of partial equivalences closed under forth extensions, every member extends
within the family to one whose domain contains a given finite set. -/
theorem exists_le_and_subset_dom_of_finite {F : Set (M ≃ₚ[L] N)}
    (forth : ∀ f ∈ F, ∀ m : M, ∃ g ∈ F, f ≤ g ∧ m ∈ g.dom) {f : M ≃ₚ[L] N} (hf : f ∈ F)
    {s : Set M} (hs : s.Finite) : ∃ g ∈ F, f ≤ g ∧ s ⊆ g.dom := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨f, hf, le_rfl, Set.empty_subset _⟩
  | @insert x s _ _ ih =>
    obtain ⟨g, hg, hfg, hs⟩ := ih
    obtain ⟨g', hg', hgg', hx⟩ := forth g hg x
    exact ⟨g', hg', hfg.trans hgg', Set.insert_subset hx (hs.trans (dom_le_dom hgg'))⟩

end FirstOrder.Language.PartialEquiv

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

open PartialEquiv

/-- The partial equivalence given by an embedding is defined on all of `M`. -/
@[simp]
theorem Embedding.toPartialEquiv_dom (f : M ↪[L] N) : f.toPartialEquiv.dom = ⊤ := (rfl)

/-- The partial equivalence given by an embedding has the range of the embedding as codomain. -/
@[simp]
theorem Embedding.toPartialEquiv_cod (f : M ↪[L] N) : f.toPartialEquiv.cod = f.toHom.range :=
  (rfl)

/-- A finitely generated partial equivalence below `e` extends within `e` to cover any
element in the domain of `e`. -/
theorem FGEquiv.exists_le_le_of_mem_dom (f : L.FGEquiv M N)
    {e : M ≃ₚ[L] N} (h : f.val ≤ e) {m : M} (hm : m ∈ e.dom) :
    ∃ g : L.FGEquiv M N, m ∈ g.val.dom ∧ f ≤ g ∧ g.val ≤ e := by
  have hA : Substructure.closure L {m} ⊔ f.val.dom ≤ e.dom :=
    sup_le (Substructure.closure_le.2 (Set.singleton_subset_iff.2 hm))
      (PartialEquiv.dom_le_dom h)
  have hfg : (e.domRestrict hA).dom.FG := by
    rw [PartialEquiv.domRestrict_dom]
    exact (Substructure.fg_closure_singleton m).sup f.property
  have hm' : m ∈ (e.domRestrict hA).dom := by
    rw [PartialEquiv.domRestrict_dom]
    exact mem_of_le_of_mem le_sup_left (Substructure.subset_closure (Set.mem_singleton m))
  exact ⟨⟨e.domRestrict hA, hfg⟩, hm', PartialEquiv.le_domRestrict f.val e le_sup_right hA h,
    e.domRestrict_le hA⟩

/-- A finitely generated partial equivalence below `e` extends within `e` to cover any
element in the codomain of `e`. -/
theorem FGEquiv.exists_le_le_of_mem_cod (f : L.FGEquiv M N)
    {e : M ≃ₚ[L] N} (h : f.val ≤ e) {n : N} (hn : n ∈ e.cod) :
    ∃ g : L.FGEquiv M N, n ∈ g.val.cod ∧ f ≤ g ∧ g.val ≤ e := by
  have hs : f.symm.val ≤ e.symm := PartialEquiv.monotone_symm h
  obtain ⟨g, hng, hfg, hge⟩ := f.symm.exists_le_le_of_mem_dom hs hn
  have hg : g.symm.val ≤ e := PartialEquiv.symm_le_iff.2 hge
  exact ⟨g.symm, hng, PartialEquiv.symm_le_iff.1 hfg, hg⟩

/-- In a family of finitely generated partial equivalences closed under forth extensions, every
member extends within the family to one whose domain contains a given finitely generated
substructure. -/
theorem FGEquiv.exists_le_and_le_dom_of_fg {T : Set (L.FGEquiv M N)}
    (hT : ∀ g ∈ T, ∀ m : M, ∃ g' ∈ T, m ∈ g'.val.dom ∧ g ≤ g') {g : L.FGEquiv M N} (hg : g ∈ T)
    {A : L.Substructure M} (hA : A.FG) : ∃ g' ∈ T, A ≤ g'.val.dom ∧ g ≤ g' := by
  obtain ⟨s, rfl⟩ := hA
  have forth : ∀ f ∈ Subtype.val '' T, ∀ m : M,
      ∃ f' ∈ Subtype.val '' T, f ≤ f' ∧ m ∈ f'.dom := by
    rintro _ ⟨f, hf, rfl⟩ m
    obtain ⟨f', hf', hm, hff'⟩ := hT f hf m
    exact ⟨f'.val, Set.mem_image_of_mem _ hf', hff', hm⟩
  obtain ⟨_, ⟨g', hg', rfl⟩, hgg', hs⟩ :=
    exists_le_and_subset_dom_of_finite forth (Set.mem_image_of_mem _ hg) s.finite_toSet
  exact ⟨g', hg', Substructure.closure_le.2 hs, hgg'⟩

end FirstOrder.Language
