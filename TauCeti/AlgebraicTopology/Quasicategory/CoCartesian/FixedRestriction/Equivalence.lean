/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FixedRestriction

/-!
# Equivalences of coCartesian functors with prescribed restriction

Let `p : X ⟶ B` and `q : Y ⟶ B` be maps of simplicial sets with a common part `A`, included by
`i : A ⟶ X` and `j : A ⟶ Y` over `B`. The vertices of
`SSet.ihomOver.fixedRestriction.coCartesianFunctors i ⟨j, h⟩` are the coCartesian functors from `p`
to `q` that restrict to the identity of `A`. Such a functor `F` is an *equivalence* when it has an
*inverse*: a functor `G` of the same kind from `q` to `p` whose composites with `F` are joined to
the identities by equivalences of the coCartesian functors from `p` to `p` and from `q` to `q`.

The maps `p` and `q` are arbitrary. When they carry the following structures, this is the usual
notion of equivalence:

* When `A` is empty, `B` is `N(Fin_*)` and `p` and `q` are symmetric monoidal quasicategories
  (`SSet.SymmetricMonoidal`), these are the equivalences of symmetric monoidal quasicategories.
* When `A` is empty, `B` is `N(Assoc^⊗)` and `p` and `q` are monoidal quasicategories
  (`SSet.MonoidalQuasicategory`), these are the equivalences of monoidal quasicategories.
* When `B` is `N(LM^⊗)`, `p` and `q` are left-tensored quasicategories
  (`SSet.LeftTensoredQuasicategory`), and `i` and `j` exhibit `A` as the restrictions of `p` and `q`
  to the algebra color, these are the equivalences of left-tensored quasicategories over the
  monoidal quasicategory `A` (`SSet.linearFunctors`).

The definitions need only the equation `h : j ≫ q = i ≫ p`, and so do the facts that identities,
inverses and isomorphisms are equivalences. The other results have further hypotheses:

* invariance, uniqueness of inverses and composition compose equivalences in complexes of
  coCartesian functors, and ask that these complexes be quasicategories. The complex of functors
  from `p` to `q` is one when `i` is a monomorphism and `q` is an inner fibration
  (`SSet.ihomOver.fixedRestriction.coCartesianFunctors.quasicategory`);
* an equivalence induces a categorical equivalence on the fibres over a vertex `b` of `B` whenever
  the fibres of `p` and of `q` over `b` are quasicategories.

## Main definitions

In the namespace `SSet.ihomOver.fixedRestriction.coCartesianFunctors`:

* `IsInverse F G`: the functors `F` and `G` are inverse to each other up to equivalence.
* `IsEquivalence F`: the functor `F` has an inverse up to equivalence.
* `ofIso`: the vertex of an isomorphism `X ≅ Y` compatible with `p`, `q`, `i` and `j`.

## Main results

* `isEquivalence_idVertex`, `IsInverse.isEquivalence_right`, `IsEquivalence.comp`: identities,
  inverses and composites of equivalences are equivalences.
* `isEquivalence_iff_of_isEquivalence`: functors joined by an equivalence are equivalences together.
* `IsInverse.exists_isEquivalence`: an equivalence joins two inverses of one functor.
* `IsEquivalence.isCategoricalEquivalence_fiberMap`: an equivalence is a categorical equivalence on
  the fibres over a vertex when these are quasicategories.
* `isEquivalence_ofIso`: isomorphisms are equivalences.

## References

* J. Lurie, *Higher Algebra*, Definition 2.1.3.7 (symmetric monoidal functors) and §4.6.2 (the
  ∞-category `LinFun_C(M, N)` of linear functors).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet.ihomOver.fixedRestriction.coCartesianFunctors

variable {A X Y Z B : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B} {r : Z ⟶ B} {i : A ⟶ X} {j : A ⟶ Y}
  {k : A ⟶ Z}

/-! ### Functors joined by equivalences -/

/-- If equivalences join `F` to `F'` and `G` to `G'`, then an equivalence joins the composites. -/
lemma exists_isEquivalence_compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    {F F' : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌}
    {G G' : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌}
    (hF : ∃ e : Edge F F', e.IsEquivalence) (hG : ∃ e : Edge G G', e.IsEquivalence) :
    ∃ e : Edge (compVertex F G) (compVertex F' G'), e.IsEquivalence := by
  obtain ⟨e, he⟩ := hF
  obtain ⟨e', he'⟩ := hG
  rw [compVertex_def, compVertex_def]
  refine ⟨(e.tensor e').map (comp i ⟨j, hj⟩ ⟨k, hk⟩),
    ((Edge.isEquivalence_tensor_iff _).2 ⟨?_, ?_⟩).map _⟩
  -- The projections of a product of simplicial sets evaluate a pair to its components.
  · exact (Edge.isEquivalence_iff_of_edge_eq rfl).1 he
  · exact (Edge.isEquivalence_iff_of_edge_eq rfl).1 he'

/-- If an equivalence joins `F` to `F'`, then an equivalence joins the functors they induce on the
fibres over a vertex `b` of the base. -/
lemma exists_isEquivalence_fiberMap {h : j ≫ q = i ≫ p}
    {F F' : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌} (hF : ∃ e : Edge F F', e.IsEquivalence)
    (b : B _⦋0⦌) :
    ∃ e : Edge ((ihomObj₀Equiv (fiber p b) (fiber q b)).symm
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.fiberMap b))
      ((ihomObj₀Equiv (fiber p b) (fiber q b)).symm
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F').val.fiberMap b)), e.IsEquivalence := by
  obtain ⟨e, he⟩ := hF
  have hv (v : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌) :=
    (Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app i ⟨j, h⟩ b v)
  exact ⟨(e.map _).ofEq (hv F) (hv F'), (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

/-! ### Inverses and equivalences -/

/-- Two coCartesian functors `F` from `p` to `q` and `G` from `q` to `p` with prescribed
restrictions are *inverse* to each other when their two composites are joined to the identities by
equivalences of the coCartesian functors from `p` to `p` and from `q` to `q`. -/
structure IsInverse {h : j ≫ q = i ≫ p} (F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌)
    (G : (coCartesianFunctors j ⟨i, h.symm⟩ : SSet) _⦋0⦌) : Prop where
  /-- `F` followed by `G` is equivalent to the identity of `p`. -/
  hom_inv : ∃ e : Edge (compVertex F G) (idVertex p i), e.IsEquivalence
  /-- `G` followed by `F` is equivalent to the identity of `q`. -/
  inv_hom : ∃ e : Edge (compVertex G F) (idVertex q j), e.IsEquivalence

/-- A coCartesian functor `F` from `p` to `q` with prescribed restriction is an *equivalence* when
it has an inverse. -/
def IsEquivalence {h : j ≫ q = i ≫ p} (F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌) : Prop :=
  ∃ G : (coCartesianFunctors j ⟨i, h.symm⟩ : SSet) _⦋0⦌, IsInverse F G

/-- An equivalence is a coCartesian functor that has an inverse. -/
lemma isEquivalence_iff {h : j ≫ q = i ≫ p} {F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌} :
    IsEquivalence F ↔ ∃ G : (coCartesianFunctors j ⟨i, h.symm⟩ : SSet) _⦋0⦌, IsInverse F G :=
  Iff.rfl

namespace IsInverse

/-- Functors whose composites are equal to the identities are inverse to each other. -/
lemma of_eq {h : j ≫ q = i ≫ p} {F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌}
    {G : (coCartesianFunctors j ⟨i, h.symm⟩ : SSet) _⦋0⦌} (hFG : compVertex F G = idVertex p i)
    (hGF : compVertex G F = idVertex q j) : IsInverse F G where
  hom_inv := hFG ▸ ⟨Edge.id _, Edge.isEquivalence_id _⟩
  inv_hom := hGF ▸ ⟨Edge.id _, Edge.isEquivalence_id _⟩

variable (p i) in
/-- The identity is inverse to itself. -/
@[simp]
protected lemma id : IsInverse (idVertex p i) (idVertex p i) :=
  of_eq (by simp) (by simp)

section

variable {h : j ≫ q = i ≫ p} {F F' : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌}
  {G G' : (coCartesianFunctors j ⟨i, h.symm⟩ : SSet) _⦋0⦌}

/-- Being inverse to each other is symmetric. -/
lemma symm (hFG : IsInverse F G) : IsInverse G F :=
  ⟨hFG.inv_hom, hFG.hom_inv⟩

/-- A functor with an inverse is an equivalence. -/
lemma isEquivalence (hFG : IsInverse F G) : IsEquivalence F :=
  ⟨G, hFG⟩

/-- **An inverse of a functor is an equivalence.** -/
lemma isEquivalence_right (hFG : IsInverse F G) : IsEquivalence G :=
  hFG.symm.isEquivalence

/-- If an equivalence joins `F` to `F'`, then the inverses of `F` are inverses of `F'`. -/
lemma of_isEquivalence [Quasicategory (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet)]
    [Quasicategory (coCartesianFunctors (p := q) (q := q) j ⟨j, rfl⟩ : SSet)]
    (hFG : IsInverse F G) {e : Edge F F'} (he : e.IsEquivalence) : IsInverse F' G := by
  have h₁ := exists_isEquivalence_compVertex ⟨e, he⟩ ⟨Edge.id G, Edge.isEquivalence_id G⟩
  have h₂ := exists_isEquivalence_compVertex ⟨Edge.id G, Edge.isEquivalence_id G⟩ ⟨e, he⟩
  obtain ⟨h₃, h₄⟩ := hFG
  constructor
  all_goals rw [← HomotopyCategory.nonempty_iso_mk_iff] at *
  · exact ⟨h₁.some.symm ≪≫ h₃.some⟩
  · exact ⟨h₂.some.symm ≪≫ h₄.some⟩

/-- **Inverses are unique up to equivalence**: an equivalence joins two inverses of one functor. -/
theorem exists_isEquivalence [Quasicategory (coCartesianFunctors j ⟨i, h.symm⟩ : SSet)]
    (hG : IsInverse F G) (hG' : IsInverse F G') : ∃ e : Edge G G', e.IsEquivalence := by
  -- Both are equivalent to the composite of `G`, `F` and `G'`.
  have h₁ := exists_isEquivalence_compVertex ⟨Edge.id G, Edge.isEquivalence_id G⟩ hG'.hom_inv
  have h₂ := exists_isEquivalence_compVertex hG.inv_hom ⟨Edge.id G', Edge.isEquivalence_id G'⟩
  rw [compVertex_idVertex] at h₁
  rw [idVertex_compVertex, compVertex_assoc] at h₂
  rw [← HomotopyCategory.nonempty_iso_mk_iff] at h₁ h₂ ⊢
  exact ⟨h₁.some.symm ≪≫ h₂.some⟩

/-- A functor with an inverse induces a categorical equivalence on the fibres over a vertex `b` of
the base when these are quasicategories. -/
theorem isCategoricalEquivalence_fiberMap (hFG : IsInverse F G) (b : B _⦋0⦌)
    [Quasicategory (fiber p b : SSet)] [Quasicategory (fiber q b : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩)
      (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.fiberMap b)) := by
  have hα := exists_isEquivalence_fiberMap hFG.hom_inv b
  have hβ := exists_isEquivalence_fiberMap hFG.inv_hom b
  rw [obj₀EquivCoCartesianFunctor_compVertex, obj₀EquivCoCartesianFunctor_idVertex,
    CoCartesianFunctor.comp_fiberMap, CoCartesianFunctor.id_fiberMap] at hα hβ
  obtain ⟨α, hα⟩ := hα
  obtain ⟨β, hβ⟩ := hβ
  exact QCat.isCategoricalEquivalence_of_isEquivalence_comp
    (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor j ⟨i, h.symm⟩ G).val.fiberMap b)) hα hβ

end

/-- One half of `IsInverse.comp`: if `F` followed by `G` and `F'` followed by `G'` are equivalent
to identities, so is `F`, `F'`, `G'`, `G` in this order. -/
private lemma exists_isEquivalence_comp_comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    [Quasicategory (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet)]
    {F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌}
    {G : (coCartesianFunctors j ⟨i, hj.symm⟩ : SSet) _⦋0⦌}
    {F' : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌}
    {G' : (coCartesianFunctors k ⟨j, hk.symm⟩ : SSet) _⦋0⦌}
    (hFG : ∃ e : Edge (compVertex F G) (idVertex p i), e.IsEquivalence)
    (hFG' : ∃ e : Edge (compVertex F' G') (idVertex q j), e.IsEquivalence) :
    ∃ e : Edge (compVertex (compVertex F F') (compVertex G' G)) (idVertex p i),
      e.IsEquivalence := by
  have h := exists_isEquivalence_compVertex ⟨Edge.id F, Edge.isEquivalence_id F⟩
    (exists_isEquivalence_compVertex hFG' ⟨Edge.id G, Edge.isEquivalence_id G⟩)
  rw [idVertex_compVertex, compVertex_assoc, ← compVertex_assoc F] at h
  rw [← HomotopyCategory.nonempty_iso_mk_iff] at h hFG ⊢
  exact ⟨h.some ≪≫ hFG.some⟩

/-- The composite of inverses, in the opposite order, is an inverse of the composite. -/
lemma comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    [Quasicategory (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet)]
    [Quasicategory (coCartesianFunctors (p := r) (q := r) k ⟨k, rfl⟩ : SSet)]
    {F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌}
    {G : (coCartesianFunctors j ⟨i, hj.symm⟩ : SSet) _⦋0⦌}
    {F' : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌}
    {G' : (coCartesianFunctors k ⟨j, hk.symm⟩ : SSet) _⦋0⦌} (hFG : IsInverse F G)
    (hFG' : IsInverse F' G') : IsInverse (compVertex F F') (compVertex G' G) :=
  ⟨exists_isEquivalence_comp_comp hFG.hom_inv hFG'.hom_inv,
    exists_isEquivalence_comp_comp hFG'.inv_hom hFG.inv_hom⟩

end IsInverse

variable (p i) in
/-- **The identity is an equivalence.** -/
@[simp]
lemma isEquivalence_idVertex : IsEquivalence (idVertex p i) :=
  (IsInverse.id p i).isEquivalence

/-- **Being an equivalence is invariant**: if an equivalence joins `F` to `F'`, then `F` is an
equivalence exactly when `F'` is one. -/
theorem isEquivalence_iff_of_isEquivalence {h : j ≫ q = i ≫ p}
    [Quasicategory (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet)]
    [Quasicategory (coCartesianFunctors (p := q) (q := q) j ⟨j, rfl⟩ : SSet)]
    {F F' : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌} {e : Edge F F'} (he : e.IsEquivalence) :
    IsEquivalence F ↔ IsEquivalence F' :=
  ⟨fun ⟨G, hG⟩ ↦ ⟨G, hG.of_isEquivalence he⟩,
    fun ⟨G, hG⟩ ↦ ⟨G, hG.of_isEquivalence he.invStruct.invStructInv.isEquivalence⟩⟩

namespace IsEquivalence

/-- **A composite of equivalences is an equivalence.** -/
theorem comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    [Quasicategory (coCartesianFunctors (p := p) (q := p) i ⟨i, rfl⟩ : SSet)]
    [Quasicategory (coCartesianFunctors (p := r) (q := r) k ⟨k, rfl⟩ : SSet)]
    {F : (coCartesianFunctors i ⟨j, hj⟩ : SSet) _⦋0⦌}
    {F' : (coCartesianFunctors j ⟨k, hk⟩ : SSet) _⦋0⦌} (hF : IsEquivalence F)
    (hF' : IsEquivalence F') : IsEquivalence (compVertex F F') := by
  obtain ⟨G, hG⟩ := hF
  obtain ⟨G', hG'⟩ := hF'
  exact (hG.comp hG').isEquivalence

/-- **An equivalence is a categorical equivalence on the fibres** over a vertex `b` of the base
when these are quasicategories. -/
theorem isCategoricalEquivalence_fiberMap {h : j ≫ q = i ≫ p}
    {F : (coCartesianFunctors i ⟨j, h⟩ : SSet) _⦋0⦌} (hF : IsEquivalence F) (b : B _⦋0⦌)
    [Quasicategory (fiber p b : SSet)] [Quasicategory (fiber q b : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩)
      (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.fiberMap b)) :=
  hF.choose_spec.isCategoricalEquivalence_fiberMap b

end IsEquivalence

/-! ### Isomorphisms -/

/-- The vertex given by an isomorphism `e : X ≅ Y` over the base that is compatible with the
inclusions `i` and `j` of the common part. -/
noncomputable def ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    (coCartesianFunctors (p := p) (q := q) i
      ⟨j, by rw [← hij, Category.assoc, he]⟩ : SSet) _⦋0⦌ :=
  (obj₀EquivCoCartesianFunctor i ⟨j, _⟩).symm
    ⟨.ofIso e he, by rw [CoCartesianFunctor.ofIso_hom, hij]⟩

/-- The coCartesian functor of the vertex of an isomorphism is that isomorphism. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨j, by rw [← hij, Category.assoc, he]⟩
      (ofIso e he hij)).val = .ofIso e he :=
  congrArg Subtype.val ((obj₀EquivCoCartesianFunctor i ⟨j, _⟩).apply_symm_apply _)

/-- The vertices of an isomorphism and of its inverse are inverse to each other. -/
@[simp]
lemma isInverse_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    IsInverse (ofIso e he hij)
      (ofIso e.symm (show e.inv ≫ p = q by rw [Iso.inv_comp_eq, he])
        (show j ≫ e.inv = i by rw [← hij, Category.assoc, e.hom_inv_id, Category.comp_id])) :=
  .of_eq (vertex_ext (by simp)) (vertex_ext (by simp))

/-- **An isomorphism over the base compatible with the common part is an equivalence.** -/
@[simp]
lemma isEquivalence_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    IsEquivalence (ofIso e he hij) :=
  (isInverse_ofIso e he hij).isEquivalence

end SSet.ihomOver.fixedRestriction.coCartesianFunctors
