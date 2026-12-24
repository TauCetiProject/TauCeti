/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.LinearFunctors

/-!
# Linear equivalences of left-tensored quasicategories

Let `p : X ⟶ N(LM^⊗)` and `q : Y ⟶ N(LM^⊗)` be maps of simplicial sets with a common part `A`,
included by `i : A ⟶ X` and `j : A ⟶ Y` over `N(LM^⊗)`, and let `SSet.linearFunctors i j h` be the
complex of linear functors from `p` to `q`. A linear functor `F` from `p` to `q` is a *linear
equivalence* when it has a *linear inverse*: a linear functor `G` from `q` to `p` whose composites
with `F` are joined to the identities by equivalences of the linear functors from `p` to `p` and
from `q` to `q`.

For two left-tensored quasicategories over one monoidal quasicategory `pA : A ⟶ N(Assoc^⊗)`, the
maps `i` and `j` exhibit `A` as the restrictions of `p` and of `q` to the algebra color, and these
are the equivalences of modules over that monoidal quasicategory. The definition and the results
below use only the equation `h : j ≫ q = i ≫ p`. When `i` is a monomorphism and `p` an inner
fibration, the linear functors from `p` to `p` form a quasicategory, so that its equivalences
compose; this is what the composition of linear equivalences needs.

A linear equivalence induces a categorical equivalence on the fibres over every vertex of
`N(LM^⊗)` (`SSet.linearFunctors.IsLinearEquivalence.isCategoricalEquivalence_fiberMap`), in
particular on the module quasicategories
(`SSet.linearFunctors.IsLinearEquivalence.isCategoricalEquivalence_underlying`).

## Main definitions

* `SSet.linearFunctors.IsLinearInverse F G`: the linear functors `F` and `G` are inverse to each
  other up to equivalence.
* `SSet.linearFunctors.IsLinearEquivalence F`: the linear functor `F` has a linear inverse.
* `SSet.linearFunctors.ofIso`: the linear functor of an isomorphism `X ≅ Y` compatible with `p`,
  `q`, `i` and `j`.

## Main results

* `SSet.linearFunctors.isLinearEquivalence_idVertex`,
  `SSet.linearFunctors.IsLinearInverse.isLinearEquivalence_right`,
  `SSet.linearFunctors.IsLinearEquivalence.comp`: identities, linear inverses and composites of
  linear equivalences are linear equivalences.
* `SSet.linearFunctors.isLinearEquivalence_iff_of_isEquivalence`: equivalent linear functors are
  linear equivalences together.
* `SSet.linearFunctors.IsLinearInverse.exists_isEquivalence`: two linear inverses of one linear
  functor are equivalent.
* `SSet.linearFunctors.IsLinearEquivalence.isCategoricalEquivalence_fiberMap`: a linear equivalence
  is a categorical equivalence on every fibre.
* `SSet.linearFunctors.isLinearEquivalence_ofIso`: isomorphisms are linear equivalences.

## References

* J. Lurie, *Higher Algebra*, §4.6.2 (the ∞-category `LinFun_C(M, N)` of linear functors).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial TauCeti

namespace SSet.linearFunctors

open LeftTensoredQuasicategory
open ihomOver.fixedRestriction.coCartesianFunctors (obj₀EquivCoCartesianFunctor
  toCoCartesianFunctors ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app)

variable {A X Y Z : SSet.{u}} {p : X ⟶ nerve LM.{u}} {q : Y ⟶ nerve LM.{u}}
  {r : Z ⟶ nerve LM.{u}} {i : A ⟶ X} {j : A ⟶ Y} {k : A ⟶ Z}

/-! ### Equivalent linear functors -/

/-- Composites of equivalent linear functors are equivalent. -/
lemma exists_isEquivalence_compVertex {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q}
    {F F' : (linearFunctors i j hj : SSet) _⦋0⦌} {G G' : (linearFunctors j k hk : SSet) _⦋0⦌}
    (hF : ∃ e : Edge F F', e.IsEquivalence) (hG : ∃ e : Edge G G', e.IsEquivalence) :
    ∃ e : Edge (compVertex F G) (compVertex F' G'), e.IsEquivalence := by
  obtain ⟨e, he⟩ := hF
  obtain ⟨e', he'⟩ := hG
  rw [compVertex_eq, compVertex_eq]
  refine ⟨(e.tensor e').map (ihomOver.fixedRestriction.coCartesianFunctors.comp i ⟨j, hj⟩ ⟨k, hk⟩),
    ((Edge.isEquivalence_tensor_iff _).2 ⟨?_, ?_⟩).map _⟩
  -- The projections of a product of simplicial sets evaluate a pair to its components.
  · exact (Edge.isEquivalence_iff_of_edge_eq rfl).1 he
  · exact (Edge.isEquivalence_iff_of_edge_eq rfl).1 he'

/-- Equivalent linear functors induce equivalent functors on the fibres over every vertex `b` of
`N(LM^⊗)`. -/
lemma exists_isEquivalence_fiberMap {h : j ≫ q = i ≫ p}
    {F F' : (linearFunctors i j h : SSet) _⦋0⦌} (hF : ∃ e : Edge F F', e.IsEquivalence)
    (b : (nerve LM.{u}) _⦋0⦌) :
    ∃ e : Edge ((ihomObj₀Equiv (fiber p b) (fiber q b)).symm
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.fiberMap b))
      ((ihomObj₀Equiv (fiber p b) (fiber q b)).symm
        ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F').val.fiberMap b)), e.IsEquivalence := by
  obtain ⟨e, he⟩ := hF
  have hv (v : (linearFunctors i j h : SSet) _⦋0⦌) :=
    (Equiv.eq_symm_apply _).2 (ihomObj₀Equiv_toCoCartesianFunctors_evalFiber_app i ⟨j, h⟩ b v)
  exact ⟨(e.map _).ofEq (hv F) (hv F'), (Edge.isEquivalence_ofEq_iff _ _).2 (he.map _)⟩

/-! ### Linear inverses and linear equivalences -/

/-- Two linear functors `F` from `p` to `q` and `G` from `q` to `p` are *linear inverses* of each
other when their two composites are joined to the identities by equivalences of the linear functors
from `p` to `p` and from `q` to `q`. -/
structure IsLinearInverse {h : j ≫ q = i ≫ p} (F : (linearFunctors i j h : SSet) _⦋0⦌)
    (G : (linearFunctors j i h.symm : SSet) _⦋0⦌) : Prop where
  /-- `F` followed by `G` is equivalent to the identity of `p`. -/
  hom_inv : ∃ e : Edge (compVertex F G) (idVertex p i), e.IsEquivalence
  /-- `G` followed by `F` is equivalent to the identity of `q`. -/
  inv_hom : ∃ e : Edge (compVertex G F) (idVertex q j), e.IsEquivalence

/-- A linear functor `F` from `p` to `q` is a *linear equivalence* when it has a linear inverse. -/
def IsLinearEquivalence {h : j ≫ q = i ≫ p} (F : (linearFunctors i j h : SSet) _⦋0⦌) : Prop :=
  ∃ G : (linearFunctors j i h.symm : SSet) _⦋0⦌, IsLinearInverse F G

/-- A linear equivalence is a linear functor that has a linear inverse. -/
lemma isLinearEquivalence_iff {h : j ≫ q = i ≫ p} {F : (linearFunctors i j h : SSet) _⦋0⦌} :
    IsLinearEquivalence F ↔ ∃ G : (linearFunctors j i h.symm : SSet) _⦋0⦌, IsLinearInverse F G :=
  Iff.rfl

namespace IsLinearInverse

/-- Linear functors whose composites are equal to the identities are linear inverses. -/
lemma of_eq {h : j ≫ q = i ≫ p} {F : (linearFunctors i j h : SSet) _⦋0⦌}
    {G : (linearFunctors j i h.symm : SSet) _⦋0⦌} (hFG : compVertex F G = idVertex p i)
    (hGF : compVertex G F = idVertex q j) : IsLinearInverse F G where
  hom_inv := hFG ▸ ⟨Edge.id _, Edge.isEquivalence_id _⟩
  inv_hom := hGF ▸ ⟨Edge.id _, Edge.isEquivalence_id _⟩

variable (p i) in
/-- The identity linear functor is a linear inverse of itself. -/
protected lemma id : IsLinearInverse (idVertex p i) (idVertex p i) :=
  of_eq (by simp) (by simp)

section

variable {h : j ≫ q = i ≫ p} {F F' : (linearFunctors i j h : SSet) _⦋0⦌}
  {G G' : (linearFunctors j i h.symm : SSet) _⦋0⦌}

/-- Being linear inverses is symmetric. -/
lemma symm (hFG : IsLinearInverse F G) : IsLinearInverse G F :=
  ⟨hFG.inv_hom, hFG.hom_inv⟩

/-- A linear functor with a linear inverse is a linear equivalence. -/
lemma isLinearEquivalence (hFG : IsLinearInverse F G) : IsLinearEquivalence F :=
  ⟨G, hFG⟩

/-- **A linear inverse of a linear functor is a linear equivalence.** -/
lemma isLinearEquivalence_right (hFG : IsLinearInverse F G) : IsLinearEquivalence G :=
  hFG.symm.isLinearEquivalence

/-- A linear functor equivalent to `F` has the linear inverses of `F`. -/
lemma of_isEquivalence [Mono i] [InnerFibration p] [Mono j] [InnerFibration q]
    (hFG : IsLinearInverse F G) {e : Edge F F'} (he : e.IsEquivalence) :
    IsLinearInverse F' G := by
  have h₁ := exists_isEquivalence_compVertex ⟨e, he⟩ ⟨Edge.id G, Edge.isEquivalence_id G⟩
  have h₂ := exists_isEquivalence_compVertex ⟨Edge.id G, Edge.isEquivalence_id G⟩ ⟨e, he⟩
  obtain ⟨h₃, h₄⟩ := hFG
  constructor
  all_goals rw [← HomotopyCategory.nonempty_iso_mk_iff] at *
  · exact ⟨h₁.some.symm ≪≫ h₃.some⟩
  · exact ⟨h₂.some.symm ≪≫ h₄.some⟩

/-- **Linear inverses are unique up to equivalence**: an equivalence joins two linear inverses of
one linear functor. -/
theorem exists_isEquivalence [Mono j] [InnerFibration p] (hG : IsLinearInverse F G)
    (hG' : IsLinearInverse F G') : ∃ e : Edge G G', e.IsEquivalence := by
  -- Both are equivalent to the composite of `G`, `F` and `G'`.
  have h₁ := exists_isEquivalence_compVertex ⟨Edge.id G, Edge.isEquivalence_id G⟩ hG'.hom_inv
  have h₂ := exists_isEquivalence_compVertex hG.inv_hom ⟨Edge.id G', Edge.isEquivalence_id G'⟩
  rw [compVertex_idVertex] at h₁
  rw [idVertex_compVertex, compVertex_assoc] at h₂
  rw [← HomotopyCategory.nonempty_iso_mk_iff] at h₁ h₂ ⊢
  exact ⟨h₁.some.symm ≪≫ h₂.some⟩

/-- A linear functor with a linear inverse induces a categorical equivalence on the fibres over
every vertex `b` of `N(LM^⊗)`. -/
theorem isCategoricalEquivalence_fiberMap (hFG : IsLinearInverse F G) (b : (nerve LM.{u}) _⦋0⦌)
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

/-- One half of `IsLinearInverse.comp`: if `F` followed by `G` and `F'` followed by `G'` are
equivalent to identities, so is `F`, `F'`, `G'`, `G` in this order. -/
private lemma exists_isEquivalence_comp_comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q} [Mono i]
    [InnerFibration p] {F : (linearFunctors i j hj : SSet) _⦋0⦌}
    {G : (linearFunctors j i hj.symm : SSet) _⦋0⦌} {F' : (linearFunctors j k hk : SSet) _⦋0⦌}
    {G' : (linearFunctors k j hk.symm : SSet) _⦋0⦌}
    (hFG : ∃ e : Edge (compVertex F G) (idVertex p i), e.IsEquivalence)
    (hFG' : ∃ e : Edge (compVertex F' G') (idVertex q j), e.IsEquivalence) :
    ∃ e : Edge (compVertex (compVertex F F') (compVertex G' G)) (idVertex p i),
      e.IsEquivalence := by
  have h := exists_isEquivalence_compVertex ⟨Edge.id F, Edge.isEquivalence_id F⟩
    (exists_isEquivalence_compVertex hFG' ⟨Edge.id G, Edge.isEquivalence_id G⟩)
  rw [idVertex_compVertex, compVertex_assoc, ← compVertex_assoc F] at h
  rw [← HomotopyCategory.nonempty_iso_mk_iff] at h hFG ⊢
  exact ⟨h.some ≪≫ hFG.some⟩

/-- The composite of linear inverses, in the opposite order, is a linear inverse of the
composite. -/
lemma comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q} [Mono i] [InnerFibration p] [Mono k]
    [InnerFibration r] {F : (linearFunctors i j hj : SSet) _⦋0⦌}
    {G : (linearFunctors j i hj.symm : SSet) _⦋0⦌} {F' : (linearFunctors j k hk : SSet) _⦋0⦌}
    {G' : (linearFunctors k j hk.symm : SSet) _⦋0⦌} (hFG : IsLinearInverse F G)
    (hFG' : IsLinearInverse F' G') : IsLinearInverse (compVertex F F') (compVertex G' G) :=
  ⟨exists_isEquivalence_comp_comp hFG.hom_inv hFG'.hom_inv,
    exists_isEquivalence_comp_comp hFG'.inv_hom hFG.inv_hom⟩

end IsLinearInverse

variable (p i) in
/-- **The identity linear functor is a linear equivalence.** -/
@[simp]
lemma isLinearEquivalence_idVertex : IsLinearEquivalence (idVertex p i) :=
  (IsLinearInverse.id p i).isLinearEquivalence

/-- **Linear equivalences are invariant under equivalence of linear functors.** -/
theorem isLinearEquivalence_iff_of_isEquivalence {h : j ≫ q = i ≫ p} [Mono i] [InnerFibration p]
    [Mono j] [InnerFibration q] {F F' : (linearFunctors i j h : SSet) _⦋0⦌} {e : Edge F F'}
    (he : e.IsEquivalence) : IsLinearEquivalence F ↔ IsLinearEquivalence F' := by
  refine ⟨fun ⟨G, hG⟩ ↦ ⟨G, hG.of_isEquivalence he⟩, fun ⟨G, hG⟩ ↦ ⟨G, ?_⟩⟩
  obtain ⟨i⟩ := HomotopyCategory.nonempty_iso_mk_iff.2 ⟨e, he⟩
  obtain ⟨e', he'⟩ := HomotopyCategory.nonempty_iso_mk_iff.1 ⟨i.symm⟩
  exact hG.of_isEquivalence he'

namespace IsLinearEquivalence

/-- **A composite of linear equivalences is a linear equivalence.** -/
theorem comp {hj : j ≫ q = i ≫ p} {hk : k ≫ r = j ≫ q} [Mono i] [InnerFibration p] [Mono k]
    [InnerFibration r] {F : (linearFunctors i j hj : SSet) _⦋0⦌}
    {F' : (linearFunctors j k hk : SSet) _⦋0⦌} (hF : IsLinearEquivalence F)
    (hF' : IsLinearEquivalence F') : IsLinearEquivalence (compVertex F F') := by
  obtain ⟨G, hG⟩ := hF
  obtain ⟨G', hG'⟩ := hF'
  exact (hG.comp hG').isLinearEquivalence

variable {h : j ≫ q = i ≫ p} {F : (linearFunctors i j h : SSet) _⦋0⦌}

/-- **A linear equivalence is a categorical equivalence on every fibre** over `N(LM^⊗)`. -/
theorem isCategoricalEquivalence_fiberMap (hF : IsLinearEquivalence F) (b : (nerve LM.{u}) _⦋0⦌)
    [Quasicategory (fiber p b : SSet)] [Quasicategory (fiber q b : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨fiber p b, inferInstance⟩)
      (Y := ⟨fiber q b, inferInstance⟩)
      (ObjectProperty.homMk ((obj₀EquivCoCartesianFunctor i ⟨j, h⟩ F).val.fiberMap b)) :=
  hF.choose_spec.isCategoricalEquivalence_fiberMap b

/-- **The underlying functor of a linear equivalence**, between the module quasicategories, **is a
categorical equivalence.** -/
theorem isCategoricalEquivalence_underlying (hF : IsLinearEquivalence F)
    [Quasicategory (moduleFiber p : SSet)] [Quasicategory (moduleFiber q : SSet)] :
    QCat.IsCategoricalEquivalence (X := ⟨moduleFiber p, inferInstance⟩)
      (Y := ⟨moduleFiber q, inferInstance⟩)
      (ObjectProperty.homMk (ihomObj₀Equiv _ _ ((underlying i j h).app _ F))) := by
  rw [ihomObj₀Equiv_underlying_app]
  exact hF.isCategoricalEquivalence_fiberMap LM.Color.m.vertex

end IsLinearEquivalence

/-! ### Isomorphisms -/

/-- The linear functor given by an isomorphism `e : X ≅ Y` over `N(LM^⊗)` that is compatible with
the inclusions `i` and `j` of the common part. -/
noncomputable def ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    (linearFunctors i j (show j ≫ q = i ≫ p by rw [← hij, Category.assoc, he]) : SSet) _⦋0⦌ :=
  (obj₀EquivCoCartesianFunctor i ⟨j, _⟩).symm
    ⟨.ofIso e he, by rw [CoCartesianFunctor.ofIso_hom, hij]⟩

/-- The coCartesian functor of the linear functor of an isomorphism is that isomorphism. -/
@[simp]
lemma obj₀EquivCoCartesianFunctor_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    dsimp% (obj₀EquivCoCartesianFunctor i ⟨j, by rw [← hij, Category.assoc, he]⟩
      (ofIso e he hij)).val = .ofIso e he :=
  congrArg Subtype.val ((obj₀EquivCoCartesianFunctor i ⟨j, _⟩).apply_symm_apply _)

/-- The linear functors of an isomorphism and of its inverse are linear inverses. -/
lemma isLinearInverse_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    IsLinearInverse (ofIso e he hij)
      (ofIso e.symm (show e.inv ≫ p = q by rw [Iso.inv_comp_eq, he])
        (show j ≫ e.inv = i by rw [← hij, Category.assoc, e.hom_inv_id, Category.comp_id])) :=
  .of_eq (vertex_ext (by simp)) (vertex_ext (by simp))

/-- **An isomorphism over `N(LM^⊗)` compatible with the common part is a linear equivalence.** -/
@[simp]
lemma isLinearEquivalence_ofIso (e : X ≅ Y) (he : e.hom ≫ q = p) (hij : i ≫ e.hom = j) :
    IsLinearEquivalence (ofIso e he hij) :=
  (isLinearInverse_ofIso e he hij).isLinearEquivalence

end SSet.linearFunctors
