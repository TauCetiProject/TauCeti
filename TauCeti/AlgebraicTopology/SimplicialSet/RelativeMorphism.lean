/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.InternalHom.FixedRestriction
public import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Restriction

/-!
# Relative homotopy classes and weak homotopy equivalences

Relative maps to a simplicial set with prescribed restriction on a subcomplex are vertices of
the fibre of the corresponding restriction map of mapping spaces, and a relative homotopy between
two of them exists exactly when there is an edge between the corresponding vertices. For a Kan
target, a weak homotopy equivalence of both members of a pair induces a weak homotopy equivalence
of these fibres (`fixedRestriction.isWeakHomotopyEquivalence_precomp`), hence a bijection on
relative homotopy classes
(`RelativeMorphism.HomotopyClass.precomp_bijective_of_isWeakHomotopyEquivalence`). This gives the
relative invariance needed to compare simplicial maps on a pair and on a subdivided pair.

For a pullback square of monomorphisms, the relative union embeds in the ambient target
by Mathlib's `IsPushout.desc_mono_of_isPullback`. Mapping out of the union is a pullback
of mapping spaces, so restriction of fixed-boundary families is a trivial fibration when
both comparison maps are weak homotopy equivalences. The end inclusions of the two mapping
cylinders reduce an arbitrary map of pairs to this case. The quotient comparison uses
Mathlib's `RelativeMorphism.HomotopyClass` and the tensor-hom adjunction through
`SSet.ihomEdgeEquiv`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite
open scoped Simplicial

namespace SSet

variable {A A' X X' K : SSet.{u}}

namespace fixedRestriction

variable {i : A ⟶ X} {j : A' ⟶ X'} {a : A ⟶ K} {b : A' ⟶ K}

/-- If the map of ambient simplicial sets is a monic weak equivalence and the boundary is
unchanged, the restriction on the fixed-boundary mapping spaces into a Kan complex is a trivial
fibration. -/
lemma rlp_monomorphisms_precomp_of_isWeakHomotopyEquivalence (f : X ⟶ X') [Mono f]
    [IsWeakHomotopyEquivalence f] (j : A ⟶ X') (w : i ≫ f = j) (a : A ⟶ K) [KanComplex K] :
    (monomorphisms SSet.{u}).rlp
      (precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a)) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_precomp_id f w a)
    (rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence f K)

/-- For a pullback square of monomorphisms with weak homotopy equivalences on the
ambient sets and the boundaries, restriction of fixed-boundary mapping spaces into a Kan
complex is a trivial fibration. -/
lemma rlp_monomorphisms_precomp_of_isPullback (f : X ⟶ X') (g : A ⟶ A')
    [Mono f] [Mono j] [IsWeakHomotopyEquivalence f] [IsWeakHomotopyEquivalence g]
    (sq : IsPullback i g f j) (h : g ≫ b = a) [KanComplex K] :
    (monomorphisms SSet.{u}).rlp (precomp f g sq.w h) := by
  let P := pushout i g
  let l : X ⟶ P := pushout.inl i g
  let r : A' ⟶ P := pushout.inr i g
  let po : IsPushout i g l r := IsPushout.of_hasPushout i g
  let m := po.desc f j sq.w
  -- The relative union embeds in the ambient target, and is weakly equivalent to it.
  have : Mono g := sq.mono_snd_of_mono
  have : Mono m := po.desc_mono_of_isPullback sq
  have : IsWeakHomotopyEquivalence l := isWeakHomotopyEquivalence_of_isPushout po.flip
  have : IsWeakHomotopyEquivalence (l ≫ m) := by rw [po.inl_desc]; infer_instance
  have := IsWeakHomotopyEquivalence.of_precomp l m
  have := isIso_precomp_of_isPushout l g po h
  have hm := rlp_monomorphisms_precomp_of_isWeakHomotopyEquivalence (i := r) m j
    (po.inr_desc _ _ _) b
  have hc := precomp_comp l g po.w h m (𝟙 A') (k := j)
    (by simpa only [Category.id_comp] using po.inr_desc f j sq.w) (Category.id_comp b)
  simp only [show l ≫ m = f from po.inl_desc _ _ _, Category.comp_id] at hc
  rw [← hc]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hm
    ((monomorphisms SSet.{u}).rlp_of_isIso (precomp l g po.w h))

/-- A weak homotopy equivalence of pairs induces a weak homotopy equivalence of fixed-boundary
mapping spaces into a Kan complex. Both boundary inclusions are monomorphisms. -/
theorem isWeakHomotopyEquivalence_precomp (f : X ⟶ X') (g : A ⟶ A') [Mono i] [Mono j]
    [IsWeakHomotopyEquivalence f] [IsWeakHomotopyEquivalence g] (w : i ≫ f = g ≫ j)
    (h : g ≫ b = a) [KanComplex K] : IsWeakHomotopyEquivalence (precomp f g w h) := by
  let m := mappingCylinder.map g i j w.symm
  let c := mappingCylinder.retraction g ≫ b
  have ws := (mappingCylinder.isPullback_source_map g i j w.symm).flip
  have wt := (mappingCylinder.isPullback_target_map g i j w.symm).flip
  have hs : mappingCylinder.source g ≫ c = a := by simp [c, h]
  have ht : mappingCylinder.target g ≫ c = b := by simp [c]
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_precomp_of_isPullback (j := m) _ _ ws hs)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    (rlp_monomorphisms_precomp_of_isPullback (j := m) _ _ wt ht)
  have wr : m ≫ mappingCylinder.retraction f = mappingCylinder.retraction g ≫ j :=
    mappingCylinder.map_retraction g i j w.symm
  -- Restriction to the target end has the cylinder retraction as a section on mapping spaces.
  have he := precomp_comp (mappingCylinder.target f) (mappingCylinder.target g) wt.w ht
    (mappingCylinder.retraction f) (mappingCylinder.retraction g) wr (rfl : _ ≫ b = c)
  simp only [mappingCylinder.target_retraction, precomp_id] at he
  -- The analogous composite at the source end is restriction along the original map of pairs.
  have hf := precomp_comp (mappingCylinder.source f) (mappingCylinder.source g) ws.w hs
    (mappingCylinder.retraction f) (mappingCylinder.retraction g) wr (rfl : _ ≫ b = c)
  simp only [mappingCylinder.source_retraction] at hf
  rw [← hf]
  exact (isWeakHomotopyEquivalence_section_comp_iff _ _ he).2 inferInstance

/-- A weak homotopy equivalence of pairs induces a bijection on connected components of
fixed-boundary mapping spaces into a Kan complex. -/
lemma bijective_mapπ₀_precomp (f : X ⟶ X') (g : A ⟶ A') [Mono i] [Mono j]
    [IsWeakHomotopyEquivalence f] [IsWeakHomotopyEquivalence g] (w : i ≫ f = g ≫ j)
    (h : g ≫ b = a) [KanComplex K] : Function.Bijective (mapπ₀ (precomp f g w h)) := by
  obtain ⟨k, ⟨H⟩, ⟨H'⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse _).1
    (isWeakHomotopyEquivalence_precomp f g w h)
  exact Function.bijective_iff_has_inverse.2 ⟨mapπ₀ k,
    fun c ↦ by rw [← mapπ₀_comp_apply, H.mapπ₀_eq, mapπ₀_id_apply],
    fun c ↦ by rw [← mapπ₀_comp_apply, H'.mapπ₀_eq, mapπ₀_id_apply]⟩

end fixedRestriction

namespace RelativeMorphism

variable {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex} {a : (A : SSet) ⟶ B}

/-- Relative morphisms are the vertices of the mapping space with the prescribed boundary. -/
noncomputable def vertexEquiv : RelativeMorphism A B a ≃
    (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌ :=
  Equiv.trans ⟨fun f ↦ ⟨f.map, f.comm⟩, fun f ↦ ⟨f.val, f.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fixedRestriction.obj₀Equiv A.ι (a ≫ B.ι)).symm

@[simp]
lemma vertexEquiv_val (f : RelativeMorphism A B a) :
    (dsimp% only [Subfunctor.toFunctor_obj] (vertexEquiv f).val) =
      (ihomObj₀Equiv X Y).symm f.map :=
  fixedRestriction.obj₀Equiv_symm_apply_val _ _ _

@[simp]
lemma vertexEquiv_symm_map (v : (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    (dsimp% only [Subfunctor.toFunctor_obj] (vertexEquiv.symm v).map) =
      ihomObj₀Equiv X Y v.val :=
  fixedRestriction.obj₀Equiv_apply_val _ _ v

/-- There is a relative homotopy between two relative morphisms exactly when there is an edge
between the corresponding vertices of the fixed-boundary mapping space. -/
lemma nonempty_homotopy_iff_nonempty_edge (f g : RelativeMorphism A B a) :
    Nonempty (Homotopy f g) ↔ Nonempty (SSet.Edge (vertexEquiv f) (vertexEquiv g)) := by
  constructor
  · rintro ⟨H⟩
    let e := (ihomEdgeEquiv f.map g.map).symm (SSet.Homotopy.mk' H.h H.h₀ H.h₁)
    have he : e.edge ∈ (fixedRestriction A.ι (a ≫ B.ι)).obj _ := by
      have heq : e.edge = (ihomObjEquiv X Y).symm H.h :=
        (ihomEdgeEquiv_symm_apply_edge _ _ _).trans (ihomObjEquiv_symm_apply _ _).symm
      rw [mem_fixedRestriction_obj_iff, heq, Equiv.apply_symm_apply, H.rel]
    exact ⟨(e.toSubcomplex _ he).ofEq (Subtype.ext (vertexEquiv_val f).symm)
      (Subtype.ext (vertexEquiv_val g).symm)⟩
  · rintro ⟨e⟩
    have hv (k : RelativeMorphism A B a) :
        (fixedRestriction A.ι (a ≫ B.ι)).ι.app _ (vertexEquiv k) =
          (ihomObj₀Equiv X Y).symm k.map := by
      rw [Subfunctor.ι_app, TypeCat.ofHom_apply, vertexEquiv_val]
    let E : Edge ((ihomObj₀Equiv X Y).symm f.map) ((ihomObj₀Equiv X Y).symm g.map) :=
      (e.map (fixedRestriction A.ι (a ≫ B.ι)).ι).ofEq (hv f) (hv g)
    let H := ihomEdgeEquiv f.map g.map E
    refine ⟨⟨H.h, H.h₀, H.h₁, ?_⟩⟩
    have hE : E.edge = e.edge.val :=
      (Edge.ofEq_edge _ (hv f) (hv g)).trans ((Edge.map_edge e _).trans
        (by rw [Subfunctor.ι_app, TypeCat.ofHom_apply]))
    have hh : H.h = ihomObjEquiv X Y e.edge.val := by
      rw [ihomEdgeEquiv_apply_h, hE, ihomObjEquiv_apply]
    rw [hh]
    exact (mem_fixedRestriction_obj_iff _ _ _).1 e.edge.property

/-- The relative homotopy classes are the connected components of the fixed-boundary mapping
space. -/
noncomputable def homotopyClassEquivπ₀ : HomotopyClass A B a ≃
    π₀ (fixedRestriction A.ι (a ≫ B.ι) : SSet) where
  toFun := Quot.lift (fun f ↦ π₀.mk (vertexEquiv f)) (fun f g h ↦ by
    obtain ⟨e⟩ := (nonempty_homotopy_iff_nonempty_edge f g).1 h
    exact π₀.sound e)
  invFun := π₀.lift (fun v ↦ (vertexEquiv.symm v).homotopyClass) (fun x y e ↦ by
    obtain ⟨H⟩ := (nonempty_homotopy_iff_nonempty_edge (vertexEquiv.symm x) (vertexEquiv.symm y)).2
      (by simpa using Nonempty.intro e)
    exact H.eq)
  left_inv c := by
    obtain ⟨f, rfl⟩ := HomotopyClass.eq_homotopyClass c
    -- Mathlib defines `homotopyClass` as `Quot.mk`, on which `Quot.lift` computes.
    exact (π₀.lift_mk _ _ _).trans (by rw [Equiv.symm_apply_apply])
  right_inv c := by
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    rw [π₀.lift_mk]
    exact congrArg π₀.mk (vertexEquiv.apply_symm_apply v)

-- Mathlib defines `homotopyClass` as `Quot.mk`, so this is the computation rule of `Quot.lift`.
@[simp]
lemma homotopyClassEquivπ₀_homotopyClass (f : RelativeMorphism A B a) :
    homotopyClassEquivπ₀ f.homotopyClass = π₀.mk (vertexEquiv f) := (rfl)

@[simp]
lemma homotopyClassEquivπ₀_symm_mk (v : (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    homotopyClassEquivπ₀.symm (π₀.mk v) = (vertexEquiv.symm v).homotopyClass := by
  rw [Equiv.symm_apply_eq, homotopyClassEquivπ₀_homotopyClass, Equiv.apply_symm_apply]

/-- The equivalence with connected components respects precomposition of relative morphisms. -/
lemma homotopyClassEquivπ₀_precomp {Z : SSet.{u}} {C : Z.Subcomplex} {b : (B : SSet) ⟶ C}
    {c : (A : SSet) ⟶ C} (f : RelativeMorphism A B a) (h : HomotopyClass B C b)
    (hc : a ≫ b = c) :
    homotopyClassEquivπ₀ (h.precomp f hc) =
      mapπ₀ (fixedRestriction.precomp f.map a f.comm (by rw [← hc, Category.assoc]))
        (homotopyClassEquivπ₀ h) := by
  obtain ⟨g, rfl⟩ := HomotopyClass.eq_homotopyClass h
  simp only [precomp_homotopyClass, homotopyClassEquivπ₀_homotopyClass, mapπ₀_mk]
  congr 1
  apply (fixedRestriction.obj₀Equiv _ _).injective
  apply Subtype.ext
  rw [fixedRestriction.obj₀Equiv_precomp_app_val]
  simp

/-- Precomposition by a weak homotopy equivalence of simplicial pairs induces a bijection
on homotopy classes of maps into a Kan complex with prescribed boundary values. The boundary
value `c` of the composite need only be propositionally equal to `a ≫ b`. -/
theorem HomotopyClass.precomp_bijective_of_isWeakHomotopyEquivalence {Z : SSet.{u}}
    {C : Z.Subcomplex} [KanComplex Z]
    (f : RelativeMorphism A B a) [IsWeakHomotopyEquivalence f.map] [IsWeakHomotopyEquivalence a]
    (b : (B : SSet) ⟶ C) {c : (A : SSet) ⟶ C} (hc : a ≫ b = c) :
    Function.Bijective (fun h : HomotopyClass B C b ↦ h.precomp f hc) := by
  have w : a ≫ b ≫ C.ι = c ≫ C.ι := by rw [← hc, Category.assoc]
  let p := fixedRestriction.precomp f.map a f.comm w
  have hp := fixedRestriction.bijective_mapπ₀_precomp f.map a f.comm w (K := Z)
  have he : (fun h : HomotopyClass B C b ↦ h.precomp f hc) =
      homotopyClassEquivπ₀.symm ∘ mapπ₀ p ∘ homotopyClassEquivπ₀ := by
    funext h
    apply homotopyClassEquivπ₀.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply, homotopyClassEquivπ₀_precomp f h hc, p]
  rw [he]
  exact homotopyClassEquivπ₀.symm.bijective.comp (hp.comp homotopyClassEquivπ₀.bijective)

end RelativeMorphism

end SSet
