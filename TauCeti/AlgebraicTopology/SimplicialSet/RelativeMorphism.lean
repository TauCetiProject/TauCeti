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
the fibre of the corresponding restriction map of mapping spaces. Relative homotopies are its
edges. For a Kan target, weak homotopy equivalences of both members of a pair induce bijections
on these relative homotopy classes (`RelativeMorphism.HomotopyClass.bijective_precomp`).
This gives the relative invariance needed to compare simplicial maps on a pair and on a
subdivided pair.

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
      (precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a)) := by
  have hw : (pre f).app K ≫ (pre i).app K = (pre j).app K := by
    rw [← NatTrans.comp_app, ← pre_map, w]
  have he : precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a) =
      fiber.map ((pre f).app K) hw ((ihomObj₀Equiv A K).symm a) := by
    rw [← cancel_mono (fixedRestriction i a).ι]
    simp
  rw [he]
  exact (monomorphisms SSet.{u}).rlp.of_isPullback
    (fiber.isPullback_map _ hw _) (rlp_monomorphisms_pre_app_of_isWeakHomotopyEquivalence f K)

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
  have hc : precomp m (𝟙 A') (i := r) (j := j)
      (by simpa only [Category.id_comp] using po.inr_desc f j sq.w) (Category.id_comp b) ≫
      precomp l g po.w h = precomp f g sq.w h := by
    rw [← cancel_mono (fixedRestriction i a).ι]
    simp only [Category.assoc, precomp_ι, precomp_ι_assoc, ← NatTrans.comp_app, ← pre_map]
    have hmf : l ≫ m = f := po.inl_desc _ _ _
    rw [hmf]
  rw [← hc]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hm
    ((monomorphisms SSet.{u}).rlp_of_isIso (precomp l g po.w h))

/-- A weak homotopy equivalence of pairs induces a bijection on connected components of
fixed-boundary mapping spaces into a Kan complex. Both boundary inclusions are monomorphisms. -/
lemma bijective_mapπ₀_precomp (f : X ⟶ X') (g : A ⟶ A') [Mono i] [Mono j]
    [IsWeakHomotopyEquivalence f] [IsWeakHomotopyEquivalence g] (w : i ≫ f = g ≫ j)
    (h : g ≫ b = a) [KanComplex K] : Function.Bijective (mapπ₀ (precomp f g w h)) := by
  let m := mappingCylinder.map g i j w.symm
  let c := mappingCylinder.retraction g ≫ b
  have ws := (mappingCylinder.isPullback_source_map g i j w.symm).flip
  have wt := (mappingCylinder.isPullback_target_map g i j w.symm).flip
  have hs : mappingCylinder.source g ≫ c = a := by simp [c, h]
  have ht : mappingCylinder.target g ≫ c = b := by simp [c]
  have bs := bijective_mapπ₀_of_rlp_monomorphisms
    (rlp_monomorphisms_precomp_of_isPullback (j := m) _ _ ws hs)
  have bt := bijective_mapπ₀_of_rlp_monomorphisms
    (rlp_monomorphisms_precomp_of_isPullback (j := m) _ _ wt ht)
  have wr : m ≫ mappingCylinder.retraction f = mappingCylinder.retraction g ≫ j :=
    mappingCylinder.map_retraction g i j w.symm
  -- Restriction to the target end has the cylinder retraction as a section on mapping spaces.
  have he := precomp_comp (mappingCylinder.target f) (mappingCylinder.target g) wt.w ht
    (mappingCylinder.retraction f) (mappingCylinder.retraction g) wr (rfl : _ ≫ b = c)
  simp only [mappingCylinder.target_retraction, precomp_id] at he
  have br : Function.Bijective (mapπ₀ (precomp (mappingCylinder.retraction f)
      (mappingCylinder.retraction g) wr (rfl : _ ≫ b = c))) := by
    apply (Function.Bijective.of_comp_iff' bt _).1
    simp only [Function.comp_def, ← mapπ₀_comp_apply, he, mapπ₀_id_apply]
    exact Function.bijective_id
  -- The analogous composite at the source end is restriction along the original map of pairs.
  have hf := precomp_comp (mappingCylinder.source f) (mappingCylinder.source g) ws.w hs
    (mappingCylinder.retraction f) (mappingCylinder.retraction g) wr (rfl : _ ≫ b = c)
  simp only [mappingCylinder.source_retraction] at hf
  rw [← hf]
  simpa only [Function.comp_def, ← mapπ₀_comp_apply] using bs.comp br

end fixedRestriction

namespace RelativeMorphism

variable {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex} {a : (A : SSet) ⟶ B}

/-- Relative morphisms are the vertices of the mapping space with the prescribed boundary. -/
noncomputable def vertexEquiv : RelativeMorphism A B a ≃
    (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌ where
  toFun f := ⟨(ihomObj₀Equiv X Y).symm f.map, by
    apply mem_fiber_of_app_eq_map _ _ _ (𝟙 ⦋0⦌)
    simp [pre_app_app_ihomObj₀Equiv_symm]⟩
  invFun v := ⟨ihomObj₀Equiv X Y v.val, by
    have hv := fiber.app_coe_obj₀ ((pre A.ι).app Y) v
    rw [← (ihomObj₀Equiv X Y).symm_apply_apply v.val, pre_app_app_ihomObj₀Equiv_symm] at hv
    exact (ihomObj₀Equiv (A : SSet) Y).symm.injective hv⟩
  left_inv f := by ext; simp
  right_inv v := Subtype.ext (by simp)

@[simp]
lemma vertexEquiv_val (f : RelativeMorphism A B a) :
    (dsimp% only [Subfunctor.toFunctor_obj] (vertexEquiv f).val) =
      (ihomObj₀Equiv X Y).symm f.map := (rfl)

@[simp]
lemma vertexEquiv_symm_map (v : (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    (dsimp% only [Subfunctor.toFunctor_obj] (vertexEquiv.symm v).map) =
      ihomObj₀Equiv X Y v.val := (rfl)

/-- Relative homotopies correspond to edges of the fixed-boundary mapping space. -/
lemma nonempty_homotopy_iff_nonempty_edge (f g : RelativeMorphism A B a) :
    Nonempty (Homotopy f g) ↔ Nonempty (SSet.Edge (vertexEquiv f) (vertexEquiv g)) := by
  constructor
  · rintro ⟨H⟩
    let e := (ihomEdgeEquiv f.map g.map).symm (SSet.Homotopy.mk' H.h H.h₀ H.h₁)
    have he : e.edge ∈ (fixedRestriction A.ι (a ≫ B.ι)).obj _ := by
      have heq : e.edge = (ihomObjEquiv X Y).symm H.h :=
        (ihomEdgeEquiv_symm_apply_edge _ _ _).trans (ihomObjEquiv_symm_apply _ _).symm
      rw [mem_fixedRestriction_obj_iff, heq, Equiv.apply_symm_apply, H.rel]
    exact ⟨e.toSubcomplex _ he⟩
  · rintro ⟨e⟩
    let E : Edge ((ihomObj₀Equiv X Y).symm f.map) ((ihomObj₀Equiv X Y).symm g.map) :=
      (e.map (fixedRestriction A.ι (a ≫ B.ι)).ι).ofEq (vertexEquiv_val f) (vertexEquiv_val g)
    let H := ihomEdgeEquiv f.map g.map E
    refine ⟨⟨H.h, H.h₀, H.h₁, ?_⟩⟩
    have hh : H.h = ihomObjEquiv X Y e.edge.val :=
      (ihomEdgeEquiv_apply_h f.map g.map E).trans (ihomObjEquiv_apply _ _).symm
    rw [hh]
    exact (mem_fixedRestriction_obj_iff _ _ _).1 e.edge.property

/-- The component of the fixed-boundary mapping space containing a relative homotopy class. -/
private noncomputable def HomotopyClass.toπ₀ :
    HomotopyClass A B a → π₀ (fixedRestriction A.ι (a ≫ B.ι) : SSet) :=
  Quot.lift (fun f ↦ π₀.mk (vertexEquiv f)) (fun f g h ↦ by
    obtain ⟨e⟩ := (nonempty_homotopy_iff_nonempty_edge f g).1 h
    exact π₀.sound e)

-- Mathlib defines `homotopyClass` as `Quot.mk`, so this is the computation rule of `Quot.lift`.
private lemma HomotopyClass.toπ₀_homotopyClass (f : RelativeMorphism A B a) :
    HomotopyClass.toπ₀ f.homotopyClass = π₀.mk (vertexEquiv f) := rfl

/-- The relative homotopy class of a component of the fixed-boundary mapping space. -/
private noncomputable def HomotopyClass.ofπ₀ :
    π₀ (fixedRestriction A.ι (a ≫ B.ι) : SSet) → HomotopyClass A B a :=
  π₀.lift (fun v ↦ (vertexEquiv.symm v).homotopyClass) (fun x y e ↦ by
    obtain ⟨H⟩ := (nonempty_homotopy_iff_nonempty_edge (vertexEquiv.symm x) (vertexEquiv.symm y)).2
      (by simpa using Nonempty.intro e)
    exact H.eq)

private lemma HomotopyClass.ofπ₀_mk (v : (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    HomotopyClass.ofπ₀ (π₀.mk v) = (vertexEquiv.symm v).homotopyClass :=
  π₀.lift_mk _ _ _

/-- The relative homotopy classes are the connected components of the fixed-boundary mapping
space. -/
noncomputable def homotopyClassEquivπ₀ : HomotopyClass A B a ≃
    π₀ (fixedRestriction A.ι (a ≫ B.ι) : SSet) where
  toFun := HomotopyClass.toπ₀
  invFun := HomotopyClass.ofπ₀
  left_inv c := by
    obtain ⟨f, rfl⟩ := HomotopyClass.eq_homotopyClass c
    rw [HomotopyClass.toπ₀_homotopyClass, HomotopyClass.ofπ₀_mk, Equiv.symm_apply_apply]
  right_inv c := by
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    rw [HomotopyClass.ofπ₀_mk, HomotopyClass.toπ₀_homotopyClass, Equiv.apply_symm_apply]

@[simp]
lemma homotopyClassEquivπ₀_homotopyClass (f : RelativeMorphism A B a) :
    homotopyClassEquivπ₀ f.homotopyClass = π₀.mk (vertexEquiv f) :=
  HomotopyClass.toπ₀_homotopyClass f

@[simp]
lemma homotopyClassEquivπ₀_symm_mk (v : (fixedRestriction A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    homotopyClassEquivπ₀.symm (π₀.mk v) = (vertexEquiv.symm v).homotopyClass :=
  HomotopyClass.ofπ₀_mk v

/-- The equivalence with connected components respects precomposition of relative morphisms. -/
lemma homotopyClassEquivπ₀_precomp {Z : SSet.{u}} {C : Z.Subcomplex} {b : (B : SSet) ⟶ C}
    {c : (A : SSet) ⟶ C} (f : RelativeMorphism A B a) (h : HomotopyClass B C b)
    (hc : a ≫ b = c) :
    homotopyClassEquivπ₀ (h.precomp f hc) =
      mapπ₀ (fixedRestriction.precomp f.map a f.comm (by rw [← hc, Category.assoc]))
        (homotopyClassEquivπ₀ h) := by
  have w : a ≫ b ≫ C.ι = c ≫ C.ι := by rw [← hc, Category.assoc]
  obtain ⟨g, rfl⟩ := HomotopyClass.eq_homotopyClass h
  simp only [precomp_homotopyClass, homotopyClassEquivπ₀_homotopyClass, mapπ₀_mk]
  congr 1
  apply Subtype.ext
  rw [vertexEquiv_val]
  have hv : ((fixedRestriction.precomp f.map a f.comm w).app _ (vertexEquiv g)).val =
      ((pre f.map).app Z).app _ (vertexEquiv g).val := by
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, Subfunctor.ι_app,
      TypeCat.ofHom_apply] using
      congr($(fixedRestriction.precomp_ι f.map a f.comm w).app (op ⦋0⦌) (vertexEquiv g))
  rw [hv, vertexEquiv_val, pre_app_app_ihomObj₀Equiv_symm, comp_map]

/-- Precomposition by a weak homotopy equivalence of simplicial pairs induces a bijection
on homotopy classes of maps into a Kan complex with prescribed boundary values. The boundary
value `c` of the composite need only be propositionally equal to `a ≫ b`. -/
theorem HomotopyClass.bijective_precomp {Z : SSet.{u}} {C : Z.Subcomplex} [KanComplex Z]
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
