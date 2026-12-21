/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.MappingCylinder
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Restriction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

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

/-- The mapping space of maps from `X` into `K` whose restriction along `i` is `a`.
A parameterized family has constant restriction along `i`. -/
abbrev relativeMappingSpace (i : A ⟶ X) (a : A ⟶ K) : ((ihom X).obj K).Subcomplex :=
  fiber ((pre i).app K) ((ihomObj₀Equiv A K).symm a)

namespace relativeMappingSpace

variable {i : A ⟶ X} {j : A' ⟶ X'} {a : A ⟶ K} {b : A' ⟶ K}

/-- A family of maps has the prescribed restriction exactly when its uncurried map is
constant along the boundary in the parameter direction. -/
lemma range_le_iff {P : SSet.{u}} (v : P ⟶ (ihom X).obj K) :
    Subcomplex.range v ≤ relativeMappingSpace i a ↔ i ▷ P ≫ uncurry v = fst A P ≫ a := by
  rw [range_le_fiber_iff, const_ihomObj₀Equiv_symm, eq_curry_iff, uncurry_pre_app]

/-- Precomposition of families with fixed restriction along a commutative square. -/
noncomputable def precomp (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a) :
    (relativeMappingSpace j b : SSet) ⟶ relativeMappingSpace i a :=
  fiber.lift ((relativeMappingSpace j b).ι ≫ (pre f).app K) _ _ (by
    rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, w, pre_map, NatTrans.comp_app,
      ← Category.assoc, fiber.ι_comp, const_comp, pre_app_app_ihomObj₀Equiv_symm, h])

@[reassoc (attr := simp)]
lemma precomp_ι (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a) :
    precomp f g w h ≫ (relativeMappingSpace i a).ι =
      (relativeMappingSpace j b).ι ≫ (pre f).app K :=
  fiber.lift_ι _ _ _ _

@[simp]
lemma precomp_id (i : A ⟶ X) (a : A ⟶ K) :
    precomp (𝟙 X) (𝟙 A) (i := i) (j := i) (by simp) (Category.id_comp a) = 𝟙 _ := by
  rw [← cancel_mono (relativeMappingSpace i a).ι]
  simp

/-- Precomposition of families along a composite of commutative squares. -/
lemma precomp_comp {A'' X'' : SSet.{u}} {k : A'' ⟶ X''} {c : A'' ⟶ K}
    (f : X ⟶ X') (g : A ⟶ A') (w : i ≫ f = g ≫ j) (h : g ≫ b = a)
    (f' : X' ⟶ X'') (g' : A' ⟶ A'') (w' : j ≫ f' = g' ≫ k) (h' : g' ≫ c = b) :
    precomp f' g' w' h' ≫ precomp f g w h =
      precomp (f ≫ f') (g ≫ g')
        (by simp only [Category.assoc, reassoc_of% w, w']) (by simp [h', h]) := by
  rw [← cancel_mono (relativeMappingSpace i a).ι]
  simp [pre_map]

/-- The restriction of a fixed-boundary mapping space along a pushout square is an
isomorphism. -/
lemma isIso_precomp_of_isPushout (f : X ⟶ X') (g : A ⟶ A') (sq : IsPushout i g f j)
    (h : g ≫ b = a) : IsIso (precomp f g sq.w h) := by
  have pb : IsPullback ((pre f).app K) ((pre j).app K) ((pre i).app K) ((pre g).app K) :=
    sq.flip.op.map (internalHom.flip.obj K)
  let e := fiber.isoOfIsPullbackOfEq pb (pre_app_app_ihomObj₀Equiv_symm g b |>.trans
    (congrArg (ihomObj₀Equiv A K).symm h))
  have he : e.hom = precomp f g sq.w h := by
    rw [← cancel_mono (relativeMappingSpace i a).ι]
    simp [e]
  rw [← he]
  infer_instance

/-- If the map of ambient simplicial sets is a monic weak equivalence and the boundary is
unchanged, the restriction on the fixed-boundary mapping spaces is a trivial fibration. -/
lemma rlp_monomorphisms_precomp_id (f : X ⟶ X') [Mono f] [IsWeakHomotopyEquivalence f]
    (j : A ⟶ X') (w : i ≫ f = j) (a : A ⟶ K) [KanComplex K] :
    (monomorphisms SSet.{u}).rlp
      (precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a)) := by
  have hw : (pre f).app K ≫ (pre i).app K = (pre j).app K := by
    rw [← NatTrans.comp_app, ← pre_map, w]
  have he : precomp (i := i) (j := j) f (𝟙 A) (by simpa using w) (Category.id_comp a) =
      fiber.map ((pre f).app K) hw ((ihomObj₀Equiv A K).symm a) := by
    rw [← cancel_mono (relativeMappingSpace i a).ι]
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
  have hm := rlp_monomorphisms_precomp_id (i := r) m j (po.inr_desc _ _ _) b
  have hc : precomp m (𝟙 A') (i := r) (j := j)
      (by simpa only [Category.id_comp] using po.inr_desc f j sq.w) (Category.id_comp b) ≫
      precomp l g po.w h = precomp f g sq.w h := by
    rw [← cancel_mono (relativeMappingSpace i a).ι]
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

end relativeMappingSpace

namespace RelativeMorphism

variable {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex} {a : (A : SSet) ⟶ B}

/-- Relative morphisms are the vertices of the mapping space with the prescribed boundary. -/
noncomputable def vertexEquiv : RelativeMorphism A B a ≃
    (relativeMappingSpace A.ι (a ≫ B.ι) : SSet) _⦋0⦌ where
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
lemma vertexEquiv_symm_map (v : (relativeMappingSpace A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    (dsimp% only [Subfunctor.toFunctor_obj] (vertexEquiv.symm v).map) =
      ihomObj₀Equiv X Y v.val := (rfl)

/-- Relative homotopies correspond to edges of the fixed-boundary mapping space. -/
lemma nonempty_homotopy_iff_nonempty_edge (f g : RelativeMorphism A B a) :
    Nonempty (Homotopy f g) ↔ Nonempty (SSet.Edge (vertexEquiv f) (vertexEquiv g)) := by
  constructor
  · rintro ⟨H⟩
    let e := (ihomEdgeEquiv f.map g.map).symm (SSet.Homotopy.mk' H.h H.h₀ H.h₁)
    have he : e.edge ∈ (relativeMappingSpace A.ι (a ≫ B.ι)).obj _ := by
      apply mem_fiber_of_app_eq_map _ _ _ (SimplexCategory.σ 0)
      have heq : e.edge = yonedaEquiv (curry H.h) := ihomEdgeEquiv_symm_apply_edge _ _ _
      rw [heq, ← yonedaEquiv_comp, curry_pre_app, H.rel, ← σ_zero_ihomObj₀Equiv_symm]
      rfl
    exact ⟨e.toSubcomplex _ he⟩
  · rintro ⟨e⟩
    let E : Edge ((ihomObj₀Equiv X Y).symm f.map) ((ihomObj₀Equiv X Y).symm g.map) :=
      (e.map (relativeMappingSpace A.ι (a ≫ B.ι)).ι).ofEq (vertexEquiv_val f) (vertexEquiv_val g)
    let H := ihomEdgeEquiv f.map g.map E
    refine ⟨⟨H.h, H.h₀, H.h₁, ?_⟩⟩
    have he := e.edge.property
    rw [mem_fiber_iff] at he
    have he' : ((pre A.ι).app Y).app _ e.edge.val =
        yonedaEquiv (curry (fst (A : SSet) Δ[1] ≫ (a ≫ B.ι))) := by
      have hσ : (op ⦋1⦌).unop.const ⦋0⦌ 0 = SimplexCategory.σ 0 := Subsingleton.elim _ _
      rw [hσ, ← SimplicialObject.σ_def, σ_zero_ihomObj₀Equiv_symm] at he
      exact he
    have hh : H.h = uncurry (yonedaEquiv.symm e.edge.val) :=
      ihomEdgeEquiv_apply_h f.map g.map E
    rw [hh, ← uncurry_pre_app, yonedaEquiv_symm_comp, he', Equiv.symm_apply_apply, uncurry_curry]

/-- The relative homotopy classes are the connected components of the fixed-boundary mapping
space. -/
noncomputable def homotopyClassEquivPiZero : HomotopyClass A B a ≃
    π₀ (relativeMappingSpace A.ι (a ≫ B.ι) : SSet) where
  toFun := Quot.lift (fun f ↦ π₀.mk (vertexEquiv f)) (fun f g h ↦ by
    obtain ⟨e⟩ := (nonempty_homotopy_iff_nonempty_edge f g).1 h
    exact π₀.sound e)
  invFun := π₀.lift (fun v ↦ (vertexEquiv.symm v).homotopyClass) (fun x y e ↦ by
    obtain ⟨H⟩ := (nonempty_homotopy_iff_nonempty_edge (vertexEquiv.symm x) (vertexEquiv.symm y)).2
      (by simpa using Nonempty.intro e)
    exact H.eq)
  left_inv c := by
    obtain ⟨f, rfl⟩ := HomotopyClass.eq_homotopyClass c
    -- Compute the two quotient maps on a representative.
    change π₀.lift _ _ (π₀.mk (vertexEquiv f)) = f.homotopyClass
    rw [π₀.lift_mk, Equiv.symm_apply_apply]
  right_inv c := by
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    rw [π₀.lift_mk]
    -- The outer quotient map reduces on the representative of the relative class.
    change π₀.mk (vertexEquiv (vertexEquiv.symm v)) = π₀.mk v
    rw [Equiv.apply_symm_apply]

@[simp]
lemma homotopyClassEquivPiZero_homotopyClass (f : RelativeMorphism A B a) :
    homotopyClassEquivPiZero f.homotopyClass = π₀.mk (vertexEquiv f) := (rfl)

@[simp]
lemma homotopyClassEquivPiZero_symm_mk (v : (relativeMappingSpace A.ι (a ≫ B.ι) : SSet) _⦋0⦌) :
    homotopyClassEquivPiZero.symm (π₀.mk v) = (vertexEquiv.symm v).homotopyClass :=
  (rfl)

/-- The equivalence with connected components respects precomposition of relative morphisms. -/
lemma homotopyClassEquivPiZero_precomp {Z : SSet.{u}} {C : Z.Subcomplex} {b : (B : SSet) ⟶ C}
    (f : RelativeMorphism A B a) (h : HomotopyClass B C b) :
    homotopyClassEquivPiZero (h.precomp f (rfl : a ≫ b = a ≫ b)) =
      mapπ₀ (relativeMappingSpace.precomp f.map a f.comm (Category.assoc a b C.ι).symm)
        (homotopyClassEquivPiZero h) := by
  obtain ⟨g, rfl⟩ := HomotopyClass.eq_homotopyClass h
  simp only [precomp_homotopyClass, homotopyClassEquivPiZero_homotopyClass, mapπ₀_mk]
  congr 1
  apply Subtype.ext
  rw [vertexEquiv_val]
  have hv : ((relativeMappingSpace.precomp f.map a f.comm
      (Category.assoc a b C.ι).symm).app _ (vertexEquiv g)).val =
      ((pre f.map).app Z).app _ (vertexEquiv g).val :=
    congr($(relativeMappingSpace.precomp_ι f.map a f.comm
      (Category.assoc a b C.ι).symm).app (op ⦋0⦌) (vertexEquiv g))
  rw [hv, vertexEquiv_val, pre_app_app_ihomObj₀Equiv_symm, comp_map]

/-- Precomposition by a weak homotopy equivalence of simplicial pairs induces a bijection
on homotopy classes of maps into a Kan complex with prescribed boundary values. -/
theorem HomotopyClass.bijective_precomp {Z : SSet.{u}} {C : Z.Subcomplex} [KanComplex Z]
    (f : RelativeMorphism A B a) [IsWeakHomotopyEquivalence f.map] [IsWeakHomotopyEquivalence a]
    (b : (B : SSet) ⟶ C) : Function.Bijective
      (fun h : HomotopyClass B C b ↦ h.precomp f (rfl : a ≫ b = a ≫ b)) := by
  let p := relativeMappingSpace.precomp f.map a f.comm (Category.assoc a b C.ι).symm
  have hp := relativeMappingSpace.bijective_mapπ₀_precomp f.map a f.comm
    (Category.assoc a b C.ι).symm (K := Z)
  have he : (fun h : HomotopyClass B C b ↦ h.precomp f (rfl : a ≫ b = a ≫ b)) =
      homotopyClassEquivPiZero.symm ∘ mapπ₀ p ∘ homotopyClassEquivPiZero := by
    funext h
    apply homotopyClassEquivPiZero.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply, homotopyClassEquivPiZero_precomp, p]
  rw [he]
  exact homotopyClassEquivPiZero.symm.bijective.comp (hp.comp homotopyClassEquivPiZero.bijective)

end RelativeMorphism

end SSet
