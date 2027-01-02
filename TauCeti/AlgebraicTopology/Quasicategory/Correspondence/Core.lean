/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Homotopy

/-!
# Correspondences with invertible right leg

On the homotopy category the span with legs `l` and `r` acts by the opposite of
`r⁻¹ ≫ l`. The middle square of a correspondence triangle proves functoriality.
This functor is an equivalence, without using higher horn fillers in correspondences.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

open HomotopyCategory

variable {C : SSet.{u}}

/-- Correspondences whose admissible edges are precisely the equivalences. -/
abbrev coreCorr (C : SSet.{u}) := corr C (C.core.obj (op ⦋1⦌))

variable {x y z : coreCorr C _⦋0⦌}

lemma isIso_sndEdge (f : (coreCorr C).Edge x y) : IsIso (homMk (sndEdge f)) :=
  ((Edge.edge_mem_core_iff (sndEdge f)).mp (sndLeg_mem f.edge)).isIso_homotopyCategoryHomMk

/-- Read a span with invertible right leg as a backwards morphism. -/
noncomputable def reverseMap (f : (coreCorr C).Edge x y) : mk (obj y) ⟶ mk (obj x) :=
  have := isIso_sndEdge f
  inv (homMk (sndEdge f)) ≫ homMk (fstEdge f)

@[reassoc (attr := simp)]
lemma sndEdge_reverseMap (f : (coreCorr C).Edge x y) :
    homMk (sndEdge f) ≫ reverseMap f = homMk (fstEdge f) := by
  have := isIso_sndEdge f
  simp [reverseMap]

lemma reverseMap_id (x : coreCorr C _⦋0⦌) : reverseMap (Edge.id x) = 𝟙 _ := by
  have := isIso_sndEdge (Edge.id x)
  rw [← cancel_epi (homMk (sndEdge (Edge.id x))), sndEdge_reverseMap, Category.comp_id]
  exact congrArg homMk (Edge.ext ((fstLeg_id x).trans (sndLeg_id x).symm))

/-- The backwards morphism associated to a composite is the reverse composite. -/
lemma reverseMap_comp
    {f : (coreCorr C).Edge x y} {g : (coreCorr C).Edge y z} {h : (coreCorr C).Edge x z}
    (t : Edge.CompStruct f g h) : reverseMap g ≫ reverseMap f = reverseMap h := by
  let p := pullback t.simplex
  have hy : (square.edgeSnd p 1).edge = (fstEdge g).edge := by
    rw [edgeSnd_one, t.d₀, fstEdge_edge]
  have hx : (square.edgeFst p 1).edge = (sndEdge f).edge := by
    rw [edgeFst_one, t.d₂, sndEdge_edge]
  obtain ⟨l, hl, hl', hl''⟩ := fstLeg_comp t.simplex
  obtain ⟨r, hr, hr', hr''⟩ := sndLeg_comp t.simplex
  rw [t.d₂] at hl'
  rw [t.d₀] at hr'
  rw [t.d₁] at hl'' hr''
  have hs : square.vertex p 0 0 = apex h := by
    rw [← (square.edgeSnd p 0).src_eq, ← hl, apex, ← hl'']
    exact (δ_comp_δ_self_apply (i := 1) l).symm
  let a := (square.edgeSnd p 0).ofEq hs
    (show _ = apex f by rw [← (square.edgeFst p 1).src_eq, hx, (sndEdge f).src_eq])
  let b := (square.edgeFst p 0).ofEq hs
    (show _ = apex g by rw [← (square.edgeSnd p 1).src_eq, hy, (fstEdge g).src_eq])
  have ha : homMk a ≫ homMk (fstEdge f) = homMk (fstEdge h) :=
    homMk_comp_homMk (.mk l hl hl' hl'')
  have hb : homMk b ≫ homMk (sndEdge g) = homMk (sndEdge h) :=
    homMk_comp_homMk (.mk r hr hr' hr'')
  have hab := square.homMk_comp_homMk_eq_of_edge_eq p
    (f := b) (g := fstEdge g) (f' := a) (g' := sndEdge f) rfl hy rfl hx
  have := isIso_sndEdge h
  rw [← cancel_epi (homMk (sndEdge h)), sndEdge_reverseMap, ← hb, Category.assoc,
    sndEdge_reverseMap_assoc, ← Category.assoc, hab, Category.assoc, sndEdge_reverseMap, ha]

/-- The functor from the homotopy category of correspondences with invertible right
leg to the opposite homotopy category of the original quasicategory. -/
noncomputable def reverseFunctor (C : SSet.{u}) :
    (coreCorr C).HomotopyCategory ⥤ C.HomotopyCategoryᵒᵖ :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (coreCorr C))
    (fun x ↦ op (mk (obj x)))
    (fun e ↦ (reverseMap (Edge.ofTruncated e)).op)
    (fun x ↦ congrArg Quiver.Hom.op (reverseMap_id x))
    (fun t ↦ congrArg Quiver.Hom.op (reverseMap_comp (Edge.CompStruct.ofTruncated t)))

@[simp]
lemma reverseFunctor_obj (x : coreCorr C _⦋0⦌) :
    (reverseFunctor C).obj (mk x) = op (mk (obj x)) := rfl

@[simp]
lemma reverseFunctor_map (f : (coreCorr C).Edge x y) :
    (reverseFunctor C).map (homMk f) = (reverseMap f).op := by
  unfold reverseFunctor homMk
  erw [Truncated.HomotopyCategory.lift_map_homMk
    (map_comp := fun t ↦ congrArg Quiver.Hom.op (reverseMap_comp (Edge.CompStruct.ofTruncated t)))]
  rfl

variable [Quasicategory C]

/-- Equality of backwards morphisms detects left homotopy. -/
lemma reverseMap_eq_iff {f g : (coreCorr C).Edge x y} :
    reverseMap f = reverseMap g ↔ Nonempty (Edge.HomotopyL f g) := by
  constructor
  · intro h
    have := isIso_sndEdge f
    have := isIso_sndEdge g
    refine (nonempty_homotopyL_iff isGeometricSetup_core).mpr
      ⟨asIso (homMk (sndEdge g)) ≪≫ (asIso (homMk (sndEdge f))).symm, ?_, ?_⟩
    · change (homMk (sndEdge g) ≫ inv (homMk (sndEdge f))) ≫ _ = _
      rw [Category.assoc]
      change homMk (sndEdge g) ≫ reverseMap f = _
      rw [h, sndEdge_reverseMap]
    · simp
  · rintro ⟨t⟩
    simpa [reverseMap_id] using reverseMap_comp t

/-- Every backwards morphism is represented by a span with identity right leg. -/
lemma reverseMap_surjective :
    Function.Surjective (reverseMap : (coreCorr C).Edge x y → _) := by
  intro k
  obtain ⟨e, rfl⟩ := HomotopyCategory.homMk_surjective k
  let s : Span (C.core.obj (op ⦋1⦌)) (obj x) (obj y) :=
    ⟨e.edge, (Edge.id (obj y)).edge, e.src_eq.trans (Edge.id _).src_eq.symm,
      e.tgt_eq, (Edge.id _).tgt_eq, (Edge.edge_mem_core_iff _).mpr (Edge.isEquivalence_id _)⟩
  obtain ⟨f, hf⟩ := (span_bijective (x := x) (y := y) isGeometricSetup_core).surjective s
  have := isIso_sndEdge f
  refine ⟨f, ?_⟩
  rw [← cancel_epi (homMk (sndEdge f)), sndEdge_reverseMap]
  exact (homMk_comp_homMk ((Edge.CompStruct.idComp e).ofEq
    (f₀₁ := sndEdge f) (f₁₂ := e) (f₀₂ := fstEdge f)
    (congrArg Span.snd hf).symm rfl (congrArg Span.fst hf).symm)).symm

instance : (reverseFunctor C).Full where
  map_surjective {X Y} := by
    cases X with | mk x =>
    cases Y with | mk y =>
    intro k
    obtain ⟨f, hf⟩ := reverseMap_surjective (x := x) (y := y) k.unop
    exact ⟨homMk f, (reverseFunctor_map f).trans (congrArg Quiver.Hom.op hf)⟩

instance : (reverseFunctor C).Faithful where
  map_injective {X Y} := by
    cases X with | mk x =>
    cases Y with | mk y =>
    intro f g h
    obtain ⟨f, rfl⟩ := homMk_surjective (x := x) (y := y) isGeometricSetup_core f
    obtain ⟨g, rfl⟩ := homMk_surjective (x := x) (y := y) isGeometricSetup_core g
    rw [reverseFunctor_map, reverseFunctor_map] at h
    obtain ⟨t⟩ := reverseMap_eq_iff.mp (Quiver.Hom.op_inj h)
    simpa using homMk_comp_homMk t

instance : (reverseFunctor C).EssSurj where
  mem_essImage Y := by
    obtain ⟨Y, rfl⟩ := op_surjective Y
    cases Y with | mk y =>
    obtain ⟨x, hx⟩ := (objEquiv (C := C) isGeometricSetup_core).surjective y
    exact ⟨mk x, ⟨eqToIso (by rw [reverseFunctor_obj, ← hx]; rfl)⟩⟩

instance : (reverseFunctor C).IsEquivalence where

/-- For the minimal geometric setup the homotopy category of correspondences
is equivalent to the opposite of the original homotopy category. -/
noncomputable def coreHomotopyEquivalence (C : SSet.{u}) [Quasicategory C] :
    (coreCorr C).HomotopyCategory ≌ C.HomotopyCategoryᵒᵖ :=
  (reverseFunctor C).asEquivalence

end SSet.corr
