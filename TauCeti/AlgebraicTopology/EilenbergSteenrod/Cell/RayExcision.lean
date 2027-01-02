/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Cell.RayTriple
public import TauCeti.AlgebraicTopology.EilenbergSteenrod.Triple
import Mathlib.Tactic.Linarith

/-!
# Excision and suspension at a point

In the punctured product, remove the lower closed half-space. The remaining
pair retracts onto the slice at height one. Along with the exact sequence of
the ray triple, this shifts both dimension and homology degree by one.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits Set Topology TopPair

universe u

namespace TauCeti.TopTriple

variable (E : Type u) [TopologicalSpace E] [Zero E]

/-- The upper open half-space. -/
abbrev upperHalf := {p : E × ℝ | 0 < p.2}

/-- The pair after excision in the complement of the origin. -/
abbrev upperPair : TopPair.{u} :=
  TopPair.ofSubset (X := TopCat.of (upperHalf E)) {p | p.val.1 ≠ 0}

omit [TopologicalSpace E] in
/-- The upper half-space in the punctured product. -/
theorem upperHalf_subset : upperHalf E ⊆ {(0 : E × ℝ)}ᶜ := by
  rintro _ h rfl
  exact lt_irrefl (0 : ℝ) h

/-- Inclusion into the inner pair of the ray triple. -/
def upperInclusion : upperPair E ⟶ innerPair.obj (rayTriple E) :=
  TopPair.ofHom (TopCat.ofHom (ContinuousMap.inclusion (upperHalf_subset E)))
    (TopCat.ofHom ⟨fun p ↦ ⟨p.val.val, fun h ↦ p.property h.1⟩, by fun_prop⟩) rfl

/-- Excision of the lower closed half-space inside the punctured product. -/
instance [T1Space E] : IsExcisive (upperInclusion E) where
  isEmbedding_fst := Topology.IsEmbedding.inclusion (upperHalf_subset E)
  range_fst_map := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨p.val, rfl⟩, ⟨Hom.snd (upperInclusion E) p, rfl⟩⟩
    · rintro ⟨⟨p, rfl⟩, ⟨q, hq⟩⟩
      have he : q.val = p.val := congrArg Subtype.val hq
      refine ⟨⟨p, ?_⟩, rfl⟩
      exact fun h ↦ q.property (he.symm ▸
        (show p.val.1 = 0 ∧ 0 ≤ p.val.2 from ⟨h, le_of_lt p.property⟩))
  closure_range_fst_compl := by
    have ho : IsOpen (rayCompl E) :=
      ((isClosed_singleton (X := E) (x := 0)).preimage continuous_fst |>.inter
        (isClosed_le continuous_const continuous_snd)).isOpen_compl
    have hr : IsOpen (range (innerPair.obj (rayTriple E)).map) := by
      rw [show range (innerPair.obj (rayTriple E)).map = Subtype.val ⁻¹' rayCompl E from
        range_ofInclusion_map (X := TopCat.of (E × ℝ)) (rayCompl_subset E)]
      exact ho.preimage continuous_subtypeVal
    rw [hr.interior_eq]
    have hi : IsOpen (range (Hom.fst (upperInclusion E))) := by
      have he : range (Hom.fst (upperInclusion E)) = Subtype.val ⁻¹' upperHalf E := by
        ext p
        constructor
        · rintro ⟨q, rfl⟩
          exact q.property
        · intro hp
          exact ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩
      rw [he]
      exact (isOpen_lt continuous_const continuous_snd).preimage continuous_subtypeVal
    rw [hi.isClosed_compl.closure_eq]
    intro p hp
    refine ⟨⟨p.val, ?_⟩, Subtype.ext rfl⟩
    rintro ⟨hx, ht⟩
    have hpos : 0 < p.val.2 := ht.lt_of_ne fun h ↦
      p.property (Prod.ext hx h.symm)
    exact hp ⟨⟨p.val, hpos⟩, Subtype.ext rfl⟩

/-- Projection from the upper half-space forgets height. -/
def upperProjection :
    upperPair E ⟶ TopPair.ofSubset (X := TopCat.of E) {0}ᶜ :=
  ofSubsetMap (TopCat.ofHom ⟨fun p : upperHalf E ↦ p.val.1, by fun_prop⟩) fun _ hx ↦ hx

/-- Inclusion of the slice at height one. -/
def upperSlice :
    TopPair.ofSubset (X := TopCat.of E) {0}ᶜ ⟶ upperPair E :=
  ofSubsetMap (TopCat.ofHom
    (⟨fun x ↦ ⟨(x, 1), (zero_lt_one : (0 : ℝ) < 1)⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩ : C(E, upperHalf E)))
    fun _ hx ↦ hx

@[simp]
lemma upperSlice_projection :
    upperSlice E ≫ upperProjection E = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  erw [Hom.fst_comp, upperProjection, upperSlice, ofSubsetMap_fst, ofSubsetMap_fst]
  rfl

/-- Deform the upper half-space to height one, keeping the first coordinate. -/
def upperRetraction :
    TopPair.Homotopy (𝟙 (upperPair E)) (upperProjection E ≫ upperSlice E) := by
  let f : TopCat.Homotopy (𝟙 (TopCat.of (upperHalf E)))
      (Hom.fst (upperProjection E ≫ upperSlice E)) :=
    { toFun := fun p ↦ ⟨(p.2.val.1, (1 - (p.1 : ℝ)) * p.2.val.2 + (p.1 : ℝ)), by
        have h : 0 < p.2.val.2 := p.2.property
        have h₀ := p.1.property.1
        have h₁ := p.1.property.2
        change 0 < (1 - (p.1 : ℝ)) * p.2.val.2 + (p.1 : ℝ)
        rcases h₁.eq_or_lt with he | ht
        · rw [he]; simp
        · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) h) h₀⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (by
        change (1 - (0 : ℝ)) * x.val.2 + 0 = x.val.2
        simp))
      map_one_left := fun x ↦ by
        erw [Hom.fst_comp, upperProjection, upperSlice, ofSubsetMap_fst, ofSubsetMap_fst]
        refine Subtype.ext (Prod.ext rfl ?_)
        change (1 - (1 : ℝ)) * x.val.2 + 1 = 1
        simp }
  have H := ofSubsetHomotopy (B := {p : upperHalf E | p.val.1 ≠ 0})
    (B' := {p : upperHalf E | p.val.1 ≠ 0}) (g₀ := 𝟙 _) (g₁ := Hom.fst
      (upperProjection E ≫ upperSlice E)) f (fun _ _ hp ↦ hp)
  erw [ofSubsetMap_id] at H
  convert H using 1
  apply TopPair.hom_ext_of_fst
  erw [ofSubsetMap_fst]

/-- The height projection induces an isomorphism for every homotopy invariant
homology pretheory. -/
theorem isIso_upperProjection {C : Type*} [Category* C] [HasZeroMorphisms C]
    {ι : Type*} {c : ComplexShape ι} (H : HomologyPretheory.{u} C c)
    [H.IsHomotopyInvariant] (i : ι) : IsIso ((H.Hₚ i).map (upperProjection E)) := by
  refine ⟨(H.Hₚ i).map (upperSlice E), ?_, ?_⟩
  · rw [← CategoryTheory.Functor.map_comp, ← H.map_eq_of_homotopy (upperRetraction E),
      CategoryTheory.Functor.map_id]
  · rw [← CategoryTheory.Functor.map_comp, upperSlice_projection, CategoryTheory.Functor.map_id]

end TauCeti.TopTriple

end
end
