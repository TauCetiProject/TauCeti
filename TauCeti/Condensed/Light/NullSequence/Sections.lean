/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.NullSequence.Basic
public import Mathlib.Condensed.Light.Monoidal

import TauCeti.CategoryTheory.Monoidal.Preadditive
import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.Monoidal
import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Families of null sequences as sections

For a light profinite set `S`, maps `nullSeq R ⊗ R[S] ⟶ M` are the same as sections of `M` on
`ℕ∪{∞} × S` that vanish on `{∞} × S`: families of null sequences in `M` parametrized by `S`.
Under this identification, precomposition with the null shift is restriction along successor in
the first coordinate, and the parameter is restricted by precomposition in the second coordinate.

This identification is used in `TauCeti.Condensed.Light.Solid.Basic` to restate solidity as
unique summability of families of null sequences (`isLightSolid_iff_existsUnique`), the
null-sequence criterion of Rodríguez Camargo, *Notes on Solid Geometry*, Definition 3.2.1,
written out in sections.

Restriction of a family `y` of null sequences along a map into `ℕ∪{∞} × X` vanishes when the map
lands at infinity (`TauCeti.map_eq_zero_of_fst_eq_sequenceInfty`). Restrictions along maps whose
nontrivial parts have disjoint loci add up (`TauCeti.map_eq_map_add_map`): this is how identities
between reindexed families, such as splitting a sequence into two disjointly supported pieces, are
checked pointwise on a cover of the parameter space by two closed subsets.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory LightCondensed Opposite

namespace TauCeti

section NullFamilies

open CartesianMonoidalCategory LightProfinite

variable {R : Type u} [Ring R] (M : LightCondMod R)

/-- A closed subset of a light profinite set, as a light profinite set. -/
private noncomputable def closedPart {W : LightProfinite.{u}} (K : Set W) (hK : IsClosed K) :
    LightProfinite.{u} :=
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  LightProfinite.of K

/-- The inclusion of a closed subset. -/
private noncomputable def closedPartι {W : LightProfinite.{u}} (K : Set W) (hK : IsClosed K) :
    closedPart K hK ⟶ W :=
  ConcreteCategory.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

/-- Sections over a light profinite set are determined by their restrictions to two closed
subsets covering it. -/
private lemma ext_of_isClosed_cover {W : LightProfinite.{u}} {K₁ K₂ : Set W} (h₁ : IsClosed K₁)
    (h₂ : IsClosed K₂) (hcov : ∀ w, w ∈ K₁ ∨ w ∈ K₂) {x y : M.obj.obj (op W)}
    (hx₁ : M.obj.map (closedPartι K₁ h₁).op x = M.obj.map (closedPartι K₁ h₁).op y)
    (hx₂ : M.obj.map (closedPartι K₂ h₂).op x = M.obj.map (closedPartι K₂ h₂).op y) :
    x = y := by
  let K (b : Bool) : Set W := cond b K₁ K₂
  have hK (b : Bool) : IsClosed (K b) := by cases b <;> assumption
  refine LightCondMod.ext_of_jointly_surjective M (fun b ↦ closedPartι (K b) (hK b))
    (fun w ↦ ?_) fun b ↦ ?_
  · rcases hcov w with h | h
    · exact ⟨true, ⟨w, h⟩, rfl⟩
    · exact ⟨false, ⟨w, h⟩, rfl⟩
  · cases b
    · exact hx₂
    · exact hx₁

variable {M}

/-- A family of null sequences restricts to zero along a map into the copy of the parameter
space at infinity. -/
lemma map_eq_zero_of_fst_eq_sequenceInfty {X W : LightProfinite.{u}}
    {y : M.obj.obj (op (liftedSequence ⊗ X))} (hy : M.obj.map (inftyPoint ▷ X).op y = 0)
    (α : W ⟶ liftedSequence ⊗ X) (hα : ∀ w, fst liftedSequence X (α w) = sequenceInfty) :
    M.obj.map α.op y = 0 := by
  have h : α = lift (CompHausLike.const W (PUnit.unit : LightProfinite.of PUnit.{u + 1}))
      (α ≫ snd _ _) ≫ inftyPoint ▷ X := by
    refine ConcreteCategory.hom_ext _ _ fun w ↦ ?_
    rw [ConcreteCategory.comp_apply, LightProfinite.lift_apply, whiskerRight_prodMk,
      inftyPoint_apply, ConcreteCategory.comp_apply, ← hα w]
    generalize α w = p
    induction p using prodMk_induction with | h a b
    rfl
  rw [h, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hy, map_zero]

/-- Restriction of a family of null sequences along a map `γ` that agrees pointwise with one of
two maps `α` and `β` while the other one lands at infinity is the sum of the restrictions
along `α` and `β`. -/
lemma map_eq_map_add_map {X W : LightProfinite.{u}} {y : M.obj.obj (op (liftedSequence ⊗ X))}
    (hy : M.obj.map (inftyPoint ▷ X).op y = 0) (α β γ : W ⟶ liftedSequence ⊗ X)
    (h : ∀ w, (fst liftedSequence X (α w) = sequenceInfty ∧ γ w = β w) ∨
      (fst liftedSequence X (β w) = sequenceInfty ∧ γ w = α w)) :
    M.obj.map γ.op y = M.obj.map α.op y + M.obj.map β.op y := by
  have hc (f : W ⟶ liftedSequence ⊗ X) :
      IsClosed {w | fst liftedSequence X (f w) = sequenceInfty} :=
    isClosed_singleton.preimage (f ≫ fst _ _).hom.hom.continuous
  have he (f g : W ⟶ liftedSequence ⊗ X) : IsClosed {w | f w = g w} :=
    isClosed_eq f.hom.hom.continuous g.hom.hom.continuous
  have hres {K : Set W} (hK : IsClosed K) (f : W ⟶ liftedSequence ⊗ X) :
      M.obj.map (closedPartι K hK).op (M.obj.map f.op y) =
        M.obj.map (closedPartι K hK ≫ f).op y := by
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  refine ext_of_isClosed_cover M ((hc α).inter (he γ β)) ((hc β).inter (he γ α)) h ?_ ?_
  · rw [map_add, hres, hres, hres,
      map_eq_zero_of_fst_eq_sequenceInfty hy (closedPartι _ _ ≫ α) fun w ↦ by
        exact w.property.1, zero_add,
      show closedPartι _ ((hc α).inter (he γ β)) ≫ γ = closedPartι _ _ ≫ β from
        ConcreteCategory.hom_ext _ _ fun w ↦ w.property.2]
  · rw [map_add, hres, hres, hres,
      map_eq_zero_of_fst_eq_sequenceInfty hy (closedPartι _ _ ≫ β) fun w ↦ by
        exact w.property.1, add_zero,
      show closedPartι _ ((hc β).inter (he γ α)) ≫ γ = closedPartι _ _ ≫ α from
        ConcreteCategory.hom_ext _ _ fun w ↦ w.property.2]

end NullFamilies

variable (R : Type u) [CommRing R]

/-- The quotient `R[ℕ∪{∞} × S] ⟶ nullSeq R ⊗ R[S]` that kills the copy of `S` at infinity. -/
private noncomputable def nullSeqQuotient (S : LightProfinite.{u}) :
    (lightProfiniteToLightCondSet ⋙ free R).obj (liftedSequence.{u} ⊗ S) ⟶
      nullSeq R ⊗ (free R).obj S.toCondensed :=
  Functor.OplaxMonoidal.δ (lightProfiniteToLightCondSet ⋙ free R) liftedSequence S ≫
    (toReducedLightFree R).app (Under.mk inftyPoint) ▷ (free R).obj S.toCondensed

/-- The quotient kills the copy of `S` at infinity. -/
@[reassoc]
private lemma map_inftyPoint_comp_nullSeqQuotient (S : LightProfinite.{u}) :
    (free R).map (lightProfiniteToLightCondSet.map (inftyPoint ▷ S)) ≫ nullSeqQuotient R S = 0 := by
  rw [nullSeqQuotient, ← Functor.comp_map, ← Functor.OplaxMonoidal.δ_natural_left_assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map]
  have h : (free R).map (lightProfiniteToLightCondSet.map inftyPoint.{u}) ≫
      (toReducedLightFree R).app (Under.mk inftyPoint) = 0 :=
    free_map_comp_toReducedLightFree R (Under.mk inftyPoint)
  rw [← comp_whiskerRight, h, MonoidalPreadditive.zero_whiskerRight, comp_zero]

/-- The quotient intertwines successor in the first coordinate with the null shift. -/
@[reassoc]
private lemma nullSeqQuotient_comp_nullShift (S : LightProfinite.{u}) :
    nullSeqQuotient R S ≫ nullShift R ▷ (free R).obj S.toCondensed =
      (lightProfiniteToLightCondSet ⋙ free R).map (natShift ▷ S) ≫ nullSeqQuotient R S := by
  rw [nullSeqQuotient, assoc, ← comp_whiskerRight, toReducedLightFree_comp_nullShift,
    comp_whiskerRight, ← Functor.OplaxMonoidal.δ_natural_left_assoc, Functor.comp_map]
  -- The sides differ only in how objects of the composite free functor are written.
  rfl

/-- The quotient is natural in the parameter space. -/
@[reassoc]
private lemma nullSeqQuotient_comp_whiskerLeft {S T : LightProfinite.{u}} (g : S ⟶ T) :
    nullSeqQuotient R S ≫ nullSeq R ◁ (free R).map (lightProfiniteToLightCondSet.map g) =
      (lightProfiniteToLightCondSet ⋙ free R).map (liftedSequence ◁ g) ≫
        nullSeqQuotient R T := by
  rw [nullSeqQuotient, nullSeqQuotient, assoc, ← whisker_exchange,
    ← Functor.OplaxMonoidal.δ_natural_right_assoc]
  -- The sides differ only in how objects of the composite free functor are written.
  rfl

/-- The chosen splitting of the quotient is one minus the projection onto the copy of `S` at
infinity. -/
@[reassoc]
private lemma nullSeqQuotient_comp_retract (S : LightProfinite.{u}) :
    nullSeqQuotient R S ≫ (reducedLightFreeRetract R (Under.mk inftyPoint.{u})).i ▷ _ ≫
      Functor.LaxMonoidal.μ (lightProfiniteToLightCondSet ⋙ free R) liftedSequence S =
    𝟙 _ - (lightProfiniteToLightCondSet ⋙ free R).map
      ((CompHausLike.isTerminalPUnit.from liftedSequence.{u} ≫ inftyPoint) ▷ S) := by
  rw [nullSeqQuotient, assoc, ← comp_whiskerRight_assoc,
    toReducedLightFree_comp_reducedLightFreeRetract_i]
  have hμ := Functor.LaxMonoidal.μ_natural_left (lightProfiniteToLightCondSet ⋙ free R)
    (CompHausLike.isTerminalPUnit.from liftedSequence.{u} ≫ inftyPoint) S
  rw [← Functor.map_comp, sub_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub]
  -- The identity in the splitting lives over the underlying object of `Under.mk inftyPoint`.
  erw [MonoidalCategory.id_whiskerRight, id_comp, Functor.Monoidal.δ_μ, hμ,
    Functor.Monoidal.δ_μ_assoc]

/-- Maps out of `nullSeq R ⊗ R[S]` are sections on `ℕ∪{∞} × S` vanishing on `{∞} × S`. -/
noncomputable def nullSeqTensorFreeHomEquiv (S : LightProfinite.{u}) (M : LightCondMod R) :
    (nullSeq R ⊗ (free R).obj S.toCondensed ⟶ M) ≃+
      (M.obj.map (inftyPoint ▷ S).op).hom.toAddMonoidHom.ker where
  toFun g := ⟨(liftedSequence ⊗ S).freeModuleHomEquiv (nullSeqQuotient R S ≫ g), by
    rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, ModuleCat.Hom.hom,
      ← LightProfinite.freeModuleHomEquiv_comp, map_inftyPoint_comp_nullSeqQuotient_assoc,
      zero_comp, map_zero]⟩
  invFun φ := (reducedLightFreeRetract R (Under.mk inftyPoint.{u})).i ▷ _ ≫
    Functor.LaxMonoidal.μ (lightProfiniteToLightCondSet ⋙ free R) liftedSequence S ≫
      (liftedSequence ⊗ S).freeModuleHomEquiv.symm φ.val
  left_inv g := by
    dsimp only
    rw [AddEquiv.symm_apply_apply, nullSeqQuotient, assoc, Functor.Monoidal.μ_δ_assoc,
      ← comp_whiskerRight_assoc, ← reducedLightFreeRetract_r, Retract.retract,
      id_whiskerRight, id_comp]
  right_inv φ := by
    have key : (free R).map (lightProfiniteToLightCondSet.map (inftyPoint ▷ S)) ≫
        (liftedSequence ⊗ S).freeModuleHomEquiv.symm φ.val = 0 := by
      apply (LightProfinite.freeModuleHomEquiv _).injective
      rw [LightProfinite.freeModuleHomEquiv_comp, AddEquiv.apply_symm_apply, map_zero]
      exact AddMonoidHom.mem_ker.mp φ.property
    apply Subtype.ext
    dsimp only
    rw [nullSeqQuotient_comp_retract_assoc, Preadditive.sub_comp, id_comp, comp_whiskerRight,
      Functor.map_comp, Functor.map_comp, assoc, key, comp_zero, sub_zero,
      AddEquiv.apply_symm_apply]
  map_add' g h := Subtype.ext <| by
    simp only [AddMemClass.coe_add, Preadditive.comp_add, map_add]

variable {R}

/-- The family represented by a map is the section of the map after the quotient. -/
private lemma nullSeqTensorFreeHomEquiv_apply_val {S : LightProfinite.{u}} {M : LightCondMod R}
    (g : nullSeq R ⊗ (free R).obj S.toCondensed ⟶ M) :
    (nullSeqTensorFreeHomEquiv R S M g : M.obj.obj (op _)) =
      (liftedSequence ⊗ S).freeModuleHomEquiv (nullSeqQuotient R S ≫ g) := (rfl)

/-- Precomposition with the null shift restricts the family along successor. -/
@[simp↓] -- A pre-lemma, like `reducedLightFreeHomEquiv_comp_val`.
lemma nullSeqTensorFreeHomEquiv_nullShift_val {S : LightProfinite.{u}} {M : LightCondMod R}
    (g : nullSeq R ⊗ (free R).obj S.toCondensed ⟶ M) :
    (nullSeqTensorFreeHomEquiv R S M (nullShift R ▷ _ ≫ g) : M.obj.obj (op _)) =
      M.obj.map (natShift ▷ S).op (nullSeqTensorFreeHomEquiv R S M g) := by
  rw [nullSeqTensorFreeHomEquiv_apply_val, nullSeqTensorFreeHomEquiv_apply_val,
    nullSeqQuotient_comp_nullShift_assoc,
    LightProfinite.freeModuleHomEquiv_comp]

/-- Restricting the parameter restricts the family in the second coordinate. -/
@[simp↓] -- A pre-lemma, like `reducedLightFreeHomEquiv_comp_val`.
lemma nullSeqTensorFreeHomEquiv_whiskerLeft_val {S T : LightProfinite.{u}} {M : LightCondMod R}
    (f : S ⟶ T) (g : nullSeq R ⊗ (free R).obj T.toCondensed ⟶ M) :
    (nullSeqTensorFreeHomEquiv R S M
        (nullSeq R ◁ (free R).map (lightProfiniteToLightCondSet.map f) ≫ g) :
        M.obj.obj (op _)) =
      M.obj.map (liftedSequence ◁ f).op (nullSeqTensorFreeHomEquiv R T M g) := by
  rw [nullSeqTensorFreeHomEquiv_apply_val, nullSeqTensorFreeHomEquiv_apply_val,
    nullSeqQuotient_comp_whiskerLeft_assoc,
    LightProfinite.freeModuleHomEquiv_comp]

/-- Postcomposition applies the coefficient map to the family. -/
-- Not `@[simp]`: `op_tensorObj` rewrites the type of the left-hand side, so `simpNF` rejects it.
lemma nullSeqTensorFreeHomEquiv_postcomp_val {S : LightProfinite.{u}} {M N : LightCondMod R}
    (g : nullSeq R ⊗ (free R).obj S.toCondensed ⟶ M) (f : M ⟶ N) :
    (nullSeqTensorFreeHomEquiv R S N (g ≫ f) : N.obj.obj (op _)) =
      f.hom.app _ (nullSeqTensorFreeHomEquiv R S M g : M.obj.obj (op (liftedSequence ⊗ S))) := by
  rw [nullSeqTensorFreeHomEquiv_apply_val, nullSeqTensorFreeHomEquiv_apply_val, ← assoc,
    LightProfinite.freeModuleHomEquiv_postcomp]

/-- Restriction to infinity does not see the successor. -/
lemma map_inftyPoint_map_natShift {S : LightProfinite.{u}} {M : LightCondMod R}
    (x : M.obj.obj (op (liftedSequence ⊗ S))) :
    M.obj.map (inftyPoint ▷ S).op (M.obj.map (natShift ▷ S).op x) =
      M.obj.map (inftyPoint ▷ S).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← comp_whiskerRight,
    inftyPoint_comp_natShift]

end TauCeti
