/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.CyclicSubgroup.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.MulBy.Finite

/-!
# The translation relation of a cyclic subgroup

For a cyclic subgroup of an elliptic curve, translation and projection give a finite locally
free equivalence relation on the total space. Both arrows lie over multiplication by the
order of the subgroup.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

section Relation

variable {S : Scheme.{u}} {E H : Over S} [GrpObj E] [GrpObj H]
  (i : H ⟶ E) [IsMonHom i] [Mono i]

/-- Right translation of a group scheme by a subgroup scheme. -/
private noncomputable def subgroupTranslation : E ⊗ H ⟶ E :=
  fst E H * (snd E H ≫ i)

omit [GrpObj H] [IsMonHom i] [Mono i] in
private lemma subgroupTranslation_rel_iff {T : Over S} {a b : T ⟶ E} :
    TauCeti.CategoryTheory.Rel.ofPairHom (fst E H) (subgroupTranslation i) T a b ↔
      ∃ c : T ⟶ H, a * (c ≫ i) = b := by
  rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
  constructor
  · rintro ⟨r, rfl, rfl⟩
    exact ⟨r ≫ snd E H, by simp [subgroupTranslation, MonObj.comp_mul]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨lift a c, lift_fst _ _, ?_⟩
    simp [subgroupTranslation, MonObj.comp_mul]

private lemma translation_isEquivalenceRelation :
    IsEquivalenceRelation (fst E H) (subgroupTranslation i) := by
  apply TauCeti.CategoryTheory.isEquivalenceRelation_iff.mpr
  constructor
  · refine ⟨fun _ f g h₁ h₂ ↦ CartesianMonoidalCategory.hom_ext _ _ h₁ ?_⟩
    simp only [subgroupTranslation, MonObj.comp_mul, h₁, mul_right_inj,
      ← Category.assoc, cancel_mono] at h₂
    exact h₂
  · intro T
    constructor
    · intro a
      apply (subgroupTranslation_rel_iff i).2
      exact ⟨1, by simp⟩
    · intro a b hab
      obtain ⟨c, rfl⟩ := (subgroupTranslation_rel_iff i).1 hab
      exact (subgroupTranslation_rel_iff i).2 ⟨c⁻¹, by simp [GrpObj.inv_comp]⟩
    · intro a b d hab hbd
      obtain ⟨c, rfl⟩ := (subgroupTranslation_rel_iff i).1 hab
      obtain ⟨c', rfl⟩ := (subgroupTranslation_rel_iff i).1 hbd
      exact (subgroupTranslation_rel_iff i).2 ⟨c * c', by simp [MonObj.mul_comp, _root_.mul_assoc]⟩

/-- Projection and translation by a subgroup form an equivalence relation of schemes. -/
private theorem isEquivalenceRelation_subgroupTranslation :
    IsEquivalenceRelation (fst E H).left (subgroupTranslation i).left := by
  let p := fst E H
  let q := subgroupTranslation i
  let e := (translation_isEquivalenceRelation i).nonempty_equivalenceRelation.some
  let F := Over.forget S
  have : JointlyMono₂ (F.map p) (F.map q) := by
    refine ⟨fun {T} f g h₁ h₂ ↦ ?_⟩
    let f' : Over.mk (f ≫ (E ⊗ H).hom) ⟶ E ⊗ H := Over.homMk f
    have hg : g ≫ (E ⊗ H).hom = f ≫ (E ⊗ H).hom := by
      rw [← Over.w p, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ E.hom) h₁.symm
    let g' : Over.mk (f ≫ (E ⊗ H).hom) ⟶ E ⊗ H := Over.homMk g hg
    exact congrArg Over.Hom.left (e.right_cancellation f' g' (Over.OverMorphism.ext h₁)
      (Over.OverMorphism.ext h₂))
  exact EquivalenceRelation.isEquivalenceRelation
    { __ := e.toReflexiveRelation.map F
      __ := e.toSymmetricRelation.map F
      __ := e.toTransitiveRelation.map F }

end Relation

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) (I : E.carrier.IdealSheafData)

/-- The translation map `E ×ₛ C ⟶ E` sends `(x,c)` to `x+c`, where `C` is the closed
subscheme cut out by `I`. -/
noncomputable def subschemeTranslation :
    pullback E.structureMap (I.subschemeι ≫ E.structureMap) ⟶ E.carrier :=
  (subgroupTranslation (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)).left

/-- Translation is addition after including the second factor into the elliptic curve. -/
theorem subschemeTranslation_eq :
    E.subschemeTranslation I = pullback.lift
      (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (pullback.snd E.structureMap (I.subschemeι ≫ E.structureMap) ≫ I.subschemeι)
      (by simp [pullback.condition]) ≫ E.addition := by
  exact E.hom_mul_left _ _

/-- The translation morphism and the first projection have the same map to the base. -/
@[reassoc (attr := simp)]
theorem subschemeTranslation_structureMap :
    E.subschemeTranslation I ≫ E.structureMap =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ E.structureMap :=
  Over.w (subgroupTranslation (Over.homMk I.subschemeι :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap))

variable {E I} {N : ℕ}

/-- Projection and translation by an order-`N` cyclic subgroup form an equivalence
relation on the elliptic curve as a scheme. -/
theorem IsCyclicSubgroup.isEquivalenceRelation_translation (h : E.IsCyclicSubgroup I N) :
    IsEquivalenceRelation (pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap))
      (E.subschemeTranslation I) := by
  obtain ⟨grp, hi⟩ := h.exists_grpObj_isMonHom
  let := grp
  let := hi
  exact isEquivalenceRelation_subgroupTranslation (Over.homMk I.subschemeι rfl :
    Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap)

/-- Multiplication by `N` is constant along translations by an order-`N` cyclic subgroup.
Thus the translation relation lies over the target of the finite morphism `[N]`. -/
@[reassoc]
theorem IsCyclicSubgroup.subschemeTranslation_mulBy (h : E.IsCyclicSubgroup I N) :
    E.subschemeTranslation I ≫ (E.mulBy N).left =
      pullback.fst E.structureMap (I.subschemeι ≫ E.structureMap) ≫ (E.mulBy N).left := by
  let i : Over.mk (I.subschemeι ≫ E.structureMap) ⟶ Over.mk E.structureMap :=
    Over.homMk I.subschemeι
  have hi : i ≫ E.mulBy N = 1 := Over.OverMorphism.ext h.subschemeι_comp_mulBy
  change (subgroupTranslation i ≫ E.mulBy N).left = (fst _ _ ≫ E.mulBy N).left
  rw [subgroupTranslation, MonObj.mul_comp, Category.assoc, hi, MonObj.comp_one, _root_.mul_one]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
