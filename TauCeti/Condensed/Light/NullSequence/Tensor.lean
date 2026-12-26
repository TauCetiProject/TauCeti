/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.LightProfinite.Sequence.Smash
public import TauCeti.Condensed.Light.NullSequence.Basic
public import TauCeti.Condensed.Light.Monoidal

import TauCeti.Condensed.Light.Basic
import TauCeti.Condensed.Light.NullSequence.Sections
import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Condensed.Light.EffectiveEpi

/-!
# Tensor products of null-sequence modules

The smash quotient of two convergent sequences identifies sections vanishing on both edges at
infinity with null sequences indexed by pairs. Consequently the tensor square of the reduced
free null-sequence module is again a null-sequence module, with the finite indices paired.
This is the reduced free-object calculation underlying the tensor product of countable free
solid modules.
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory CartesianMonoidalCategory LightCondensed
  Opposite

namespace LightCondMod

open TauCeti

variable {R : Type u} [Ring R] (M : LightCondMod.{u} R)

private lemma map_eq_zero_of_smash_eq_infty
    (x : M.obj.obj (op (liftedSequence ⊗ liftedSequence)))
    (h₁ : M.obj.map (inftyPoint ▷ liftedSequence).op x = 0)
    (h₂ : M.obj.map (liftedSequence ◁ inftyPoint).op x = 0)
    {W : LightProfinite.{u}} (f : W ⟶ liftedSequence ⊗ liftedSequence)
    (hf : ∀ w, sequenceSmash (f w) = sequenceInfty) : M.obj.map f.op x = 0 := by
  apply M.ext_of_isClosed_cover
    (K₁ := {w | ((fst liftedSequence liftedSequence) (f w)) = sequenceInfty})
    (K₂ := {w | ((snd liftedSequence liftedSequence) (f w)) = sequenceInfty})
    (isClosed_eq (by fun_prop) continuous_const)
    (isClosed_eq (by fun_prop) continuous_const)
    (fun w ↦ (sequenceSmash_eq_infty_iff _).mp (hf w))
  · intro T π hπ
    rw [M.map_map, map_zero]
    exact map_eq_zero_of_fst_eq_sequenceInfty h₁ (π ≫ f) hπ
  · intro T π hπ
    have h : π ≫ f = CartesianMonoidalCategory.lift (π ≫ f ≫ fst _ _)
        (CompHausLike.const _ (PUnit.unit : LightProfinite.of PUnit.{u + 1})) ≫
          liftedSequence ◁ inftyPoint := by
      refine ConcreteCategory.hom_ext _ _ fun t ↦ ?_
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, LightProfinite.lift_apply,
        LightProfinite.whiskerLeft_prodMk, inftyPoint_apply, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, ← hπ t]
      generalize f (π t) = p
      induction p using LightProfinite.prodMk_induction with | h a b
      rw [LightProfinite.fst_prodMk, LightProfinite.snd_prodMk]
    rw [M.map_map, map_zero, h, ← M.map_map, h₂, map_zero]

private lemma map_sequenceSmash_compatible
    (x : M.obj.obj (op (liftedSequence ⊗ liftedSequence)))
    (h₁ : M.obj.map (inftyPoint ▷ liftedSequence).op x = 0)
    (h₂ : M.obj.map (liftedSequence ◁ inftyPoint).op x = 0)
    {W : LightProfinite.{u}} (f g : W ⟶ liftedSequence ⊗ liftedSequence)
    (hfg : f ≫ sequenceSmash = g ≫ sequenceSmash) :
    M.obj.map f.op x = M.obj.map g.op x := by
  apply M.ext_of_isClosed_cover
    (K₁ := {w | f w = g w})
    (K₂ := {w | sequenceSmash (f w) = sequenceInfty ∧
      sequenceSmash (g w) = sequenceInfty})
    (isClosed_eq (by fun_prop) (by fun_prop))
    ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const))
    (fun w ↦ (sequenceSmash_eq_iff _ _).mp (ConcreteCategory.congr_hom hfg w))
  · intro T π hπ
    rw [M.map_map, M.map_map]
    have he : π ≫ f = π ≫ g := ConcreteCategory.hom_ext _ _ fun t ↦ hπ t
    rw [he]
  · intro T π hπ
    rw [M.map_map, M.map_map,
      map_eq_zero_of_smash_eq_infty M x h₁ h₂ (π ≫ f) (fun t ↦ (hπ t).1),
      map_eq_zero_of_smash_eq_infty M x h₁ h₂ (π ≫ g) (fun t ↦ (hπ t).2)]

/-- A section on the square vanishing on the two edges descends uniquely along the smash
quotient. The descended section vanishes at infinity. -/
theorem existsUnique_map_sequenceSmash_eq
    (x : M.obj.obj (op (liftedSequence ⊗ liftedSequence)))
    (h₁ : M.obj.map (inftyPoint ▷ liftedSequence).op x = 0)
    (h₂ : M.obj.map (liftedSequence ◁ inftyPoint).op x = 0) :
    ∃! y : M.obj.obj (op liftedSequence),
      M.obj.map sequenceSmash.op y = x ∧ M.obj.map inftyPoint.op y = 0 := by
  have hcov : ∀ s : liftedSequence.{u}, ∃ (_ : Unit)
      (t : (liftedSequence ⊗ liftedSequence : LightProfinite.{u})),
      sequenceSmash t = s := by
    intro s
    obtain ⟨t, ht⟩ := sequenceSmash_surjective s
    exact ⟨(), t, ht⟩
  obtain ⟨y, hy⟩ := M.exists_map_eq_of_jointly_surjective
    (fun _ : Unit ↦ sequenceSmash) hcov (fun _ ↦ x)
    (fun {_} _ _ f g hfg ↦ map_sequenceSmash_compatible M x h₁ h₂ f g hfg)
  have hy' := hy ()
  have hy₀ : M.obj.map inftyPoint.op y = 0 := by
    let a : LightProfinite.of PUnit.{u + 1} ⟶ liftedSequence ⊗ liftedSequence :=
      CartesianMonoidalCategory.lift inftyPoint inftyPoint
    have ha : a ≫ sequenceSmash = inftyPoint := by
      apply ConcreteCategory.hom_ext
      intro t
      dsimp only [a]
      rw [ConcreteCategory.comp_apply, LightProfinite.lift_apply, inftyPoint_apply,
        sequenceSmash_infty_left]
    rw [← ha, ← M.map_map, hy']
    exact map_eq_zero_of_smash_eq_infty M x h₁ h₂ a fun t ↦ by
      dsimp only [a]
      rw [LightProfinite.lift_apply, inftyPoint_apply, sequenceSmash_infty_left]
  refine ⟨y, ⟨hy', hy₀⟩, fun z hz ↦ ?_⟩
  exact M.ext_of_jointly_surjective (fun _ : Unit ↦ sequenceSmash) hcov
    fun _ ↦ hz.1.trans hy'.symm

end LightCondMod

namespace TauCeti

section Tensor

variable (R : Type u) [CommRing R]

local notation "F" => lightProfiniteToLightCondSet ⋙ free R
local notation "C" => liftedSequence
local notation "q₀" => NatTrans.app (toReducedLightFree R) (Under.mk inftyPoint)
local notation "b" => coprod.desc
  ((CategoryTheory.Functor.map F inftyPoint) ▷ CategoryTheory.Functor.obj F C)
  (CategoryTheory.Functor.obj F C ◁ CategoryTheory.Functor.map F inftyPoint)

private noncomputable def smashTensorCofork : CokernelCofork b :=
  CokernelCofork.ofπ
    (Functor.LaxMonoidal.μ F C C ≫ (F).map sequenceSmash ≫ q₀) (by
      have hz : (F).map inftyPoint ≫ q₀ = 0 :=
        free_map_comp_toReducedLightFree R (Under.mk inftyPoint)
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
          ← (F).map_comp_assoc, inftyPoint_whiskerRight_comp_sequenceSmash,
          (F).map_comp, assoc]
        simp only [hz, comp_zero]
      · rw [coprod.inr_desc_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
          ← (F).map_comp_assoc, whiskerLeft_inftyPoint_comp_sequenceSmash,
          (F).map_comp, assoc]
        simp only [hz, comp_zero])

private lemma exists_smashTensor_section (s : CokernelCofork b) :
    ∃ y : s.pt.obj.obj (op C),
      s.pt.obj.map sequenceSmash.op y = (C ⊗ C).freeModuleHomEquiv
        (Functor.OplaxMonoidal.δ F C C ≫ s.π) ∧ s.pt.obj.map inftyPoint.op y = 0 := by
  let h := Functor.OplaxMonoidal.δ F C C ≫ s.π
  have h₁ : ((F).map inftyPoint ▷ (F).obj C) ≫ s.π = 0 := by
    have hs := coprod.inl ≫= s.condition
    simpa only [coprod.inl_desc_assoc, comp_zero, zero_comp] using hs
  have h₂ : ((F).obj C ◁ (F).map inftyPoint) ≫ s.π = 0 := by
    have hs := coprod.inr ≫= s.condition
    simpa only [coprod.inr_desc_assoc, comp_zero, zero_comp] using hs
  have he₁ : (F).map (inftyPoint ▷ C) ≫ h = 0 := by
    dsimp only [h]
    rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, h₁, comp_zero]
  have he₂ : (F).map (C ◁ inftyPoint) ≫ h = 0 := by
    dsimp only [h]
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, h₂, comp_zero]
  obtain ⟨y, hy, -⟩ := s.pt.existsUnique_map_sequenceSmash_eq
    ((C ⊗ C).freeModuleHomEquiv h)
    (by
      rw [← LightProfinite.freeModuleHomEquiv_comp]
      simpa only [Functor.comp_map, map_zero] using
        congrArg ((LightProfinite.of PUnit.{u + 1} ⊗ C).freeModuleHomEquiv) he₁)
    (by
      rw [← LightProfinite.freeModuleHomEquiv_comp]
      simpa only [Functor.comp_map, map_zero] using
        congrArg ((C ⊗ LightProfinite.of PUnit.{u + 1}).freeModuleHomEquiv) he₂)
  exact ⟨y, hy⟩

private lemma existsUnique_smashTensor_desc (s : CokernelCofork b) :
    ∃! g : nullSeq R ⟶ s.pt, (smashTensorCofork R).π ≫ g = s.π := by
  let h := Functor.OplaxMonoidal.δ F C C ≫ s.π
  obtain ⟨y, hy⟩ := exists_smashTensor_section R s
  let y₀ : (s.pt.obj.map inftyPoint.op).hom.toAddMonoidHom.ker :=
    ⟨y, AddMonoidHom.mem_ker.mpr hy.2⟩
  let g := (reducedLightFreeHomEquiv R (Under.mk inftyPoint) s.pt).symm y₀
  have hg₀ : q₀ ≫ g = (C).freeModuleHomEquiv.symm y :=
    toReducedLightFree_comp_reducedLightFreeHomEquiv_symm R (Under.mk inftyPoint) s.pt y₀
  have hg : (F).map sequenceSmash ≫ q₀ ≫ g = h := by
    apply (LightProfinite.freeModuleHomEquiv _).injective
    rw [hg₀]
    simp only [Functor.comp_map, LightProfinite.freeModuleHomEquiv_comp,
      AddEquiv.apply_symm_apply]
    exact hy.1
  have hfac : (smashTensorCofork R).π ≫ g = s.π := by
    dsimp only [smashTensorCofork, Cofork.π_ofπ]
    rw [assoc, assoc, hg]
    dsimp only [h]
    rw [Functor.Monoidal.μ_δ_assoc]
  refine ⟨g, hfac, fun g' hg' ↦ ?_⟩
  have : EffectiveEpi sequenceSmash.{u} :=
    (LightProfinite.effectiveEpi_iff_surjective _).mpr sequenceSmash_surjective
  have : Epi ((F).map sequenceSmash) := by
    dsimp only [Functor.comp_map]
    infer_instance
  apply Cofork.IsColimit.hom_ext (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))
  apply (cancel_epi ((F).map sequenceSmash)).mp
  apply (cancel_epi (Functor.LaxMonoidal.μ F C C)).mp
  simpa only [smashTensorCofork, Cofork.π_ofπ, assoc] using hg'.trans hfac.symm

private noncomputable def smashTensorIsColimit : IsColimit (smashTensorCofork R) :=
  Cofork.IsColimit.ofExistsUnique (existsUnique_smashTensor_desc R)

/-- The tensor square of the reduced free null-sequence module is the reduced free module on
the pairs of finite indices, identified with the null sequence by `Nat.pair`. -/
noncomputable def nullSeqTensorIso : nullSeq R ⊗ nullSeq R ≅ nullSeq R :=
  (CokernelCofork.isColimitTensor
    (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))
    (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))).coconePointUniqueUpToIso
      (smashTensorIsColimit R)

/-- The tensor isomorphism sends a pair of reduced free generators to the generator indexed by
their pair; this equation characterizes it on the quotient of the free tensor square. -/
@[reassoc (attr := simp)]
lemma tensor_toReducedLightFree_comp_nullSeqTensorIso_hom :
    (q₀ ⊗ₘ q₀) ≫ (nullSeqTensorIso R).hom =
      Functor.LaxMonoidal.μ F C C ≫ (F).map sequenceSmash ≫ q₀ :=
  (CokernelCofork.isColimitTensor
    (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))
    (toReducedLightFreeIsCokernel R (Under.mk inftyPoint))).comp_coconePointUniqueUpToIso_hom
      (smashTensorIsColimit R) WalkingParallelPair.one

/-- The inverse tensor isomorphism is characterized on the free square by the same quotient. -/
@[reassoc]
lemma free_sequenceSmash_comp_nullSeqTensorIso_inv :
    Functor.LaxMonoidal.μ F C C ≫ (F).map sequenceSmash ≫ q₀ ≫
      (nullSeqTensorIso R).inv = q₀ ⊗ₘ q₀ := by
  simp only [Functor.comp_map]
  rw [← tensor_toReducedLightFree_comp_nullSeqTensorIso_hom_assoc, Iso.hom_inv_id,
    comp_id]

end Tensor

end TauCeti
