/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The sign of the first projective cocycle in the short exact sequence triangle

The third morphism of Mathlib's mapping-cone triangle is induced by the negative of the
first projection. Consequently, a lift of the degree-zero augmentation to the middle term
of a short exact sequence yields a first projective cocycle whose class is the negative of
the extension class.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex

section Cone

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K X Y : CochainComplex C ℤ} (φ : X ⟶ Y)
  (α : Cocycle K X 1) (β : Cochain K Y 0)
  (eq : δ 0 1 β + α.val.comp (Cochain.ofHom φ) (add_zero 1) = 0)

/-- After a lift to the standard cone, its connecting morphism represents the negative
of the degree-one component of that lift. -/
theorem mappingCone_lift_connecting :
    mappingCone.lift φ α β eq ≫ (mappingCone.triangle φ).mor₃ =
      Cocycle.equivHomShift.symm (-α) := by
  change _ ≫ Cocycle.equivHomShift.symm (-mappingCone.fst φ) = _
  rw [← Cocycle.equivHomShift_symm_precomp]
  apply congrArg Cocycle.equivHomShift.symm
  apply Subtype.ext
  change (Cochain.ofHom (mappingCone.lift φ α β eq)).comp (-(mappingCone.fst φ).val)
    (zero_add 1) = -α.val
  rw [Cochain.comp_neg, mappingCone.lift_fst]

end Cone

section Projective

open CochainComplex.mappingCone CategoryTheory.Abelian DerivedCategory

universe w

variable {D : Type*} [Category* D] [Abelian D] [HasExt.{w} D]
  {S : ShortComplex D} (hs : S.ShortExact) (R : ProjectiveResolution S.X₃)

local notation "single₀" => HomologicalComplex.single D (ComplexShape.up ℤ) 0

/-- A lift of the projective augmentation to the cone computes the extension class as the
negative of the cohomology class of its degree-one component. -/
theorem projective_cone_extClass
    (α : Cocycle R.cochainComplex ((single₀).obj S.X₁) 1)
    (β : Cochain R.cochainComplex ((single₀).obj S.X₂) 0)
    (eq : δ 0 1 β + α.val.comp (Cochain.ofHom ((single₀).map S.f)) (add_zero 1) = 0)
    (hπ : lift ((single₀).map S.f) α β eq ≫ descShortComplex (S.map single₀) = R.π') :
    hs.extClass = R.extEquivCohomologyClass.symm (.mk (-α)) := by
  have := HasDerivedCategory.standard D
  ext
  simp only [ShortComplex.ShortExact.extClass_hom,
    ProjectiveResolution.extEquivCohomologyClass_symm_mk_hom,
    singleFunctorIsoCompQ_hom_app, singleFunctorIsoCompQ_inv_app, Category.id_comp,
    ShiftedHom.mk₀_comp]
  apply (cancel_epi (Q.map R.π')).1
  rw [IsIso.hom_inv_id_assoc]
  rw [← hπ, Functor.map_comp, Category.assoc, hs.descShortComplex_singleδ]
  simp only [← Category.assoc, ← Functor.map_comp, mappingCone_lift_connecting]
  exact (ShiftedHom.comp_mk₀_id (ShiftedHom.map (Cocycle.equivHomShift.symm (-α)) Q)
    (0 : ℤ) rfl).symm

/-- If `b` lifts the augmentation and `a` factors its composite with the first differential
through `S.f`, then the extension class is the negative of the degree-one class of `a`. -/
theorem extClass_eq_neg_projective_extMk (a : R.complex.X 1 ⟶ S.X₁)
    (b : R.complex.X 0 ⟶ S.X₂) (hab : R.complex.d 1 0 ≫ b = a ≫ S.f)
    (hb : b ≫ S.g = R.π.f 0) :
    let ha : R.complex.d 2 1 ≫ a = 0 := by
      have := hs.mono_f
      apply (cancel_mono S.f).1
      rw [Category.assoc, ← hab, ← Category.assoc, HomologicalComplex.d_comp_d]
      simp only [Limits.zero_comp]
    hs.extClass = -R.extMk a 2 rfl ha := by
  intro ha
  let f := (R.cochainComplexXIso (-1) 1 rfl).hom ≫ a
  let g := (R.cochainComplexXIso 0 0 rfl).hom ≫ b
  have hf : R.cochainComplex.d (-2) (-1) ≫ f = 0 := by
    rw [R.cochainComplex_d (-2) (-1) 2 1 (by decide) (by decide)]
    simp only [f, Category.assoc, Iso.inv_hom_id_assoc, ha, Limits.comp_zero]
  have hfg : R.cochainComplex.d (-1) 0 ≫ g = f ≫ S.f := by
    rw [R.cochainComplex_d (-1) 0 1 0 (by decide) (by decide)]
    simp only [f, g, Category.assoc, Iso.inv_hom_id_assoc, hab]
  let α : Cocycle R.cochainComplex ((single₀).obj S.X₁) 1 :=
    Cocycle.toSingleMk f (by decide) (-2) (by decide) hf
  let β : Cochain R.cochainComplex ((single₀).obj S.X₂) 0 := Cochain.toSingleMk g (by decide)
  have eq : δ 0 1 β + α.val.comp (Cochain.ofHom ((single₀).map S.f)) (add_zero 1) = 0 := by
    change δ 0 1 (Cochain.toSingleMk g _) +
      (Cochain.toSingleMk f (show (-1 : ℤ) + 1 = 0 by decide)).comp
        (Cochain.ofHom ((single₀).map S.f)) (add_zero 1) = 0
    rw [Cochain.δ_toSingleMk g _ 1 (-1) (by decide), ← Cochain.toSingleMk_postcomp, hfg]
    simp
  have hπ :
      lift ((single₀).map S.f) α β eq ≫ descShortComplex (S.map single₀) = R.π' := by
    ext n
    by_cases hn : n = 0
    · subst n
      rw [HomologicalComplex.comp_f, descShortComplex, desc_f _ _ _ _ 0 1 rfl]
      simp only [Cochain.zero_v, Limits.comp_zero, zero_add, ← Category.assoc]
      refine (congrArg (· ≫ ((single₀).map S.g).f 0)
        (lift_f_snd_v ((single₀).map S.f) α β eq 0 0 (by decide))).trans ?_
      change (Cochain.toSingleMk g (show (0 : ℤ) + 0 = 0 by decide)).v 0 0 _ ≫
        ((single₀).map S.g).f 0 = _
      rw [Cochain.toSingleMk_v, R.π'_f_zero]
      simp only [g, HomologicalComplex.single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc b S.g, hb]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _
  refine (projective_cone_extClass hs R α β eq hπ).trans ?_
  change R.extEquivCohomologyClass.symm (.mk (-α)) = -R.extEquivCohomologyClass.symm (.mk α)
  rw [← R.extEquivCohomologyClass_symm_neg]
  rfl

end Projective

end TauCeti
