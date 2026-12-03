/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Subcategory
public import TauCeti.Algebra.Ring.Hom
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Scalar extension of linearized Frobenius modules

The identity and composition comparisons for scalar extension are monoidal and satisfy the
pseudofunctor coherence laws. Scalar extension also restricts to the finitely generated,
finite projective and finite free full subcategories.

The dual comparison of a finite projective module evaluates on pure tensors by
`(s ⊗ φ)(t ⊗ m) = s * t * f (φ m)`
(`TauCeti.FrobeniusModuleCat.extendScalars_evaluation_mapRightDualIso_hom_tmul`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

/-- The identity comparison for scalar extension of linearized Frobenius modules is monoidal. -/
instance {R : Type u} [CommRing R] {σ : R →+* R}
    (h : (RingHom.id R).comp σ = σ.comp (RingHom.id R)) :
    NatTrans.IsMonoidal (extendScalarsId h).hom := by
  have hinv : NatTrans.IsMonoidal (extendScalarsId h).inv := by
    refine ⟨hom_ext ?_, fun M N ↦ hom_ext ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
      simp only [Functor.id_obj, extendScalarsId_inv_app_hom_f, extendScalars_ε_hom_f,
        Functor.LaxMonoidal.id_ε, Category.id_comp]
      exact (ModuleCat.extendScalarsId_inv_app_apply (𝟙_ (ModuleCat R)) 1).trans
        (ModuleCat.extendScalars_ε_apply (RingHom.id R) 1).symm
    · refine ModuleCat.MonoidalCategory.tensor_ext fun m n ↦ ?_
      simp only [comp_hom_f, Functor.id_obj, Functor.LaxMonoidal.id_μ, tensorHom_hom_f,
        extendScalarsId_inv_app_hom_f, extendScalars_μ_hom_f, Category.id_comp]
      refine (ModuleCat.extendScalarsId_inv_app_apply (M.carrier ⊗ N.carrier) _).trans ?_
      refine Eq.trans ?_ (ModuleCat.comp_apply _ _ _).symm
      refine Eq.trans ?_ (congrArg _ (ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _)).symm
      -- The scalar factor uses restriction of scalars along the identity. Its module instance
      -- is definitionally the usual one, but rewriting on this tensor does not unfold it.
      refine Eq.trans ?_ (congrArg _ (congrArg₂ (TensorProduct.tmul R
        (M := (ModuleCat.extendScalars (RingHom.id R)).obj M.carrier)
        (N := (ModuleCat.extendScalars (RingHom.id R)).obj N.carrier))
        (ModuleCat.extendScalarsId_inv_app_apply M.carrier m)
        (ModuleCat.extendScalarsId_inv_app_apply N.carrier n))).symm
      have ht := ModuleCat.extendScalars_μ_tmul (RingHom.id R) M.carrier N.carrier 1 1 m n
      rw [one_mul] at ht
      exact ht.symm
  -- Apply monoidality of the inverse to the symmetric iso, whose inverse is the original hom.
  have : NatTrans.IsMonoidal (extendScalarsId h).symm.hom := hinv
  exact inferInstanceAs (NatTrans.IsMonoidal (extendScalarsId h).symm.inv)

section Comp

variable {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃}
  {f₁₂ : R₁ →+* R₂} {f₂₃ : R₂ →+* R₃}
  {h₁₂ : f₁₂.comp σ₁ = σ₂.comp f₁₂} {h₂₃ : f₂₃.comp σ₂ = σ₃.comp f₂₃}
  (h₁₃ : (f₂₃.comp f₁₂).comp σ₁ = σ₃.comp (f₂₃.comp f₁₂))

/-- The composition isomorphism of scalar extension on linearized Frobenius modules is monoidal. -/
instance : NatTrans.IsMonoidal (extendScalarsComp f₁₂ h₁₂ f₂₃ h₂₃ h₁₃).hom where
  unit := hom_ext <| by
    have hunit := NatTrans.IsMonoidal.unit (τ := (ModuleCat.extendScalarsComp f₁₂ f₂₃).hom)
    simp only [Functor.LaxMonoidal.comp_ε] at hunit
    simp only [comp_hom_f, Functor.LaxMonoidal.comp_ε, extendScalarsComp_hom_app_hom_f,
      extendScalars_ε_hom_f, extendScalars_map_hom_f]
    exact hunit
  tensor M N := hom_ext <| by
    have htensor := NatTrans.IsMonoidal.tensor
      (τ := (ModuleCat.extendScalarsComp f₁₂ f₂₃).hom) M.carrier N.carrier
    simp only [Functor.LaxMonoidal.comp_μ] at htensor
    simp only [comp_hom_f, Functor.LaxMonoidal.comp_μ, tensorHom_hom_f,
      extendScalarsComp_hom_app_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f]
    exact htensor

end Comp

section Coherence

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃} {σ₄ : R₄ →+* R₄}
  (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (f₃₄ : R₃ →+* R₄)
  (h₁₂ : f₁₂.comp σ₁ = σ₂.comp f₁₂) (h₂₃ : f₂₃.comp σ₂ = σ₃.comp f₂₃)
  (h₃₄ : f₃₄.comp σ₃ = σ₄.comp f₃₄)

/-- Associativity coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_assoc :
    (extendScalarsComp (f₂₃.comp f₁₂) (RingHom.comp_intertwines h₁₂ h₂₃) f₃₄ h₃₄
        (RingHom.comp_intertwines (RingHom.comp_intertwines h₁₂ h₂₃) h₃₄)).hom ≫
      Functor.whiskerRight
        (extendScalarsComp f₁₂ h₁₂ f₂₃ h₂₃ (RingHom.comp_intertwines h₁₂ h₂₃)).hom _ =
        (extendScalarsComp f₁₂ h₁₂ (f₃₄.comp f₂₃) (RingHom.comp_intertwines h₂₃ h₃₄)
            (RingHom.comp_intertwines h₁₂ (RingHom.comp_intertwines h₂₃ h₃₄))).hom ≫
          Functor.whiskerLeft _
            (extendScalarsComp f₂₃ h₂₃ f₃₄ h₃₄ (RingHom.comp_intertwines h₂₃ h₃₄)).hom ≫
              (Functor.associator _ _ _).inv := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_assoc f₁₂ f₂₃ f₃₄)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id, comp_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalars_map_hom_f] at hM ⊢
  exact hM

/-- Left unitality coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_id_comp :
    (extendScalarsComp (σ := σ₁) (RingHom.id R₁) rfl f₁₂ h₁₂ h₁₂).hom ≫
        Functor.whiskerRight (extendScalarsId (σ := σ₁) rfl).hom _ ≫ (Functor.leftUnitor _).hom =
      𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_id_comp f₁₂)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    NatTrans.id_app, comp_hom_f, id_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalarsId_hom_app_hom_f, extendScalars_map_hom_f] at hM ⊢
  exact hM

/-- Right unitality coherence for `extendScalarsComp`. -/
@[reassoc]
theorem extendScalars_comp_id :
    (extendScalarsComp (σ'' := σ₂) f₁₂ h₁₂ (RingHom.id R₂) rfl h₁₂).hom ≫
        Functor.whiskerLeft _ (extendScalarsId (σ := σ₂) rfl).hom ≫ (Functor.rightUnitor _).hom =
      𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ hom_ext ?_)
  have hM := congrArg (·.app M.carrier) (ModuleCat.extendScalars_comp_id f₁₂)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    NatTrans.id_app, comp_hom_f, id_hom_f, extendScalarsComp_hom_app_hom_f,
    extendScalarsId_hom_app_hom_f] at hM ⊢
  exact hM

end Coherence

section Subcategories

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- Scalar extension preserves finitely generated linearized Frobenius modules. -/
theorem isFG_extendScalars :
    isFG σ ≤ (isFG τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := isFG_iff.mp hM
  exact isFG_iff.mpr inferInstance

/-- Scalar extension preserves finite projective linearized Frobenius modules. -/
theorem isFiniteProjective_extendScalars :
    isFiniteProjective σ ≤ (isFiniteProjective τ).inverseImage (extendScalars f h) :=
  fun M hM ↦ by
    have : Module.Finite R M.carrier := (isFiniteProjective_iff.mp hM).1
    have : Module.Projective R M.carrier := (isFiniteProjective_iff.mp hM).2
    exact isFiniteProjective_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension preserves finite free linearized Frobenius modules. -/
theorem isFiniteFree_extendScalars :
    isFiniteFree σ ≤ (isFiniteFree τ).inverseImage (extendScalars f h) := fun M hM ↦ by
  have : Module.Finite R M.carrier := (isFiniteFree_iff.mp hM).1
  have : Module.Free R M.carrier := (isFiniteFree_iff.mp hM).2
  exact isFiniteFree_iff.mpr ⟨inferInstance, inferInstance⟩

/-- Scalar extension restricted to finitely generated linearized Frobenius modules. -/
noncomputable abbrev extendScalarsFG :
    (isFG σ).FullSubcategory ⥤ (isFG τ).FullSubcategory :=
  (isFG τ).lift ((isFG σ).ι ⋙ extendScalars f h) fun M ↦
    isFG_extendScalars f h M.obj M.property

/-- Scalar extension restricted to finite projective linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteProjective :
    (isFiniteProjective σ).FullSubcategory ⥤ (isFiniteProjective τ).FullSubcategory :=
  (isFiniteProjective τ).lift ((isFiniteProjective σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteProjective_extendScalars f h M.obj M.property

/-- Scalar extension restricted to finite free linearized Frobenius modules. It is braided
monoidal. -/
noncomputable abbrev extendScalarsFiniteFree :
    (isFiniteFree σ).FullSubcategory ⥤ (isFiniteFree τ).FullSubcategory :=
  (isFiniteFree τ).lift ((isFiniteFree σ).ι ⋙ extendScalars f h) fun M ↦
    isFiniteFree_extendScalars f h M.obj M.property

/-- The restriction of scalar extension to finitely generated objects is braided monoidal. -/
noncomputable instance : (extendScalarsFG f h).Braided :=
  ObjectProperty.braidedLift (isFG τ) ((isFG σ).ι ⋙ extendScalars f h) _

/-- The restriction of scalar extension to finite projective objects is braided monoidal. -/
noncomputable instance : (extendScalarsFiniteProjective f h).Braided :=
  ObjectProperty.braidedLift (isFiniteProjective τ)
    ((isFiniteProjective σ).ι ⋙ extendScalars f h) _

/-- The restriction of scalar extension to finite free objects is braided monoidal. -/
noncomputable instance : (extendScalarsFiniteFree f h).Braided :=
  ObjectProperty.braidedLift (isFiniteFree τ) ((isFiniteFree σ).ι ⋙ extendScalars f h) _

end Subcategories

section Dual

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}
  (f : R →+* S) (h : f.comp σ = τ.comp f)

/-- The dual comparison `S ⊗_{R,f} M^∨ ≅ (S ⊗_{R,f} M)^∨` evaluates on pure tensors by
`(s ⊗ φ)(t ⊗ m) = s * t * f (φ m)`. -/
theorem extendScalars_evaluation_mapRightDualIso_hom_tmul (M : FrobeniusModuleCat σ)
    [Module.Finite R M.carrier] [Module.Projective R M.carrier]
    (s t : S) (φ : Module.Dual R M.carrier) (m : M.carrier) :
    (ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f.hom
        ((((extendScalars f h).mapRightDualIso M).hom.hom.f.hom (s ⊗ₜ[R, f] φ)) ⊗ₜ[S]
          (t ⊗ₜ[R, f] m)) =
      s * t * f (φ m) := by
  let _ : Algebra R S := f.toAlgebra
  have hw := congrArg
    (fun (u : ((extendScalars f h).obj M.dual ⊗ (extendScalars f h).obj M) ⟶
        𝟙_ (FrobeniusModuleCat τ)) ↦
      u.hom.f.hom (TensorProduct.tmul S
        (M := ((extendScalars f h).obj M.dual).carrier) (N := ((extendScalars f h).obj M).carrier)
        (s ⊗ₜ[R, f] φ) (t ⊗ₜ[R, f] m)))
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := extendScalars f h) M)
  have hlhs :
      (((extendScalars f h).mapRightDualIso M).hom ▷ (extendScalars f h).obj M ≫
          ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f
        (TensorProduct.tmul S
          (M := ((extendScalars f h).obj M.dual).carrier) (N := ((extendScalars f h).obj M).carrier)
          (s ⊗ₜ[R, f] φ) (t ⊗ₜ[R, f] m)) =
      (ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M)ᘁ).hom.f
        ((((extendScalars f h).mapRightDualIso M).hom.hom.f (s ⊗ₜ[R, f] φ)) ⊗ₜ[S]
          (t ⊗ₜ[R, f] m)) := by
    simp only [comp_hom_f, whiskerRight_hom_f]
    refine (ModuleCat.comp_apply _ _ _).trans ?_
    exact congrArg _ (ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _)
  refine hlhs.symm.trans (hw.trans ?_)
  simp only [comp_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f, extendScalars_η_hom_f]
  have hμ := ModuleCat.extendScalars_μ_tmul f M.dual.carrier M.carrier s t φ m
  refine (congrArg (fun y ↦ (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (((ModuleCat.extendScalars f).map (ε_ M Mᘁ).hom.f) y)) hμ).trans <|
    (congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (ModuleCat.ExtendScalars.map_tmul f (ε_ M Mᘁ).hom.f (s * t) _)).trans <|
    (congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)).hom
      (congrArg ((s * t) ⊗ₜ[R, f] ·) (evaluation_hom_f_tmul M φ m))).trans ?_
  rw [ModuleCat.extendScalars_η]
  exact (AlgebraTensorModule.rid_tmul (R := R) (A := S) (M := S) (φ m) (s * t)).trans
    (by rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm])

end Dual

end TauCeti.FrobeniusModuleCat
