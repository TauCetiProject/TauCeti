/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.ExtendScalars.Basic
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Counit
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Coherence of scalar extension for linearized Frobenius modules

The identity and composition comparisons for scalar extension are monoidal and satisfy the
pseudofunctor coherence laws. The square comparison `extendScalarsSquareIso` is monoidal.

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

/-- The comparison of scalar extension along a ring map equal to a composite is monoidal. -/
instance (f₁₃ : R₁ →+* R₃) (hf : f₁₃ = f₂₃.comp f₁₂) (h₁₃ : f₁₃.comp σ₁ = σ₃.comp f₁₃) :
    NatTrans.IsMonoidal (extendScalarsComp' f₁₂ h₁₂ f₂₃ h₂₃ f₁₃ hf h₁₃).hom := by
  subst hf
  rw [extendScalarsComp'_rfl]
  infer_instance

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

/-- Componentwise associativity for the scalar-extension composition comparison. -/
@[reassoc]
theorem extendScalars_assoc_app (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp (f₂₃.comp f₁₂) (RingHom.comp_intertwines h₁₂ h₂₃) f₃₄ h₃₄
        (RingHom.comp_intertwines (RingHom.comp_intertwines h₁₂ h₂₃) h₃₄)).hom.app M ≫
      (extendScalars f₃₄ h₃₄).map
        ((extendScalarsComp f₁₂ h₁₂ f₂₃ h₂₃ (RingHom.comp_intertwines h₁₂ h₂₃)).hom.app M) =
    (extendScalarsComp f₁₂ h₁₂ (f₃₄.comp f₂₃) (RingHom.comp_intertwines h₂₃ h₃₄)
        (RingHom.comp_intertwines h₁₂ (RingHom.comp_intertwines h₂₃ h₃₄))).hom.app M ≫
      (extendScalarsComp f₂₃ h₂₃ f₃₄ h₃₄ (RingHom.comp_intertwines h₂₃ h₃₄)).hom.app
        ((extendScalars f₁₂ h₁₂).obj M) := by
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Category.comp_id] using
    NatTrans.congr_app (extendScalars_assoc f₁₂ f₂₃ f₃₄ h₁₂ h₂₃ h₃₄) M

/-- Extending the identity comparison cancels the composition comparison with the source
identity map. -/
@[reassoc]
theorem extendScalars_id_comp_app (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp (σ := σ₁) (RingHom.id R₁) rfl f₁₂ h₁₂ h₁₂).hom.app M ≫
      (extendScalars f₁₂ h₁₂).map ((extendScalarsId (σ := σ₁) rfl).hom.app M) = 𝟙 _ := by
  simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, Category.comp_id, NatTrans.id_app] using
    NatTrans.congr_app (extendScalars_id_comp f₁₂ h₁₂) M

/-- Applying the identity comparison cancels the composition comparison with the target
identity map. -/
@[reassoc]
theorem extendScalars_comp_id_app (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp (σ'' := σ₂) f₁₂ h₁₂ (RingHom.id R₂) rfl h₁₂).hom.app M ≫
      (extendScalarsId (σ := σ₂) rfl).hom.app ((extendScalars f₁₂ h₁₂).obj M) = 𝟙 _ := by
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
    Functor.comp_obj, Functor.id_obj, Category.comp_id, NatTrans.id_app] using
    NatTrans.congr_app (extendScalars_comp_id f₁₂ h₁₂) M

end Coherence

section NamedComposite

variable {R₁ R₂ R₃ R₄ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
  {σ₁ : R₁ →+* R₁} {σ₂ : R₂ →+* R₂} {σ₃ : R₃ →+* R₃} {σ₄ : R₄ →+* R₄}

/-- The inverse comparison with the identity map agrees with the unit comparison. -/
theorem extendScalarsComp'_comp_id_inv_app (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp' f hf (RingHom.id R₂) rfl f (RingHom.id_comp f).symm hf).inv.app M =
      (extendScalarsId (σ := σ₂) rfl).hom.app ((extendScalars f hf).obj M) := by
  apply hom_ext
  simp only [extendScalarsComp'_inv_app_hom_f, extendScalarsId_hom_app_hom_f]
  have h := ModuleCat.extendScalarsComp'_comp_id_inv_app f (RingHom.id R₂) f rfl
    (RingHom.id_comp f).symm M.carrier
  simp only [ModuleCat.extendScalarsId'_rfl, eqToHom_refl, Category.comp_id] at h
  exact h

/-- The inverse comparisons for named composites satisfy associativity. -/
theorem extendScalarsComp'_assoc_inv_app (f : R₁ →+* R₂) (hf : f.comp σ₁ = σ₂.comp f)
    (g : R₂ →+* R₃) (hg : g.comp σ₂ = σ₃.comp g) (h : R₃ →+* R₄) (hh : h.comp σ₃ = σ₄.comp h)
    (fg : R₁ →+* R₃) (hfg_eq : g.comp f = fg) (hfg : fg.comp σ₁ = σ₃.comp fg)
    (hgh : (h.comp g).comp σ₂ = σ₄.comp (h.comp g))
    (fgh : R₁ →+* R₄) (hfgh_eq : (h.comp g).comp f = fgh) (hfgh : fgh.comp σ₁ = σ₄.comp fgh)
    (M : FrobeniusModuleCat σ₁) :
    (extendScalarsComp g hg h hh hgh).hom.app ((extendScalars f hf).obj M) ≫
      (extendScalars h hh).map ((extendScalarsComp' f hf g hg fg hfg_eq.symm hfg).inv.app M) ≫
      (extendScalarsComp' fg hfg h hh fgh
        (by rw [← hfg_eq, ← RingHom.comp_assoc, hfgh_eq]) hfgh).inv.app M =
      (extendScalarsComp' f hf (h.comp g) hgh fgh hfgh_eq.symm hfgh).inv.app M := by
  apply hom_ext
  simp only [comp_hom_f, extendScalarsComp_hom_app_hom_f, extendScalars_map_hom_f,
    extendScalarsComp'_inv_app_hom_f]
  have h' := ModuleCat.extendScalarsComp'_assoc_inv_app f g h fg (h.comp g) fgh fgh
    hfg_eq.symm rfl hfgh_eq.symm
    (by rw [← hfg_eq, ← RingHom.comp_assoc, hfgh_eq]) M.carrier
  simp only [ModuleCat.extendScalarsComp'_rfl, eqToHom_refl, Category.comp_id] at h'
  exact h'.symm

end NamedComposite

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
  -- Evaluate the defining identity of the dual comparison on a pure tensor. Its factors name
  -- their carriers: a bare `⊗ₜ[S]` would place them in `S ⊗[R] Module.Dual R M`, which carries
  -- no `S`-module structure.
  have hw := congrArg
    (fun (u : ((extendScalars f h).obj M.dual ⊗ (extendScalars f h).obj M) ⟶
        𝟙_ (FrobeniusModuleCat τ)) ↦
      u.hom.f.hom (TensorProduct.tmul S
        (M := ((extendScalars f h).obj M.dual).carrier) (N := ((extendScalars f h).obj M).carrier)
        (s ⊗ₜ[R, f] φ) (t ⊗ₜ[R, f] m)))
    (Functor.mapRightDualIso_hom_whiskerRight_evaluation (F := extendScalars f h) M)
  -- Unfold the whiskered composite in `hw` to the evaluation in the goal.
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
  -- The right side applies `η ∘ (extendScalars f).map (ε_ M Mᘁ) ∘ μ` to a pure tensor. Its
  -- carriers are those of `FrobeniusModuleCat`, which agree with the `ModuleCat` ones only
  -- definitionally, so the pure-tensor lemmas are applied by unification rather than by `rw`.
  -- First `μ` merges the two pure tensors into `(s * t) ⊗ (φ ⊗ m)`,
  refine (ModuleCat.comp_apply _ _ _).trans <| (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg (fun y ↦ Functor.OplaxMonoidal.η (ModuleCat.extendScalars f)
      ((ModuleCat.extendScalars f).map (ε_ M Mᘁ).hom.f y))
      (ModuleCat.extendScalars_μ_tmul f Mᘁ.carrier M.carrier s t φ m)).trans ?_
  -- then the base change of the evaluation sends it to `(s * t) ⊗ (φ m)`, which `η` multiplies out.
  exact (congrArg (Functor.OplaxMonoidal.η (ModuleCat.extendScalars f))
    (ModuleCat.ExtendScalars.map_tmul f (ε_ M Mᘁ).hom.f (s * t) _)).trans <|
    (ModuleCat.extendScalars_η_tmul f (s * t) _).trans <|
    (mul_comm _ _).trans (congrArg (s * t * f ·) (evaluation_hom_f_tmul M φ m))

end Dual

section SquareMonoidal

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {σ : R →+* R} {τ : S →+* S} {σ' : R' →+* R'} {τ' : S' →+* S'}
  {f : R →+* S} {hf : f.comp σ = τ.comp f}
  {f' : R' →+* S'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : R →+* R'} {hi : i.comp σ = σ'.comp i}
  {j : S →+* S'} {hj : j.comp τ = τ'.comp j}

/-- Equality of intertwining ring maps induces a monoidal natural transformation between the
corresponding scalar-extension functors. -/
theorem isMonoidal_eqToHom_extendScalars_congr {g₁ g₂ : R →+* S'}
    {hg₁ : g₁.comp σ = τ'.comp g₁} {hg₂ : g₂.comp σ = τ'.comp g₂} (h : g₁ = g₂) :
    NatTrans.IsMonoidal (eqToHom (extendScalars_congr (hf := hg₁) (hg := hg₂) h)) := by
  subst h
  exact { unit := by simp, tensor := fun _ _ ↦ by simp }

/-- The square comparison isomorphism for scalar extension is monoidal. -/
instance isMonoidal_extendScalarsSquareIso (hsq : f'.comp i = j.comp f) :
    NatTrans.IsMonoidal
      (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom := by
  have := isMonoidal_eqToHom_extendScalars_congr
    (hg₁ := RingHom.comp_intertwines hi hf') (hg₂ := RingHom.comp_intertwines hf hj) hsq
  rw [extendScalarsSquareIso_hom]
  infer_instance

end SquareMonoidal

end TauCeti.FrobeniusModuleCat
