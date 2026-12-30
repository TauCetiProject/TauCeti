/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic

/-!
# Extension of scalars of graded modules in stages

For graded `k`-algebras `A → B → C` with `A` and `B` commutative, extending the scalars of
a graded `A`-module `M` to `B` and then to `C` is the same as extending them to `C`: the
isomorphism `C ⊗[B] (B ⊗[A] M) ≅ C ⊗[A] M` preserves total degree. Extension along the identity of
`A` is naturally isomorphic to the identity functor (`TauCeti.GradedModuleCat.extendScalarsIdIso`).

For a graded augmentation `A → k`, the tower `k → A → k` recovers a graded `k`-module `Q` from the
extended graded `A`-module `A ⊗[k] Q`, as its fibre at the augmentation
(`TauCeti.GradedModuleCat.fiberExtendScalarsIso`).

The composition comparison uses Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`.

## Main definitions

* `TauCeti.GradedModuleCat.extendScalarsCompIso`: extension of scalars in stages.
* `TauCeti.GradedModuleCat.fiberExtendScalarsIso`: the fibre of an extended graded module.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.GradedModuleCat

universe v uk uA uB uC

section Comp

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {C : Type uC} [Ring C] [Algebra k C] [Algebra A C] [Algebra B C]
  [IsScalarTower k B C] [IsScalarTower A B C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)

/-- Extension along graded `k`-algebra maps `A → B → C` agrees with extension along their
composite via the graded isomorphism `C ⊗[B] (B ⊗[A] M) ≅ C ⊗[A] M`, natural in `M`. -/
def extendScalarsCompIso :
    let _ : IsScalarTower k A C := IsScalarTower.to₁₂₄ k A B C
    have hAC : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A C a ∈ 𝒞 i := fun _ _ ha ↦ by
      rw [IsScalarTower.algebraMap_apply A B C]
      exact hBC (hAB ha)
    extendScalars.{max uB v} hAB ⋙ extendScalars hBC ≅ extendScalars.{max uB v} hAC := by
  intro inst hAC
  -- The inverse inserts the degree-zero unit of `B`.
  have hdeg (M : GradedModuleCat.{max uB v} 𝒜) :
      LinearMap.IsHomogeneous (AlgebraTensorModule.cancelBaseChange A B C C M).toLinearMap
        (extendScalarsObj hBC (extendScalarsObj hAB M)).grading.piece
        (extendScalarsObj hAC M).grading.piece 0 := by
    have := InternalGrading.gradedSMul_ofDecomposition_of_algebraMap_mem hAC
    refine LinearMap.IsHomogeneous.linearEquiv_symm
      (e := (AlgebraTensorModule.cancelBaseChange A B C C M).symm) ?_
    refine (InternalGrading.ofDecomposition 𝒞).isHomogeneous_of_tmul_mem_tensorProductOver
      𝒜 M.grading _ _ 0 fun {p q c m} hc hm ↦ ?_
    rw [LinearEquiv.coe_toLinearMap, AlgebraTensorModule.cancelBaseChange_symm_tmul, add_zero]
    rw [InternalGrading.ofDecomposition_piece] at hc
    simpa only [zero_add] using tmul_mem_extendScalarsObj_piece hBC (extendScalarsObj hAB M) hc
      (tmul_mem_extendScalarsObj_piece hAB M SetLike.GradedOne.one_mem hm)
  exact NatIso.ofComponents
    (fun M ↦ isoMk (AlgebraTensorModule.cancelBaseChange A B C C M) fun d z ↦
      (LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff
        (hdeg M) d z).symm)
    fun f ↦ hom_ext <| by
      simp only [Functor.comp_map, hom_comp, extendScalars_map_hom, isoMk_hom_hom]
      -- Both base change and left tensoring here are `AlgebraTensorModule.map id`.
      exact (AlgebraTensorModule.lTensor_comp_cancelBaseChange A B C (M := C) f.hom).symm

/-- Extension of scalars in stages on pure tensors. -/
@[simp]
theorem extendScalarsCompIso_hom_app_tmul (M : GradedModuleCat.{max uB v} 𝒜) (c : C) (b : B)
    (m : M) :
    dsimp% only [Functor.comp_obj]
    ((extendScalarsCompIso.{v} hAB hBC).hom.app M).hom (c ⊗ₜ[B] (b ⊗ₜ[A] m)) =
      (b • c) ⊗ₜ[A] m :=
  AlgebraTensorModule.cancelBaseChange_tmul ..

/-- The inverse of extension of scalars in stages on pure tensors. -/
@[simp]
theorem extendScalarsCompIso_inv_app_tmul (M : GradedModuleCat.{max uB v} 𝒜) (c : C) (m : M) :
    dsimp% only [Functor.comp_obj]
    ((extendScalarsCompIso.{v} hAB hBC).inv.app M).hom (c ⊗ₜ[A] m) =
      c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul ..

end Comp

section Fibre

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- For an augmentation `A → k` splitting `k → A`, the fibre of the extended graded module
`A ⊗[k] Q` is naturally isomorphic to `Q`. The grading hypothesis says the augmentation kills all
nonzero degrees. -/
def fiberExtendScalarsIso
    (hε : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A k a ∈ trivialGrading k k i) :
    extendScalars.{max uk uA v} (algebraMap_mem_of_mem_trivialGrading 𝒜) ⋙ extendScalars hε ≅
      𝟭 (GradedModuleCat.{max uk uA v} (trivialGrading k k)) :=
  extendScalarsCompIso.{max uk v} (algebraMap_mem_of_mem_trivialGrading 𝒜) hε ≪≫
    extendScalarsIdIso.{max uA v} _

-- The tensor product over the coefficient algebra uses its action on the graded module.
attribute [-instance] isModuleBase in
/-- On a graded `k`-module, the identification of the fibre is
`c ⊗ₜ (a ⊗ₜ x) ↦ (ε(a) c) • x`. -/
@[simp]
theorem fiberExtendScalarsIso_hom_app_tmul
    (hε : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A k a ∈ trivialGrading k k i)
    (Q : GradedModuleCat.{max uk uA v} (trivialGrading k k))
    (c : k) (a : A) (x : Q) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
    ((fiberExtendScalarsIso.{v} hε).hom.app Q).hom (c ⊗ₜ[A] (a ⊗ₜ[k] x)) =
      (a • c) • x := by
  simp only [fiberExtendScalarsIso, Iso.trans_hom, NatTrans.comp_app, hom_comp,
    LinearMap.comp_apply]
  exact (congrArg _ (extendScalarsCompIso_hom_app_tmul ..)).trans
    (extendScalarsIdIso_hom_app_tmul ..)

attribute [-instance] isModuleBase in
/-- The inverse fibre comparison sends `x` to `1 ⊗ₜ (1 ⊗ₜ x)`. -/
@[simp]
theorem fiberExtendScalarsIso_inv_app_apply
    (hε : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A k a ∈ trivialGrading k k i)
    (Q : GradedModuleCat.{max uk uA v} (trivialGrading k k)) (x : Q) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
    ((fiberExtendScalarsIso.{v} hε).inv.app Q).hom x = (1 : k) ⊗ₜ[A] ((1 : A) ⊗ₜ[k] x) := by
  simp only [fiberExtendScalarsIso, Iso.trans_inv, NatTrans.comp_app, hom_comp,
    LinearMap.comp_apply]
  exact (congrArg _ (extendScalarsIdIso_inv_app_apply ..)).trans
    (extendScalarsCompIso_inv_app_tmul ..)

end Fibre

end TauCeti.GradedModuleCat
