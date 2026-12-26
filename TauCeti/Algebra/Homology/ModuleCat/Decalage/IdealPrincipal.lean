/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Ideal
public import TauCeti.Algebra.Homology.ModuleCat.Decalage.PowerTrivialization

/-!
# Comparison of ideal and principal décalage

A basis of an invertible ideal identifies its tensor-power filtration with the
principal filtration of the corresponding generator. In particular the normalized
principal décalage computes the intrinsic ideal complex in every degree.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct Submodule

universe u

namespace CochainComplex

open DecalageFiltration

variable {R : Type u} [CommRing R] {I : Ideal R} {f : R}

/-- A regular generator trivializes its ideal. -/
noncomputable def spanGeneratorEquiv (hf : IsSMulRegular R f) : R ≃ₗ[R] Ideal.span {f} :=
  (LinearEquiv.ofInjective (LinearMap.lsmul R R f) hf).trans
    (LinearEquiv.ofEq _ _ (by
      ext x
      rw [Ideal.mem_span_singleton]
      exact exists_congr fun _ ↦ eq_comm))

@[simp]
lemma spanGeneratorEquiv_one (hf : IsSMulRegular R f) :
    (spanGeneratorEquiv hf 1 : R) = f :=
  mul_one f

lemma torsionBySet_eq_bot_of_regular_mem (hf : f ∈ I) {M : Type*} [AddCommGroup M]
    [Module R M] (h : IsSMulRegular M f) : torsionBySet R M I = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ h ?_
  exact ((mem_torsionBySet_iff _ _).mp hx ⟨f, hf⟩).trans (smul_zero f).symm

variable [Module.Invertible R I] (u : R ≃ₗ[R] I) (hu : (u 1 : R) = f)

/-- Trivialize the twist by the chosen basis of the ideal. -/
noncomputable def idealTwistTrivialization : (idealTwist I).functor ≅ 𝟭 _ :=
  (tensoringRight (ModuleCat.{u} R)).mapIso u.symm.toModuleIso ≪≫ rightUnitorNatIso _

lemma idealTwistTrivialization_tmul (X : ModuleCat.{u} R) (x : X) (a : I) :
    (idealTwistTrivialization u).hom.app X (x ⊗ₜ[R] a) = u.symm a • x := by
  change ((X ◁ u.symm.toModuleIso.hom) ≫ (ρ_ X).hom) (x ⊗ₜ[R] a) = _
  rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  rfl

include hu in
lemma idealTwistTrivialization_mul (X : ModuleCat.{u} R) :
    (idealTwistMul I).app X = (idealTwistTrivialization u).hom.app X ≫ (f • 𝟙 X) := by
  refine ConcreteCategory.ext_apply fun z ↦ ?_
  induction (show X ⊗[R] I from z) using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy]
  | tmul x a =>
    erw [idealTwistMul_tmul, ModuleCat.comp_apply, idealTwistTrivialization_tmul]
    change (a : R) • x = f • u.symm a • x
    rw [← mul_smul, mul_comm f, ← hu]
    have h : u.symm a • u 1 = a := by rw [← map_smul, smul_eq_mul, mul_one, u.apply_symm_apply]
    exact congrArg (fun b : I ↦ (b : R) • x) h.symm

variable {C D : CochainComplex (ModuleCat.{u} R) ℤ}
  (rC : ∀ n, IsSMulRegular (C.X n) f) (rD : ∀ n, IsSMulRegular (D.X n) f)

/-- Comparison with the normalized principal complex for a chosen regular generator. -/
noncomputable def idealPrincipalIso :
    idealDecalage I (C := C)
        (fun n ↦ torsionBySet_eq_bot_of_regular_mem (hu ▸ (u 1).property) (rC n)) ≅
      C.principalDecalage f rC :=
  powersPrincipalIso (idealTwist I) (idealTwistTrivialization u) (idealTwistMul I)
    (idealTwistTrivialization_mul u hu) _ rC

lemma idealPrincipalIso_naturality (φ : C ⟶ D) :
    idealDecalageMap I (fun n ↦ torsionBySet_eq_bot_of_regular_mem (hu ▸ (u 1).property) (rC n))
        (fun n ↦ torsionBySet_eq_bot_of_regular_mem (hu ▸ (u 1).property) (rD n)) φ ≫
      (idealPrincipalIso u hu rD).hom =
      (idealPrincipalIso u hu rC).hom ≫ principalDecalageMap rC rD φ :=
  powersPrincipalIso_naturality _ _ _ _ _ _ _ _ _

end CochainComplex
