/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.KacMoody.Basic
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.SemiDirect
import Mathlib.LinearAlgebra.Projection
import TauCeti.Algebra.Lie.Presentation.Serre.Derivation

/-!
# The derived Lie algebra of a Kac–Moody presentation

The canonical map `TauCeti.KacMoody.serreHom` embeds Mathlib's Serre presentation
`Matrix.ToLieAlgebra K A` as the derived Lie algebra of the presentation on the full Cartan
realization. This holds over any field, including for singular matrices and enlarged realizations.

To prove injectivity, choose a complement to the coroot span. In a semidirect sum, represent the
coroots by the corresponding generators of Serre's presentation and the complementary Cartan
directions by the diagonal derivations `TauCeti.serreWeightDerivation`. This gives a model of all
the relations of the full presentation in which the Serre algebra embeds as the first factor.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, §1.3.
-/

public section

open LieAlgebra LieAlgebra.SemiDirectSum LieSubalgebra

namespace TauCeti.KacMoody

variable {I K H : Type*} [Field K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)

private noncomputable def corootSpanBasis : Module.Basis I K R.corootSpan :=
  (Module.Basis.span R.coroot_linearIndependent).map
    (LinearEquiv.ofEq _ _ R.corootSpan_def.symm)

private theorem corootSpanBasis_apply (i : I) :
    corootSpanBasis R i = ⟨R.coroot i, R.coroot_mem_corootSpan i⟩ := by
  apply Subtype.ext
  simp [corootSpanBasis]

variable [DecidableEq I]

local notation "S" => Matrix.ToLieAlgebra K A
local notation "C" => lieSpan K S (Set.range (serreH K A))
local notation "D" => serreWeightDerivationHom (K := K) A
local notation "L" => S ⋊⁅D⁆ AbelianLieAlgebra (I → K)

private noncomputable def corootSpanToSerreCartan : R.corootSpan →ₗ[K] C :=
  (corootSpanBasis R).constr K
    (fun i => ⟨serreH K A i, subset_lieSpan (Set.mem_range_self i)⟩)

@[simp] private theorem coe_corootSpanToSerreCartan_coroot (i : I) :
    (corootSpanToSerreCartan R ⟨R.coroot i, R.coroot_mem_corootSpan i⟩ : S) =
      serreH K A i := by
  rw [← corootSpanBasis_apply]
  simp only [corootSpanToSerreCartan, Module.Basis.constr_basis]

private theorem ad_corootSpanToSerreCartan (x : R.corootSpan) :
    LieDerivation.ad K S (corootSpanToSerreCartan R x) =
      D ((AbelianLieAlgebra.equiv K (I → K)).symm (R.rootEvaluation x)) := by
  have h : (LieDerivation.ad K S).toLinearMap ∘ₗ (C).incl.toLinearMap ∘ₗ
      corootSpanToSerreCartan R =
      (D).toLinearMap ∘ₗ (AbelianLieAlgebra.equiv K (I → K)).symm.toLinearMap ∘ₗ
        R.rootEvaluation ∘ₗ R.corootSpan.subtype := by
    apply (corootSpanBasis R).ext
    intro i
    apply serre_derivation_ext A <;> intro j <;>
      simp [corootSpanBasis_apply, Int.cast_smul_eq_zsmul, neg_smul]
  exact LinearMap.congr_fun h x

private theorem weightDerivation_corootSpanToSerreCartan
    (c : AbelianLieAlgebra (I → K)) (x : R.corootSpan) :
    D c (corootSpanToSerreCartan R x) = 0 := by
  have h : (D c).toLinearMap ∘ₗ (C).incl.toLinearMap ∘ₗ corootSpanToSerreCartan R = 0 := by
    apply (corootSpanBasis R).ext
    intro i
    simp [corootSpanBasis_apply]
  exact LinearMap.congr_fun h x

variable {Z : Submodule K H} (hZ : IsCompl R.corootSpan Z)

private noncomputable def cartanModel : H →ₗ[K] L :=
  (toProdl D).symm.toLinearMap.comp
    ((((C).incl.toLinearMap ∘ₗ corootSpanToSerreCartan R) ∘ₗ R.corootSpan.projectionOnto Z hZ).prod
      ((AbelianLieAlgebra.equiv K (I → K)).symm.toLinearMap ∘ₗ R.rootEvaluation ∘ₗ
        (LinearMap.id - R.corootSpan.projection Z hZ)))

private theorem cartanModel_apply (x : H) :
    cartanModel R hZ x =
      ⟨corootSpanToSerreCartan R (R.corootSpan.projectionOnto Z hZ x),
        (AbelianLieAlgebra.equiv K (I → K)).symm
          (R.rootEvaluation (x - R.corootSpan.projection Z hZ x))⟩ :=
  (rfl)

@[simp] private theorem cartanModel_coroot (i : I) :
    cartanModel R hZ (R.coroot i) = inl D (serreH K A i) := by
  simp [cartanModel_apply, Submodule.projectionOnto_apply_of_mem_left hZ
    (R.coroot_mem_corootSpan i),
    Submodule.projection_apply_left hZ ⟨R.coroot i, R.coroot_mem_corootSpan i⟩]

private theorem lie_cartanModel_inl (x : H) (z : S) :
    ⁅cartanModel R hZ x, inl D z⁆ =
      inl D (serreWeightDerivation A (R.rootEvaluation x) z) := by
  have h := congrArg (fun δ : LieDerivation K S S => δ z)
    (ad_corootSpanToSerreCartan R (R.corootSpan.projectionOnto Z hZ x))
  simp only [LieDerivation.ad_apply_apply] at h
  simp only [cartanModel_apply, inl_eq_mk, lie_eq_mk, map_zero, LieDerivation.zero_apply,
    sub_zero, trivial_lie_zero]
  congr 1
  have hweight : D ((AbelianLieAlgebra.equiv K (I → K)).symm (R.rootEvaluation x)) z =
      serreWeightDerivation A (R.rootEvaluation x) z := by simp
  rw [← hweight, h, ← Submodule.coe_projectionOnto_apply, map_sub, map_sub, map_sub,
    LieDerivation.sub_apply]
  abel

private theorem cartanModelRelations :
    SatisfiesRelations R (cartanModel R hZ) (inl D ∘ serreE K A) (inl D ∘ serreF K A) where
  lie_cartan_cartan x y := by
    have : IsLieAbelian C := isLieAbelian_lieSpan_iff.mpr
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; simp)
    have hab (a b : R.corootSpan) :
        ⁅(corootSpanToSerreCartan R a : S), (corootSpanToSerreCartan R b : S)⁆ = 0 :=
      ((C).incl.map_lie _ _).symm.trans (by simp [trivial_lie_zero])
    simp [cartanModel_apply, hab, weightDerivation_corootSpanToSerreCartan, trivial_lie_zero,
      -serreWeightDerivationHom_apply]
  lie_cartan_positive x j := by
    rw [Function.comp_apply, lie_cartanModel_inl, serreWeightDerivation_serreE, map_smul,
      CartanRealization.rootEvaluation_apply]
  lie_cartan_negative x j := by
    rw [Function.comp_apply, lie_cartanModel_inl, serreWeightDerivation_serreF, map_smul,
      CartanRealization.rootEvaluation_apply, neg_smul]
  lie_positive_negative_self i := by
    simp only [Function.comp_apply, ← LieHom.map_lie, lie_serreE_serreF_self, cartanModel_coroot]
  lie_positive_negative_of_ne i j hij := by
    simp only [Function.comp_apply, ← LieHom.map_lie, lie_serreE_serreF_of_ne K A hij, map_zero]
  serre_positive i j := by
    simp only [Function.comp_apply, ← LieHom.map_lie, ← LieHom.map_ad_pow,
      ad_pow_lie_serreE_serreE, map_zero]
  serre_negative i j := by
    simp only [Function.comp_apply, ← LieHom.map_lie, ← LieHom.map_ad_pow,
      ad_pow_lie_serreF_serreF, map_zero]

/-- The Serre presentation embeds in the Lie algebra of any Cartan realization of its matrix. -/
theorem serreHom_injective : Function.Injective (serreHom R) := by
  -- In the semidirect model the two maps compose to the inclusion of the Serre factor.
  obtain ⟨Z, hZ⟩ := R.corootSpan.exists_isCompl
  let f := lift (cartanModelRelations R hZ)
  have h : f.comp (serreHom R) = inl D := by
    apply serre_hom_ext
    · intro i
      simp [f]
    · intro i
      simp [f]
  apply Function.Injective.of_comp (f := f)
  rw [← LieHom.coe_comp, h]
  exact inl_injective D

/-- Mathlib's Serre presentation is canonically isomorphic to the derived Lie algebra
of the presentation on the full Cartan realization. -/
noncomputable def serreEquivDerived :
    S ≃ₗ⁅K⁆ derivedSeries K (PresentedLieAlgebra R) 1 :=
  (LieEquiv.ofInjective (serreHom R) (serreHom_injective R)).trans
    (LieEquiv.ofEq _ _ (congrArg SetLike.coe (range_serreHom_eq_derivedSeries R)))

/-- On the ambient Lie algebra, the derived equivalence is the canonical comparison map. -/
@[simp] theorem coe_serreEquivDerived_apply (x : S) :
    (serreEquivDerived R x : PresentedLieAlgebra R) = serreHom R x :=
  (rfl)

end TauCeti.KacMoody
