/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic
public import TauCeti.RingTheory.Etale.AugmentedQuotient

/-!
# Distributions in étale neighbourhoods of the identity

A formally étale map of coordinate algebras preserving the identity points induces an
isomorphism on identity jets. Dualizing gives push-forward isomorphisms at every finite
order and on the union of all orders. This applies to pointed morphisms of schemes, such
as multiplication from a big cell. The maps on distributions are linear.
-/

public section

open WithConv
open TauCeti TauCeti.Bialgebra

namespace AlgHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Bialgebra R A] [Bialgebra R B]
variable (f : A →ₐ[R] B)
variable (hε : (Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A)
variable (hf : @Algebra.FormallyEtale A B _ _ f.toRingHom.toAlgebra)

/-- A formally étale map preserving the counits induces an isomorphism of identity jets. -/
noncomputable def augmentationJetEquiv (n : ℕ) :
    (A ⧸ (Bialgebra.AugmentationIdeal R A ^ (n + 1))) ≃ₐ[R]
      (B ⧸ (Bialgebra.AugmentationIdeal R B ^ (n + 1))) :=
  (Ideal.quotientEquivAlgOfEq R (by rw [hε])).trans
    (f.quotientKerPowEquiv (Bialgebra.counitAlgHom R B) n hf)

@[simp]
theorem augmentationJetEquiv_mk (n : ℕ) (a : A) :
    f.augmentationJetEquiv hε hf n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
  simp only [augmentationJetEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    quotientKerPowEquiv_mk]

/-- Push-forward on distributions of order at most `n` along a formally étale map preserving
the identity. -/
noncomputable def distributionsEquiv (n : ℕ) :
    distributions R B n ≃ₗ[R] distributions R A n :=
  (distributionsEquivDual R B n).trans <|
    (f.augmentationJetEquiv hε hf n).toLinearEquiv.dualMap.trans
      (distributionsEquivDual R A n).symm

@[simp]
theorem ofConv_distributionsEquiv_apply (n : ℕ) (μ : distributions R B n) (a : A) :
    (f.distributionsEquiv hε hf n μ).val.ofConv a = μ.val.ofConv (f a) := by
  simp [distributionsEquiv, ofConv_distributionsEquivDual_symm_apply,
    distributionsEquivDual_apply_mk]

/-- Push-forward along a counit-preserving algebra map on distributions of arbitrary order. -/
noncomputable def distributionLinearMap :
    distributionAlgebra R B →ₗ[R] distributionAlgebra R A :=
  ((WithConv.linearEquiv R (Module.Dual R A)).symm.toLinearMap.comp
    (f.toLinearMap.dualMap.comp
      ((WithConv.linearEquiv R (Module.Dual R B)).toLinearMap.comp
        (distributionAlgebra R B).val.toLinearMap))).codRestrict
    (distributionAlgebra R A).toSubmodule fun μ ↦ by
      obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.mp μ.property
      exact mem_distributionAlgebra_iff.mpr ⟨n, f.toConv_comp_mem_distributions hε hn⟩

@[simp]
theorem ofConv_distributionLinearMap_apply (μ : distributionAlgebra R B) (a : A) :
    (f.distributionLinearMap hε μ).val.ofConv a = μ.val.ofConv (f a) :=
  (rfl)

/-- Push-forward along a formally étale map preserving the identity is a linear isomorphism
on the spaces of distributions. -/
noncomputable def distributionLinearEquiv :
    distributionAlgebra R B ≃ₗ[R] distributionAlgebra R A :=
  LinearEquiv.ofBijective (f.distributionLinearMap hε) (by
    constructor
    · classical
      intro μ ν h
      obtain ⟨n, hn⟩ := exists_forall_mem_distributions ({μ, ν} :
        Finset (distributionAlgebra R B))
      have hμ := hn μ (by simp)
      have hν := hn ν (by simp)
      have he : f.distributionsEquiv hε hf n ⟨μ.val, hμ⟩ =
          f.distributionsEquiv hε hf n ⟨ν.val, hν⟩ := by
        apply Subtype.ext
        apply ofConv_injective
        ext a
        simpa using congrArg (fun ξ : distributionAlgebra R A ↦ ξ.val.ofConv a) h
      exact Subtype.ext (congrArg (fun ξ : distributions R B n ↦ ξ.val)
        ((f.distributionsEquiv hε hf n).injective he))
    · intro μ
      obtain ⟨n, hn⟩ := mem_distributionAlgebra_iff.mp μ.property
      let ν := (f.distributionsEquiv hε hf n).symm ⟨μ.val, hn⟩
      refine ⟨⟨ν.val, mem_distributionAlgebra_iff.mpr ⟨n, ν.property⟩⟩, ?_⟩
      apply Subtype.ext
      apply ofConv_injective
      ext a
      exact (ofConv_distributionsEquiv_apply f hε hf n ν a).symm.trans
        (congrArg (fun ξ : distributions R A n ↦ ξ.val.ofConv a)
          ((f.distributionsEquiv hε hf n).apply_symm_apply ⟨μ.val, hn⟩)))

@[simp]
theorem ofConv_distributionLinearEquiv_apply (μ : distributionAlgebra R B) (a : A) :
    (f.distributionLinearEquiv hε hf μ).val.ofConv a = μ.val.ofConv (f a) :=
  ofConv_distributionLinearMap_apply f hε μ a

/-- Étale push-forward preserves and reflects the order bound of a distribution. -/
@[simp]
theorem distributionLinearEquiv_mem_distributions_iff (μ : distributionAlgebra R B) (n : ℕ) :
    (f.distributionLinearEquiv hε hf μ).val ∈ distributions R A n ↔
      μ.val ∈ distributions R B n := by
  constructor
  · intro h
    let ν := (f.distributionsEquiv hε hf n).symm ⟨_, h⟩
    have he : f.distributionsEquiv hε hf n ν = ⟨_, h⟩ :=
      (f.distributionsEquiv hε hf n).apply_symm_apply _
    let ξ : distributionAlgebra R B :=
      ⟨ν.val, mem_distributionAlgebra_iff.mpr ⟨n, ν.property⟩⟩
    have hξ : ξ = μ := by
      apply (f.distributionLinearEquiv hε hf).injective
      apply Subtype.ext
      apply ofConv_injective
      ext a
      simpa [ξ] using congrArg (fun η : distributions R A n ↦ η.val.ofConv a) he
    exact hξ ▸ ν.property
  · exact f.toConv_comp_mem_distributions hε

end AlgHom
