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

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, §7,
  for distributions supported at a point and their description by finite-order jets.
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
    quotientKerPowEquiv_apply, quotientKerPowMap_mk]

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

include hf in
private theorem distributionLinearMap_bijOn (n : ℕ) :
    Set.BijOn (f.distributionLinearMap hε)
      {μ | μ.val ∈ distributions R B n} {μ | μ.val ∈ distributions R A n} := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ
    dsimp only [Set.mem_ofPred_eq]
    exact f.distributionLinearMap_mem_distributions hε hμ
  · intro μ hμ ν hν he
    have he' : f.distributionsEquiv hε hf n ⟨μ.val, hμ⟩ =
        f.distributionsEquiv hε hf n ⟨ν.val, hν⟩ := by
      apply Subtype.ext
      apply ofConv_injective
      ext a
      simpa using congrArg (fun ξ : distributionAlgebra R A ↦ ξ.val.ofConv a) he
    exact Subtype.ext (congrArg (fun ξ : distributions R B n ↦ ξ.val)
      ((f.distributionsEquiv hε hf n).injective he'))
  · intro μ hμ
    let ν := (f.distributionsEquiv hε hf n).symm ⟨μ.val, hμ⟩
    refine ⟨⟨ν.val, mem_distributionAlgebra_iff.mpr ⟨n, ν.property⟩⟩, ν.property, ?_⟩
    apply Subtype.ext
    apply ofConv_injective
    ext a
    rw [ofConv_distributionLinearMap_apply]
    exact (ofConv_distributionsEquiv_apply f hε hf n ν a).symm.trans
      (congrArg (fun ξ : distributions R A n ↦ ξ.val.ofConv a)
        ((f.distributionsEquiv hε hf n).apply_symm_apply ⟨μ.val, hμ⟩))

/-- Push-forward along a formally étale map preserving the identity is a linear isomorphism
on the spaces of distributions. -/
noncomputable def distributionLinearEquiv :
    distributionAlgebra R B ≃ₗ[R] distributionAlgebra R A :=
  LinearEquiv.ofBijective (f.distributionLinearMap hε) (by
    have hB : (⋃ n, {μ : distributionAlgebra R B |
        μ.val ∈ distributions R B n}) = Set.univ := by
      ext μ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact mem_distributionAlgebra_iff.mp μ.property
    have hA : (⋃ n, {μ : distributionAlgebra R A |
        μ.val ∈ distributions R A n}) = Set.univ := by
      ext μ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact mem_distributionAlgebra_iff.mp μ.property
    have hm : Monotone (fun n ↦ {μ : distributionAlgebra R B |
        μ.val ∈ distributions R B n}) :=
      fun _ _ hij _ hμ ↦ distributions_mono R B hij hμ
    have hb := Set.bijOn_iUnion_of_directed hm.directed_le (f.distributionLinearMap_bijOn hε hf)
    rw [hB, hA] at hb
    exact Set.bijOn_univ.mp hb)

/-- The étale equivalence has the usual push-forward as its forward map. -/
-- Keep this an explicit rewrite so that simp preserves the equivalence when reflecting order.
theorem distributionLinearEquiv_apply (μ : distributionAlgebra R B) :
    f.distributionLinearEquiv hε hf μ = f.distributionLinearMap hε μ :=
  LinearEquiv.ofBijective_apply _ _

/-- Étale push-forward evaluates by precomposition with the coordinate map. -/
@[simp]
theorem ofConv_distributionLinearEquiv_apply (μ : distributionAlgebra R B) (a : A) :
    (f.distributionLinearEquiv hε hf μ).val.ofConv a = μ.val.ofConv (f a) := by
  rw [distributionLinearEquiv_apply, ofConv_distributionLinearMap_apply]

/-- The inverse of étale push-forward cancels the push-forward map. -/
@[simp]
theorem distributionLinearEquiv_symm_apply_distributionLinearMap
    (μ : distributionAlgebra R B) :
    (f.distributionLinearEquiv hε hf).symm (f.distributionLinearMap hε μ) = μ := by
  rw [← distributionLinearEquiv_apply f hε hf, LinearEquiv.symm_apply_apply]

/-- Pushing forward the inverse image under the étale equivalence recovers the distribution. -/
@[simp]
theorem distributionLinearMap_distributionLinearEquiv_symm_apply
    (μ : distributionAlgebra R A) :
    f.distributionLinearMap hε ((f.distributionLinearEquiv hε hf).symm μ) = μ :=
  (f.distributionLinearEquiv_apply hε hf _).symm.trans
    ((f.distributionLinearEquiv hε hf).apply_symm_apply μ)

/-- Étale push-forward preserves and reflects the order bound of a distribution. -/
@[simp]
theorem distributionLinearEquiv_mem_distributions_iff (μ : distributionAlgebra R B) (n : ℕ) :
    (f.distributionLinearEquiv hε hf μ).val ∈ distributions R A n ↔
      μ.val ∈ distributions R B n := by
  have hi : Function.Injective (f.distributionLinearMap hε) := by
    intro μ ν he
    apply (f.distributionLinearEquiv hε hf).injective
    simpa only [distributionLinearEquiv_apply] using he
  have hm := hi.injOn.mem_image_iff
    (Set.subset_univ {μ : distributionAlgebra R B | μ.val ∈ distributions R B n})
    (Set.mem_univ μ)
  rw [(f.distributionLinearMap_bijOn hε hf n).image_eq] at hm
  simpa only [Set.mem_ofPred_eq, distributionLinearEquiv_apply] using hm

end AlgHom
