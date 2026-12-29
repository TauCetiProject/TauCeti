/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Rescale
public import TauCeti.CategoryTheory.Dagger.Standard
public import TauCeti.CategoryTheory.Monoidal.Mon.Connected

/-!
# Connected dagger Frobenius objects are standard

Let `Q` be a dagger Frobenius object with multiplication `m` and unit `i`. Its self-duality
(`TauCeti.DaggerFrobeniusObj.exactPairing`) has copairing `m†i`, and closes an endomorphism `f` of
`Q` to the two endomorphisms `i†m(f ⊗ 1)m†i` and `i†m(1 ⊗ f)m†i` of the tensor unit. The
self-duality is standard when these agree for all `f`.

The endomorphisms `m(f ⊗ 1)m†` and `m(1 ⊗ f)m†` of `Q` commute with right and left multiplication
respectively, by the Frobenius equations. If `Q` is connected, they are therefore scalars. By
associativity these scalars agree after multiplication by `m m†`, so they agree when `m m†` can be
cancelled, and in particular for a Q-system. Hence a connected Q-system is standard.

Connectedness is assumed in the form `Function.Surjective fun c : R => c • η[Q]`, see
`TauCeti.CategoryTheory.Monoidal.Mon.Connected`.

## Main declarations

* `TauCeti.DaggerFrobeniusObj.isStandard_exactPairing_iff`: standardness in terms of the
  endomorphisms `m(f ⊗ 1)m†` and `m(1 ⊗ f)m†`.
* `TauCeti.DaggerFrobeniusObj.isStandard_exactPairing_of_mono_of_surjective`: a connected
  dagger Frobenius object for which `m m†` is a monomorphism is standard.
* `TauCeti.IsQSystem.isStandard_exactPairing_of_surjective`: a connected Q-system is standard.
* `TauCeti.DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff`: standardness is invariant under
  rescaling.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Corollary 3.9. There standardness is part of
  the definition of a Q-system, and connected Q-systems are called irreducible.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]

namespace DaggerFrobeniusObj

variable [DaggerMonoidalCategory C] (Q : C)

section

variable [MonObj Q] [DaggerFrobeniusObj Q]

/-- The self-duality of a dagger Frobenius object is standard exactly when `m(f ⊗ 1)m†` and
`m(1 ⊗ f)m†` have the same matrix coefficient `i†(·)i` at the unit `i`, for every endomorphism
`f`. -/
theorem isStandard_exactPairing_iff :
    (exactPairing Q).IsStandard ↔ ∀ f : Q ⟶ Q,
      η[Q] ≫ (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q]) ≫ dagger η[Q] =
        η[Q] ≫ (dagger μ[Q] ≫ Q ◁ f ≫ μ[Q]) ≫ dagger η[Q] := by
  simp only [ExactPairing.isStandard_iff, exactPairing_coevaluation, exactPairing_evaluation,
    dagger_comp, dagger_dagger, Category.assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- A connected dagger Frobenius object is standard if `m m†` is a monomorphism. -/
theorem isStandard_exactPairing_of_mono_of_surjective
    {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    [Mono (dagger μ[Q] ≫ μ[Q])] (hQ : Function.Surjective fun c : R => c • η[Q]) :
    (exactPairing Q).IsStandard := by
  rw [isStandard_exactPairing_iff]
  intro f
  obtain ⟨a, ha⟩ := MonObj.exists_eq_smul_id_of_whiskerRight_comp_mul hQ
    (dagger_mul_comp_whiskerRight_comp_mul_whiskerRight Q f)
  obtain ⟨b, hb⟩ := MonObj.exists_eq_smul_id_of_whiskerLeft_comp_mul hQ
    (whiskerLeft_dagger_mul_comp_whiskerLeft_comp_mul Q f)
  have key := MonObj.dagger_mul_comp_whiskerRight_whiskerLeft_comp_mul Q f
  rw [ha, hb] at key ⊢
  have hab : b • 𝟙 Q = a • 𝟙 Q := by
    rw [← cancel_mono (dagger μ[Q] ≫ μ[Q])]
    simpa using key
  rw [hab]

end

/-- The self-duality of a dagger Frobenius object rescaled by an invertible scalar is standard
exactly when the original one is. -/
theorem isStandard_exactPairing_rescale_iff [Preadditive C] [MonoidalPreadditive C]
    {R : Type*} [CommSemiring R] [StarRing R] [Linear R C] [DaggerLinear R C] [MonoidalLinear R C]
    [h : MonObj Q] [DaggerFrobeniusObj Q] (c : Rˣ) :
    (@exactPairing _ _ _ _ Q (h.rescale c) _ (DaggerFrobeniusObj.rescale Q c)).IsStandard ↔
      (exactPairing Q).IsStandard := by
  have hc : star (c : R) * star (↑c⁻¹ : R) = 1 := by rw [← star_mul']; simp
  refine (@isStandard_exactPairing_iff _ _ _ _ _ Q (h.rescale c)
    (DaggerFrobeniusObj.rescale Q c)).trans (Iff.trans ?_ (isStandard_exactPairing_iff Q).symm)
  simp [smul_smul, mul_comm, mul_left_comm, hc]

end DaggerFrobeniusObj

/-- **A connected Q-system is standard.** The self-duality of a Q-system `Q` with copairing `m†i` is
a standard solution of the conjugate equations when every morphism `𝟙_ C ⟶ Q` is a multiple of the
unit. -/
theorem IsQSystem.isStandard_exactPairing_of_surjective [DaggerMonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (Q : C) [MonObj Q] [IsQSystem Q] (hQ : Function.Surjective fun c : R => c • η[Q]) :
    (DaggerFrobeniusObj.exactPairing Q).IsStandard := by
  have : Mono (dagger μ[Q] ≫ μ[Q]) := by
    rw [IsQSystem.dagger_mul_comp_mul]
    infer_instance
  exact DaggerFrobeniusObj.isStandard_exactPairing_of_mono_of_surjective Q hQ

end TauCeti
