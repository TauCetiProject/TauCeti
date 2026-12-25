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
* `TauCeti.DaggerFrobeniusObj.dagger_mul_comp_mul_eq_smul_id_iff`: `m m†` is a scalar exactly when
  `i` is an eigenvector of it.
* `TauCeti.DaggerFrobeniusObj.isStandard_exactPairing_of_mono`: a connected dagger Frobenius object
  for which `m m†` is a monomorphism is standard.
* `TauCeti.IsQSystem.isStandard_exactPairing`: a connected Q-system is standard.
* `TauCeti.DaggerFrobeniusObj.isStandard_exactPairing_rescale_iff`: standardness is invariant under
  rescaling.

## References

* M. Bischoff, Y. Kawahigashi, R. Longo and K.-H. Rehren, *Tensor categories and endomorphisms of
  von Neumann algebras*, arXiv:1407.4793, Lemma 3.3 and Corollary 3.9. There standardness is part of
  the definition of a Q-system, and connected Q-systems are called irreducible.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]

/-- For a monoid object with multiplication `m`, multiplying `m(1 ⊗ f)m†` into the left factor of
`m m†` is the same as multiplying `m(f ⊗ 1)m†` into the right factor. -/
@[reassoc]
theorem dagger_mul_comp_whiskerRight_whiskerLeft_comp_mul [DaggerMonoidalCategory C] (Q : C)
    [MonObj Q] (f : Q ⟶ Q) :
    dagger μ[Q] ≫ (dagger μ[Q] ≫ Q ◁ f ≫ μ[Q]) ▷ Q ≫ μ[Q] =
      dagger μ[Q] ≫ Q ◁ (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q]) ≫ μ[Q] := by
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    MonObj.mul_assoc, MonObj.dagger_mul_comp_whiskerLeft_dagger_mul_assoc,
    associator_naturality_middle_assoc]

namespace DaggerFrobeniusObj

variable [DaggerMonoidalCategory C] (Q : C)

section

variable [MonObj Q] [DaggerFrobeniusObj Q]

/-- The endomorphism `m(f ⊗ 1)m†` of a dagger Frobenius object commutes with right
multiplication. -/
@[reassoc]
theorem dagger_mul_comp_whiskerRight_comp_mul_whiskerRight (f : Q ⟶ Q) :
    (dagger μ[Q] ≫ f ▷ Q ≫ μ[Q]) ▷ Q ≫ μ[Q] = μ[Q] ≫ dagger μ[Q] ≫ f ▷ Q ≫ μ[Q] := by
  rw [frobenius_left_assoc]
  simp only [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, associator_naturality_left_assoc,
    whisker_exchange_assoc]

omit [DaggerMonoidalCategory C] in
/-- The endomorphism `m(1 ⊗ f)m†` of a dagger Frobenius object commutes with left
multiplication. -/
@[reassoc]
theorem whiskerLeft_dagger_mul_comp_whiskerLeft_comp_mul (f : Q ⟶ Q) :
    Q ◁ (dagger μ[Q] ≫ Q ◁ f ≫ μ[Q]) ≫ μ[Q] = μ[Q] ≫ dagger μ[Q] ≫ Q ◁ f ≫ μ[Q] := by
  rw [frobenius_right_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    MonObj.mul_assoc, associator_naturality_right_assoc, Iso.inv_hom_id_assoc]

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

/-- For a dagger Frobenius object with multiplication `m` and unit `i`, the composite `m m†` is the
scalar `r` as soon as it multiplies `i` by `r`. -/
theorem dagger_mul_comp_mul_eq_smul_id_iff {R : Type*} [Semiring R] [Linear R C]
    [MonoidalLinear R C] {r : R} :
    dagger μ[Q] ≫ μ[Q] = r • 𝟙 Q ↔ η[Q] ≫ dagger μ[Q] ≫ μ[Q] = r • η[Q] := by
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  have hg := dagger_mul_comp_whiskerRight_comp_mul_whiskerRight Q (𝟙 Q)
  simp only [id_whiskerRight, Category.id_comp] at hg
  rw [MonObj.eq_whiskerRight_comp_mul_of_whiskerRight_comp_mul hg, h]
  simp

/-- A connected dagger Frobenius object is standard if `m m†` is a monomorphism. -/
theorem isStandard_exactPairing_of_mono {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    [Mono (dagger μ[Q] ≫ μ[Q])] (hQ : Function.Surjective fun c : R => c • η[Q]) :
    (exactPairing Q).IsStandard := by
  rw [isStandard_exactPairing_iff]
  intro f
  obtain ⟨a, ha⟩ := MonObj.exists_eq_smul_id_of_whiskerRight_comp_mul hQ
    (dagger_mul_comp_whiskerRight_comp_mul_whiskerRight Q f)
  obtain ⟨b, hb⟩ := MonObj.exists_eq_smul_id_of_whiskerLeft_comp_mul hQ
    (whiskerLeft_dagger_mul_comp_whiskerLeft_comp_mul Q f)
  have key := dagger_mul_comp_whiskerRight_whiskerLeft_comp_mul Q f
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
  simp only [MonObj.rescale_one, MonObj.rescale_mul, dagger_smul, Linear.smul_comp,
    Linear.comp_smul, smul_smul]
  have hz : star (c : R) * (↑c⁻¹ * star (↑c⁻¹ : R)) * c = 1 := by
    rw [mul_left_comm, hc, mul_one, Units.inv_mul]
  simp only [hz, one_smul]

end DaggerFrobeniusObj

/-- **A connected Q-system is standard.** The self-duality of a Q-system `Q` with copairing `m†i` is
a standard solution of the conjugate equations when every morphism `𝟙_ C ⟶ Q` is a multiple of the
unit. -/
theorem IsQSystem.isStandard_exactPairing [DaggerMonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]
    (Q : C) [MonObj Q] [IsQSystem Q] (hQ : Function.Surjective fun c : R => c • η[Q]) :
    (DaggerFrobeniusObj.exactPairing Q).IsStandard := by
  have : Mono (dagger μ[Q] ≫ μ[Q]) := by
    rw [IsQSystem.dagger_mul_comp_mul]
    infer_instance
  exact DaggerFrobeniusObj.isStandard_exactPairing_of_mono Q hQ

end TauCeti
