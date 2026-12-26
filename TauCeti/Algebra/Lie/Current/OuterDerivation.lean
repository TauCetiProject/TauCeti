/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.CompletedDerivation
public import TauCeti.Algebra.Lie.Current.LevelDeformation.Basic
public import TauCeti.Algebra.Lie.Derivation.DividedCommutator.Outer

/-!
# Outer derivations of the completed enveloping algebra attached to its center

Let `Û` be the completed enveloping algebra, at the central value `a`, of the residue central
extension of an invariant symmetric form on a Lie algebra `L` over a field, and let `A_ℏ` be its
deformation in the level (`TauCeti.CurrentAlgebra.LevelDeformation`). A lift `x ∈ A_ℏ` of a central
element `z` of `Û` gives the derivation

`δ_x (y mod ℏ) = [x, y] / ℏ mod ℏ`

of `Û`. It is continuous, and its class in the continuous outer derivations of `Û` depends only on
`z`. This file specializes the morphism `θ` of `AlgHom.cotangentToOuterDerivation`, which sends the
differential `dz` to the class of `δ_x`, to this deformation.

A continuous derivation of `Û` is determined by its values on the modes `z ⊗ tᵏ`. So one can
identify `δ_x`, and with it `θ (dz)`, by computing the commutators of a single lift `x` with the
modes modulo `ℏ²` (`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_d_eq_mkQ`).

## Main definitions

* `TauCeti.CurrentAlgebra.completedCenterPoissonBracket`: the Poisson bracket on the center of `Û`.
* `TauCeti.CurrentAlgebra.levelDividedDerivation`: the map `x ↦ δ_x`.
* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`: the morphism `θ`.

## Main results

* `TauCeti.CurrentAlgebra.continuous_levelDividedDerivation`: the derivations `δ_x` are continuous.
* `TauCeti.CurrentAlgebra.levelDividedDerivation_eq_of_commutator_eq`: a continuous derivation which
  agrees with `δ_x` on the modes is `δ_x`.
* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_d_eq_mkQ`: the resulting computation
  of `θ (dz)`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra Topology
open LieAlgebra.ofTwoCocycle
  (centralElement centralElement_mem_center envelopingι envelopingι_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

local notation "c" => twoCocycleOfBilinear K L Φ hΦ hΦs
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ιE" => UniversalEnvelopingAlgebra.ι K (L := ofTwoCocycle c)

/-- The kernel of the specialization consists of the multiples of `ℏ`, in the form required by the
constructions with divided commutators. -/
theorem exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero
    (x : LevelDeformation Φ hΦ hΦs a) (hx : levelSpecialization Φ hΦ hΦs a x = 0) :
    ∃ y, levelParameter Φ hΦ hΦs a * y = x :=
  (levelSpecialization_eq_zero_iff.1 hx).imp fun _ ↦ Eq.symm

/-- **The Poisson bracket on the center of the completed enveloping algebra** defined by the
deformation in the level. Its values are those of `TauCeti.CurrentAlgebra.completedCenterBracket`,
by `AlgHom.centerPoissonBracket_apply`. -/
abbrev completedCenterPoissonBracket : PoissonBracket K (Subalgebra.center K Û) :=
  (levelSpecialization Φ hΦ hΦs a).centerPoissonBracket (levelParameter Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective
    (levelParameter_mem_center Φ hΦ hΦs a) (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)

/-- **The derivation of `Û` attached to a lift of a central element**: for `x` in `A_ℏ` with central
specialization, `δ_x` sends the specialization of `y` to that of `[x, y] / ℏ`. -/
abbrev levelDividedDerivation :
    (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a) →ₗ[K] derivationLieAlgebra K Û :=
  (levelSpecialization Φ hΦ hΦs a).centerDividedDerivation (levelParameter Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective
    (levelParameter_mem_center Φ hΦ hΦs a) (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)

/-- **The derivations `δ_x` are continuous.** -/
theorem continuous_levelDividedDerivation
    (x : (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)) :
    Continuous (levelDividedDerivation Φ hΦ hΦs a x : Module.End K Û) := by
  -- Division by `ℏ` is continuous, because `ℏ` is regular on the quotients `U(ĝ) / J_n`.
  have hind : IsInducing (levelParameter Φ hΦ hΦs a * ·) := by
    have hb := (levelDeformationTower Φ hΦ hΦs a).hasBasis_nhds_zero
    refine (IsTopologicalAddGroup.isInducing_iff_nhds_zero
      (f := AddMonoidHom.mulLeft (levelParameter Φ hΦ hΦs a))).2 <|
        hb.ext (hb.comap _) (fun n _ ↦ ⟨n + 1, trivial, fun y hy ↦ ?_⟩)
          fun n _ ↦ ⟨n, trivial, fun y hy ↦ ?_⟩
    · rw [Set.mem_preimage, AddMonoidHom.coe_mulLeft, levelParameter_mul, SetLike.mem_coe,
        LinearMap.mem_ker] at hy
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      exact ModuleTower.limπ_supPow_eq_zero_of_limπ_smul_eq_zero
        (extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs)
        (commute_ι_sub_algebraMap_of_mem_center (centralElement_mem_center _) a)
        (fun u hu ↦ extensionOrderLeftIdeal_natCast_antitone Φ hΦ hΦs n.le_succ
          ((ι_centralElement_sub_algebraMap_mul_mem_extensionOrderLeftIdeal_iff Φ hΦ hΦs a).1 hu))
        hy
    · rw [SetLike.mem_coe] at hy
      rw [Set.mem_preimage, AddMonoidHom.coe_mulLeft, levelParameter_mul, SetLike.mem_coe]
      exact Submodule.smul_mem _ _ hy
  exact AlgHom.continuous_centerDividedDerivation _ _ _ _ _
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).isQuotientMap hind x

/-- **The morphism `θ` for the completed enveloping algebra**, from the differentials of the center
of `Û` to the continuous outer derivations of `Û`: it sends `dz` to the class of `δ_x` for any lift
`x` of `z` to `A_ℏ`. It is the instance of `AlgHom.cotangentToOuterDerivation` for the deformation
in the level, and a morphism of Lie–Rinehart algebras over the center. -/
abbrev completedCotangentToOuterDerivation :
    LieRinehartAlgebra.Hom (.id K (Subalgebra.center K Û))
      (completedCenterPoissonBracket Φ hΦ hΦs a).Cotangent (ContinuousOuterDerivation K Û) :=
  (levelSpecialization Φ hΦ hΦs a).cotangentToOuterDerivation (levelParameter Φ hΦ hΦs a)
    (isOpenQuotientMap_levelSpecialization Φ hΦ hΦs a).surjective
    (levelParameter_mem_center Φ hΦ hΦs a) (isLeftRegular_levelParameter Φ hΦ hΦs a)
    (exists_levelParameter_mul_eq_of_levelSpecialization_eq_zero Φ hΦ hΦs a)
    (continuous_levelDividedDerivation Φ hΦ hΦs a)

variable {Φ hΦ hΦs a}

/-- **The derivation `δ_x` is determined by the commutators of `x` with the modes.** Let `D` be a
continuous derivation of `Û`. If for every mode `y ⊗ tᵏ` there is `q ∈ A_ℏ` with
`[x, y ⊗ tᵏ] = ℏ q` whose specialization is `D (y ⊗ tᵏ)`, then `δ_x = D`. -/
theorem levelDividedDerivation_eq_of_commutator_eq
    {x : (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a)}
    {D : derivationLieAlgebra K Û} (hD : Continuous (D : Module.End K Û))
    (h : ∀ (k : ℤ) (y : L), ∃ q, levelParameter Φ hΦ hΦs a * q =
        x * toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (HahnSeries.single k (1 : K) ⊗ₜ[K] y, 0))) -
          toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (HahnSeries.single k (1 : K) ⊗ₜ[K] y, 0))) *
            x ∧
      levelSpecialization Φ hΦ hΦs a q = (D : Module.End K Û) (toCompletedEnveloping Φ hΦ hΦs a
        (envelopingι c a (HahnSeries.single k (1 : K) ⊗ₜ[K] y)))) :
    levelDividedDerivation Φ hΦ hΦs a x = D := by
  refine derivationLieAlgebra_ext_single Φ hΦ hΦs a (continuous_levelDividedDerivation ..) hD
    fun k y ↦ ?_
  obtain ⟨q, hq, hDq⟩ := h k y
  rw [← hDq, envelopingι_apply, ← levelSpecialization_toLevelDeformation_ι]
  exact AlgHom.centerDividedDerivation_apply_of_commutator_eq _ _ _ _ _ _ x hq

/-- **The value of `θ` at `dz` is computed by the commutators of one lift with the modes.** Let
`x ∈ A_ℏ` be a lift of the central element `z` of `Û`, and let `D` be a continuous derivation of
`Û`. If for every mode `y ⊗ tᵏ` there is `q ∈ A_ℏ` with `[x, y ⊗ tᵏ] = ℏ q` whose specialization is
`D (y ⊗ tᵏ)`, then `θ (dz)` is the class of `D`. -/
theorem completedCotangentToOuterDerivation_d_eq_mkQ {z : Subalgebra.center K Û}
    {x : LevelDeformation Φ hΦ hΦs a} (hx : levelSpecialization Φ hΦ hΦs a x = z)
    (D : continuousDerivationLieAlgebra K Û)
    (h : ∀ (k : ℤ) (y : L), ∃ q, levelParameter Φ hΦ hΦs a * q =
        x * toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (HahnSeries.single k (1 : K) ⊗ₜ[K] y, 0))) -
          toLevelDeformation Φ hΦ hΦs a (ιE (ofProd c (HahnSeries.single k (1 : K) ⊗ₜ[K] y, 0))) *
            x ∧
      levelSpecialization Φ hΦ hΦs a q = ((D : derivationLieAlgebra K Û) : Module.End K Û)
        (toCompletedEnveloping Φ hΦ hΦs a
          (envelopingι c a (HahnSeries.single k (1 : K) ⊗ₜ[K] y)))) :
    completedCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d z) = LieIdeal.mkQ _ D := by
  let x' : (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a) :=
    ⟨x, (Subalgebra.mem_comap _ _ _).2 (hx ▸ z.property)⟩
  have hz : (levelSpecialization Φ hΦ hΦs a).subalgebraComap _ x' = z :=
    Subtype.ext ((AlgHom.subalgebraComap_coe_apply _ _ x').trans hx)
  rw [← hz, AlgHom.cotangentToOuterDerivation_d, AlgHom.centerToOuterDerivation_subalgebraComap]
  congr 1
  refine Subtype.ext ((AlgHom.coe_centerContinuousDividedDerivation ..).trans ?_)
  exact levelDividedDerivation_eq_of_commutator_eq (x := x')
    (mem_continuousDerivationLieAlgebra.1 D.property) h

end TauCeti.CurrentAlgebra
