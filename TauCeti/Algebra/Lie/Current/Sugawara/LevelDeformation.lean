/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.Basic
public import TauCeti.Algebra.Lie.Current.Sugawara.Basic

/-!
# Segal--Sugawara modes in the deformation in the level

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form is nondegenerate,
and let `Φ` be an invariant symmetric form on `L`. Let `A_ℏ` be the deformation in the level
(`TauCeti.CurrentAlgebra.LevelDeformation`) of the completed enveloping algebra `Û` at the central
value `a`; in it the central element of the affine algebra acts by `a + ℏ`.

The normally ordered products of the currents converge in `A_ℏ` as they do in `Û`, so there are
Segal--Sugawara modes `Sₙ(ℏ) = ∑ᵢ :xᵢ yᵢ:_n` in `A_ℏ`, which specialize to the modes `Sₙ` of `Û` at
`ℏ = 0`. For the mode `z_k` of `z ∈ L` and the vector `w` dual to `Φ(z, ·)` under the Killing form,

`[z_k, Sₙ(ℏ)] = k z_{n+k} - 2 k (a + ℏ) w_{n+k}`.

At the critical level `2 a Φ = κ_L` one has `2 a w = z`, and only the term `-2 k ℏ w_{n+k}` remains.
So `[Sₙ(ℏ), z_k] = ℏ a⁻¹ k z_{n+k}`: the modes `Sₙ(ℏ)` are central modulo `ℏ`, and to first order in
`ℏ` their commutators are given by the vector fields `a⁻¹ t^{n+1} d/dt`.

## Main definitions

* `TauCeti.CurrentAlgebra.deformedSugawaraMode`: the modes `Sₙ(ℏ)`.

## Main results

* `TauCeti.CurrentAlgebra.levelSpecialization_deformedSugawaraMode`: `Sₙ(ℏ)` specializes to `Sₙ`.
* `TauCeti.CurrentAlgebra.toLevelDeformation_mul_deformedSugawaraMode_sub_mul`: the commutator with
  the modes of the currents.
* `TauCeti.CurrentAlgebra.levelParameter_mul_eq_deformedSugawaraMode_mul_sub_mul`: its form at the
  critical level.

## References

* T. Hayashi, *Sugawara operators and Kac–Kazhdan conjecture*, Invent. Math. 94 (1988), 13–52.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

section Summable

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

/-- **The normally ordered products of the currents converge in the deformation in the level**: all
but finitely many summands of `:x y:_n` lie in each of the left ideals `J_N + ℏᴺ U(ĝ)`. -/
theorem summable_lieHomNormalOrderedSummand_toLevelDeformation (n : ℤ) (x y : L) :
    Summable fun m ↦ lieHomNormalOrderedSummand ((toLevelDeformation Φ hΦ hΦs a).toLieHom.comp
      (UniversalEnvelopingAlgebra.ι R)) 0 n m x y := by
  refine (ModuleTower.summable_iff_forall_eventually_limπ_eq_zero _ _).2 fun N ↦
    Filter.eventually_cofinite.2 <|
      (Finset.Ico (min (n + 1 - N) 0) (max (N : ℤ) 0)).finite_toSet.subset fun m hm ↦ ?_
  by_contra h
  apply hm
  rw [← map_lieHomNormalOrderedSummand, coe_toLevelDeformation, ← LinearMap.comp_apply,
    ModuleTower.limπ_comp_toLimQuotients, ModuleTower.quotientsπ_eq_zero_iff]
  exact ModuleTower.le_supPow N (lieHomNormalOrderedSummand_mem _
    (fun u hu ↦ ι_ofProd_mem_extensionOrderLeftIdeal hu) h x y)

end Summable

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : K)

/-- The image in the deformation of the mode `x ⊗ tᵐ`. -/
local notation "ιℏ[" x ", " m "]" =>
  toLevelDeformation Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι K
    (ofProd (twoCocycleOfBilinear K L Φ hΦ hΦs) (HahnSeries.single m (1 : K) ⊗ₜ[K] x, 0)))

/-- **The Segal--Sugawara modes in the deformation in the level**: the modes
`Sₙ(ℏ) = ∑ᵢ :xᵢ yᵢ:_n` of the normally ordered Casimir field, formed in `A_ℏ`. -/
def deformedSugawaraMode (n : ℤ) : LevelDeformation Φ hΦ hΦs a :=
  TensorProduct.lift (lieHomNormalOrderedMode _
    (summable_lieHomNormalOrderedSummand_toLevelDeformation Φ hΦ hΦs a) n) (killingForm K L).casimir

variable {Φ hΦ hΦs a}

/-- The mode `Sₙ(ℏ)` is obtained by applying the normally ordered mode of index `n` in `A_ℏ` to
`(killingForm K L).casimir`. -/
theorem deformedSugawaraMode_def (n : ℤ) :
    deformedSugawaraMode Φ hΦ hΦs a n = TensorProduct.lift (lieHomNormalOrderedMode _
      (summable_lieHomNormalOrderedSummand_toLevelDeformation Φ hΦ hΦs a) n)
        (killingForm K L).casimir :=
  (rfl)

/-- **The modes `Sₙ(ℏ)` specialize to the Segal--Sugawara modes** `Sₙ` of `Û` at `ℏ = 0`. -/
@[simp]
theorem levelSpecialization_deformedSugawaraMode (n : ℤ) :
    levelSpecialization Φ hΦ hΦs a (deformedSugawaraMode Φ hΦ hΦs a n) =
      sugawaraMode Φ hΦ hΦs a n := by
  rw [deformedSugawaraMode, sugawaraMode_def, normalOrderedMode_def, ← AlgHom.toLinearMap_apply,
    ← LinearMap.comp_apply]
  congr 1
  refine TensorProduct.ext' fun x y ↦ ?_
  simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply]
  exact map_lieHomNormalOrderedMode _
    (summable_lieHomNormalOrderedSummand_toLevelDeformation Φ hΦ hΦs a) (levelSpecialization ..)
    (isOpenQuotientMap_levelSpecialization ..).continuous
    (F' := (toCompletedEnveloping Φ hΦ hΦs a).toLieHom.comp
      (CentralQuotient.ι (centralElement _) a))
    (levelSpecialization_toLevelDeformation_ι Φ hΦ hΦs a)
    (summable_lieHomNormalOrderedSummand_toCompletedEnveloping Φ hΦ hΦs a) n x y

/-- **The commutator of a current with the modes `Sₙ(ℏ)`.** For the image `z_k` in `A_ℏ` of the mode
`z ⊗ tᵏ` and the vector `w` dual to `Φ(z, ·)` under the Killing form,
`[z_k, Sₙ(ℏ)] = k z_{n+k} - 2 k (a + ℏ) w_{n+k}`. -/
theorem toLevelDeformation_mul_deformedSugawaraMode_sub_mul {z w : L}
    (hw : ∀ y, killingForm K L w y = Φ z y) (k n : ℤ) :
    ιℏ[z, k] * deformedSugawaraMode Φ hΦ hΦs a n - deformedSugawaraMode Φ hΦ hΦs a n * ιℏ[z, k] =
      (k : K) • ιℏ[z, n + k] -
        (2 * k : K) • ((algebraMap K _ a + levelParameter Φ hΦ hΦs a) * ιℏ[w, n + k]) := by
  rw [← toLevelDeformation_ι_centralElement]
  exact lieHom_mul_lift_lieHomNormalOrderedMode_casimir_sub_mul _
    (summable_lieHomNormalOrderedSummand_toLevelDeformation Φ hΦ hΦs a) hw k n

/-- **The commutator of the modes `Sₙ(ℏ)` with a current at the critical level** `2 a Φ = κ_L`:
`[Sₙ(ℏ), z_k] = ℏ a⁻¹ k z_{n+k}`. -/
theorem levelParameter_mul_eq_deformedSugawaraMode_mul_sub_mul
    (h : (2 * a) • Φ = killingForm K L) (z : L) (k n : ℤ) :
    levelParameter Φ hΦ hΦs a * ((a⁻¹ * k) • ιℏ[z, n + k]) =
      deformedSugawaraMode Φ hΦ hΦs a n * ιℏ[z, k] -
        ιℏ[z, k] * deformedSugawaraMode Φ hΦ hΦs a n := by
  have hι (r : K) (m : ℤ) : ιℏ[r • z, m] = r • ιℏ[z, m] :=
    lieHom_single_tmul_smul
      ((toLevelDeformation Φ hΦ hΦs a).toLieHom.comp (UniversalEnvelopingAlgebra.ι K)) r z m
  rcases subsingleton_or_nontrivial L with _ | _
  · have h₀ (m : ℤ) : ιℏ[z, m] = 0 := by
      rw [Subsingleton.elim z ((0 : K) • z), hι, zero_smul]
    simp only [h₀, smul_zero, mul_zero, zero_mul, sub_zero]
  have ha := two_mul_ne_zero_of_smul_eq_killingForm h
  rw [← neg_sub, toLevelDeformation_mul_deformedSugawaraMode_sub_mul (w := (2 * a)⁻¹ • z) fun y ↦ by
    simp only [← h, map_smul, LinearMap.smul_apply, inv_smul_smul₀ ha], hι]
  have ha₂ : (2 : K) ≠ 0 := left_ne_zero_of_mul ha
  have ha₀ : a ≠ 0 := right_ne_zero_of_mul ha
  simp only [add_mul, mul_smul_comm, ← Algebra.smul_def, smul_add]
  match_scalars <;> field_simp
  ring

end TauCeti.CurrentAlgebra
