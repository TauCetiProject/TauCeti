/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.LevelDeformation.OuterDerivation
public import TauCeti.Algebra.Lie.Current.Sugawara.LevelDeformation

import TauCeti.Algebra.Lie.Current.Sugawara.Degree
import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# The outer derivations attached to the critical Segal--Sugawara modes

Let `L` be a finite-dimensional Lie algebra over a field `K` whose Killing form `κ_L` is
nondegenerate, let `Φ` be an invariant symmetric form on `L`, and let `a` be a central value with
`2 a Φ = κ_L`. This is the critical level, at which the Segal--Sugawara modes `Sₙ` are central in
the completed enveloping algebra `Û`. We compute the morphism `θ` from the differentials of the
center of `Û` to its continuous outer derivations
(`TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation`) on them:

`θ (dSₙ) = a⁻¹ [t^{n+1} d/dt]`.

When `Φ` is a multiple of `κ_L` and the level is not critical, the Witt vector fields are inner
derivations of `Û`. At the critical level their outer classes are, up to the scalar `a`, those
attached to the Segal--Sugawara modes. As `θ` is compatible with the actions on the center, the
Poisson bracket of `Sₙ` with a central element `z` is
`{Sₙ, z} = a⁻¹ t^{n+1} d/dt (z)`, and

`{Sₘ, Sₙ} = a⁻¹ ((n - m) S_{m+n} + δ_{m+n, 0} ((m ^ 3 - m) / 6) (dim L / 2))`.

So the Poisson brackets of the Segal--Sugawara modes satisfy the Virasoro relations, up to
normalization.

## Main definitions

* `TauCeti.CurrentAlgebra.criticalSugawaraMode`: the mode `Sₙ` as an element of the center.

## Main results

* `TauCeti.CurrentAlgebra.levelDividedDerivation_deformedSugawaraMode`: the divided commutators
  with the mode `Sₙ(ℏ)` of the deformation are the derivation `a⁻¹ t^{n+1} d/dt` of `Û`.
* `TauCeti.CurrentAlgebra.completedCotangentToOuterDerivation_d_criticalSugawaraMode`: the formula
  for `θ (dSₙ)`.
* `TauCeti.CurrentAlgebra.coe_completedCenterBracket_criticalSugawaraMode`: the formula for
  `{Sₙ, z}`.
* `TauCeti.CurrentAlgebra.completedCenterBracket_criticalSugawaraMode`: the formula for `{Sₘ, Sₙ}`.

## References

* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, §7.4.
* T. Hayashi, *Sugawara operators and Kac–Kazhdan conjecture*, Invent. Math. 94 (1988), 13–52.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, §8.1.4.
-/

public section

noncomputable section

open scoped TensorProduct
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι envelopingι_apply)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L]
  {Φ : LinearMap.BilinForm K L} (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The critical Segal--Sugawara mode** `Sₙ`, as an element of the center of `Û`. -/
def criticalSugawaraMode (n : ℤ) : Subalgebra.center K Û :=
  ⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩

/-- The underlying element of the critical Segal--Sugawara mode is `Sₙ`. -/
@[simp]
theorem coe_criticalSugawaraMode (n : ℤ) :
    (criticalSugawaraMode hΦ hΦs h n : Û) = sugawaraMode Φ hΦ hΦs a n :=
  (rfl)

/-- The critical Segal--Sugawara mode is `Sₙ` with the proof that it is central. -/
theorem criticalSugawaraMode_def (n : ℤ) :
    criticalSugawaraMode hΦ hΦs h n = ⟨sugawaraMode Φ hΦ hΦs a n, sugawaraMode_mem_center h n⟩ :=
  (rfl)

include h in
/-- At the critical level the mode `Sₙ(ℏ)` of the deformation specializes to a central element. -/
theorem deformedSugawaraMode_mem_comap_center (n : ℤ) :
    deformedSugawaraMode Φ hΦ hΦs a n ∈
      (Subalgebra.center K Û).comap (levelSpecialization Φ hΦ hΦs a) := by
  simpa using sugawaraMode_mem_center h n

/-- **The divided commutators with the modes `Sₙ(ℏ)`** at the critical level: the derivation
`y mod ℏ ↦ [Sₙ(ℏ), y] / ℏ mod ℏ` of `Û` is the completed Witt vector field `t^{n+1} d/dt`, up to the
scalar `a⁻¹`. -/
theorem levelDividedDerivation_deformedSugawaraMode (n : ℤ) :
    levelDividedDerivation Φ hΦ hΦs a ⟨_, deformedSugawaraMode_mem_comap_center hΦ hΦs h n⟩ =
      a⁻¹ • vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (n + 1) 1) := by
  refine levelDividedDerivation_eq_of_commutator_eq
    ((continuous_vectorFieldCompletedEnvelopingDerivation ..).const_smul a⁻¹) fun k z ↦
      ⟨_, levelParameter_mul_eq_deformedSugawaraMode_mul_sub_mul h z k n, ?_⟩
  rw [map_smul, levelSpecialization_toLevelDeformation, ← CentralQuotient.ι_apply,
    ← envelopingι_apply]
  simp only [SetLike.val_smul, LinearMap.smul_apply,
    vectorFieldCompletedEnvelopingDerivation_single_add_one_envelopingι_single_tmul,
    ← Int.cast_smul_eq_zsmul K, smul_smul]

/-- **The morphism `θ` on the critical Segal--Sugawara modes**: `θ (dSₙ) = a⁻¹ [t^{n+1} d/dt]`, the
class of the completed Witt vector field `t^{n+1} d/dt`, up to the scalar `a⁻¹`. -/
theorem completedCotangentToOuterDerivation_d_criticalSugawaraMode (n : ℤ) :
    completedCotangentToOuterDerivation Φ hΦ hΦs a
        ((completedCenterPoissonBracket Φ hΦ hΦs a).d (criticalSugawaraMode hΦ hΦs h n)) =
      a⁻¹ • LieIdeal.mkQ _ (⟨vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
        (HahnSeries.single (n + 1) 1), mem_continuousDerivationLieAlgebra.2
          (continuous_vectorFieldCompletedEnvelopingDerivation ..)⟩ :
            continuousDerivationLieAlgebra K Û) := by
  rw [← map_smul]
  exact completedCotangentToOuterDerivation_d_of_levelDividedDerivation_eq
    ((levelSpecialization_deformedSugawaraMode n).trans (coe_criticalSugawaraMode hΦ hΦs h n).symm)
    (levelDividedDerivation_deformedSugawaraMode hΦ hΦs h n)

/-- **The Poisson bracket with a critical Segal--Sugawara mode** is the action of a Witt vector
field on the center: `{Sₙ, z} = a⁻¹ t^{n+1} d/dt (z)`. -/
theorem coe_completedCenterBracket_criticalSugawaraMode (n : ℤ) (z : Subalgebra.center K Û) :
    (completedCenterBracket Φ hΦ hΦs a (criticalSugawaraMode hΦ hΦs h n) z : Û) =
      a⁻¹ • (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a (HahnSeries.single (n + 1) 1) :
        Module.End K Û) z := by
  have hθ := congrArg (fun D ↦ (ContinuousOuterDerivation.restrictCenter K Û D z : Û))
    (completedCotangentToOuterDerivation_d_criticalSugawaraMode hΦ hΦs h n)
  simpa only [AlgHom.cotangentToOuterDerivation_d, AlgHom.restrictCenter_centerToOuterDerivation,
    map_smul, ContinuousOuterDerivation.restrictCenter_mkQ, smul_apply, SetLike.val_smul,
    derivationLieAlgebra.coe_restrictCenter_apply] using hθ

/-- **The Poisson brackets of the critical Segal--Sugawara modes**:

`{Sₘ, Sₙ} = a⁻¹ ((n - m) S_{m+n} + δ_{m+n, 0} ((m ^ 3 - m) / 6) (dim L / 2))`,

where `(m ^ 3 - m) / 6` is computed in `ℤ` before casting to `K`. Here `2 ≠ 0` in `K` unless `L` is
zero. -/
theorem completedCenterBracket_criticalSugawaraMode (m n : ℤ) :
    completedCenterBracket Φ hΦ hΦs a (criticalSugawaraMode hΦ hΦs h m)
        (criticalSugawaraMode hΦ hΦs h n) =
      a⁻¹ • (((n - m : ℤ) : K) • criticalSugawaraMode hΦ hΦs h (m + n) +
        algebraMap K _ (if m + n = 0 then
          ((m ^ 3 - m) / 6 : ℤ) * ((Module.finrank K L : K) / 2) else 0)) := by
  -- The contraction of the Killing form with its Casimir tensor is the trace of the identity.
  have htr : a * TensorProduct.lift Φ (killingForm K L).casimir = (Module.finrank K L : K) / 2 := by
    rcases subsingleton_or_nontrivial L with _ | _
    · rw [Subsingleton.elim (killingForm K L).casimir 0, map_zero, mul_zero,
        Module.finrank_zero_of_subsingleton, Nat.cast_zero, zero_div]
    have := neZero_two_of_smul_eq_killingForm h
    rw [eq_div_iff two_ne_zero, ← lift_killingForm_casimir_eq_finrank K L]
    have hs : TensorProduct.lift (killingForm K L) = (2 * a) • TensorProduct.lift Φ := by
      rw [← h, TensorProduct.lift_smul]
    rw [hs, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine Subtype.ext ?_
  rw [coe_completedCenterBracket_criticalSugawaraMode, coe_criticalSugawaraMode,
    vectorFieldCompletedEnvelopingDerivation_single_add_one_sugawaraMode]
  simp only [mul_assoc, htr, SetLike.val_smul, AddMemClass.coe_add, coe_criticalSugawaraMode,
    Subalgebra.coe_algebraMap]

end TauCeti.CurrentAlgebra
