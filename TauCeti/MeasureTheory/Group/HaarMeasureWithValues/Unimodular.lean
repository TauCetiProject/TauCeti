/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Pushforward
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Real
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Haar measures with values on a unimodular group

Let `G` be a locally compact group which is unimodular, in the sense that the modular character of
its real Haar measure is trivial. Then every left Haar measure on `G`, with values in any module, is
right invariant: a compact open set `K` and its translate `K g` have the same volume for the real
Haar measure, so they consist of the same number of left cosets of a small compact open subgroup.
Hence the character by which `G` acts on `A`-valued Haar measures is trivial, when it is defined.

A right invariant Haar measure is invariant under inversion.

## Main results

* `TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_self_of_modularCharacter_eq_one`: every
  Haar measure on a unimodular group is right invariant.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq_one_of_modularCharacter_eq_one`:
  on a unimodular group the character of right translation is trivial.
* `TauCeti.HaarMeasureWithValues.integral_congrLeftₗ_inv`: `∫ f(x⁻¹) dμ = ∫ f(x) dμ` for a right
  invariant `μ`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §3.1.
-/

public section

open LocallyConstant MeasureTheory MulOpposite TopologicalSpace
open scoped NNReal Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Haar measures on a unimodular group are right invariant.** The values may lie in any
module. -/
theorem rightTranslation_apply_eq_self_of_modularCharacter_eq_one [LocallyCompactSpace G]
    {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    (hG : (Measure.modularCharacter : G →* ℝ≥0) = 1) (g : G) (μ : HaarMeasureWithValues A G) :
    rightTranslation R A G g μ = μ := by
  borelize G
  have : (Measure.haar : Measure G).IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular _ (DFunLike.congr_fun hG)
  ext K
  rw [rightTranslation_apply_apply]
  exact apply_eq_of_measure_eq Measure.haar μ (measure_smul _ (op g) (K : Set G))

/-- **Unimodular groups.** If the modular character of `G` is trivial, then so is the character by
which `G` acts by right translation on the `A`-valued Haar measures. -/
theorem rightTranslationCharacter_eq_one_of_modularCharacter_eq_one [LocallyCompactSpace G]
    [Semiring A] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)
    (hG : (Measure.modularCharacter : G →* ℝ≥0) = 1) : rightTranslationCharacter A hU₀ h = 1 := by
  ext g
  rw [coe_rightTranslationCharacter_apply, ← rightTranslation_apply_apply (R := A),
    rightTranslation_apply_eq_self_of_modularCharacter_eq_one hG, normalized_apply_self, one_apply,
    Units.val_one]

/-- A right invariant Haar measure is invariant under inversion. -/
theorem integral_congrLeftₗ_inv [T2Space G] [CommSemiring A] {M : Type*} [AddCommMonoid M]
    [Module A M] {μ : HaarMeasureWithValues A G} (hμ : ∀ g, rightTranslation A A G g μ = μ)
    (f : compactlySupported A G M) :
    μ.integral (compactlySupported.congrLeftₗ A M (Homeomorph.inv G) f) = μ.integral f := by
  let i := (Homeomorph.inv G).toCocompactMap
  -- the measure `K ↦ μ(K⁻¹)`
  let ν : HaarMeasureWithValues A G :=
    { toCompactOpensAddContent := μ.toCompactOpensAddContent.pushforward i
      map_smul' g K := by
        have hK : CompactOpens.comap i (g • K) = op g⁻¹ • CompactOpens.comap i K :=
          SetLike.ext fun x ↦ by
            simp [i, CompactOpens.mem_comap, CompactOpens.mem_smul_iff_inv_smul_mem]
        simpa [hK] using congr($(hμ g⁻¹) (CompactOpens.comap i K)) }
  have hνi : ν.toCompactOpensAddContent = μ.toCompactOpensAddContent.pushforward i := rfl
  have hν : ν = μ := ext_of_forall_exists_le fun U hU ↦ ⟨U, hU, le_rfl, by
    rw [hνi, CompactOpensAddContent.pushforward_apply]
    refine congrArg μ (SetLike.ext fun x ↦ ?_)
    simp [i, CompactOpens.mem_comap]⟩
  conv_rhs => rw [← hν, hνi, CompactOpensAddContent.integral_pushforward]
  congr 1
  ext x
  simp [i]

end TauCeti.HaarMeasureWithValues
