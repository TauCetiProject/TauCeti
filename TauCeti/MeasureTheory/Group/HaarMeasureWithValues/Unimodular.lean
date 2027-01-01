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
# Right invariance of Haar measures with values

Let `G` be a locally compact group, and let `g` be an element at which the modular character of the
real Haar measure is trivial. Then right translation by `g` fixes every left Haar measure on `G`,
with values in any module: a compact open set `K` and its translate `K g` have the same volume for
the real Haar measure, so they consist of the same number of left cosets of a small compact open
subgroup. Hence the character by which `G` acts on `A`-valued Haar measures is trivial at `g`, when
it is defined. If `G` is unimodular, this applies to every `g`, and every left Haar measure is right
invariant.

A right invariant Haar measure is invariant under inversion.

## Main results

* `TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_self_of_modularCharacter_eq_one`: right
  translation by `g` fixes every Haar measure, if the modular character is trivial at `g`.
* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq_one_of_modularCharacter_eq_one`:
  in that case the character of right translation is trivial at `g`.
* `TauCeti.HaarMeasureWithValues.pushforward_inv_eq_self`: a right invariant Haar measure is
  invariant under inversion, and `TauCeti.HaarMeasureWithValues.apply_comap_inv`: `μ(K⁻¹) = μ(K)`.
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

/-- Right translation by an element with trivial modular character fixes every left Haar measure.
The values may lie in any module. In particular, Haar measures on a unimodular group are right
invariant. -/
theorem rightTranslation_apply_eq_self_of_modularCharacter_eq_one [LocallyCompactSpace G]
    {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A] {g : G}
    (hg : Measure.modularCharacter g = 1) (μ : HaarMeasureWithValues A G) :
    rightTranslation R A G g μ = μ := by
  borelize G
  ext K
  rw [rightTranslation_apply_apply]
  refine apply_eq_of_measure_eq Measure.haar μ ?_
  rw [CompactOpens.coe_smul, ← Set.preimage_smul_inv]
  simpa [hg] using Measure.measure_preimage_mul_right_eq_modularCharacter_mul_of_regular
    Measure.haar g⁻¹ (K : Set G)

/-- The character by which `G` acts by right translation on the `A`-valued Haar measures is trivial
at the elements with trivial modular character. -/
theorem rightTranslationCharacter_eq_one_of_modularCharacter_eq_one [LocallyCompactSpace G]
    [Semiring A] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)
    {g : G} (hg : Measure.modularCharacter g = 1) : rightTranslationCharacter A hU₀ h g = 1 := by
  ext
  rw [coe_rightTranslationCharacter_apply, ← rightTranslation_apply_apply (R := A),
    rightTranslation_apply_eq_self_of_modularCharacter_eq_one hg, normalized_apply_self,
    Units.val_one]

section Inversion

variable [T2Space G]

/-- A right invariant Haar measure is invariant under inversion: its pushforward along `x ↦ x⁻¹` is
itself. The values may lie in any module. -/
theorem pushforward_inv_eq_self {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {μ : HaarMeasureWithValues A G} (hμ : ∀ g, rightTranslation R A G g μ = μ) :
    μ.toCompactOpensAddContent.pushforward (Homeomorph.inv G).toCocompactMap =
      μ.toCompactOpensAddContent := by
  let i := (Homeomorph.inv G).toCocompactMap
  -- the pushforward is a left Haar measure, because `μ` is right invariant
  let ν : HaarMeasureWithValues A G :=
    { toCompactOpensAddContent := μ.toCompactOpensAddContent.pushforward i
      map_smul' g K := by
        have hK : CompactOpens.comap i (g • K) = op g⁻¹ • CompactOpens.comap i K :=
          SetLike.ext fun x ↦ by
            simp [i, CompactOpens.mem_comap, CompactOpens.mem_smul_iff_inv_smul_mem]
        simpa [hK] using congr($(hμ g⁻¹) (CompactOpens.comap i K)) }
  have hνi : ν.toCompactOpensAddContent = μ.toCompactOpensAddContent.pushforward i := rfl
  -- it agrees with `μ` on compact open subgroups, which are stable under inversion
  have hν : ν = μ := ext_of_forall_exists_le fun U hU ↦ ⟨U, hU, le_rfl, by
    rw [hνi, CompactOpensAddContent.pushforward_apply]
    refine congrArg μ (SetLike.ext fun x ↦ ?_)
    simp [i, CompactOpens.mem_comap]⟩
  rw [← hνi, hν]

/-- For a right invariant Haar measure `μ` and a compact open set `K`, `μ(K⁻¹) = μ(K)`. -/
theorem apply_comap_inv {R : Type*} [Semiring R] [AddCommMonoid A] [Module R A]
    {μ : HaarMeasureWithValues A G} (hμ : ∀ g, rightTranslation R A G g μ = μ)
    (K : CompactOpens G) :
    μ (CompactOpens.comap (Homeomorph.inv G).toCocompactMap K) = μ K := by
  rw [← CompactOpensAddContent.pushforward_apply, pushforward_inv_eq_self hμ]

/-- Integrals against a right invariant Haar measure are invariant under inversion:
`∫ f(x⁻¹) dμ = ∫ f(x) dμ`. -/
theorem integral_congrLeftₗ_inv [CommSemiring A] {M : Type*} [AddCommMonoid M] [Module A M]
    {μ : HaarMeasureWithValues A G} (hμ : ∀ g, rightTranslation A A G g μ = μ)
    (f : compactlySupported A G M) :
    μ.integral (compactlySupported.congrLeftₗ A M (Homeomorph.inv G) f) = μ.integral f := by
  conv_rhs => rw [← pushforward_inv_eq_self hμ, CompactOpensAddContent.integral_pushforward]
  congr 1
  ext x
  simp

end Inversion

end TauCeti.HaarMeasureWithValues
