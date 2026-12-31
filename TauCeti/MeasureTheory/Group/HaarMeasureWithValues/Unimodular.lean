/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Pushforward
import TauCeti.MeasureTheory.Group.Conjugation
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Haar measures with values on a unimodular group

Let `G` be a topological group with a compact open subgroup whose pro-order is invertible in a
semiring `A`. If `G` is unimodular, in the sense that the modular character of its real Haar measure
is trivial, then every `A`-valued left Haar measure on `G` is right invariant. The two notions are
compared through indices of compact open subgroups: both the modular character and the character of
right translation on `A`-valued Haar measures at `g` are the ratio of the indices of
`g⁻¹ U g ∩ U` in `U` and in `g⁻¹ U g`.

A right invariant Haar measure is invariant under inversion, and every Haar measure is invariant
under the involutive automorphisms of `G`.

## Main results

* `TauCeti.HaarMeasureWithValues.rightTranslationCharacter_eq_one_of_modularCharacter_eq_one`:
  on a unimodular group the character of right translation is trivial, and hence
  `TauCeti.HaarMeasureWithValues.rightTranslation_apply_eq_self_of_modularCharacter_eq_one`: every
  Haar measure is right invariant.
* `TauCeti.HaarMeasureWithValues.integral_congrLeftₗ_inv`: `∫ f(x⁻¹) dμ = ∫ f(x) dμ` for a right
  invariant `μ`.
* `TauCeti.HaarMeasureWithValues.pushforward_eq_self_of_involutive`: `e_* μ = μ` for an involutive
  automorphism `e` of `G`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §3.1.
-/

public section

open LocallyConstant MeasureTheory MulOpposite TopologicalSpace
open scoped NNReal Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G))

/-- **Unimodular groups.** If the modular character of `G` is trivial, then so is the character by
which `G` acts by right translation on the `A`-valued Haar measures. -/
theorem rightTranslationCharacter_eq_one_of_modularCharacter_eq_one [LocallyCompactSpace G]
    [Semiring A] (h : HasUnitProOrder A U₀)
    (hG : (Measure.modularCharacter : G →* ℝ≥0) = 1) : rightTranslationCharacter A hU₀ h = 1 := by
  borelize G
  let m : Measure G := Measure.haar
  have : m.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_modularCharacter_eq_one_of_regular m (DFunLike.congr_fun hG)
  ext g
  -- the conjugate `V = g⁻¹ U₀ g` has the same measure as `U₀`, hence the same relative index
  let V : Subgroup G := ConjAct.toConjAct g⁻¹ • (U₀ : Subgroup G)
  have hV : (V : Set G) = ConjAct.toConjAct g⁻¹ • (U₀ : Set G) := Subgroup.coe_pointwise_smul _ _
  have hVo : IsOpen (V : Set G) := hV ▸ U₀.isOpen.smul _
  have hVc : IsCompact (V : Set G) := hV ▸ hU₀.smul _
  have hmV : m V = m (U₀ : Subgroup G) := (congrArg m hV).trans (measure_smul _ _ _)
  have hind := Subgroup.relIndex_mul_measure_eq
    (Subgroup.Commensurable.of_isCompact_of_isOpen hU₀ U₀.isOpen hVc hVo)
    U₀.isOpen.measurableSet hVo.measurableSet m
  have h₀ : m (U₀ : Subgroup G) ≠ 0 := (U₀.isOpen.measure_pos m ⟨1, one_mem _⟩).ne'
  have h₁ : m (U₀ : Subgroup G) ≠ ⊤ := hU₀.measure_lt_top.ne
  rw [hmV, ENNReal.mul_left_inj h₀ h₁, Nat.cast_inj] at hind
  rw [coe_rightTranslationCharacter_apply_eq_relIndex, one_apply, Units.val_one]
  have hu := h.isUnit_relIndex_openSubgroup hU₀ ⟨V, hVo⟩
  exact (congrArg (fun n : ℕ ↦ (n : A) * _) hind).trans (Ring.mul_inverse_cancel _ hu)

include hU₀

/-- **Haar measures on a unimodular group are right invariant.** -/
theorem rightTranslation_apply_eq_self_of_modularCharacter_eq_one [LocallyCompactSpace G]
    [Semiring A] (h : HasUnitProOrder A U₀) (hG : (Measure.modularCharacter : G →* ℝ≥0) = 1)
    (g : G) (μ : HaarMeasureWithValues A G) : rightTranslation A A G g μ = μ := by
  rw [rightTranslation_apply_eq_smul hU₀ h,
    rightTranslationCharacter_eq_one_of_modularCharacter_eq_one hU₀ h hG, one_apply,
    Units.val_one, one_smul]

variable [T2Space G]

/-- A right invariant Haar measure is invariant under inversion. -/
theorem integral_congrLeftₗ_inv [CommSemiring A] {M : Type*} [AddCommMonoid M] [Module A M]
    (h : HasUnitProOrder A U₀) {μ : HaarMeasureWithValues A G}
    (hμ : ∀ g, rightTranslation A A G g μ = μ) (f : compactlySupported A G M) :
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
  have hν : ν = μ := ext_of_apply_toCompactOpens_eq hU₀ h <| by
    refine (CompactOpensAddContent.pushforward_apply _ _ _).trans <|
      congrArg μ (SetLike.ext fun x ↦ ?_)
    simp [i, CompactOpens.mem_comap]
  conv_rhs => rw [← hν]
  rw [show ν.integral f = _ from CompactOpensAddContent.integral_pushforward _ _ _]
  congr 1
  ext x
  simp [i]

/-- Every Haar measure on `G` is invariant under the involutive automorphisms of `G`: such an
automorphism preserves a compact open subgroup. -/
theorem pushforward_eq_self_of_involutive [Semiring A] (h : HasUnitProOrder A U₀) {e : G ≃ₜ* G}
    (he : Function.Involutive e) (μ : HaarMeasureWithValues A G) : μ.pushforward e = μ := by
  let U : OpenSubgroup G := U₀ ⊓ U₀.comap (e : G →* G) e.continuous
  have hU : IsCompact (U : Set G) := hU₀.inter_right (OpenSubgroup.isClosed _)
  refine ext_of_apply_toCompactOpens_eq hU (h.mono_openSubgroup hU₀ inf_le_left) <|
    pushforward_apply_toCompactOpens e μ hU hU fun x ↦ ?_
  simp [U, he x, and_comm]

end TauCeti.HaarMeasureWithValues
