/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Hilbert
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant

/-!
# Restriction of partially periodic Sobolev functions to a fundamental domain

An element of the mixed Sobolev space `Hᵏ_Λ` is square integrable over every fundamental domain `F`
of the group of periods `Λ`, and is determined by its restriction to `F`. This gives a continuous
linear injection `Hᵏ_Λ → L²(F)` of norm at most one, which preserves the norm for `k = 0`.

## Main definition

* `TauCeti.PartiallyPeriodicSobolev.toLpRestrict`: the restriction of an element of `Hᵏ_Λ` to a
  fundamental domain, as an element of `L²`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.toLpRestrict_injective`
* `TauCeti.PartiallyPeriodicSobolev.norm_toLpRestrict_zero`
* `TauCeti.PartiallyPeriodicSobolev.tendsto_iff_tendsto_eLpNorm_sub`: convergence in `L²_Λ` is
  convergence in the `L²` seminorm over a fundamental domain.
-/

public section

open Filter Function MeasureTheory
open scoped ENNReal Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {F : Set (EuclideanSpace ℝ (Fin n))}

/-- An element of `Hᵏ_Λ` is square integrable over every fundamental domain. -/
theorem memLp_two_restrict (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    MemLp (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) 2 (volume.restrict F) := by
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  simpa only [hg.zero_eq] using memLp_of_isWeakDerivFamily hF x hg (α := 0) (by simp)

private theorem norm_toLp_le (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    ‖(memLp_two_restrict hF x).toLp‖ ≤ ‖x‖ := by
  rw [← eNorm_le_iff_norm_le, ← ENNReal.pow_le_pow_left_iff two_ne_zero,
    eNorm_sq_eq_sobolevNormSq hF, Lp.eNorm_def,
    eLpNorm_congr_ae (memLp_two_restrict hF x).coeFn_toLp,
    eLpNorm_two_sq_eq_lintegral (memLp_two_restrict hF x).aestronglyMeasurable,
    ← sobolevNormSq_zero]
  exact sobolevNormSq_mono F _ (Nat.zero_le k)

/-- The restriction of an element of `Hᵏ_Λ` to a fundamental domain of `Λ`, as an element of `L²`.
It does not increase the norm. -/
noncomputable def toLpRestrict (hF : IsAddFundamentalDomain Λ F volume) :
    sobolevSpace Λ k →L[ℝ] Lp ℝ 2 (volume.restrict F) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (memLp_two_restrict hF x).toLp
      map_add' := fun x y ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (AEEqFun.coeFn_add x.val y.val))
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (AEEqFun.coeFn_smul c x.val)) } 1
    fun x ↦ (norm_toLp_le hF x).trans_eq (one_mul _).symm

/-- `toLpRestrict` does not change the function on the fundamental domain. -/
theorem toLpRestrict_ae_eq (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    toLpRestrict hF x =ᵐ[volume.restrict F] (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) :=
  (memLp_two_restrict hF x).coeFn_toLp

/-- The `L²` norm over a fundamental domain is at most the norm of `Hᵏ_Λ`. -/
theorem norm_toLpRestrict_le (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ k) :
    ‖toLpRestrict hF x‖ ≤ ‖x‖ :=
  norm_toLp_le hF x

/-- An element of `Hᵏ_Λ` is determined by its restriction to a fundamental domain. -/
theorem toLpRestrict_injective (hF : IsAddFundamentalDomain Λ F volume) :
    Injective (toLpRestrict (k := k) hF) := fun x y hxy ↦ by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine sobolevSpace.ext (hF.ae_eq_of_ae_eq_restrict
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic x ha)
    (Λ.forall_vadd_ae_eq_iff.2 fun _ ha ↦ ae_periodic y ha) ?_)
  exact (toLpRestrict_ae_eq hF x).symm.trans (hxy ▸ toLpRestrict_ae_eq hF y)

/-- The norm of `H⁰_Λ` is the `L²` norm over a fundamental domain. -/
@[simp]
theorem norm_toLpRestrict_zero (hF : IsAddFundamentalDomain Λ F volume) (x : sobolevSpace Λ 0) :
    ‖toLpRestrict hF x‖ = ‖x‖ := by
  rw [← eNorm_eq_iff_norm_eq, Lp.eNorm_def, eLpNorm_congr_ae (toLpRestrict_ae_eq hF x),
    eNorm_eq_eLpNorm hF]

/-- Convergence in `L²_Λ` is convergence in the `L²` seminorm over any fundamental domain. -/
theorem tendsto_iff_tendsto_eLpNorm_sub (hF : IsAddFundamentalDomain Λ F volume) {ι : Type*}
    {l : Filter ι} {x : ι → sobolevSpace Λ 0} {x₀ : sobolevSpace Λ 0} :
    Tendsto x l (𝓝 x₀) ↔
      Tendsto (fun s ↦ eLpNorm (⇑(x s : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) -
        ⇑(x₀ : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)) 2 (volume.restrict F)) l (𝓝 0) := by
  rw [tendsto_iff_eNorm_sub_tendsto_zero]
  refine tendsto_congr fun s ↦ ?_
  rw [eNorm_eq_eLpNorm hF, Submodule.coe_sub]
  exact eLpNorm_congr_ae (ae_restrict_of_ae (AEEqFun.coeFn_sub _ _))

end TauCeti.PartiallyPeriodicSobolev
