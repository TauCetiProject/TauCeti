/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Distribution.Sobolev
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.BesselPotential.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# The mixed Sobolev space without periods is the Sobolev space of the whole space

For the trivial group of periods `Λ = 0` the whole space is a fundamental domain, and the mixed
Sobolev space `Hᵏ_Λ` is the Sobolev space `Hᵏ` of the Euclidean space. This file compares it with
the two other descriptions of that space:

* the iterated weak-derivative graph space `TauCeti.Wkp volume ⊤ 2 k`: the two spaces consist of the
  same functions, and their norms are equivalent;
* Mathlib's Bessel-potential condition `TemperedDistribution.MemSobolev k 2`, on the tempered
  distribution of the complexified function.

The norms of `H⁰` and `H¹` agree with those of `Wkp`. From order `2` on they differ in general: the
norm of `Hᵏ_Λ` is the `ℓ²` norm over the multi-indices, that of `Wkp` uses operator norms of the
iterated gradients.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.wkpEquiv`: the continuous linear equivalence between `Hᵏ_Λ` for
  `Λ = 0` and `Wkp volume ⊤ 2 k` that preserves the function.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.exists_wkp_value_ae_eq_iff`: a function is the value of an
  element of `Wkp volume ⊤ 2 k` exactly when its mixed Sobolev norm over the whole space is finite.
* `TauCeti.PartiallyPeriodicSobolev.mem_sobolevSpace_bot_iff_memSobolev`: an `L²` function is in
  `Hᵏ_Λ` for `Λ = 0` exactly when it satisfies Mathlib's `MemSobolev k 2`.
* `TauCeti.PartiallyPeriodicSobolev.norm_wkpEquiv_zero`,
  `TauCeti.PartiallyPeriodicSobolev.norm_wkpEquiv_one`: the equivalence is isometric at the orders
  `0` and `1`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal SchwartzMap Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {k : ℕ}

/-! ### Functions of finite norm -/

/-- Membership in `Hᵏ_Λ` for `Λ = 0` is finiteness of the mixed Sobolev norm over the whole
space. -/
theorem mem_sobolevSpace_bot_iff {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace ⊥ k ↔ sobolevNormSq univ k x < ⊤ := by
  rw [mem_sobolevSpace_iff_ae (.univ_of_subsingleton volume), and_iff_right_iff_imp]
  rintro - a ha
  simp only [AddSubgroup.mem_bot.1 ha, add_zero, EventuallyEq.rfl]

/-- An almost everywhere strongly measurable function has finite mixed Sobolev norm over the whole
space exactly when it has a weak derivative family of square integrable functions. -/
theorem sobolevNormSq_univ_lt_top_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u) :
    sobolevNormSq univ k u < ⊤ ↔ ∃ g, IsWeakDerivFamily k u g ∧
      ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g α) 2 := by
  rw [sobolevNormSq_lt_top_iff]
  refine exists_congr fun g ↦ and_congr_right fun hg ↦ ?_
  rw [hg.derivativeFamilyNormSq_lt_top_iff hu, Measure.restrict_univ]

private theorem exists_family_of_wkp (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (w : Wkp volume ⊤ 2 k)
    (hw : (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u) :
    ∃ g, IsWeakDerivFamily k u g ∧ ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g α) 2 := by
  induction k generalizing u with
  | zero =>
    exact ⟨fun _ ↦ u, .intro rfl fun _ _ h ↦ (Nat.not_lt_zero _ h).elim,
      fun _ _ ↦ (Wkp.memLp_value 0 w).ae_eq hw⟩
  | succ k ih =>
    choose d hd using fun i : Fin n ↦
      Wkp.exists_hasWeakLineDerivOn_value k w (EuclideanSpace.single i 1)
    choose h hh hh2 using fun i ↦ ih (d i) .rfl
    obtain ⟨g, hg, hgh⟩ := IsWeakDerivFamily.exists_succ
      (fun i ↦ (hd i).congr_ae (ae_restrict_of_ae hw)) hh
    refine ⟨g, hg, fun α hα ↦ ?_⟩
    rcases eq_or_ne α 0 with rfl | h0
    · rw [hg.zero_eq]
      exact (Wkp.memLp_value _ w).ae_eq hw
    · obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
      exact (hh2 i β (by omega)).ae_eq (hgh i β (by omega)).symm

private theorem exists_wkp_of_family (k : ℕ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g)
    (hg2 : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g α) 2) :
    ∃ w : Wkp volume ⊤ 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u := by
  have hu : MemLp u 2 (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
    rw [Measure.restrict_coe_opens_top, ← hg.zero_eq]
    exact hg2 0 (by simp)
  have hu' : hu.toLp =ᵐ[volume] u := by
    simpa only [Measure.ae_restrict_coe_opens_top] using hu.coeFn_toLp
  induction k generalizing u g with
  | zero => exact ⟨hu.toLp, by rwa [Wkp.value_zero]⟩
  | succ k ih =>
    have hd (i : Fin n) : ∃ d : Wkp volume ⊤ 2 k,
        HasWeakLineDerivOn volume ⊤ hu.toLp (Wkp.value k d)
          (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      have hgi : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g (α + Pi.single i 1)) 2 :=
        fun α hα ↦ hg2 _ (by simpa [Finset.sum_add_distrib] using hα)
      have hi : MemLp (g (Pi.single i 1)) 2
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
        rw [Measure.restrict_coe_opens_top]
        exact hg2 _ (by simp)
      obtain ⟨d, hd⟩ := ih (hg.shift i) hgi hi
        (by simpa only [Measure.ae_restrict_coe_opens_top] using hi.coeFn_toLp)
      refine ⟨d, ?_⟩
      rw [EuclideanSpace.basisFun_apply]
      exact ((hg.hasWeakLineDerivOn_single i).congr_ae
        (ae_restrict_of_ae hu'.symm)).congr_ae_deriv (ae_restrict_of_ae hd.symm)
    obtain ⟨w, hw⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn
      (EuclideanSpace.basisFun (Fin n) ℝ) hu.toLp k hd
    exact ⟨w, by rwa [hw]⟩

/-- **The functions of `Wkp volume ⊤ 2 k`** are the functions of finite mixed Sobolev norm over the
whole space. -/
theorem exists_wkp_value_ae_eq_iff {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u) :
    (∃ w : Wkp volume ⊤ 2 k, (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] u) ↔
      sobolevNormSq univ k u < ⊤ := by
  rw [sobolevNormSq_univ_lt_top_iff hu]
  exact ⟨fun ⟨w, hw⟩ ↦ exists_family_of_wkp k w hw, fun ⟨_, hg, hg2⟩ ↦
    exists_wkp_of_family k hg hg2⟩

/-- A map to `ℝᴺ` has finite mixed Sobolev norm over the whole space exactly when each of its
coordinates is the value of an element of `Wkp volume ⊤ 2 k`. -/
theorem sobolevNormSqVec_univ_lt_top_iff {N : ℕ} {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hu : ∀ j, AEStronglyMeasurable fun x ↦ u x j) :
    sobolevNormSqVec univ k u < ⊤ ↔ ∀ j, ∃ w : Wkp volume ⊤ 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] fun x ↦ u x j := by
  rw [sobolevNormSqVec_lt_top_iff]
  exact forall_congr' fun j ↦ (exists_wkp_value_ae_eq_iff (hu j)).symm

/-- A class of functions is in `Hᵏ_Λ` for `Λ = 0` exactly when it is the value of an element of
`Wkp volume ⊤ 2 k`. -/
theorem mem_sobolevSpace_bot_iff_exists_wkp {x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ} :
    x ∈ sobolevSpace ⊥ k ↔ ∃ w : Wkp volume ⊤ 2 k,
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume] x := by
  rw [mem_sobolevSpace_bot_iff, exists_wkp_value_ae_eq_iff x.aestronglyMeasurable]

/-- **An `L²` function is in `Hᵏ_Λ` for `Λ = 0` exactly when it satisfies Mathlib's Sobolev
condition** `MemSobolev k 2`, for the tempered distribution of its complexification. -/
theorem mem_sobolevSpace_bot_iff_memSobolev
    (u : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (u : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) ∈ sobolevSpace ⊥ k ↔
      TemperedDistribution.MemSobolev k 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp u)) := by
  rw [mem_sobolevSpace_bot_iff_exists_wkp, Lp.memSobolev_natCast_iff_exists_wkp_value_eq
    ENNReal.one_lt_two ENNReal.ofNat_ne_top k u]

/-! ### The equivalence with `Wkp` -/

private theorem isAddFundamentalDomain_bot_top :
    IsAddFundamentalDomain (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n)))
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) volume :=
  .univ_of_subsingleton volume

private theorem exists_wkpEquiv (k : ℕ) :
    ∃ e : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k ≃L[ℝ] Wkp volume ⊤ 2 k,
      (Wkp.valueL k).comp e.toContinuousLinearMap =
        toLpRestrict isAddFundamentalDomain_bot_top := by
  refine ContinuousLinearMap.exists_continuousLinearEquiv_comp_eq_of_range_eq _ _
    (toLpRestrict_injective _) (Wkp.valueL_injective k) ?_
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := mem_sobolevSpace_bot_iff_exists_wkp.1 x.property
    refine ⟨w, Lp.ext ?_⟩
    simp only [ContinuousLinearMap.coe_coe, Wkp.valueL_apply]
    exact EventuallyEq.trans (ae_restrict_of_ae hw) (toLpRestrict_ae_eq _ x).symm
  · rintro ⟨w, rfl⟩
    have hm : AEStronglyMeasurable (Wkp.value k w) volume :=
      (Wkp.memLp_value k w).aestronglyMeasurable
    refine ⟨⟨AEEqFun.mk _ hm, mem_sobolevSpace_bot_iff_exists_wkp.2
      ⟨w, (AEEqFun.coeFn_mk _ hm).symm⟩⟩, Lp.ext ?_⟩
    simp only [ContinuousLinearMap.coe_coe, Wkp.valueL_apply]
    exact EventuallyEq.trans (toLpRestrict_ae_eq _ _) (ae_restrict_of_ae (AEEqFun.coeFn_mk _ hm))

variable (n k) in
/-- **The Sobolev space `Hᵏ_Λ` for `Λ = 0` is `Wkp volume ⊤ 2 k`**: the continuous linear
equivalence that preserves the function. In particular the two norms are equivalent. -/
noncomputable def wkpEquiv :
    sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k ≃L[ℝ]
      Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 k :=
  (exists_wkpEquiv k).choose

private theorem value_wkpEquiv (x : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k) :
    Wkp.value k (wkpEquiv n k x) = toLpRestrict isAddFundamentalDomain_bot_top x :=
  (Wkp.valueL_apply k _).symm.trans (DFunLike.congr_fun (exists_wkpEquiv k).choose_spec x)

/-- `wkpEquiv` does not change the function. -/
theorem value_wkpEquiv_ae_eq (x : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k) :
    (Wkp.value k (wkpEquiv n k x) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume]
      (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) := by
  rw [value_wkpEquiv]
  simpa only [Measure.ae_restrict_coe_opens_top] using
    toLpRestrict_ae_eq isAddFundamentalDomain_bot_top x

/-- The inverse of `wkpEquiv` does not change the function. -/
theorem coe_wkpEquiv_symm_ae_eq (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 k) :
    ((wkpEquiv n k).symm w : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      (Wkp.value k w : EuclideanSpace ℝ (Fin n) → ℝ) := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (value_wkpEquiv_ae_eq ((wkpEquiv n k).symm w)).symm

/-- **At order `0` the two norms agree.** (Not `@[simp]`: the type `Wkp … 0` reduces through the
recursion on the order, and the `simpNF` linter finds that the left-hand side does not simplify with
the lemma. The same holds for `norm_wkpEquiv_one`.) -/
theorem norm_wkpEquiv_zero (x : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) 0) :
    ‖wkpEquiv n 0 x‖ = ‖x‖ := by
  rw [← norm_toLpRestrict_zero isAddFundamentalDomain_bot_top x, ← value_wkpEquiv, Wkp.value_zero]

/-- **At order `1` the two norms agree**: the squared norm of the gradient is the sum of the squared
norms of the partial derivatives. -/
theorem norm_wkpEquiv_one (x : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) 1) :
    ‖wkpEquiv n 1 x‖ = ‖x‖ := by
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  set w := wkpEquiv n 1 x
  have hF := isAddFundamentalDomain_bot_top (n := n)
  have hgrad (i : Fin n) : (fun z ↦ Wkp.iteratedGradient 0 w z i) =ᵐ[volume] g (Pi.single i 1) := by
    have h1 := ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn
      (EuclideanSpace.single i 1)).congr_ae (ae_restrict_of_ae (value_wkpEquiv_ae_eq x))
    have h2 := h1.ae_eq (hg.hasWeakLineDerivOn_single i)
    rw [Measure.ae_restrict_coe_opens_top] at h2
    filter_upwards [h2] with z hz
    rw [← hz]
    simp [EuclideanSpace.inner_single_right]
  have hG : ‖Wkp.iteratedGradient 0 w‖ₑ ^ 2 =
      ∑ i, ∫⁻ z in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        ‖g (Pi.single i 1) z‖ₑ ^ 2 := by
    have hm (i : Fin n) : AEStronglyMeasurable (fun z ↦ Wkp.iteratedGradient 0 w z i)
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (Wkp.iteratedGradient 0 w))
    rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
    -- The fibre of the first iterated gradient is the Euclidean space itself.
    refine (lintegral_congr fun z ↦
      PiLp.eNorm_sq_eq_of_L2 (E := fun _ : Fin n ↦ ℝ) (Wkp.iteratedGradient 0 w z)).trans ?_
    rw [lintegral_finsetSum' _ fun i _ ↦ (hm i).eNorm.pow_const 2]
    exact Finset.sum_congr rfl fun i _ ↦ lintegral_congr_ae
      (EventuallyEq.fun_comp (ae_restrict_of_ae (hgrad i)) (‖·‖ₑ ^ 2))
  have hV : ‖Wkp.value 1 w‖ₑ ^ 2 =
      ∫⁻ z in ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))),
        ‖(x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z‖ₑ ^ 2 := by
    rw [Lp.eNorm_def, eLpNorm_two_sq_eq_lintegral (Lp.aestronglyMeasurable _)]
    exact lintegral_congr_ae
      (EventuallyEq.fun_comp (ae_restrict_of_ae (value_wkpEquiv_ae_eq x)) (‖·‖ₑ ^ 2))
  have hx := eNorm_sq_eq_sobolevNormSq hF x
  rw [hg.sobolevNormSq_one_eq, ← hV, ← hG] at hx
  have hw : ‖w‖ ^ 2 = ‖Wkp.value 1 w‖ ^ 2 + ‖Wkp.iteratedGradient 0 w‖ ^ 2 := by
    rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq, Wkp.value_succ,
      Wkp.value_zero]
  have hx' : ‖x‖ ^ 2 = ‖Wkp.value 1 w‖ ^ 2 + ‖Wkp.iteratedGradient 0 w‖ ^ 2 := by
    have := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow,
      ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_eNorm, toReal_eNorm, toReal_eNorm] at this
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hw.trans hx'.symm)

/-- **The norm of `Hᵏ_Λ` for `Λ = 0` is equivalent to the Bessel-potential norm** of the
complexified function, with constants that depend only on `n` and `k`. -/
theorem exists_norm_le_mul_norm_toBesselPotentialSpace (n k : ℕ) :
    ∃ C : ℝ, ∀ x : sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k,
      ‖x‖ ≤ C * ‖Wkp.toBesselPotentialSpace ENNReal.one_lt_two ENNReal.ofNat_ne_top k
        (wkpEquiv n k x)‖ ∧
      ‖Wkp.toBesselPotentialSpace ENNReal.one_lt_two ENNReal.ofNat_ne_top k (wkpEquiv n k x)‖ ≤
        C * ‖x‖ := by
  obtain ⟨C, hC⟩ := Wkp.exists_norm_le_mul_norm_toBesselPotentialSpace
    (E := EuclideanSpace ℝ (Fin n)) ENNReal.one_lt_two ENNReal.ofNat_ne_top k
  let T := Wkp.toBesselPotentialSpace (E := EuclideanSpace ℝ (Fin n)) ENNReal.one_lt_two
    ENNReal.ofNat_ne_top k
  let S := T.comp (wkpEquiv n k).toContinuousLinearMap
  let R : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 k →L[ℝ] _ :=
    (wkpEquiv n k).symm.toContinuousLinearMap
  refine ⟨max (‖R‖ * C) ‖S‖, fun x ↦ ⟨?_, ?_⟩⟩
  · calc ‖x‖ = ‖R (wkpEquiv n k x)‖ := by simp [R]
      _ ≤ ‖R‖ * ‖wkpEquiv n k x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (C * ‖T (wkpEquiv n k x)‖) := by gcongr; exact hC _
      _ = ‖R‖ * C * ‖T (wkpEquiv n k x)‖ := (mul_assoc ..).symm
      _ ≤ _ := by gcongr; exact le_max_left ..
  · exact (S.le_opNorm x).trans (by gcongr; exact le_max_right ..)

end TauCeti.PartiallyPeriodicSobolev
