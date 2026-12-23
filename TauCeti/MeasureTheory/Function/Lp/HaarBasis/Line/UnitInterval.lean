/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Bochner
public import TauCeti.MeasureTheory.Function.Lp.HaarBasis.Line.Basic
import TauCeti.MeasureTheory.Constructions.UnitInterval.Dyadic.RealLine
import TauCeti.MeasureTheory.Constructions.UnitInterval.Affine
import TauCeti.Data.Nat.Log

/-!
# Identifying line and unit-interval Haar projections

The cancellative line projection on `[i / 2^k, (i + 1) / 2^k)` is the unit-interval
Haar function numbered `2^k + i` times its vector coefficient. The identification is
pointwise below `1` and almost everywhere on the closed unit interval. It applies
to arbitrary real-line functions, since both coefficients use the same Bochner
integrals, including their values on nonintegrable functions.

The real-line projection vanishes outside the unit interval. Its `Lᵖ` seminorm,
and the seminorm of any finite scalar combination of these projections, therefore
agree exactly with the corresponding unit-interval Haar expressions. These
identities transport finite multiplier tests between the two domains.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 287–290.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem dyadic_child_endpoints (k i : ℕ) :
    ((2 * i : ℕ) : ℝ) / 2 ^ (k + 1) = (i : ℝ) / 2 ^ k ∧
      (((2 * i : ℕ) : ℝ) + 1) / 2 ^ (k + 1) =
        (i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ / 2 ∧
      (((2 * i + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1) =
        (i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ := by
  have hleft : ((2 * i : ℕ) : ℝ) / 2 ^ (k + 1) = (i : ℝ) / 2 ^ k := by
    push_cast
    rw [pow_succ]
    field_simp
  have hmid : (((2 * i : ℕ) : ℝ) + 1) / 2 ^ (k + 1) =
      (i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ / 2 := by
    push_cast
    rw [pow_succ]
    field_simp
  have hright : (((2 * i + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1) =
      (i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  exact ⟨hleft, hmid, hright⟩

/-- Restricting a real-line function to the unit interval gives the usual difference
of half-cell integrals for each cancellative Haar coefficient. -/
theorem unitInterval.haarCoeff_restrict_two_pow_add {k i : ℕ} (hi : i < 2 ^ k) (f : ℝ → E) :
    haarCoeff (fun t : I ↦ f t) (2 ^ k + i) =
      (2 : ℝ) ^ k • ((∫ t in Ico ((i : ℝ) / 2 ^ k)
        ((i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ / 2), f t) -
        ∫ t in Ico ((i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹ / 2)
          ((i : ℝ) / 2 ^ k + (2 ^ k : ℝ)⁻¹), f t) := by
  have hn : 0 < 2 ^ k + i := by positivity
  have hL : 2 * (2 ^ k + i) = 2 ^ (k + 1) + 2 * i := by ring
  have hR : 2 * (2 ^ k + i) + 1 = 2 ^ (k + 1) + (2 * i + 1) := by ring
  have hiL : 2 * i < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hiR : 2 * i + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
  have hμL := unitInterval.volume_real_dyadicCell_two_mul_add (e := 0) hn two_pos
  simp only [add_zero] at hμL
  simp only [unitInterval.haarCoeff_of_pos _ hn, setAverage_eq, hμL,
    unitInterval.volume_real_dyadicCell_two_mul_add (e := 1) hn one_lt_two,
    unitInterval.volume_real_dyadicCell hn,
    Nat.log_pow_add (by omega : i < (2 - 1) * 2 ^ k), inv_div]
  rw [hR, hL, unitInterval.setIntegral_dyadicCell_two_pow_add hiL,
    unitInterval.setIntegral_dyadicCell_two_pow_add hiR]
  obtain ⟨hleft, hmid, hright⟩ := dyadic_child_endpoints k i
  push_cast at hleft hmid hright ⊢
  rw [hleft, hmid, hright]
  simp only [div_eq_mul_inv, inv_inv]
  module

/-- Below the right endpoint, the line Haar projection on a standard dyadic cell is
the corresponding unit-interval Haar function times its coefficient. -/
theorem haarPiece_eq_haarFun_smul_haarCoeff {k i : ℕ} (hi : i < 2 ^ k)
    (f : ℝ → E) {t : I} (ht : (t : ℝ) < 1) :
    haarPiece ((i : ℝ) / 2 ^ k) ((2 : ℝ) ^ k)⁻¹ f t =
      unitInterval.haarFun (2 ^ k + i) t •
        unitInterval.haarCoeff (fun s : I ↦ f s) (2 ^ k + i) := by
  have hL : 2 * (2 ^ k + i) = 2 ^ (k + 1) + 2 * i := by ring
  have hR : 2 * (2 ^ k + i) + 1 = 2 ^ (k + 1) + (2 * i + 1) := by ring
  have hmL := unitInterval.mem_dyadicCell_two_pow_add_iff
    (k := k + 1) (i := 2 * i) (by rw [pow_succ]; omega) ht
  have hmR := unitInterval.mem_dyadicCell_two_pow_add_iff
    (k := k + 1) (i := 2 * i + 1) (by rw [pow_succ]; omega) ht
  rw [haarPiece_def, unitInterval.haarCoeff_restrict_two_pow_add hi,
    unitInterval.haarFun_of_ne_zero (by positivity), Pi.sub_apply, hR, hL]
  obtain ⟨hleft, hmid, hright⟩ := dyadic_child_endpoints k i
  have hIL := congrArg₂ Ico hleft.symm hmid.symm
  have hIR := congrArg₂ Ico hmid.symm hright.symm
  push_cast at hIL hIR hmL hmR
  simp only [hIL, hIR]
  have hp : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  simp only [Set.indicator, Pi.one_apply, hmL, hmR, inv_inv, mem_Ico,
    div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm (t : ℝ)]
  split_ifs <;> first | module | (exfalso; grind)

/-- The identification of a standard line projection with its unit-interval Haar
coefficient holds almost everywhere, including the closed interval convention. -/
theorem haarPiece_ae_eq_haarFun_smul_haarCoeff {k i : ℕ} (hi : i < 2 ^ k) (f : ℝ → E) :
    (fun t : I ↦ haarPiece ((i : ℝ) / 2 ^ k) ((2 : ℝ) ^ k)⁻¹ f t) =ᵐ[volume]
      fun t ↦ unitInterval.haarFun (2 ^ k + i) t •
        unitInterval.haarCoeff (fun s : I ↦ f s) (2 ^ k + i) := by
  filter_upwards [unitInterval.ae_coe_lt_one] with t ht
  exact haarPiece_eq_haarFun_smul_haarCoeff hi f ht

/-- Restricting a standard-grid Haar projection to the unit interval gives its
unit-interval Haar component almost everywhere. -/
theorem gridPiece_ae_eq_haarFun_smul_haarCoeff {k i : ℕ} (hi : i < 2 ^ k) (f : ℝ → E) :
    (fun t : I ↦ gridPiece (fun _ ↦ 0) ((k : ℤ), (i : ℤ)) f t) =ᵐ[volume]
      fun t ↦ unitInterval.haarFun (2 ^ k + i) t •
        unitInterval.haarCoeff (fun s : I ↦ f s) (2 ^ k + i) := by
  simpa only [gridPiece_def, dyadicGridPoint_def, zero_add, zpow_neg, zpow_natCast,
    Int.cast_natCast, div_eq_mul_inv] using haarPiece_ae_eq_haarFun_smul_haarCoeff hi f

/-- Finite scalar combinations of the standard line Haar projections inside `[0,1)`
have exactly the seminorm of the corresponding unit-interval Haar polynomial.
The exponent may be zero or infinity, and the scalars may be real or complex. -/
theorem eLpNorm_sum_smul_gridPiece_eq_eLpNorm_sum_haarFun_smul {𝕜 : Type*} [Monoid 𝕜]
    [DistribMulAction 𝕜 E] [SMulCommClass 𝕜 ℝ E]
    (s : Finset (ℕ × ℕ)) (hs : ∀ j ∈ s, j.2 < 2 ^ j.1)
    (a : ℕ × ℕ → 𝕜) (f : ℝ → E) (p : ℝ≥0∞) :
    eLpNorm (fun t : ℝ ↦ ∑ j ∈ s, a j •
      gridPiece (fun _ ↦ 0) ((j.1 : ℤ), (j.2 : ℤ)) f t) p volume =
      eLpNorm (fun t : I ↦ ∑ j ∈ s, unitInterval.haarFun (2 ^ j.1 + j.2) t •
        (a j • unitInterval.haarCoeff (fun u : I ↦ f u) (2 ^ j.1 + j.2))) p volume := by
  have hsupport (j : ℕ × ℕ) (hj : j ∈ s) :
      dyadicGridCell (fun _ ↦ 0) (j.1 : ℤ) (j.2 : ℤ) ⊆ Icc (0 : ℝ) 1 := by
    intro x hx
    simp only [mem_dyadicGridCell, dyadicGridPoint_def, zero_add, zpow_neg,
      zpow_natCast, Int.cast_natCast, Int.cast_add, Int.cast_one] at hx
    have hp : (0 : ℝ) < 2 ^ j.1 := by positivity
    have hi : (j.2 : ℝ) + 1 ≤ 2 ^ j.1 := by exact_mod_cast hs j hj
    exact ⟨(mul_nonneg (Nat.cast_nonneg j.2) (inv_nonneg.mpr hp.le)).trans hx.1,
      hx.2.le.trans (by simpa only [div_eq_mul_inv] using (div_le_one hp).2 hi)⟩
  have hzero : (fun t : ℝ ↦ ∑ j ∈ s, a j •
      gridPiece (fun _ ↦ 0) ((j.1 : ℤ), (j.2 : ℤ)) f t) =ᵐ[volume.restrict (Icc 0 1)ᶜ] 0 := by
    apply ae_restrict_of_forall_mem measurableSet_Icc.compl
    intro t ht
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [gridPiece_of_notMem (fun hx ↦ ht (hsupport j hj hx)), smul_zero]
  have he := eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero measurableSet_Icc hzero p
  rw [← _root_.unitInterval.volume_def] at he
  refine he.trans (eLpNorm_congr_ae ?_)
  have hterm (j : ℕ × ℕ) (hj : j ∈ s) :
      (fun t : I ↦ a j • gridPiece (fun _ ↦ 0) ((j.1 : ℤ), (j.2 : ℤ)) f t) =ᵐ[volume]
        fun t ↦ unitInterval.haarFun (2 ^ j.1 + j.2) t •
          (a j • unitInterval.haarCoeff (fun u : I ↦ f u) (2 ^ j.1 + j.2)) := by
    filter_upwards [gridPiece_ae_eq_haarFun_smul_haarCoeff (hs j hj) f] with t ht
    rw [ht, smul_comm]
  simpa only [Finset.sum_fn] using eventuallyEq_sum hterm

end TauCeti
