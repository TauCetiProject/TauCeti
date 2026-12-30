/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.Normed.Module.TypeCotype.BlockMinimum
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Steinhaus.PhaseLaw
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Log
import TauCeti.Analysis.Normed.Module.TypeCotype.Bochner
import TauCeti.Analysis.Normed.Module.TypeCotype.Exponent.Two
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.Analysis.Normed.Module.TypeCotype.PhaseGrid
import TauCeti.Analysis.Normed.Module.TypeCotype.SignGrid
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Probability.RandomSums.Norm.Sign
import TauCeti.Probability.RandomSums.UnitRandomization

/-!
# The König–Tzafriri theorem

A real or complex normed space with nontrivial type has finite cotype, with an explicit cotype
exponent and constant controlled by its type bound. Specifically, if `1 < a` and the optimal
unit-law type constant at exponent and moment `a` satisfies `τ(a) ≤ A`, then:

* over `ℝ`, the space has cotype `2 + (2 A) ^ (a / (a - 1))` with constant at most `2`
  (`TauCeti.TypeCotype.cot_real_le_two_of_tau_le`);
* over `ℂ`, the space has cotype `2 + (6 A) ^ (a / (a - 1))` with constant at most `3`
  (`TauCeti.TypeCotype.cot_complex_le_three_of_tau_le`).

Neither completeness nor `a ≤ 2` is assumed: on a nonzero space a finite type bound forces
`a ≤ 2` and `1 ≤ A`, while the zero space has cotype constant zero.

The proof combines two estimates for the block minimum constant `γ` of
`TauCeti.TypeCotype.BlockMinimum`:

1. Disjoint placements of `M` blocks embed `ℓ∞_M` into the Bochner space `Lᵖ` over the product
   law, which preserves the type-`p` constant. Thus any lower bound `α` on the type constant of
   `Fin M → 𝕜` at length `m` yields `γ(M) ≤ τ(p) / α`
   (`TauCeti.TypeCotype.blockMinimum_le_tau_div_of_le_typeAt_pi`). Applying the sign grid over
   `ℝ` and the phase grid over `ℂ` to `M = J ^ (m - 1)` produces `m` with `γ(M) ≤ 1 / J`.
2. Submultiplicativity (`TauCeti.TypeCotype.blockMinimum_pow_le`) gives `γ(M ^ k) ≤ J ^ (-k)`,
   and summing the resulting bounds on the decreasingly ordered norms of a tuple over the
   intervals `[M ^ k, M ^ (k + 1))` bounds the cotype constant at `b ≥ m + 1` by `J`
   (`TauCeti.TypeCotype.cot_le_of_blockMinimum_pow_le`).

## References

* H. König and L. Tzafriri, *Some theorems on almost-symmetric spaces*,
  in *Functional Analysis and Approximation*, Internat. Ser. Numer. Math. 60 (1981).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 7.1.14 and Proposition 7.1.15, pp. 64–66.
-/

public noncomputable section

open Finset MeasureTheory MeasureTheory.Measure TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

section General

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p : ℝ≥0∞}

/-- Submultiplicativity iterated along powers: for a sign-symmetric probability law over `ℝ` or
`ℂ` and `1 ≤ p`, `γ(M ^ k) ≤ γ(M) ^ k` for every `M ≠ 0`. -/
theorem blockMinimum_pow_le [ν.IsNegInvariant] (hp : 1 ≤ p) {M : ℕ} (hM : M ≠ 0) (k : ℕ) :
    blockMinimum E ν p (M ^ k) ≤ blockMinimum E ν p M ^ k := by
  induction k with
  | zero =>
    simpa only [pow_zero] using blockMinimum_le_one (E := E) (ν := ν) hp one_ne_zero
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (blockMinimum_mul_le hp (pow_ne_zero k hM) hM).trans (by gcongr)

private theorem memLp_blockSum (hν : IsUnitLaw ν) {M L : ℕ} (x : Fin M → Fin L → E)
    (b : Fin M → 𝕜) :
    MemLp (fun z : Fin M × Fin L → 𝕜 ↦ ∑ kl, z kl • (b kl.1 • x kl.1 kl.2)) p
      (Measure.pi fun _ : Fin M × Fin L ↦ ν) := by
  have hcont : Continuous (fun z : Fin M × Fin L → 𝕜 ↦ ∑ kl, z kl • (b kl.1 • x kl.1 kl.2)) :=
    by fun_prop
  refine MemLp.of_bound hcont.aestronglyMeasurable
    (∑ kl : Fin M × Fin L, ‖b kl.1 • x kl.1 kl.2‖) ?_
  have hcoord : ∀ᵐ z : Fin M × Fin L → 𝕜 ∂(Measure.pi fun _ : Fin M × Fin L ↦ ν),
      ∀ kl, ‖z kl‖ = 1 :=
    ae_all_iff.mpr fun kl ↦
      (measurePreserving_eval (fun _ : Fin M × Fin L ↦ ν) kl).quasiMeasurePreserving.ae
        hν.ae_norm_eq_one
  filter_upwards [hcoord] with z hz
  calc
    ‖∑ kl : Fin M × Fin L, z kl • (b kl.1 • x kl.1 kl.2)‖
      ≤ ∑ kl : Fin M × Fin L, ‖z kl • (b kl.1 • x kl.1 kl.2)‖ := norm_sum_le _ _
    _ = ∑ kl : Fin M × Fin L, ‖b kl.1 • x kl.1 kl.2‖ :=
      Finset.sum_congr rfl fun kl _ ↦ by rw [norm_smul, hz kl, one_mul]

private def blockEmbedding (hν : IsUnitLaw ν) {M L : ℕ} (x : Fin M → Fin L → E) :
    (Fin M → 𝕜) →ₗ[𝕜] Lp E p (Measure.pi fun _ : Fin M × Fin L ↦ ν) where
  toFun b := (memLp_blockSum hν x b).toLp _
  map_add' b₁ b₂ := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Pi.add_apply, add_smul, smul_add, Finset.sum_add_distrib]
  map_smul' c b := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun kl _ ↦ smul_comm _ _ _

private theorem enorm_blockEmbedding_eq (hν : IsUnitLaw ν) {M L : ℕ}
    (x : Fin M → Fin L → E) (b : Fin M → 𝕜) :
    ‖blockEmbedding (p := p) hν x b‖ₑ =
      lawNorm ν p (fun kl : Fin M × Fin L ↦ b kl.1 • x kl.1 kl.2) := by
  rw [blockEmbedding, LinearMap.coe_mk, AddHom.coe_mk, Lp.eNorm_toLp, lawNorm_def]

private theorem norm_blockEmbedding_le (hν : IsUnitLaw ν) [Fact (1 ≤ p)] {M L : ℕ}
    (x : Fin M → Fin L → E) (b : Fin M → 𝕜) :
    ‖blockEmbedding (p := p) hν x b‖ ≤
      (lawNorm ν p (Function.uncurry x)).toNNReal * ‖b‖ := by
  have hH_top : lawNorm ν p (Function.uncurry x) ≠ ∞ := (hν.memLp_id p).lawNorm_ne_top _
  have hle : ‖blockEmbedding (p := p) hν x b‖ₑ ≤
      (‖b‖₊ : ℝ≥0∞) * lawNorm ν p (Function.uncurry x) := by
    rw [enorm_blockEmbedding_eq]
    have hsmul : ((fun kl : Fin M × Fin L ↦ b kl.1) • Function.uncurry x) =
        fun kl : Fin M × Fin L ↦ b kl.1 • x kl.1 kl.2 := rfl
    rw [← hsmul]
    exact lawNorm_smul_le_of_forall_norm_le hν.symmetricLaw (Fact.out : 1 ≤ p)
      (fun kl ↦ norm_le_pi_norm b kl.1) (Function.uncurry x)
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hH_top) hle
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ENNReal.coe_toReal, coe_nnNorm, mul_comm] at h'
  exact h'

private theorem norm_le_mul_norm_blockEmbedding (hν : IsUnitLaw ν) [Fact (1 ≤ p)] {M L : ℕ}
    (x : Fin M → Fin L → E) (hc0 : ⨅ k, lawNorm ν p (x k) ≠ 0)
    (hc_top : ⨅ k, lawNorm ν p (x k) ≠ ∞) (b : Fin M → 𝕜) :
    ‖b‖ ≤ ((⨅ k, lawNorm ν p (x k))⁻¹).toNNReal * ‖blockEmbedding (p := p) hν x b‖ := by
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  set c := ⨅ k, lawNorm ν p (x k)
  have hsup : ‖b‖ₑ = ⨆ k : Fin M, ‖b k‖ₑ := by
    simp_rw [eNorm_eq_nnNorm, Pi.nnNorm_def, Finset.sup_univ_eq_ciSup]
    exact ENNReal.coe_iSup (Set.finite_range _).bddAbove
  have hle : ‖b‖ₑ * c ≤ ‖blockEmbedding (p := p) hν x b‖ₑ := by
    rw [enorm_blockEmbedding_eq, hsup, ENNReal.iSup_mul]
    refine iSup_le fun k ↦ ?_
    calc
      ‖b k‖ₑ * c ≤ ‖b k‖ₑ * lawNorm ν p (x k) := by gcongr; exact iInf_le _ k
      _ = lawNorm ν p (b k • x k) := (lawNorm_smul _ _).symm
      _ ≤ lawNorm ν p (fun kl : Fin M × Fin L ↦ b kl.1 • x kl.1 kl.2) :=
        lawNorm_le_lawNorm_uncurry (Fact.out : 1 ≤ p) (fun j l ↦ b j • x j l) k
  have hle' : ‖b‖ₑ ≤ c⁻¹ * ‖blockEmbedding (p := p) hν x b‖ₑ := by
    calc
      ‖b‖ₑ = c⁻¹ * (‖b‖ₑ * c) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hc0 hc_top, mul_one]
      _ ≤ c⁻¹ * ‖blockEmbedding (p := p) hν x b‖ₑ := by gcongr
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc0) eNorm_ne_top) hle'
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
    ← ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc0)] at h'
  simpa only [ENNReal.coe_toReal] using h'

/-- A lower bound on the unit-law type-`p` constant of `Fin M → 𝕜` yields an upper bound on the
block minimum constant `γ(M)` in terms of the type-`p` constant of `E`. -/
theorem blockMinimum_le_tau_div_of_le_typeAt_pi (hν : IsUnitLaw ν)
    [Fact (1 ≤ p)] (hp : p ≠ ∞) {M m : ℕ} {α : ℝ≥0∞}
    (hα : α ≤ typeAt (Fin M → 𝕜) ν p p m) (hα₀ : α ≠ 0) (hα₁ : α ≠ ∞) :
    blockMinimum E ν p M ≤ tau E ν p p / α := by
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  refine blockMinimum_le_of_forall fun L x ↦ ?_
  set c := ⨅ k, lawNorm ν p (x k)
  set H := lawNorm ν p (Function.uncurry x)
  rcases eq_or_ne c 0 with hc0 | hc0
  · rw [hc0]; exact zero_le
  have hM : M ≠ 0 := by
    rintro rfl
    have hzero : typeAt (Fin 0 → 𝕜) ν p p m = 0 := by simp
    exact hα₀ (le_antisymm (hzero ▸ hα) zero_le)
  have hH_top : H ≠ ∞ := (hν.memLp_id p).lawNorm_ne_top _
  have hc_top : c ≠ ∞ := ne_top_of_le_ne_top hH_top
    ((iInf_le _ ⟨0, Nat.pos_of_ne_zero hM⟩).trans (lawNorm_le_lawNorm_uncurry Fact.out x _))
  let f := blockEmbedding (p := p) hν x
  have htrans := f.typeAt_le (ν := ν) (p := p) (s := p) (n := m)
    (norm_le_mul_norm_blockEmbedding hν x hc0 hc_top) (norm_blockEmbedding_le hν x)
  have hLp : typeAt (Lp E p (Measure.pi fun _ : Fin M × Fin L ↦ ν)) ν p p m ≤ tau E ν p p :=
    (typeAt_le_tau m).trans <| by
      simpa only [min_self] using tau_Lp_le (E := E)
        (μ := Measure.pi fun _ : Fin M × Fin L ↦ ν) (ν := ν) (p := p) hp le_rfl
  have hmain : α ≤ c⁻¹ * tau E ν p p * H := by
    calc
      α ≤ typeAt (Fin M → 𝕜) ν p p m := hα
      _ ≤ (c⁻¹).toNNReal * typeAt (Lp E p (Measure.pi fun _ : Fin M × Fin L ↦ ν)) ν p p m *
          H.toNNReal := htrans
      _ = c⁻¹ * typeAt (Lp E p (Measure.pi fun _ : Fin M × Fin L ↦ ν)) ν p p m * H := by
        rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc0), ENNReal.coe_toNNReal hH_top]
      _ ≤ c⁻¹ * tau E ν p p * H := by gcongr
  have hc_mul : c * α ≤ tau E ν p p * H := by
    calc
      c * α ≤ c * (c⁻¹ * tau E ν p p * H) := mul_le_mul_right hmain c
      _ = (c * c⁻¹) * (tau E ν p p * H) := by ring
      _ = tau E ν p p * H := by rw [ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  calc
    c ≤ tau E ν p p * H / α := (ENNReal.le_div_iff_mul_le (Or.inl hα₀) (Or.inl hα₁)).mpr hc_mul
    _ = tau E ν p p / α * H := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- At most `M ^ (k + 1)` indices `i : Fin N` satisfy `Nat.log M (i.val + 1) = k`. -/
private theorem card_filter_log_succ_eq_le {M N : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    ((univ : Finset (Fin N)).filter fun i ↦ Nat.log M (i.val + 1) = k).card ≤ M ^ (k + 1) := by
  calc
    ((univ : Finset (Fin N)).filter fun i ↦ Nat.log M (i.val + 1) = k).card
      ≤ (Ico (M ^ k) (M ^ (k + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin N ↦ i.val + 1) (fun i hi ↦ ?_)
          (fun _ _ _ _ hij ↦ Fin.ext (Nat.succ.inj hij))
        rw [coe_Ico, Set.mem_Ico]
        exact (Nat.log_eq_iff (.inr ⟨by omega, Nat.succ_ne_zero _⟩)).mp (mem_filter.mp hi).2
    _ = M ^ (k + 1) - M ^ k := Nat.card_Ico _ _
    _ ≤ M ^ (k + 1) := Nat.sub_le _ _

/-- The geometric ratio `J ^ (m - 1) / J ^ b` is at most `1 / 4` when `J ≥ 2`, `m ≥ 2`, and
`m + 1 ≤ b`. -/
private theorem pow_div_rpow_le_inv_four {J m : ℕ} {b : ℝ}
    (hJ : 2 ≤ J) (hm : 2 ≤ m) (hmb : (m + 1 : ℝ) ≤ b) :
    ((J ^ (m - 1) : ℕ) : ℝ) / (J : ℝ) ^ b ≤ (4 : ℝ)⁻¹ := by
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hexp : ((m - 1 : ℕ) : ℝ) - b ≤ -2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  calc
    ((J ^ (m - 1) : ℕ) : ℝ) / (J : ℝ) ^ b
      = (J : ℝ) ^ (((m - 1 : ℕ) : ℝ) - b) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (J : ℝ) (m - 1), Real.rpow_sub hJ_pos]
    _ ≤ (J : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    _ = ((J : ℝ) ^ (2 : ℕ))⁻¹ := by rw [Real.rpow_neg hJ_pos.le]; norm_cast
    _ ≤ ((2 : ℝ) ^ (2 : ℕ))⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hJ2 2)
    _ = (4 : ℝ)⁻¹ := by norm_num

/-- A partial geometric sum with ratio `r ∈ [0, 1/4]` is at most `J ^ 2` for `J ≥ 2`. -/
private theorem sum_range_pow_le_sq {r : ℝ} {J K : ℕ} (hJ : 2 ≤ J) (hr0 : 0 ≤ r)
    (hr : r ≤ (4 : ℝ)⁻¹) : ∑ k ∈ range K, r ^ k ≤ (J : ℝ) ^ (2 : ℕ) := by
  have hJ2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ
  have hr_lt : r < 1 := lt_of_le_of_lt hr (by norm_num)
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  have hrm : r - 1 ≠ 0 := by linarith
  calc
    ∑ k ∈ range K, r ^ k = (r ^ K - 1) / (r - 1) := geom_sum_eq hr_lt.ne K
    _ = (1 - r ^ K) / (1 - r) := by field_simp [hrm, h1mr.ne']; ring
    _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 K]) h1mr.le
    _ = (1 - r)⁻¹ := one_div _
    _ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ ≤ (J : ℝ) ^ (2 : ℕ) := by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 2]

/-- Bound on the geometric sum of `blockMinimum` powers over `[M ^ k, M ^ (k + 1))` in `ℝ`. -/
private theorem sum_inv_pow_log_rpow_le_real {J m N : ℕ} {b : ℝ}
    (hJ : 2 ≤ J) (hm : 2 ≤ m) (hmb : (m + 1 : ℝ) ≤ b) :
    ∑ i : Fin N, (((J : ℝ)⁻¹ ^ Nat.log (J ^ (m - 1)) (i.val + 1)) ^ b) ≤ (J : ℝ) ^ b := by
  set M := J ^ (m - 1)
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hM_ge2 : 2 ≤ M := by
    have := (Nat.pow_le_pow_left hJ 1).trans (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ m - 1))
    simpa [M] using this
  set K := Nat.log M N + 1
  set r : ℝ := (M : ℝ) / (J : ℝ) ^ b
  have hgroup : ∑ i : Fin N, (((J : ℝ)⁻¹ ^ Nat.log M (i.val + 1)) ^ b) =
      ∑ k ∈ range K, ∑ _i ∈ (univ : Finset (Fin N)).filter (fun i ↦ Nat.log M (i.val + 1) = k),
        (((J : ℝ)⁻¹ ^ k) ^ b) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range K)
      (g := fun i : Fin N ↦ Nat.log M (i.val + 1))
      (f := fun i : Fin N ↦ (((J : ℝ)⁻¹ ^ Nat.log M (i.val + 1)) ^ b)) (fun i _ ↦ by
        rw [mem_range]
        exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.succ_le_of_lt i.isLt)))]
    exact Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ hi ↦ by rw [(mem_filter.mp hi).2]
  have hterm (k : ℕ) : ((M ^ (k + 1) : ℕ) : ℝ) * (((J : ℝ)⁻¹ ^ k) ^ b) = (M : ℝ) * r ^ k := by
    rw [Nat.cast_pow, pow_succ', mul_assoc, div_pow, div_eq_mul_inv]
    congr 2
    rw [inv_pow, Real.inv_rpow (pow_nonneg hJ_pos.le k),
      ← Real.rpow_natCast (J : ℝ) k, ← Real.rpow_mul hJ_pos.le,
      mul_comm (k : ℝ) b, Real.rpow_mul hJ_pos.le, Real.rpow_natCast]
  rw [hgroup]
  calc
    ∑ k ∈ range K, ∑ _i ∈ (univ : Finset (Fin N)).filter (fun i ↦ Nat.log M (i.val + 1) = k),
        (((J : ℝ)⁻¹ ^ k) ^ b)
      ≤ ∑ k ∈ range K, ((M ^ (k + 1) : ℕ) : ℝ) * (((J : ℝ)⁻¹ ^ k) ^ b) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_log_succ_eq_le hM_ge2 k) (by positivity)
    _ = (M : ℝ) * ∑ k ∈ range K, r ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hterm k
    _ ≤ (M : ℝ) * (J : ℝ) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left
          (sum_range_pow_le_sq hJ (by positivity) (pow_div_rpow_le_inv_four hJ hm hmb))
          (Nat.cast_nonneg M)
    _ = (J : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
        have hm1 : m - 1 + 2 = m + 1 := by omega
        rw [Real.rpow_natCast, show M = J ^ (m - 1) from rfl, Nat.cast_pow, ← pow_add, hm1]
    _ ≤ (J : ℝ) ^ b :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ J))
          (by simpa [Nat.cast_add] using hmb)

/-- Bound on the geometric sum of `blockMinimum` powers in `ℝ≥0∞`. -/
private theorem sum_inv_pow_log_rpow_le {J m N : ℕ} {b : ℝ}
    (hJ : 2 ≤ J) (hm : 2 ≤ m) (hmb : (m + 1 : ℝ) ≤ b) :
    ∑ i : Fin N, (((J : ℝ≥0∞)⁻¹ ^ Nat.log (J ^ (m - 1)) (i.val + 1)) ^ b) ≤
      (J : ℝ≥0∞) ^ b := by
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
  have hb_pos : 0 < b := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  have hlhs : ∑ i : Fin N, (((J : ℝ≥0∞)⁻¹ ^ Nat.log (J ^ (m - 1)) (i.val + 1)) ^ b) =
      ENNReal.ofReal (∑ i : Fin N, (((J : ℝ)⁻¹ ^ Nat.log (J ^ (m - 1)) (i.val + 1)) ^ b)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hb_pos.le,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos hJ_pos, ENNReal.ofReal_natCast]
  rw [hlhs]
  exact (ENNReal.ofReal_le_ofReal (sum_inv_pow_log_rpow_le_real hJ hm hmb)).trans_eq <| by
    rw [← ENNReal.ofReal_rpow_of_nonneg hJ_pos.le hb_pos.le, ENNReal.ofReal_natCast]

/-- Coordinate bound for a decreasingly ordered tuple from a decay bound on `blockMinimum`. -/
private theorem enorm_le_inv_pow_log_mul_lawNorm (hν : IsUnitLaw ν) {q : ℝ≥0∞}
    {M N : ℕ} (hM_ne : M ≠ 0) (hp1 : 1 ≤ p) (hpq : p ≤ q) {J : ℕ}
    (hγ : blockMinimum E ν p M ≤ (J : ℝ≥0∞)⁻¹) {y : Fin N → E}
    (hy_anti : Antitone fun i : Fin N ↦ ‖y i‖) (i : Fin N) :
    ‖y i‖ₑ ≤ (J : ℝ≥0∞)⁻¹ ^ Nat.log M (i.val + 1) * lawNorm ν q y := by
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  let e : Fin (i.val + 1) ↪ Fin N := Fin.castLEEmb (Nat.succ_le_of_lt i.isLt)
  have hinf : ‖y i‖ₑ ≤ ⨅ k : Fin (i.val + 1), ‖y (e k)‖ₑ := le_iInf fun k ↦ by
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hy_anti (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.isLt)))
  have hblock := iInf_enorm_mul_le_blockMinimum_mul (ν := ν) hp1 (Nat.succ_ne_zero i.val) y e
    ((hν.memLp_id p).lawNorm_ne_top (y ∘ e))
  rw [hν.eLpNorm_id (zero_lt_one.trans_le hp1).ne', mul_one] at hblock
  have hpow : blockMinimum E ν p (i.val + 1) ≤ (J : ℝ≥0∞)⁻¹ ^ Nat.log M (i.val + 1) :=
    (blockMinimum_antitone hp1 (Nat.pow_log_le_self M (Nat.succ_ne_zero i.val))).trans
      ((blockMinimum_pow_le hp1 hM_ne _).trans (pow_le_pow_left hγ _))
  exact hinf.trans (hblock.trans (mul_le_mul' hpow (lawNorm_mono_exponent hpq y)))

/-- If the block minimum constant satisfies `γ(J ^ (m - 1)) ≤ J⁻¹` at moment `p ∈ [1, b]`
with `J ≥ 2`, `m ≥ 2`, and `m + 1 ≤ b`, then the cotype constant at exponent and moment `b`
is at most `J`. -/
theorem cot_le_of_blockMinimum_pow_le (hν : IsUnitLaw ν)
    {J m : ℕ} {b : ℝ} (hJ : 2 ≤ J) (hm : 2 ≤ m) (hmb : (m + 1 : ℝ) ≤ b)
    (hp1 : 1 ≤ p) (hpb : p ≤ ENNReal.ofReal b)
    (hγ : blockMinimum E ν p (J ^ (m - 1)) ≤ (J : ℝ≥0∞)⁻¹) :
    cot E ν (ENNReal.ofReal b) (ENNReal.ofReal b) ≤ J := by
  have : ν.IsNegInvariant := hν.symmetricLaw.isNegInvariant
  set M := J ^ (m - 1)
  have hb_pos : 0 < b := by linarith [show (2 : ℝ) ≤ m by exact_mod_cast hm]
  set q : ℝ≥0∞ := ENNReal.ofReal b
  have hM_ne : M ≠ 0 := pow_ne_zero _ (by omega)
  rw [cot_def]
  refine iSup_le fun N ↦ (hν.memLp_id q).cotypeAt_le_iff (ENNReal.natCast_ne_top J) |>.mpr fun x ↦ ?_
  set σ := Tuple.sortDesc fun i : Fin N ↦ ‖x i‖
  set y : Fin N → E := x ∘ σ
  have hsum : ∑ i : Fin N, ‖y i‖ₑ ^ b ≤ ((J : ℝ≥0∞) * lawNorm ν q y) ^ b :=
    calc
      ∑ i : Fin N, ‖y i‖ₑ ^ b
        ≤ ∑ i : Fin N, ((J : ℝ≥0∞)⁻¹ ^ Nat.log M (i.val + 1) * lawNorm ν q y) ^ b :=
          Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow
            (enorm_le_inv_pow_log_mul_lawNorm hν hM_ne hp1 hpb hγ
              (Tuple.antitone_sortDesc fun i ↦ ‖x i‖) i) hb_pos.le
      _ = (∑ i : Fin N, ((J : ℝ≥0∞)⁻¹ ^ Nat.log M (i.val + 1)) ^ b) * lawNorm ν q y ^ b := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hb_pos.le, ← Finset.sum_mul]
      _ ≤ (J : ℝ≥0∞) ^ b * lawNorm ν q y ^ b := by
          gcongr; exact sum_inv_pow_log_rpow_le hJ hm hmb
      _ = ((J : ℝ≥0∞) * lawNorm ν q y) ^ b := (ENNReal.mul_rpow_of_nonneg _ _ hb_pos.le).symm
  have hnorm_y : ENNReal.ofReal ‖WithLp.toLp q y‖ = (∑ i : Fin N, ‖y i‖ₑ ^ b) ^ (1 / b) := by
    rw [PiLp.norm_eq_sum (by simp [q, ENNReal.toReal_ofReal hb_pos.le, hb_pos]),
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)]
    simp only [q, ENNReal.toReal_ofReal hb_pos.le]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hb_pos.le, ofReal_norm]
  rw [← PiLp.norm_toLp_comp_equiv σ x, ← lawNorm_comp_equiv σ x, hnorm_y]
  exact (ENNReal.rpow_le_rpow hsum (by positivity)).trans_eq
    (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hb_pos.ne', ENNReal.rpow_one])

/-- A finite unit-law type bound at exponent `a > 1` on a nonzero space forces `a ≤ 2` and
`1 ≤ A`. -/
private theorem le_two_and_one_le_of_tau_le [Nontrivial E] (hν : IsUnitLaw ν) {a A : ℝ}
    (ha : 1 < a) (h : tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) ≤ ENNReal.ofReal A) :
    a ≤ 2 ∧ 1 ≤ A := by
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have ha_ne : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha_pos).ne'
  refine ⟨?_, ?_⟩
  · by_contra hgt
    have hgt' : (2 : ℝ≥0∞) < ENNReal.ofReal a := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff ha_pos).mpr (lt_of_not_ge hgt)
    have htop := tau_eq_top_of_two_lt (E := E) (hν.memLp_id 2) hν.integral_id
      (by simp [hν.eLpNorm_id two_ne_zero]) hgt' hgt'.le
    rw [htop] at h
    exact top_le_iff.not.mpr ENNReal.ofReal_ne_top h
  · have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal A := by
      calc
        (1 : ℝ≥0∞) = eLpNorm id (ENNReal.ofReal a) ν := (hν.eLpNorm_id ha_ne).symm
        _ ≤ tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) := eLpNorm_le_tau ha_ne
        _ ≤ ENNReal.ofReal A := h
    have hA0 : 0 ≤ A := by
      by_contra hneg
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)] at h1
      exact one_ne_zero (nonpos_iff_eq_zero.mp h1)
    simpa [ENNReal.toReal_ofReal hA0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- Derive `γ(J ^ (m - 1)) ≤ J⁻¹` from a type bound and a grid lower bound when
`(L * A) ^ (a / (a - 1)) ≤ m`. -/
private theorem blockMinimum_pow_le_inv_of_grid (hν : IsUnitLaw ν)
    {J m : ℕ} {L a A : ℝ} (hJ : 1 ≤ J) (hL : 0 < L) (ha : 1 < a) (hA : 0 < A)
    (hm : (L * A) ^ (a / (a - 1)) ≤ m)
    (hgrid : ENNReal.ofReal ((J : ℝ) / L * (m : ℝ) ^ (1 - 1 / a)) ≤
      typeAt (Fin (J ^ (m - 1)) → 𝕜) ν (ENNReal.ofReal a) (ENNReal.ofReal a) m)
    (h : tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) ≤ ENNReal.ofReal A) :
    blockMinimum E ν (ENNReal.ofReal a) (J ^ (m - 1)) ≤ (J : ℝ≥0∞)⁻¹ := by
  have : Fact (1 ≤ ENNReal.ofReal a) := ⟨ENNReal.one_le_ofReal.mpr ha.le⟩
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have hq_pos : 0 < a / (a - 1) := div_pos ha_pos (sub_pos.mpr ha)
  have hq_inv : 1 - 1 / a = (a / (a - 1))⁻¹ := by rw [inv_div]; field_simp
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ
  have hLA_pos : 0 < L * A := mul_pos hL hA
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (Real.rpow_pos_of_pos hLA_pos _) hm
  set α : ℝ := (J : ℝ) / L * (m : ℝ) ^ (1 - 1 / a)
  have hα_pos : 0 < α := by positivity
  have hA_div : A / α ≤ (J : ℝ)⁻¹ := by
    have hm_pow : L * A ≤ (m : ℝ) ^ (a / (a - 1))⁻¹ := by
      calc
        L * A = ((L * A) ^ (a / (a - 1))) ^ (a / (a - 1))⁻¹ := by
          rw [← Real.rpow_mul hLA_pos.le, mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
        _ ≤ (m : ℝ) ^ (a / (a - 1))⁻¹ := Real.rpow_le_rpow (by positivity) hm (by positivity)
    rw [show α = (J : ℝ) / L * (m : ℝ) ^ (a / (a - 1))⁻¹ by
      rw [show α = (J : ℝ) / L * (m : ℝ) ^ (1 - 1 / a) from rfl, hq_inv],
      div_le_iff₀ (by positivity)]
    calc
      A = (J : ℝ)⁻¹ * ((J : ℝ) / L * (L * A)) := by field_simp
      _ ≤ (J : ℝ)⁻¹ * ((J : ℝ) / L * (m : ℝ) ^ (a / (a - 1))⁻¹) := by gcongr
  calc
    blockMinimum E ν (ENNReal.ofReal a) (J ^ (m - 1))
      ≤ tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) / ENNReal.ofReal α :=
        blockMinimum_le_tau_div_of_le_typeAt_pi (E := E) hν ENNReal.ofReal_ne_top
          hgrid (ENNReal.ofReal_pos.mpr hα_pos).ne' ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal A / ENNReal.ofReal α := ENNReal.div_le_div_right h _
    _ = ENNReal.ofReal (A / α) := (ENNReal.ofReal_div_of_pos hα_pos).symm
    _ ≤ ENNReal.ofReal (J : ℝ)⁻¹ := ENNReal.ofReal_le_ofReal hA_div
    _ = (J : ℝ≥0∞)⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hJ_pos, ENNReal.ofReal_natCast]

/-- Shared König–Tzafriri deduction from a grid lower bound on `Fin (J ^ (m - 1)) → 𝕜`. -/
private theorem konig_tzafriri_of_grid (hν : IsUnitLaw ν)
    {J : ℕ} {L a A : ℝ} (hJ : 2 ≤ J) (hL : 2 ≤ L) (ha : 1 < a)
    (hgrid : ∀ m : ℕ, 1 ≤ m →
      ENNReal.ofReal ((J : ℝ) / L * (m : ℝ) ^ (1 - 1 / a)) ≤
        typeAt (Fin (J ^ (m - 1)) → 𝕜) ν (ENNReal.ofReal a) (ENNReal.ofReal a) m)
    (h : tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) ≤ ENNReal.ofReal A) :
    let b := ENNReal.ofReal (2 + (L * A) ^ (a / (a - 1)))
    cot E ν b b ≤ J := by
  by_cases hE : Subsingleton E
  · simp
  have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
  obtain ⟨ha2, hA1⟩ := le_two_and_one_le_of_tau_le hν ha h
  set q : ℝ := a / (a - 1)
  have hq_ge2 : 2 ≤ q := (le_div_iff₀ (sub_pos.mpr ha)).mpr (by linarith)
  have hx_ge4 : 4 ≤ (L * A) ^ q :=
    calc
      (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_ge2
      _ ≤ (L * A) ^ q := Real.rpow_le_rpow (by norm_num) (by nlinarith) (by linarith)
  set m : ℕ := ⌈(L * A) ^ q⌉₊
  have hm_ge2 : 2 ≤ m := by
    exact_mod_cast (by linarith [Nat.le_ceil ((L * A) ^ q)] : (2 : ℝ) ≤ (m : ℝ))
  have hmb : (m + 1 : ℝ) ≤ 2 + (L * A) ^ q := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (L * A) ^ q by linarith)]
  exact cot_le_of_blockMinimum_pow_le hν hJ hm_ge2 hmb (ENNReal.one_le_ofReal.mpr ha.le)
    (ENNReal.ofReal_le_ofReal (by linarith))
    (blockMinimum_pow_le_inv_of_grid hν (by omega) (by linarith) ha (by linarith)
      (Nat.le_ceil _) (hgrid m (by omega)) h)

end General

/-- **König–Tzafriri theorem over `ℝ`.** For a real normed space and any unit probability law `ν`
(i.e. `TauCeti.Probability.rademacherMeasure`), if `1 < a` and `τ(a) ≤ A`, then the space has
cotype `2 + (2 A) ^ (a / (a - 1))` with constant at most `2`. Completeness is not required. -/
theorem cot_real_le_two_of_tau_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {a A : ℝ} (ha : 1 < a)
    (h : tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) ≤ ENNReal.ofReal A) :
    let b := ENNReal.ofReal (2 + (2 * A) ^ (a / (a - 1)))
    cot E ν b b ≤ 2 := by
  have hν_eq : ν = rademacherMeasure := isUnitLaw_iff_eq_rademacherMeasure.mp hν
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have := konig_tzafriri_of_grid (E := E) hν (J := 2) (L := 2) (a := a) (A := A)
    le_rfl le_rfl ha (fun m hm ↦ ?_) h
  · simpa only [Nat.cast_ofNat] using this
  · rw [hν_eq]
    have hsg := ofReal_rpow_le_typeAt_pi (κ := Fin (2 ^ (m - 1))) (n := m - 1)
      (by simp) ha_pos ha_pos
    have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
    have hm1r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    simpa [hm1, hm1r] using hsg

/-- **König–Tzafriri theorem over `ℂ`.** For a complex normed space and any unit probability law
`ν` (i.e. `TauCeti.Probability.phaseLaw`), if `1 < a` and `τ(a) ≤ A`, then the space has cotype
`2 + (6 A) ^ (a / (a - 1))` with constant at most `3`. Completeness is not required. -/
theorem cot_complex_le_three_of_tau_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ν : Measure ℂ} [IsProbabilityMeasure ν] (hν : IsUnitLaw ν) {a A : ℝ} (ha : 1 < a)
    (h : tau E ν (ENNReal.ofReal a) (ENNReal.ofReal a) ≤ ENNReal.ofReal A) :
    let b := ENNReal.ofReal (2 + (6 * A) ^ (a / (a - 1)))
    cot E ν b b ≤ 3 := by
  have hν_eq : ν = phaseLaw := isUnitLaw_iff_eq_phaseLaw.mp hν
  have ha_pos : 0 < a := zero_lt_one.trans ha
  have := konig_tzafriri_of_grid (E := E) hν (J := 3) (L := 6) (a := a) (A := A)
    (by decide) (by norm_num) ha (fun m hm ↦ ?_) h
  · simpa only [Nat.cast_ofNat] using this
  · rw [hν_eq]
    have hpg := ofReal_cos_mul_rpow_le_typeAt_pi_phaseLaw (κ := Fin (3 ^ (m - 1)))
      (J := 3) (n := m - 1) le_rfl (by simp) ha.le ha_pos
    have hm1 : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hm
    have hm1r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm1
    simp only [Nat.cast_ofNat, Real.cos_pi_div_three, hm1, hm1r] at hpg
    convert hpg using 2
    ring

end TauCeti.TypeCotype
