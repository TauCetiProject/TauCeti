/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.TruncatedMoment
public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.GaltonWatson.LocalLimit
import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.Stable.FirstHit
import TauCeti.Probability.Moments.Tail.Basic
import TauCeti.Probability.Moments.Tail.Nat
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# The size of a critical Bienaymé–Galton–Watson tree in the Gaussian domain of attraction

Let `ν` be a critical offspring law on `ℕ`, of mean `1` and span `d`, and let `T` be the
Bienaymé–Galton–Watson (BGW) tree with offspring law `ν`. When `ν` has a finite variance
`σ² > 0`, `n^(3/2) P(|T| = n) → d / √(2πσ²)` along `n ≡ 1 (mod d)`. When the variance is infinite,
the same normalization gives the limit `0`. This file gives the exact order of `P(|T| = n)` for
offspring laws in the Gaussian domain of attraction, with finite or infinite variance: if the
truncated second moment `L₀` of the law of `ξ - 1`, with `ξ` of law `ν`, is slowly varying and
`n L₀(a n) / a n² → v > 0`, then

`n · a n · P(|T| = n) → d / √(2πv)` along `n ≡ 1 (mod d)`.

For tails `k² ν (k, ∞) → v > 0` one can take `a n = √(n log n)`, so `n^(3/2) √(log n) P(|T| = n)`
converges to `d / √(2πv)`: the infinite variance lowers `P(|T| = n)` by the factor `√(log n)`. This
covers the laws with `k³ ν {k} → C > 0`, for which `v = C / 2`.

The number of vertices of `T` has the law of the first time at which the walk with steps `ξ - 1`
started at `1` is at `0`, and the limit is that of the first passage times of left-continuous walks
in the Gaussian domain of attraction.

## Main results

* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_truncSecondMoment`: the limit of
  `n · a n · P(|T| = n)` for a slowly varying truncated second moment.
* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_tendsto_sq_mul_tail`: the limit of
  `n · √(n log n) · P(|T| = n)` for tails of order `k⁻²`.
* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount_of_tendsto_pow_three_mul_singleton`: the same
  for point masses of order `k⁻³`, where `d = 1`.

## References

* I. Kortchemski, *A simple proof of Duquesne's theorem on contour processes of conditioned
  Galton–Watson trees*, Séminaire de Probabilités XLV (2013), Lemma 1 (i), p. 544, for critical
  offspring laws of span one in the domain of attraction of a stable law of index in `(1, 2]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) [IsProbabilityMeasure ν] {v : ℝ≥0}

/-! ### The steps `x i - 1` -/

variable {ν} in
/-- If `ν` charges `0` and has nonzero mean, then the steps `x i - 1`, with `x i` independent of law
`ν`, have maximal span `ν.offspringSpan` on `-1 + ν.offspringSpan ℤ`. -/
private theorem hasMaximalSpan_step (h0 : ν {0} ≠ 0) (hm : ν.offspringMean ≠ 0) :
    ((infinitePi fun _ : ℕ ↦ ν).map fun x ↦ (x 0 : ℤ) - 1).HasMaximalSpan (-1)
      ν.offspringSpan := by
  have h := hasMaximalSpan_map_natCast_eval_infinitePi h0
    (offspringSpan_pos_of_offspringMean_ne_zero hm).ne' (0 : ℕ)
  have hx : Measurable fun x : ℕ → ℕ ↦ (x 0 : ℤ) := by fun_prop
  refine hasMaximalSpan_iff.2 ⟨h.pos, ?_, fun b h' hh ↦ ?_⟩
  · rw [← ae_iff, ae_map_iff (hx.sub_const 1).aemeasurable .of_discrete]
    simpa using (ae_map_iff hx.aemeasurable .of_discrete).1 h.ae_dvd_sub
  · rw [Ne, ← ae_iff, ae_map_iff (hx.sub_const 1).aemeasurable .of_discrete]
    simpa only [ae_map_iff hx.aemeasurable .of_discrete, sub_sub] using h.not_ae_dvd_sub (1 + b) hh

/-- The law of the real number `x i - 1`, with `x i` of law `ν`. -/
private theorem map_step :
    (infinitePi fun _ : ℕ ↦ ν).map (fun x ↦ (((x 0 : ℤ) - 1 : ℤ) : ℝ)) =
      ν.map fun k : ℕ ↦ (k : ℝ) - 1 := by
  simpa [Function.comp_def] using
    ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
      (f := fun k : ℕ ↦ (k : ℝ) - 1) .of_discrete).map_eq 0

variable {ν} in
/-- For a critical law the steps `x i - 1` have mean `0`. -/
private theorem integral_step (hcrit : ν.offspringMean = 1) :
    ∫ x : ℕ → ℕ, (((x 0 : ℤ) - 1 : ℤ) : ℝ) ∂infinitePi (fun _ : ℕ ↦ ν) = 0 := by
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    offspringMean_lt_top_iff.1 (by simp [hcrit])
  have hmean : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  have hlaw := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).hasLaw 0
  simpa [integral_sub hint (integrable_const _), hmean] using
    hlaw.integral_comp (f := fun k : ℕ ↦ (k : ℝ) - 1) .of_discrete

/-! ### The number of vertices of the tree -/

variable {ν} in
/-- For any norming `a`, the limit of `n · a n · P(τ = n)`, where `τ` is the first time at which the
walk with steps `x i - 1` started at `1` is at `0`, is the limit of `n · a n · P(|T| = n)`. -/
private theorem tendsto_bgwLaw_vertexCount_of_firstHit (hm : ν.offspringMean ≠ 0) {a : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ ↦ n * a n * (infinitePi fun _ : ℕ ↦ ν).real
        {x | (∀ s < n, 0 < ((1 : ℕ) : ℤ) + ∑ i ∈ Finset.range s, ((x i : ℤ) - 1)) ∧
          ((1 : ℕ) : ℤ) + ∑ i ∈ Finset.range n, ((x i : ℤ) - 1) = 0})
      (atTop ⊓ 𝓟 {n : ℕ | (ν.offspringSpan : ℤ) ∣ (1 : ℕ) + n * (-1)})
      (𝓝 (ν.offspringSpan * (1 : ℕ) * gaussianPDFReal 0 v 0))) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) * a (ν.offspringSpan * j + 1) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan / √(2 * Real.pi * v))) := by
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  have hn : Tendsto (fun j : ℕ ↦ ν.offspringSpan * j + 1) atTop
      (atTop ⊓ 𝓟 {n : ℕ | (ν.offspringSpan : ℤ) ∣ (1 : ℕ) + n * (-1)}) :=
    tendsto_inf.2 ⟨tendsto_offspringSpan_mul_add_one hm,
      tendsto_principal.2 (.of_forall fun j ↦ ⟨-j, by push_cast; ring⟩)⟩
  have hlim := h.comp hn
  rw [Nat.cast_one (R := ℝ), mul_one, gaussianPDFReal_self, ← div_eq_mul_inv] at hlim
  refine hlim.congr fun j ↦ ?_
  set n := ν.offspringSpan * j + 1 with hnj
  -- Both `n · P(τ = n)` and `n · P(|T| = n)` are `P(ξ₁ + ⋯ + ξₙ = n - 1)`.
  have hsum : {x : ℕ → ℕ | ∑ i ∈ Finset.range n, ((x i : ℤ) - 1) = -(1 : ℕ)} =
      {x | ∑ i ∈ Finset.range n, (x i : ℤ) = (ν.offspringSpan * j : ℕ)} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_one, hnj]
    push_cast
    omega
  have hhit := hiid.iIndepFun.natCast_mul_measureReal_firstHit_eq (fun i ↦ hiid.identDistrib i 0)
    (ae_of_all _ fun x ↦ by simp only [Function.comp_apply]; omega) 1 n
  simp only [Function.comp_apply] at hhit
  rw [hsum, infinitePi_real_setOf_sum_natCast_eq, Finset.card_range, Nat.cast_one (R := ℝ),
    one_mul] at hhit
  have htree := congrArg ENNReal.toReal
    (natCast_mul_bgwLaw_vertexCount ν (Nat.le_add_left 1 (ν.offspringSpan * j)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.add_sub_cancel, ← hnj, ← measureReal_def,
    ← measureReal_def] at htree
  have hprob := hhit.trans htree.symm
  rw [Function.comp_apply, mul_right_comm, hprob, mul_right_comm]

/-- **The size of a critical BGW tree in the Gaussian domain of attraction.** Let `ν` be a critical
offspring law of span `d`, and suppose that the truncated second moment `L₀` of the law of `ξ - 1`,
with `ξ` of law `ν`, is slowly varying. If `n L₀(a n) / a n² → v > 0`, then the number of vertices
`|T|` of the BGW tree satisfies `n · a n · P(|T| = n) → d / √(2πv)` as `n = d j + 1 → ∞`. The
variance of `ν` may be infinite. If it is a finite `σ² > 0`, one can take `a n = √n` and `v = σ²`.
The law `δ₁`, for which `L₀ = 0`, does not satisfy the hypotheses. -/
theorem tendsto_bgwLaw_vertexCount_of_truncSecondMoment (hcrit : ν.offspringMean = 1)
    (hL : IsRegularlyVarying 0 (truncSecondMoment (ν.map fun k : ℕ ↦ (k : ℝ) - 1))) {a : ℕ → ℝ}
    (hv : v ≠ 0)
    (hav : Tendsto (fun n : ℕ ↦ n * truncSecondMoment (ν.map fun k : ℕ ↦ (k : ℝ) - 1) (a n) /
      a n ^ 2) atTop (𝓝 v)) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) * a (ν.offspringSpan * j + 1) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan / √(2 * Real.pi * v))) := by
  have hm : ν.offspringMean ≠ 0 := by simp [hcrit]
  -- A critical law not charging `0` is `δ₁`, whose steps are `0`.
  have h0 : ν {0} ≠ 0 := fun h0 ↦ by
    rw [eq_dirac_one_of_offspringMean_le_one hcrit.le h0, map_dirac' .of_discrete] at hav
    refine hv (NNReal.coe_eq_zero.1 (tendsto_nhds_unique hav ?_))
    classical simp [truncSecondMoment_def, setIntegral_dirac]
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  exact tendsto_bgwLaw_vertexCount_of_firstHit hm
    (hiid.iIndepFun.tendsto_mul_measureReal_firstHit_of_truncSecondMoment
      (fun i ↦ hiid.identDistrib i 0)
      (ae_of_all _ fun x ↦ by simp only [Function.comp_apply]; omega)
      (hasMaximalSpan_step h0 hm) (integral_step hcrit)
      (by simpa only [Function.comp_apply, map_step] using hL) hv
      (by simpa only [Function.comp_apply, map_step] using hav) 1)

/-- **The size of a critical BGW tree, for offspring tails of order `k⁻²`.** Let `ν` be a critical
offspring law of span `d` with `k² ν (k, ∞) → v > 0`. Then the number of vertices `|T|` of the BGW
tree satisfies `n · √(n log n) · P(|T| = n) → d / √(2πv)` as `n = d j + 1 → ∞`. For `v = 0` the
statement fails: a finite variance `σ² > 0` gives `v = 0` and the order `n^(-3/2)`. -/
theorem tendsto_bgwLaw_vertexCount_of_tendsto_sq_mul_tail (hcrit : ν.offspringMean = 1)
    (hv : v ≠ 0)
    (htail : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2 * ν.real (Set.Ioi k)) atTop (𝓝 v)) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) *
        √((ν.offspringSpan * j + 1 : ℕ) * Real.log (ν.offspringSpan * j + 1 : ℕ)) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan / √(2 * Real.pi * v))) := by
  have hm : ν.offspringMean ≠ 0 := by simp [hcrit]
  -- A critical law not charging `0` is `δ₁`, whose tail vanishes.
  have h0 : ν {0} ≠ 0 := fun h0 ↦ by
    refine hv (NNReal.coe_eq_zero.1 (tendsto_nhds_unique htail ?_))
    rw [eq_dirac_one_of_offspringMean_le_one hcrit.le h0]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [measureReal_def, Set.indicator_of_notMem (Set.notMem_Ioi.2 (Nat.succ_le_of_lt hk))]
  -- The tail of `|ξ - 1|` at real thresholds.
  have hreal : Tendsto (fun x : ℝ ↦ x ^ (2 : ℝ) * ν.real {k : ℕ | x < |(k : ℝ)|}) atTop (𝓝 v) := by
    simpa only [Nat.abs_cast] using
      (tendsto_rpow_mul_measureReal_natCast_gt_iff ν).2 (by simpa only [Real.rpow_two] using htail)
  have hstep := AEMeasurable.of_discrete.tendsto_rpow_mul_measureReal_map_sub_const two_pos hreal 1
  rw [← map_step] at hstep
  have hiid := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := fun k : ℕ ↦ (k : ℤ) - 1) .of_discrete
  refine tendsto_bgwLaw_vertexCount_of_firstHit hm (a := fun n ↦ √(n * Real.log n))
    (hiid.iIndepFun.tendsto_mul_measureReal_firstHit_of_tendsto_sq_mul_tail
      (fun i ↦ hiid.identDistrib i 0)
      (ae_of_all _ fun x ↦ by simp only [Function.comp_apply]; omega)
      (hasMaximalSpan_step h0 hm) (integral_step hcrit) hv (hstep.congr fun x ↦ ?_) 1)
  rw [map_measureReal_apply (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop)),
    Real.rpow_two, Set.preimage_ofPred_eq]
  simp only [Function.comp_apply]

/-- **The size of a critical BGW tree, for offspring probabilities of order `k⁻³`.** Let `ν` be a
critical offspring law with `k³ ν {k} → C > 0`. Then the number of vertices `|T|` of the BGW tree
satisfies `n · √(n log n) · P(|T| = n) → 1 / √(πC)` as `n → ∞`. The law has span `1`, since it
charges all large integers, so `n` is not restricted to a residue class. -/
theorem tendsto_bgwLaw_vertexCount_of_tendsto_pow_three_mul_singleton (hcrit : ν.offspringMean = 1)
    {C : ℝ≥0} (hC : C ≠ 0)
    (hatom : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 3 * ν.real {k}) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ n * √(n * Real.log n) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = n})
      atTop (𝓝 (√(Real.pi * C))⁻¹) := by
  have hspan : ν.offspringSpan = 1 := by
    have hne : ∀ᶠ k : ℕ in atTop, ν {k} ≠ 0 :=
      (hatom.eventually_ne (NNReal.coe_ne_zero.2 hC)).mono fun k hk h ↦
        hk (by simp [measureReal_def, h])
    obtain ⟨k, hk, hk'⟩ := (hne.and ((tendsto_add_atTop_nat 1).eventually hne)).exists
    exact Nat.dvd_one.1 ((Nat.dvd_add_right (offspringSpan_dvd hk)).1 (offspringSpan_dvd hk'))
  have htail := Tendsto.rpow_mul_measureReal_Ioi (ν := ν) (α := 2) (C := C)
    (hatom.congr fun k ↦ by norm_cast) two_pos.le
  have h := tendsto_bgwLaw_vertexCount_of_tendsto_sq_mul_tail ν hcrit (v := C / 2) (by positivity)
    (by simpa using htail)
  have hconst : 2 * Real.pi * ((C / 2 : ℝ≥0) : ℝ) = Real.pi * C := by
    push_cast
    ring
  rw [hspan, hconst, Nat.cast_one, one_div] at h
  simp only [one_mul] at h
  exact (tendsto_add_atTop_iff_nat 1).1 h

end MeasureTheory.Measure
