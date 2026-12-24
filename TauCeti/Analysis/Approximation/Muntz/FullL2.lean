/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.Analysis.Approximation.Muntz.L2Distance
import TauCeti.Analysis.SpecialFunctions.Log.Summable
import TauCeti.MeasureTheory.Function.Lp.PolynomialDense

/-!
# The full Müntz theorem in `L²[0, 1]`

For an injective sequence of real exponents `λₖ > -1/2`, the linear combinations of the powers
`x ^ λₖ` are dense in `L²[0, 1]` exactly when
`∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞` (Müntz, Szász). Density is stated for functions: every
`f` with `MemLp f 2` on `[0, 1]` is within any `ε > 0` of a finite combination of the powers in
`eLpNorm`.

The proof runs through the exact distance formula: the squared `L²` distance from `x ^ q` to the
span of `x ^ λ₀, …, x ^ λₙ₋₁` is `(2q + 1)⁻¹ ∏ₖ ((q - λₖ) / (q + λₖ + 1)) ^ 2`
(`TauCeti.infDist_toLp_rpow_span_sq`). With `s = 2q + 1` and `t = 2λ + 1` the defect
`1 - ((q - λ) / (q + λ + 1)) ^ 2` of each factor is `4st / (s + t) ^ 2`, which lies within
constant factors, depending only on `q`, of the weight `t / (t ^ 2 + 1)`. So the partial products
tend to `0` when the weights are not summable, and stay above a positive constant when they are
summable and `q` is not an exponent.

* If the weights are not summable, every power `x ^ m`, `m ∈ ℕ`, lies in the closed span of the
  `x ^ λₖ`; hence so does every polynomial, and by Weierstrass' theorem and the density of bounded
  continuous functions in `L²`, every square integrable function.
* If the weights are summable, an exponent `q > -1/2` outside the countable set of the `λₖ` gives
  a power `x ^ q` at positive distance from the span.

## Main results

* `TauCeti.forall_exists_eLpNorm_sub_lt_iff_not_summable`: the full Müntz theorem in `L²[0, 1]`.

## References

* J. M. Borwein and T. Erdélyi, *Polynomials and Polynomial Inequalities*, Graduate Texts in
  Mathematics 161, Springer, New York, 1995, Theorem 4.2.2, p. 171, proof pp. 173–174.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften 303, Springer, Berlin, 1993, Chapter 11, Theorem 5.1, p. 345, and p. 347.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset Topology Polynomial
open scoped ENNReal

namespace TauCeti

/-! ### The factors of the distance formula -/

/-- With `s = 2q + 1` and `t = 2λ + 1`, the defect of a factor of the distance formula is
`4st / (s + t) ^ 2`. -/
private theorem one_sub_sq_div_eq {q l : ℝ} (h : q + l + 1 ≠ 0) :
    1 - ((q - l) / (q + l + 1)) ^ 2 =
      4 * (2 * q + 1) * (2 * l + 1) / ((2 * q + 1) + (2 * l + 1)) ^ 2 := by
  have h₂ : (2 * q + 1) + (2 * l + 1) ≠ 0 := fun h₂ ↦ h (by linarith)
  rw [div_pow, one_sub_div (pow_ne_zero _ h), div_eq_div_iff (pow_ne_zero _ h)
    (pow_ne_zero _ h₂)]
  ring

/-- For `s, t > 0`, the defect `4st / (s + t) ^ 2` is at most `4 (s + 1/s)` times the weight
`t / (t ^ 2 + 1)`. -/
private theorem four_mul_div_add_sq_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    4 * s * t / (s + t) ^ 2 ≤ 4 * (s + s⁻¹) * (t / (t ^ 2 + 1)) := by
  have h : s ^ 2 * (t ^ 2 + 1) ≤ (s ^ 2 + 1) * (s + t) ^ 2 := by
    nlinarith [mul_pos hs ht, sq_nonneg (s * t), sq_nonneg s, sq_nonneg t]
  rw [show 4 * (s + s⁻¹) * (t / (t ^ 2 + 1)) = 4 * (s ^ 2 + 1) * t / (s * (t ^ 2 + 1)) by
    field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 4 * t)]

/-- For `s, t > 0`, the weight `t / (t ^ 2 + 1)` is at most `(1 + s ^ 2) / (2s)` times the defect
`4st / (s + t) ^ 2`. -/
private theorem div_sq_add_one_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    t / (t ^ 2 + 1) ≤ (1 + s ^ 2) / (2 * s) * (4 * s * t / (s + t) ^ 2) := by
  have h : (s + t) ^ 2 ≤ 2 * (1 + s ^ 2) * (t ^ 2 + 1) := by
    nlinarith [sq_nonneg (s - t), sq_nonneg (s * t)]
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * s * t)]

/-- For `q > -1/2` and exponents `λₖ > -1/2`, the defects `1 - ((q - λₖ) / (q + λₖ + 1)) ^ 2` of
the factors of the distance formula are summable exactly when the Müntz weights
`(2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1)` are. -/
private theorem summable_one_sub_sq_div_iff {q : ℝ} (hq : -1 / 2 < q) {lam : ℕ → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) :
    Summable (fun k ↦ 1 - ((q - lam k) / (q + lam k + 1)) ^ 2) ↔
      Summable (fun k ↦ (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1)) := by
  have hs : 0 < 2 * q + 1 := by linarith
  have ht : ∀ k, 0 < 2 * lam k + 1 := fun k ↦ by linarith [hlam k]
  have hne : ∀ k, q + lam k + 1 ≠ 0 := fun k ↦ by linarith [hlam k]
  simp_rw [one_sub_sq_div_eq (hne _)]
  constructor
  · exact fun h ↦ .of_nonneg_of_le (fun k ↦ (div_pos (ht k) (by positivity)).le)
      (fun k ↦ div_sq_add_one_le hs (ht k)) (h.mul_left _)
  · exact fun h ↦ .of_nonneg_of_le (fun k ↦ (div_pos (mul_pos (mul_pos four_pos hs) (ht k))
      (pow_pos (add_pos hs (ht k)) 2)).le)
      (fun k ↦ four_mul_div_add_sq_le hs (ht k)) (h.mul_left _)

/-- A factor of the distance formula lies in `[0, 1]`. -/
private theorem sq_div_le_one {q l : ℝ} (hq : -1 / 2 < q) (hl : -1 / 2 < l) :
    ((q - l) / (q + l + 1)) ^ 2 ≤ 1 := by
  have := one_sub_sq_div_eq (by linarith : q + l + 1 ≠ 0)
  have : 0 ≤ 4 * (2 * q + 1) * (2 * l + 1) / ((2 * q + 1) + (2 * l + 1)) ^ 2 := by
    have : 0 < 2 * q + 1 := by linarith
    have : 0 < 2 * l + 1 := by linarith
    positivity
  linarith

/-! ### Distances in `L²(0, 1)` -/

/-- The `L²(0, 1)` distance from `f` to a combination of powers is the `L²` seminorm of the
difference of the functions. -/
private theorem dist_toLp_sum_rpow {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo 0 1)))
    {lam : ℕ → ℝ} (hlam : ∀ k, -1 / 2 < lam k) (s : Finset ℕ) (c : ℕ → ℝ) :
    dist hf.toLp (∑ k ∈ s, c k • (memLp_two_rpow_Ioo (hlam k)).toLp) =
      (eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Ioo 0 1))).toReal := by
  rw [dist_eq_norm, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub hf.toLp (∑ k ∈ s, c k • (memLp_two_rpow_Ioo (hlam k)).toLp),
    Lp.coeFn_fun_finsetSum s fun k ↦ c k • (memLp_two_rpow_Ioo (hlam k)).toLp,
    hf.coeFn_toLp,
    ae_all_iff.2 fun k ↦ Lp.coeFn_smul (c k) (memLp_two_rpow_Ioo (hlam k)).toLp,
    ae_all_iff.2 fun k ↦ (memLp_two_rpow_Ioo (hlam k)).coeFn_toLp] with
    x hsub hsum hf' hsmul hlam'
  simp only [hsub, Pi.sub_apply, hsum, hsmul, Pi.smul_apply, hlam', hf', smul_eq_mul]

/-- A square integrable `f` is approximated in `L²(0, 1)` by finite combinations of the powers
`x ^ λₖ` exactly when it lies in the closed span of these powers in `L²(0, 1)`. -/
private theorem forall_exists_eLpNorm_sub_lt_iff_mem_closure {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 1))) {lam : ℕ → ℝ} (hlam : ∀ k, -1 / 2 < lam k) :
    (∀ ε > (0 : ℝ), ∃ s : Finset ℕ, ∃ c : ℕ → ℝ,
        eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Ioo 0 1)) <
          ENNReal.ofReal ε) ↔
      hf.toLp ∈ closure (Submodule.span ℝ
        (range fun k ↦ (memLp_two_rpow_Ioo (hlam k)).toLp) : Set _) := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, c, h⟩
    refine ⟨∑ k ∈ s, c k • (memLp_two_rpow_Ioo (hlam k)).toLp, Submodule.sum_mem _
      fun k _ ↦ Submodule.smul_mem _ (c k)
      (Submodule.subset_span (mem_range_self k)), ?_⟩
    rw [dist_toLp_sum_rpow hf hlam]
    exact ENNReal.toReal_lt_of_lt_ofReal h
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
    refine ⟨c.support, c, ?_⟩
    rw [Finsupp.sum, dist_toLp_sum_rpow hf hlam] at h
    refine (ENNReal.lt_ofReal_iff_toReal_lt ?_).2 h
    exact (hf.sub (memLp_finsetSum _ fun k _ ↦
      (memLp_two_rpow_Ioo (hlam k)).const_mul (c k))).eLpNorm_ne_top

/-- The distance formula for the powers with exponents in a finite set of indices. -/
private theorem infDist_toLp_rpow_span_image_sq {q : ℝ} (hq : -1 / 2 < q) {lam : ℕ → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam) (s : Finset ℕ) :
    Metric.infDist (memLp_two_rpow_Ioo hq).toLp (Submodule.span ℝ
        ((fun k ↦ (memLp_two_rpow_Ioo (hlam k)).toLp) '' s) : Set _) ^ 2 =
      (2 * q + 1)⁻¹ * ∏ k ∈ s, ((q - lam k) / (q + lam k + 1)) ^ 2 := by
  rw [image_eq_range, ← Finset.prod_coe_sort s]
  exact infDist_toLp_rpow_span_sq hq (lam := fun k : s ↦ lam k) (fun k ↦ hlam k)
    (hinj.comp Subtype.val_injective)

/-- If the partial products of the distance formula tend to `0`, then `x ^ q` lies in the closed
span of the powers `x ^ λₖ` in `L²(0, 1)`. -/
private theorem toLp_rpow_mem_closure_of_tendsto {q : ℝ} (hq : -1 / 2 < q) {lam : ℕ → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam)
    (h : Tendsto (fun n ↦ ∏ k ∈ range n, ((q - lam k) / (q + lam k + 1)) ^ 2) atTop (𝓝 0)) :
    (memLp_two_rpow_Ioo hq).toLp ∈ closure (Submodule.span ℝ
      (range fun k ↦ (memLp_two_rpow_Ioo (hlam k)).toLp) : Set _) := by
  rw [Metric.mem_closure_iff_infDist_zero ⟨0, Submodule.zero_mem _⟩]
  refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
  refine ge_of_tendsto' (by simpa using h.const_mul (2 * q + 1)⁻¹) fun n ↦ ?_
  rw [← infDist_toLp_rpow_span_image_sq hq hlam hinj]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_infDist_of_subset
    (Submodule.span_mono (image_subset_range _ _)) ⟨0, Submodule.zero_mem _⟩) 2

/-- If the partial products of the distance formula stay above a positive constant, then `x ^ q`
lies outside the closed span of the powers `x ^ λₖ` in `L²(0, 1)`. -/
private theorem toLp_rpow_notMem_closure {q : ℝ} (hq : -1 / 2 < q) {lam : ℕ → ℝ}
    (hlam : ∀ k, -1 / 2 < lam k) (hinj : Function.Injective lam) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ s : Finset ℕ, δ ≤ ∏ k ∈ s, ((q - lam k) / (q + lam k + 1)) ^ 2) :
    (memLp_two_rpow_Ioo hq).toLp ∉ closure (Submodule.span ℝ
      (range fun k ↦ (memLp_two_rpow_Ioo (hlam k)).toLp) : Set _) := by
  intro hmem
  have hq' : 0 < (2 * q + 1)⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hmem _ (Real.sqrt_pos.2 (mul_pos hq' hδ))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
  have hlt := pow_lt_pow_left₀ ((Metric.infDist_le_dist_of_mem (Submodule.sum_mem _
    fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_image_of_mem _
      (Finset.mem_coe.2 hk))))).trans_lt hdist) Metric.infDist_nonneg two_ne_zero
  rw [infDist_toLp_rpow_span_image_sq hq hlam hinj, Real.sq_sqrt (mul_pos hq' hδ).le] at hlt
  exact hlt.not_ge (mul_le_mul_of_nonneg_left (h _) hq'.le)

/-- A closed subspace of `L²(0, 1)` that contains every monomial `x ^ m`, `m ∈ ℕ`, is the whole
space, by the density of the polynomials. -/
private theorem toLp_mem_of_forall_toLp_rpow_natCast_mem
    {K : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))}
    (hKc : IsClosed (K : Set (Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1)))))
    (hK : ∀ m : ℕ, ∀ hm : -1 / 2 < (m : ℝ), (memLp_two_rpow_Ioo hm).toLp ∈ K) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 1))) : hf.toLp ∈ K := by
  have hm : ∀ m : ℕ, -1 / 2 < (m : ℝ) := fun m ↦ by linarith [m.cast_nonneg (α := ℝ)]
  have hmom : ∀ m : ℕ, MemLp (fun x : ℝ ↦ x ^ m) 2 (volume.restrict (Ioo 0 1)) := fun m ↦ by
    simpa only [Real.rpow_natCast] using memLp_two_rpow_Ioo (hm m)
  have hrange : range (polynomialEvalLp ℝ hmom) ⊆ K := by
    rintro _ ⟨p, rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact (map_add (polynomialEvalLp ℝ hmom) p q).symm ▸ K.add_mem hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, polynomialEvalLp_apply,
        MemLp.toLp_congr _ (memLp_two_rpow_Ioo (hm n))
          (ae_of_all _ fun x ↦ by simp [Real.rpow_natCast])]
      exact K.smul_mem a (hK n (hm n))
  exact closure_minimal hrange hKc <| (denseRange_polynomialEvalLp (a := 0) (b := 1)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦ Ioo_subset_Icc_self hx)
    ENNReal.ofNat_ne_top hmom).closure_range ▸ mem_univ _

/-! ### The full Müntz theorem -/

/-- **The full Müntz theorem in `L²[0, 1]`** (Müntz, Szász). For an injective sequence of
exponents `λₖ > -1/2`, the linear combinations of the powers `x ^ λₖ` are dense in `L²[0, 1]`,
that is, every square integrable `f` on `[0, 1]` is within any `ε > 0` of a finite combination
`∑ₖ cₖ x ^ λₖ` in `eLpNorm`, exactly when `∑ₖ (2λₖ + 1) / ((2λₖ + 1) ^ 2 + 1) = ∞`. -/
theorem forall_exists_eLpNorm_sub_lt_iff_not_summable {lam : ℕ → ℝ}
    (hinj : Function.Injective lam) (hlam : ∀ k, -1 / 2 < lam k) :
    (∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Icc 0 1)) → ∀ ε > (0 : ℝ),
        ∃ s : Finset ℕ, ∃ c : ℕ → ℝ,
          eLpNorm (fun x ↦ f x - ∑ k ∈ s, c k * x ^ lam k) 2 (volume.restrict (Icc 0 1)) <
            ENNReal.ofReal ε) ↔
      ¬ Summable (fun k ↦ (2 * lam k + 1) / ((2 * lam k + 1) ^ 2 + 1)) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  set K := Submodule.span ℝ (range fun k ↦ (memLp_two_rpow_Ioo (hlam k)).toLp)
  constructor
  · intro h hsum
    -- An exponent `q > -1/2` outside the countable set of the `λₖ`.
    obtain ⟨q, hq, hqlam⟩ := ((countable_range lam).dense_compl ℝ).inter_open_nonempty
      (Ioi (-1 / 2)) isOpen_Ioi nonempty_Ioi
    replace hq : -1 / 2 < q := hq
    have hne : ∀ k, (q - lam k) / (q + lam k + 1) ≠ 0 := fun k ↦
      div_ne_zero (sub_ne_zero.2 fun h ↦ hqlam ⟨k, h.symm⟩) (by linarith [hlam k])
    obtain ⟨δ, hδ, hprod⟩ := exists_pos_le_prod_of_summable_abs_sub_one
      (fun k ↦ sq_pos_of_ne_zero (hne k)) <| by
        refine ((summable_one_sub_sq_div_iff hq hlam).2 hsum).congr fun k ↦ ?_
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (sq_div_le_one hq (hlam k)))]
    exact toLp_rpow_notMem_closure hq hlam hinj hδ hprod
      ((forall_exists_eLpNorm_sub_lt_iff_mem_closure _ hlam).1 (h _ (memLp_two_rpow_Ioo hq)))
  · intro hns f hf
    refine (forall_exists_eLpNorm_sub_lt_iff_mem_closure hf hlam).2 ?_
    rw [← Submodule.topologicalClosure_coe]
    refine toLp_mem_of_forall_toLp_rpow_natCast_mem K.isClosed_topologicalClosure
      (fun m hm ↦ ?_) hf
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine toLp_rpow_mem_closure_of_tendsto hm hlam hinj ?_
    simpa only [sub_sub_cancel] using tendsto_prod_range_one_sub_of_not_summable
      (fun k ↦ sub_nonneg.2 (sq_div_le_one hm (hlam k))) (fun k ↦ sub_le_self _ (sq_nonneg _))
      (by rwa [summable_one_sub_sq_div_iff hm hlam])

end TauCeti
