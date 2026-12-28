/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.ComplexPartitionFunction
public import TauCeti.Probability.LatticeFieldTheory.Ising.Block

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Analysis.Complex.AsanoContraction
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Moments.ComplexMGF

/-!
# The Lee–Yang theorem for the finite Ising model

For a ferromagnetic coupling `J` on a finite set `V` and complex fields `h_x` with positive real
part, the Ising partition function `∫ exp (-H_{V,J}(σ) + ∑_x h_x σ_x) dρ_I^{⊗V}(σ)` does not vanish.

In the variables `z_x = exp (-2 h_x)`, which lie in the open unit disc, the partition function is a
nonzero multiple of a polynomial `∑_{A ⊆ V} w(A) ∏_{x ∈ A} z_x`, where `A` is the set of the spins
`-1` and `w(A) = exp (-H_{V,J})` is a product of one factor for each pair of distinct sites. The
polynomial whose coefficients are the factors of one pair is
`e^J (1 + a z_x + a z_y + z_x z_y) ∏_{w ≠ x, y} (1 + z_w)` with `a = e^{-2J} ∈ (0, 1]`, which has no
zero in the open unit polydisc, and Asano contraction
(`TauCeti.sum_powerset_prod_mul_prod_ne_zero`) passes this to the product of the coefficients.

It follows that the Laplace transform of an Ising-block measure with ferromagnetic coupling and
nonnegative weights has zeros only on the imaginary axis. For positive weights this is the Lee–Yang
theorem for the fields `h q_n`; Hurwitz's theorem allows some of the weights to vanish.

## Main declarations

* `TauCeti.LatticeFieldTheory.complexPartitionFunction_rademacherMeasure`: the Ising partition
  function in a complex field as a sum over the spin configurations.
* `TauCeti.LatticeFieldTheory.leeYang`: the **Lee–Yang theorem**.
* `TauCeti.LatticeFieldTheory.complexMGF_isingBlockMeasure`: the Laplace transform of an Ising-block
  measure as a quotient of partition functions. It is entire, by
  `isAdmissible_isingBlockMeasure` and `IsAdmissible.differentiable_complexMGF`, and
  `norm_complexMGF_isingBlockMeasure_le` bounds it by `exp (‖z‖ ∑_n |q_n|)`.
* `TauCeti.LatticeFieldTheory.complexMGF_isingBlockMeasure_ne_zero`: this Laplace transform has no
  zero off the imaginary axis; `IsIsingBlock.complexMGF_ne_zero` is the statement for the class.

## References

* J. L. Lebowitz, D. Ruelle, E. R. Speer, *Location of the Lee–Yang zeros and absence of phase
  transitions in some Ising spin systems*, J. Math. Phys. 53 (2012), Section 1 and Lemma 2.4.
* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), the paragraph after Definition 2.1.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.LatticeFieldTheory

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-! ### The Ising partition function in a complex field -/

/-- The Ising partition function in a complex field is
`2^{-|V|} ∑_s exp (-H_J(s) + ∑_x h_x s_x)`, a sum over the spin configurations. -/
theorem complexPartitionFunction_rademacherMeasure (J : Sym2 V → ℝ) (h : V → ℂ) :
    complexPartitionFunction J rademacherMeasure h =
      (2 ^ Fintype.card V)⁻¹ * ∑ s : V → ℤˣ,
        Complex.exp ((-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ) : ℝ) + ∑ x, h x * (s x : ℤ)) := by
  rw [complexPartitionFunction_def, ← uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure,
    ← uniformOn_coe_finset_eq_uniformOfFinset, integral_map_uniformOn_finset]
  simp

/-- The Ising partition function is a continuous function of the complex field. -/
@[fun_prop]
theorem continuous_complexPartitionFunction_rademacherMeasure (J : Sym2 V → ℝ) :
    Continuous (complexPartitionFunction J rademacherMeasure) := by
  simp_rw [funext (complexPartitionFunction_rademacherMeasure J)]
  fun_prop

/-! ### The Lee–Yang theorem -/

/-- The spin configuration with the value `-1` exactly on `A`. -/
private def spinOf (A : Finset V) (x : V) : ℤˣ := if x ∈ A then -1 else 1

/-- The polynomial of one pair of sites with nonnegative coupling has no zero in the open unit
polydisc. -/
private theorem sum_powerset_exp_pair_ne_zero {x y : V} (hxy : x ≠ y) {K : ℝ} (hK : 0 ≤ K)
    {z : V → ℂ} (hz : ∀ x ∈ univ, ‖z x‖ < 1) :
    ∑ A ∈ (univ : Finset V).powerset,
      Complex.exp ((K * (((spinOf A x : ℤ) : ℝ) * ((spinOf A y : ℤ) : ℝ)) : ℝ)) *
        ∏ w ∈ A, z w ≠ 0 := by
  set t : Finset V := (univ.erase y).erase x with ht
  have hyt : y ∉ t := by simp [ht]
  have hxt : x ∉ insert y t := by simp [ht, hxy]
  have huniv : (univ : Finset V) = insert x (insert y t) := by
    ext w
    simp only [ht, mem_univ, mem_insert, mem_erase, and_true, true_iff]
    tauto
  have hfactor : ∑ A ∈ (univ : Finset V).powerset,
      Complex.exp ((K * (((spinOf A x : ℤ) : ℝ) * ((spinOf A y : ℤ) : ℝ)) : ℝ)) * ∏ w ∈ A, z w =
      Complex.exp K * (1 + (Real.exp (-2 * K) : ℝ) * z x + (Real.exp (-2 * K) : ℝ) * z y +
        z x * z y) * ∏ w ∈ t, (1 + z w) := by
    have hexp : Complex.exp K * (Real.exp (-2 * K) : ℝ) = Complex.exp (-K) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [huniv, sum_powerset_insert hxt, sum_powerset_insert hyt, sum_powerset_insert hyt,
      prod_one_add, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun A hA ↦ ?_
    have hyA : y ∉ A := fun h ↦ hyt (mem_powerset.mp hA h)
    have hxA : x ∉ A := fun h ↦ hxt (mem_insert_of_mem (mem_powerset.mp hA h))
    have hxA' : x ∉ insert y A := by simp [hxy, hxA]
    rw [prod_insert hyA, prod_insert hxA, prod_insert hxA', prod_insert hyA]
    simp only [spinOf, hxA, hyA, hxy, hxy.symm, mem_insert, or_false, or_true, ite_true,
      ite_false, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, mul_one, mul_neg,
      neg_neg, Complex.ofReal_neg]
    linear_combination (-(z x + z y) * ∏ w ∈ A, z w) * hexp
  rw [hfactor]
  refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ?_) (prod_ne_zero_iff.mpr fun w _ h ↦ ?_)
  · refine one_add_mul_add_mul_add_mul_ne_zero ?_ (hz x (mem_univ x)) (hz y (mem_univ y))
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith
  · refine (hz w (mem_univ w)).ne ?_
    rw [← neg_eq_of_add_eq_zero_right h, norm_neg, norm_one]

/-- **The Lee–Yang theorem.** For a coupling `J` that is nonnegative between distinct sites and
complex fields with positive real part at every site, the Ising partition function does not
vanish. -/
theorem leeYang {J : Sym2 V → ℝ} (hJ : ∀ x y, x ≠ y → 0 ≤ J s(x, y)) {h : V → ℂ}
    (hh : ∀ x, 0 < (h x).re) : complexPartitionFunction J rademacherMeasure h ≠ 0 := by
  have hz (x : V) (_ : x ∈ univ) : ‖Complex.exp (-2 * h x)‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa using hh x
  -- The polynomial in `z_x = exp (-2 h_x)`: its coefficients are products over the pairs of sites.
  have hP := sum_powerset_prod_mul_prod_ne_zero (univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag)
    (c := fun e A ↦ Complex.exp ((J e * (e.map fun x ↦ ((spinOf A x : ℤ) : ℝ)).mul : ℝ)))
    (fun e he z hz ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := by simpa using he
        simpa only [Sym2.map_mk, Sym2.mul_mk] using
          sum_powerset_exp_pair_ne_zero hxy (hJ x y hxy) hz)
    hz
  -- The partition function is this polynomial times a nonzero factor.
  have hsum : ∑ s : V → ℤˣ,
      Complex.exp ((-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ) : ℝ) + ∑ x, h x * (s x : ℤ)) =
      Complex.exp (∑ x, h x) * ∑ A ∈ (univ : Finset V).powerset,
        (∏ e with ¬ e.IsDiag,
          Complex.exp ((J e * (e.map fun x ↦ ((spinOf A x : ℤ) : ℝ)).mul : ℝ))) *
          ∏ x ∈ A, Complex.exp (-2 * h x) := by
    rw [mul_sum]
    refine (sum_nbij' spinOf (fun s ↦ univ.filter fun x ↦ s x = -1) (by simp) (by simp) ?_ ?_
      fun A _ ↦ ?_).symm
    · intro A _
      ext x
      by_cases hx : x ∈ A <;> simp [spinOf, hx]
    · intro s _
      ext x
      rcases Int.units_eq_one_or (s x) with hx | hx <;> simp [spinOf, hx]
    · have hfield : ∑ x, h x * (spinOf A x : ℤ) = ∑ x, h x + ∑ x ∈ A, -2 * h x := by
        have hx (x : V) : h x * (spinOf A x : ℤ) = h x + if x ∈ A then -2 * h x else 0 := by
          by_cases hx : x ∈ A <;> simp [spinOf, hx]
          ring
        simp_rw [hx, sum_add_distrib, sum_ite_mem, univ_inter]
      rw [hfield, hamiltonian_def, neg_neg, Complex.ofReal_sum, ← Complex.exp_sum,
        ← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
  rw [complexPartitionFunction_rademacherMeasure, hsum]
  exact mul_ne_zero (by simp) (mul_ne_zero (Complex.exp_ne_zero _) hP)

/-! ### The Laplace transform of an Ising-block measure -/

/-- The Laplace transform of an Ising-block measure is the quotient of the Ising partition function
in the fields `z q_n` by the one in zero field. -/
theorem complexMGF_isingBlockMeasure (K : Sym2 ι → ℝ) (q : ι → ℝ) (z : ℂ) :
    complexMGF id (isingBlockMeasure K q) z =
      complexPartitionFunction K rademacherMeasure (fun n ↦ z * q n) /
        (partitionFunction K rademacherMeasure).toReal := by
  rw [isingBlockMeasure_def, complexMGF_id_map (Measurable.aemeasurable (by fun_prop)),
    complexMGF_sum_gibbsMeasure]

/-- The Laplace transform of an Ising-block measure at `z` is at most `exp (‖z‖ ∑_n |q_n|)`. -/
theorem norm_complexMGF_isingBlockMeasure_le (K : Sym2 ι → ℝ) (q : ι → ℝ) (z : ℂ) :
    ‖complexMGF id (isingBlockMeasure K q) z‖ ≤ Real.exp (‖z‖ * ∑ n, |q n|) := by
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (‖z‖ * ∑ n, |q n|)) ?_).trans_eq
    (by simp)
  filter_upwards [ae_isingBlockMeasure_abs_le K q] with φ hφ
  rw [Complex.norm_exp, Real.exp_le_exp]
  calc (z * (id φ : ℝ)).re ≤ ‖z * (φ : ℂ)‖ := Complex.re_le_norm _
    _ = ‖z‖ * |φ| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖z‖ * ∑ n, |q n| := mul_le_mul_of_nonneg_left hφ (norm_nonneg z)

/-- **The Lee–Yang property of Ising-block measures.** For a coupling that is nonnegative between
distinct sites and nonnegative weights, the Laplace transform of the Ising-block measure has no zero
off the imaginary axis. -/
theorem complexMGF_isingBlockMeasure_ne_zero {K : Sym2 ι → ℝ}
    (hK : ∀ m n, m ≠ n → 0 ≤ K s(m, n)) {q : ι → ℝ} (hq : 0 ≤ q) {z : ℂ} (hz : z.re ≠ 0) :
    complexMGF id (isingBlockMeasure K q) z ≠ 0 := by
  wlog hpos : 0 < z.re generalizing z
  · rw [← complexMGF_id_neg]
    exact this (by simpa using hz) (by simpa using lt_of_le_of_ne (not_lt.mp hpos) hz)
  have hZ : ((partitionFunction K rademacherMeasure).toReal : ℂ) ≠ 0 := by
    rw [toReal_partitionFunction_rademacherMeasure]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  -- The transforms for the positive weights `q + ε` converge to the given one, locally uniformly.
  let F : C(ℝ × ℂ, ℂ) :=
    ⟨fun p ↦ complexMGF id (isingBlockMeasure K fun n ↦ q n + p.1) p.2, by
      simp_rw [complexMGF_isingBlockMeasure]
      exact ((continuous_complexPartitionFunction_rademacherMeasure K).comp
        (by fun_prop)).div_const _⟩
  have hF : TendstoLocallyUniformlyOn (fun ε w ↦ F (ε, w)) (fun w ↦ F (0, w)) (𝓝[>] 0)
      {w | 0 < w.re} :=
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp
      ((F.curry.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)).tendstoLocallyUniformlyOn
  have hne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ {w : ℂ | 0 < w.re}, F (ε, w) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) w (hw : 0 < w.re)
    simp only [F, ContinuousMap.coe_mk, complexMGF_isingBlockMeasure]
    refine div_ne_zero (leeYang hK fun n ↦ ?_) hZ
    rw [Complex.re_mul_ofReal]
    exact mul_pos hw (add_pos_of_nonneg_of_pos (hq n) hε)
  have hd (ε : ℝ) : Differentiable ℂ fun w ↦ F (ε, w) :=
    (isAdmissible_isingBlockMeasure K fun n ↦ q n + ε).differentiable_complexMGF
  have h := hurwitz (isOpen_lt continuous_const Complex.continuous_re)
    (convex_halfSpace_re_gt 0).isPreconnected
    (Eventually.of_forall fun ε ↦ (hd ε).differentiableOn) hF hne.frequently
  -- The limit is not identically zero: it is positive at `1`.
  have hF0 (w : ℂ) : F (0, w) = complexMGF id (isingBlockMeasure K q) w := by simp [F]
  simp only [hF0] at h
  refine h.resolve_right (fun h0 ↦ ?_) z hpos
  have h1 := h0 ((1 : ℝ) : ℂ) (by simp)
  rw [complexMGF_ofReal, Complex.ofReal_eq_zero] at h1
  exact (mgf_pos ((isAdmissible_isingBlockMeasure K q).integrable_exp_mul 1)).ne' h1

/-- **The Lee–Yang property.** The Laplace transform of a measure in the class of Ising-block
measures has no zero off the imaginary axis. -/
theorem IsIsingBlock.complexMGF_ne_zero {η : Measure ℝ} (h : IsIsingBlock η) {z : ℂ}
    (hz : z.re ≠ 0) : complexMGF id η z ≠ 0 := by
  obtain ⟨N, K, q, hK, hq, rfl⟩ := isIsingBlock_iff.mp h
  exact complexMGF_isingBlockMeasure_ne_zero (fun _ _ _ ↦ hK _) hq hz

end TauCeti.LatticeFieldTheory
