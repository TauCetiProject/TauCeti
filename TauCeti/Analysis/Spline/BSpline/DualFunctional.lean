/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Spline.BSpline.Integral
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.IteratedDeriv.Within
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.DerivativeBounds
import TauCeti.Analysis.Spline.BSpline.PeanoKernel
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Biorthogonal.Basic
import TauCeti.MeasureTheory.Function.Lp.Integral.BoundedSmul
import TauCeti.Order.Fin.Basic

/-!
# Local dual functionals and the coefficient bound for B-splines

For nondecreasing knots `t` and `1 ≤ p ≤ ∞`, a coefficient of a spline of degree `k` whose B-spline
is nondegenerate is bounded by the `Lᵖ` norm of the spline on the support of that B-spline, with a
constant depending only on `k`, `p` and the length of the support.

The coefficient of `bSpline t k j` is recovered by integration against a continuous density
supported in `[t j, t (j+k+1)]`, namely the `(k+1)`-st derivative of
`G x * (x - t (j+1)) ⋯ (x - t (j+k)) / k!`, where `G` passes smoothly from `0` to `1` across the
support. The integral of a `(k+1)`-st derivative against a B-spline is a multiple of a divided
difference, which depends only on the derivatives at the knots of order below the multiplicity.
For `a ≤ b`, `1 ≤ p ≤ ∞` and a density `g` with `|g| ≤ M` on `[a, b]`, the integral of `‖g x • f x‖`
over `[a, b]` is at most `M (b - a)^(1 - 1/p)` times the `Lᵖ` seminorm on `[a, b]` of an arbitrary
function `f`, by `TauCeti.lintegral_enorm_apply_le_mul_eLpNorm` with the operators `g x • id`.

## Main results

* `Monotone.integral_iteratedDeriv_mul_bSpline`: duality for `G` smooth near `[t i, t (i+k+1)]`.
* `Monotone.exists_dual_bSpline`: a dual density bounded by `(2k+3) 9^k / (t (j+k+1) - t j)`.
* `Monotone.eNorm_coeff_le_eLpNorm`: the coefficient bound in a real seminormed space, `1 ≤ p ≤ ∞`.
* `Monotone.abs_coeff_le_eLpNorm`: the coefficient bound for real splines, `1 ≤ p ≤ ∞`.
* `Monotone.linearIndependent_bSpline_of_ae_eq`: independence in `Lᵖ` for nondegenerate spans.

## References

* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  Theorem 4.41, (4.86)-(4.92), pp. 145-147, for the functionals and the constant. The transition
  function here is a different one, that of `Nat.exists_contDiff_transition`.
* R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Springer (1993), Chapter 5,
  Lemma 4.1, (4.6), p. 145.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal Nat

namespace TauCeti

/-- The product `(y - t (j+1)) ⋯ (y - t (j+k))`, as a function of `y`. -/
private noncomputable def knotProd (t : ℕ → ℝ) (j k : ℕ) : ℝ → ℝ :=
  fun y ↦ ∏ l ∈ Finset.Icc 1 k, (y - t (j + l))

@[fun_prop]
private theorem contDiff_knotProd (t : ℕ → ℝ) (j k : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (knotProd t j k) := by unfold knotProd; fun_prop

private theorem iteratedDeriv_succ_knotProd (t : ℕ → ℝ) (j k : ℕ) (x : ℝ) :
    iteratedDeriv (k + 1) (knotProd t j k) x = 0 := by
  unfold knotProd; simp only [← Lagrange.eval_nodal (v := fun l ↦ t (j + l))]
  simp [Polynomial.iteratedDeriv, Polynomial.iterate_derivative_eq_zero, Lagrange.natDegree_nodal]

/-- Let `H` be `C^k` at the knots `t i, …, t (i+k)` and zero on a set `s` with unique derivatives.
If every index among `i, …, i+k` whose knot is outside `s` is one of `j+1, …, j+k`, then the divided
difference of `H y * (y - t (j+1)) ⋯ (y - t (j+k))` on the knots `t i, …, t (i+k)` is zero. -/
private theorem _root_.Monotone.dividedDifference_mul_prod_sub_eq_zero {t : ℕ → ℝ} (ht : Monotone t)
    {i j k : ℕ} {H : ℝ → ℝ} (hH : ∀ p : Fin (k + 1), ContDiffAt ℝ k H (t (i + p))) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h0 : ∀ y ∈ s, H y = 0)
    (hi : ∀ l ≤ k, t (i + l) ∉ s → i + l ∈ Finset.Icc (j + 1) (j + k)) :
    dividedDifference (fun y ↦ H y * knotProd t j k y) k (fun l : Fin (k + 1) ↦ t (i + l)) = 0 := by
  rw [(ht.comp_add_val i (k + 1)).dividedDifference_congr (g := fun _ ↦ 0) fun p r hr ↦ ?_,
    dividedDifference_const, ite_self]
  have hrk : r ≤ k := by simpa [Nat.lt_succ_iff] using hr.trans_le (card_le_univ _)
  have hHr : ContDiffAt ℝ r H (t (i + p)) := (hH p).of_le (by exact_mod_cast hrk)
  by_cases hp : t (i + p) ∈ s
  · exact hs.iteratedDeriv_eq_of_eqOn (by fun_prop) contDiffAt_const
      (fun y hy ↦ by simp only [h0 y hy, zero_mul]) hp
  · -- By `hi`, the knot `t (i + p)` occurs at least as often among `t (j + 1), …, t (j + k)`.
    have hcard := hr.trans_le <| card_le_card_of_injOn (fun l : Fin (k + 1) ↦ i + l - j)
      (t := {l ∈ Finset.Icc 1 k | t (j + l) = t (i + p)}) (fun l hl ↦ by
        grind [Nat.add_sub_of_le]) fun l hl l' hl' h ↦ by grind
    obtain ⟨l, hl⟩ := card_pos.1 (r.zero_le.trans_lt hcard)
    simpa only [prod_pow_card_filter_eq_prod_comp fun _ ↦ mem_image_of_mem fun l ↦ t (j + l),
      knotProd, smul_eq_mul, mul_comm (H _), iteratedDeriv_fun_const_zero] using
      iteratedDeriv_prod_pow_sub_smul_eq_zero ((Finset.Icc 1 k).image fun l ↦ t (j + l))
        (fun b ↦ #{l ∈ Finset.Icc 1 k | t (j + l) = b}) (mem_image.2 ⟨l, mem_filter.1 hl⟩) hHr hcard

private theorem _root_.Monotone.dividedDifference_transition_mul {t : ℕ → ℝ} (ht : Monotone t)
    (i j k : ℕ) {G : ℝ → ℝ} (hG : ∀ p : Fin (k + 1), ContDiffAt ℝ k G (t (i + p))) {U : Set ℝ}
    (hU : IsOpen U) (hiU : ∀ l ≤ k, t (i + l) ∈ U) (h0 : ∀ y ∈ U, y ≤ t j → G y = 0)
    (h1 : ∀ y ∈ U, t (j + k + 1) ≤ y → G y = 1) :
    dividedDifference (fun y ↦ G y * knotProd t j k y) k (fun l : Fin (k + 1) ↦ t (i + l)) =
      if i ≤ j then 0 else 1 := by
  split_ifs with hij
  · refine ht.dividedDifference_mul_prod_sub_eq_zero hG ((uniqueDiffOn_Iic (t j)).inter hU)
      (fun y hy ↦ h0 y hy.2 (Set.mem_Iic.1 hy.1)) fun l hl hs ↦ Finset.mem_Icc.2 ?_
    have := ht.reflect_lt (notMem_Iic.1 fun h ↦ hs ⟨h, hiU l hl⟩); omega
  · have hsplit : (fun y ↦ G y * knotProd t j k y) = fun y ↦
        knotProd t j k y + (G y - 1) * knotProd t j k y := funext fun y ↦ by ring
    rw [hsplit, dividedDifference_add _ (fun _ ↦ by fun_prop)
        (fun p ↦ ((hG p).sub contDiffAt_const).mul (by fun_prop)),
      ht.dividedDifference_mul_prod_sub_eq_zero (fun p ↦ (hG p).sub contDiffAt_const)
        ((uniqueDiffOn_Ici (t (j + k + 1))).inter hU)
        (fun y hy ↦ sub_eq_zero.2 (h1 y hy.2 (Set.mem_Ici.1 hy.1)))
        fun l hl hs ↦ Finset.mem_Icc.2 ?_, add_zero]
    · unfold knotProd; simp only [← Lagrange.eval_nodal (v := fun l ↦ t (j + l))]
      rw [dividedDifference_polynomial _ k (by simp [Lagrange.natDegree_nodal])
        (ht.comp_add_val i (k + 1))]
      simpa only [Lagrange.natDegree_nodal, Nat.card_Icc, Nat.add_sub_cancel] using
        (Lagrange.nodal_monic (s := Finset.Icc 1 k) (v := fun l ↦ t (j + l))).coeff_natDegree
    · have := ht.reflect_lt (notMem_Ici.1 fun h ↦ hs ⟨h, hiU l hl⟩); omega

/-- **Duality.** Let `t` be nondecreasing and `U` an open set containing `[t i, t (i+k+1)]`. Let `G`
be `C^(k+1)` on `U`, equal to `0` on `U ∩ (-∞, t j]` and to `1` on `U ∩ [t (j+k+1), ∞)`. Then the
integral of the `(k+1)`-st derivative of `G x * (x - t (j+1)) ⋯ (x - t (j+k))` against the B-spline
`bSpline t k i` is `k!` for `i = j` and `0` for `i ≠ j`. For `i = j` the values of `G` force
`t j < t (j+k+1)`; for `i ≠ j` the B-splines may be degenerate. -/
theorem _root_.Monotone.integral_iteratedDeriv_mul_bSpline {t : ℕ → ℝ} (ht : Monotone t)
    (k i j : ℕ) {G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hiU : Icc (t i) (t (i + k + 1)) ⊆ U)
    (hG : ContDiffOn ℝ (k + 1) G U) (h0 : ∀ y ∈ U, y ≤ t j → G y = 0)
    (h1 : ∀ y ∈ U, t (j + k + 1) ≤ y → G y = 1) :
    ∫ y, iteratedDeriv (k + 1) (fun x ↦ G x * ∏ l ∈ Finset.Icc 1 k, (x - t (j + l))) y *
      bSpline t k i y = if i = j then (k ! : ℝ) else 0 := by
  rcases (ht (by omega : i ≤ i + k + 1)).eq_or_lt with h | h
  · have hi := hiU (left_mem_Icc.2 h.le)
    have hij : i ≠ j := fun e ↦
      zero_ne_one ((h0 _ hi (e ▸ le_rfl)).symm.trans (h1 _ hi (e ▸ h.ge)))
    simp [bSpline_eq_zero_of_notMem ht k i (by simp [h]), hij]
  · have hstep := sub_mul_dividedDifference_succ_comp_add
      (fun x ↦ G x * ∏ l ∈ Finset.Icc 1 k, (x - t (j + l))) ht i k
    have htU (l : ℕ) (hl : i ≤ l) (hl' : l ≤ i + k + 1) : t l ∈ U := hiU (ht.mapsTo_Icc ⟨hl, hl'⟩)
    have hdd (i' : ℕ) (hi : i ≤ i') (hi' : i' ≤ i + 1) := ht.dividedDifference_transition_mul i' j k
      (fun _ ↦ (hG.contDiffAt (hU.mem_nhds (htU _ (by omega) (by omega)))).of_le
        (by exact_mod_cast k.le_succ)) hU (fun _ _ ↦ htU _ (by omega) (by omega)) h0 h1
    simp only [knotProd] at hdd
    rw [ht.dividedDifference_eq_integral_bSpline k i h _ hU hiU (hG.mul (by fun_prop)),
      hdd _ i.le_succ le_rfl, hdd _ le_rfl i.le_succ, intervalIntegral.integral_of_le h.le,
      ← integral_Ico_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [bSpline_eq_zero_of_notMem ht k i hx, mul_zero]] at hstep
    calc _ = (k ! : ℝ) * ((if i + 1 ≤ j then 0 else 1) - if i ≤ j then 0 else 1) := by
          rw [← hstep]; field_simp [(sub_pos.2 h).ne']
      _ = _ := by split_ifs <;> first | omega | simp

private theorem _root_.Monotone.abs_iteratedDeriv_transition_mul_le {t : ℕ → ℝ} (ht : Monotone t)
    {j k : ℕ} {G : ℝ → ℝ} {x K : ℝ} (hG : ContDiffAt ℝ (k + 1) G x)
    (hx : x ∈ Ioo (t j) (t (j + k + 1))) (hGb : ∀ m ≤ k, |iteratedDeriv (m + 1) G x| ≤
      K * m ! * (4 / (t (j + k + 1) - t j)) ^ (m + 1)) :
    |iteratedDeriv (k + 1) (fun y ↦ G y * knotProd t j k y) x| ≤
      K * 5 ^ (k + 1) * k ! / (t (j + k + 1) - t j) := by
  set h := t (j + k + 1) - t j
  have hh0 : 0 < h := sub_pos.2 (hx.1.trans hx.2)
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hGb 0 k.zero_le)) (by positivity)) (by positivity)
  have hroot (l : ℕ) (hl : l ∈ Finset.Icc 1 k) : ‖x - t (j + l)‖ ≤ h := by
    rw [← dist_eq_norm]
    exact Real.dist_le_of_mem_Icc (Ioo_subset_Icc_self hx) (ht.mapsTo_Icc ⟨by grind, by grind⟩)
  have hterm (m : ℕ) (hm : m ∈ Finset.range (k + 1)) :
      |((k + 1).choose (m + 1) : ℝ) * iteratedDeriv (m + 1) G x *
        iteratedDeriv (k + 1 - (m + 1)) (knotProd t j k) x| ≤
      K * k ! / h * (4 ^ (m + 1) * (k + 1).choose (m + 1)) := by
    have hm : m ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hφ : |iteratedDeriv (k - m) (knotProd t j k) x| ≤ k.descFactorial (k - m) * h ^ m := by
      unfold knotProd
      simpa only [Real.norm_eq_abs, Nat.card_Icc, Nat.add_sub_cancel, Nat.sub_sub_self hm] using
        (Finset.Icc 1 k).norm_iteratedDeriv_prod_sub_le _ hroot (k - m)
    have hf : m ! * k.descFactorial (k - m) = k ! := by
      simpa only [Nat.sub_sub_self hm] using Nat.factorial_mul_descFactorial (Nat.sub_le k m)
    rw [abs_mul, abs_mul, Nat.abs_cast, Nat.add_sub_add_right, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (hGb m hm) hφ (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq ?_
    rw [← hf, Nat.cast_mul, div_pow, pow_succ h]
    field_simp
  have hbinom : ∑ m ∈ Finset.range (k + 1), (4 ^ (m + 1) * (k + 1).choose (m + 1) : ℝ) ≤
      (4 + 1) ^ (k + 1) := by
    rw [add_pow, sum_range_succ' _ (k + 1)]; simp
  rw [iteratedDeriv_fun_mul hG (by fun_prop), sum_range_succ', Nat.sub_zero,
    iteratedDeriv_succ_knotProd, mul_zero, add_zero]
  grw [abs_sum_le_sum_abs, sum_le_sum hterm, ← mul_sum, hbinom]
  exact le_of_eq (by ring)

/-- **Local dual densities.** For nondecreasing knots and `t j < t (j+k+1)` there is a continuous
function `g`, zero outside `(t j, t (j+k+1))` and bounded by `(2k+3) 9^k / (t (j+k+1) - t j)`,
such that `∫ g * bSpline t k i` is `1` for `i = j` and `0` for every other `i`. -/
theorem _root_.Monotone.exists_dual_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) {j : ℕ}
    (hj : t j < t (j + k + 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∉ Ioo (t j) (t (j + k + 1)), g x = 0) ∧
      (∀ x, |g x| ≤ (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j)) ∧
      ∀ i, ∫ x, g x * bSpline t k i x = if i = j then 1 else 0 := by
  have := sub_pos.2 hj
  have hk : (0 : ℝ) < k ! := by positivity
  obtain ⟨G, hG, h0, h1, hGb⟩ := k.exists_contDiff_transition hj
  set ψ : ℝ → ℝ := fun y ↦ G y * knotProd t j k y
  have hψ : ContDiff ℝ (k + 1 : ℕ) ψ := by exact_mod_cast hG.mul (contDiff_knotProd t j k)
  have hout (x : ℝ) (hx : x ∉ Ioo (t j) (t (j + k + 1))) : iteratedDeriv (k + 1) ψ x = 0 := by
    rcases le_or_gt x (t j) with h | h
    · rw [(uniqueDiffOn_Iic (t j)).iteratedDeriv_eq_of_eqOn (g := fun _ ↦ 0) hψ.contDiffAt
        contDiffAt_const (fun y hy ↦ by simp only [ψ, h0 y (Set.mem_Iic.1 hy), zero_mul])
        (Set.mem_Iic.2 h), iteratedDeriv_fun_const_zero]
    · rw [(uniqueDiffOn_Ici (t (j + k + 1))).iteratedDeriv_eq_of_eqOn (g := knotProd t j k)
        hψ.contDiffAt (by fun_prop) (fun y hy ↦ by simp only [ψ, h1 y (Set.mem_Ici.1 hy), one_mul])
        (Set.mem_Ici.2 (not_lt.1 fun h' ↦ hx ⟨h, h'⟩)), iteratedDeriv_succ_knotProd]
  refine ⟨fun x ↦ iteratedDeriv (k + 1) ψ x / k !, ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun i ↦ ?_⟩
  · exact (hψ.continuous_iteratedDeriv _ le_rfl).div_const _
  · simp only [hout x hx, zero_div]
  · by_cases hx : x ∈ Ioo (t j) (t (j + k + 1))
    · rw [abs_div, Nat.abs_cast, div_le_iff₀ hk]
      refine (ht.abs_iteratedDeriv_transition_mul_le hG.contDiffAt hx fun m _ ↦ hGb m x hx).trans ?_
      have hpow : (3 / 2 : ℝ) ^ (k + 1) / 8 * 5 ^ (k + 1) ≤ 9 ^ k := by
        calc _ = (3 / 2 * 5 : ℝ) ^ k * (15 / 16) := by rw [mul_pow]; ring
          _ ≤ 9 ^ k := (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
            (by gcongr; norm_num)
      rw [div_mul_eq_mul_div _ _ (k ! : ℝ), mul_div_assoc _ _ (8 : ℝ), mul_assoc (2 * k + 3 : ℝ)]
      gcongr
    · simp only [hout x hx, zero_div, abs_zero]; positivity
  · simp only [div_mul_eq_mul_div, ψ, knotProd]
    rw [integral_div, ht.integral_iteratedDeriv_mul_bSpline k i j isOpen_univ (Set.subset_univ _)
      hG.contDiffOn (fun y _ ↦ h0 y) fun y _ ↦ h1 y]
    split_ifs <;> simp [hk.ne']

/-- **The coefficient bound for B-splines.** Let the knots be nondecreasing, `1 ≤ p ≤ ∞` and
`h = t (j+k+1) - t j > 0`. Then the seminorm of `c j` is at most `(2k+3) 9^k h^(-1/p)` times the
`Lᵖ` seminorm of `x ↦ ∑ i, bSpline t k i x • c i` on `[t j, t (j+k+1)]`, with `1/∞ = 0`. The
coefficients lie in any real seminormed space, and the other B-splines may be degenerate. -/
theorem _root_.Monotone.eNorm_coeff_le_eLpNorm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) {n : ℕ}
    (c : Fin n → E) {j : Fin n} (hj : t j < t (j + k + 1)) :
    ‖c j‖ₑ ≤ ((2 * k + 3) * 9 ^ k : ℝ≥0∞) * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
      eLpNorm (fun x ↦ ∑ i : Fin n, bSpline t k i x • c i) p
        (volume.restrict (Icc (t j) (t (j + k + 1)))) := by
  obtain ⟨g, hg, hg0, hgb, hgd⟩ := ht.exists_dual_bSpline k hj
  have hgn (x : ℝ) : ‖g x‖ ≤ (2 * k + 3) * 9 ^ k / (t (j + k + 1) - t j) := by
    simpa only [Real.norm_eq_abs] using hgb x
  -- A norming functional reduces the bound to an integral of real functions.
  obtain ⟨L, hL, hLj⟩ := exists_dual_vector'' ℝ (c j)
  set f : ℝ → E := fun x ↦ ∑ i : Fin n, bSpline t k i x • c i
  have hcoeff : ‖c j‖ = ∫ x in Icc (t j) (t (j + k + 1)), (g x • L) (f x) := by
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_apply, smul_eq_mul] at hLj ⊢
    rw [← hLj, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hg0 x fun hx' ↦ hx (Ioo_subset_Icc_self hx'), zero_mul]]
    simpa only [f, map_sum, map_smul, smul_eq_mul, mul_comm (L _)] using
      (integral_mul_sum_mul_of_biorthogonal (fun i ↦ L (c i))
        (fun i ↦ (integrable_bSpline t k i).bdd_mul hg.aestronglyMeasurable (.of_forall hgn))
        fun i ↦ by simpa only [Fin.val_inj] using hgd i).symm
  have hC : ENNReal.ofReal ((2 * k + 3) * 9 ^ k) = (2 * k + 3) * 9 ^ k := by
    exact_mod_cast ENNReal.ofReal_natCast ((2 * k + 3) * 9 ^ k)
  have hh := (ENNReal.ofReal_pos.2 (sub_pos.2 hj)).ne'
  rw [← eNorm_norm, hcoeff]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_enorm_apply_le_mul_eLpNorm
    (W := Set.univ) (.of_forall fun x _ ↦ (norm_smul_le (g x) L).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hL).trans (hgn x))) hp (by simp)).trans_eq ?_)
  rw [Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.ofReal_div_of_pos (sub_pos.2 hj), hC,
    one_div, sub_eq_add_neg (1 : ℝ), ENNReal.rpow_add _ _ hh ENNReal.ofReal_ne_top,
    ENNReal.rpow_one, ← mul_assoc, ENNReal.div_mul_cancel hh ENNReal.ofReal_ne_top]

/-- The coefficient bound for real splines: for nondecreasing knots, `1 ≤ p ≤ ∞`, `j < n` and
`h = t (j+k+1) - t j > 0`, the absolute value of `c j` is at most `(2k+3) 9^k h^(-1/p)` times the
`Lᵖ` seminorm of `∑ i < n, c i * bSpline t k i x` on `[t j, t (j+k+1)]`, with `1/∞ = 0`. -/
theorem _root_.Monotone.abs_coeff_le_eLpNorm {t : ℕ → ℝ} (ht : Monotone t) (k : ℕ) {n : ℕ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ℕ → ℝ) {j : ℕ} (hj : j < n) (hsupp : t j < t (j + k + 1)) :
    ENNReal.ofReal |c j| ≤
      ((2 * k + 3) * 9 ^ k : ℝ≥0∞) * ENNReal.ofReal (t (j + k + 1) - t j) ^ (-(p.toReal)⁻¹) *
        eLpNorm (fun x ↦ ∑ i ∈ Finset.range n, c i * bSpline t k i x) p
          (volume.restrict (Icc (t j) (t (j + k + 1)))) := by
  simpa only [Real.eNorm_eq_ofReal_abs, smul_eq_mul, mul_comm (c _), Finset.sum_range] using
    ht.eNorm_coeff_le_eLpNorm k hp (fun i : Fin n ↦ c i) (j := ⟨j, hj⟩) hsupp

/-- Nondegenerate B-splines are linearly independent in `Lᵖ` on any interval containing
their knot spans. The representatives `B i` need only agree almost everywhere. -/
theorem _root_.Monotone.linearIndependent_bSpline_of_ae_eq {t : ℕ → ℝ}
    {n k : ℕ} {a b : ℝ} (ht : Monotone t)
    (hs : ∀ i : Fin n, Icc (t i) (t (i + k + 1)) ⊆ Icc a b)
    (hnd : ∀ i : Fin n, t i < t (i + k + 1)) {p : ℝ≥0∞}
    {B : Fin n → Lp ℝ p (volume.restrict (Icc a b))}
    (hB : ∀ i, ⇑(B i) =ᵐ[volume.restrict (Icc a b)] bSpline t k i) :
    LinearIndependent ℝ B := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hz : (fun x ↦ ∑ i : Fin n, bSpline t k i x • c i) =ᵐ[volume.restrict (Icc a b)] 0 := by
    have he := Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ c i • B i)
    filter_upwards [he, Lp.eq_zero_iff_ae_eq_zero.mp hc,
      ae_all_iff.mpr (fun i ↦ Lp.coeFn_smul_ae_eq_of_ae_eq (c i) (hB i))] with x hx hx₀ h
    simpa only [h, Pi.smul_apply, smul_eq_mul, mul_comm (c _)] using hx.symm.trans hx₀
  have hj := ht.eNorm_coeff_le_eLpNorm k (p := 1) le_rfl c (hnd j)
  rw [eLpNorm_eq_zero_of_ae_zero (hz.filter_mono
    (ae_mono (Measure.restrict_mono (hs j) le_rfl))), mul_zero] at hj
  simpa using hj

end TauCeti
