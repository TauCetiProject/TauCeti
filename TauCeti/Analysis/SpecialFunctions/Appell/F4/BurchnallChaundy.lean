/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Series
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
public import TauCeti.Analysis.SpecialFunctions.Appell.F4.BurchnallChaundyCoeff
import TauCeti.Analysis.SpecialFunctions.Appell.Convergence
import TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion
public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Pfaff
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pochhammer
import TauCeti.Topology.Algebra.Order.Field

/-!
# The Burchnall–Chaundy expansion of Appell's F₄

On the polydisc ‖x‖ < 1/5, ‖y‖ < 1/5, the Burchnall–Chaundy expansion writes
𝐅₄(α, β; γ, γ′; x(1-y), y(1-x)) as a convergent series of products of Gauss hypergeometric
functions, one in x and one in y. It holds for all complex parameters in regularized form.
Two special choices of γ′ give a single product of Gauss functions and a reduction to Appell's
𝐅₁, respectively.

## Main results

* `Complex.hasSum_regularizedAppellF4_burchnallChaundy`: the expansion (DLMF 16.16.7).
* `Complex.regularizedAppellF4_reduction_16_16_6`: the reduction to a product of Gauss functions.
* `Complex.regularizedAppellF4_reduction_16_16_5_5`: the reduction to Appell's 𝐅₁.

## References

* J. L. Burchnall and T. W. Chaundy, *Expansions of Appell's double hypergeometric functions*,
  Quart. J. Math. Oxford Ser. **11** (1940), 249–270.
* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, §3.12.
* NIST Digital Library of Mathematical Functions, §16.16, <https://dlmf.nist.gov/16.16>.
-/

public section

noncomputable section

open Finset
open scoped Nat

namespace Complex

private lemma mul_one_add_norm_lt {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    ‖x‖ * (1 + ‖y‖) < 1 / 4 := by
  rw [mem_appellF4Polydisc] at h
  calc ‖x‖ * (1 + ‖y‖) ≤ ‖x‖ * (6 / 5) := by gcongr; linarith [h.2]
    _ < (1 / 5) * (6 / 5) := by gcongr; exact h.1
    _ < 1 / 4 := by norm_num

private lemma abs_pair_mem_domain {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    (((‖x‖ * (1 + ‖y‖) : ℝ) : ℂ), ((‖y‖ * (1 + ‖x‖) : ℝ) : ℂ)) ∈ appellF4Domain := by
  have h' : (y, x) ∈ appellF4Polydisc := by
    rw [mem_appellF4Polydisc] at h ⊢
    exact ⟨h.2, h.1⟩
  have hb (u : ℝ) (hu : 0 ≤ u) (h4 : u < 1 / 4) : √‖(u : ℂ)‖ < 1 / 2 := by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg hu]
    have := Real.sqrt_lt_sqrt hu h4
    have e : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [e] at this
  rw [mem_appellF4Domain]
  have h1 := hb _ (by positivity) (mul_one_add_norm_lt h)
  have h2 := hb _ (by positivity) (mul_one_add_norm_lt h')
  dsimp only
  linarith

/-- The substitution (x, y) ↦ (x(1-y), y(1-x)) maps the polydisc of radius 1/5 into the domain of
convergence of 𝐅₄. -/
theorem appellF4Polydisc_mapsTo {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    (x * (1 - y), y * (1 - x)) ∈ appellF4Domain := by
  have H := abs_pair_mem_domain h
  rw [mem_appellF4Domain] at H ⊢
  dsimp only at H ⊢
  have h1 : ‖x * (1 - y)‖ ≤ ‖((‖x‖ * (1 + ‖y‖) : ℝ) : ℂ)‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    simpa using norm_sub_le (1 : ℂ) y
  have h2 : ‖y * (1 - x)‖ ≤ ‖((‖y‖ * (1 + ‖x‖) : ℝ) : ℂ)‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
    simpa using norm_sub_le (1 : ℂ) x
  exact (add_le_add (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2)).trans_lt H

private lemma expand_one_sub (z : ℂ) (n : ℕ) :
    (1 - z) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℂ) * (-z) ^ i := by
  rw [sub_eq_add_neg, add_comm (1 : ℂ) (-z), add_pow]
  simp [mul_comm]

private lemma expand_one_add_norm (z : ℂ) (n : ℕ) :
    (1 + ‖z‖) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * ‖z‖ ^ i := by
  rw [add_comm, add_pow]
  simp [mul_comm]

private lemma hasSum_sigma_of_summable_norm {α : Type*} {β : α → Type*}
    {f : (Σ a, β a) → ℂ} {g : α → ℂ} {s : ℂ}
    (hs : Summable fun p => ‖f p‖) (hf : ∀ a, HasSum (fun b => f ⟨a, b⟩) (g a))
    (hg : HasSum g s) : HasSum f s := by
  exact (hs.of_norm.hasSum.sigma hf).unique hg ▸ hs.of_norm.hasSum

private abbrev EL := Σ p : ℕ × ℕ, Fin (p.2 + 1) × Fin (p.1 + 1)
private abbrev CL := Σ p : ℕ × ℕ, Fin (p.1 + 1) × Fin (p.2 + 1)

private def leftExpanded (a b c c' x y : ℂ) (z : EL) : ℂ :=
  appellF4Coeff a b c c' z.1.1 z.1.2 *
    (x ^ z.1.1 * ((z.1.2.choose z.2.1 : ℂ) * (-x) ^ (z.2.1 : ℕ))) *
    (y ^ z.1.2 * ((z.1.1.choose z.2.2 : ℂ) * (-y) ^ (z.2.2 : ℕ)))

private def leftCollected (a b c c' x y : ℂ) (z : CL) : ℂ :=
  (-1 : ℂ) ^ ((z.1.1 - z.2.1) + (z.1.2 - z.2.2)) *
    (z.2.2 : ℕ).choose (z.1.1 - z.2.1) * (z.2.1 : ℕ).choose (z.1.2 - z.2.2) *
    appellF4Coeff a b c c' z.2.1 z.2.2 * x ^ z.1.1 * y ^ z.1.2

private lemma sum_fin_pair (m n : ℕ) {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) :
    ∑ p : Fin m × Fin n, f p.1 p.2 = ∑ i ∈ range m, ∑ j ∈ range n, f i j := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, f i j) m

private lemma hasSum_leftExpanded (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (leftExpanded a b c c' x y)
        (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) ∧
      Summable fun z => ‖leftExpanded a b c c' x y z‖ := by
  have hfiber (p : ℕ × ℕ) :
      HasSum (fun ij : Fin (p.2 + 1) × Fin (p.1 + 1) => leftExpanded a b c c' x y ⟨p, ij⟩)
        (appellF4Coeff a b c c' p.1 p.2 * (x * (1 - y)) ^ p.1 * (y * (1 - x)) ^ p.2) := by
    convert hasSum_fintype (fun ij : Fin (p.2 + 1) × Fin (p.1 + 1) =>
      leftExpanded a b c c' x y ⟨p, ij⟩) using 1
    dsimp only [leftExpanded]
    rw [sum_fin_pair (p.2 + 1) (p.1 + 1)
      (fun i j => appellF4Coeff a b c c' p.1 p.2 *
        (x ^ p.1 * ((p.2.choose i : ℂ) * (-x) ^ i)) *
        (y ^ p.2 * ((p.1.choose j : ℂ) * (-y) ^ j)))]
    rw [mul_pow, mul_pow, expand_one_sub, expand_one_sub]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hnorm (p : ℕ × ℕ) :
      ∑' ij : Fin (p.2 + 1) × Fin (p.1 + 1), ‖leftExpanded a b c c' x y ⟨p, ij⟩‖ =
      ‖appellF4Coeff a b c c' p.1 p.2 *
        ((‖x‖ * (1 + ‖y‖) : ℝ) : ℂ) ^ p.1 * ((‖y‖ * (1 + ‖x‖) : ℝ) : ℂ) ^ p.2‖ := by
    rw [tsum_fintype]
    dsimp only [leftExpanded]
    rw [sum_fin_pair (p.2 + 1) (p.1 + 1)
      (fun i j => ‖appellF4Coeff a b c c' p.1 p.2 *
        (x ^ p.1 * ((p.2.choose i : ℂ) * (-x) ^ i)) *
        (y ^ p.2 * ((p.1.choose j : ℂ) * (-y) ^ j))‖)]
    simp only [norm_mul, norm_pow, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y),
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖y‖),
      abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖)]
    rw [mul_pow, mul_pow, expand_one_add_norm, expand_one_add_norm]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  have hs : Summable fun z => ‖leftExpanded a b c c' x y z‖ := by
    refine (summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun _ => Summable.of_finite, ?_⟩
    simp_rw [hnorm]
    exact summable_norm_appellF4Coeff a b c c' (abs_pair_mem_domain h)
  refine ⟨hasSum_sigma_of_summable_norm hs hfiber ?_, hs⟩
  rw [regularizedAppellF4_def]
  exact (summable_norm_appellF4Coeff a b c c' (appellF4Polydisc_mapsTo h)).of_norm.hasSum

private def leftEmbed (z : EL) : CL :=
  ⟨(z.1.1 + z.2.1, z.1.2 + z.2.2), (⟨z.1.1, by dsimp; omega⟩, ⟨z.1.2, by dsimp; omega⟩)⟩

private lemma leftEmbed_injective : Function.Injective leftEmbed := by
  rintro ⟨⟨m, n⟩, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩ ⟨⟨m', n'⟩, ⟨⟨i', hi'⟩, ⟨j', hj'⟩⟩⟩ H
  have h1 := congrArg (fun z : CL => z.1.1) H
  have h2 := congrArg (fun z : CL => z.1.2) H
  have h3 := congrArg (fun z : CL => (z.2.1 : ℕ)) H
  have h4 := congrArg (fun z : CL => (z.2.2 : ℕ)) H
  dsimp [leftEmbed] at h1 h2 h3 h4
  subst_vars
  have : i = i' := by omega
  have : j = j' := by omega
  subst_vars
  rfl

private lemma hasSum_left_collected (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (fun p : ℕ × ℕ =>
      (∑ m ∈ range (p.1 + 1), ∑ n ∈ range (p.2 + 1),
        (-1 : ℂ) ^ ((p.1 - m) + (p.2 - n)) * (n.choose (p.1 - m) : ℂ) *
          (m.choose (p.2 - n) : ℂ) * appellF4Coeff a b c c' m n) * x ^ p.1 * y ^ p.2)
      (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
  have H := (hasSum_leftExpanded a b c c' h).1
  have HC : HasSum (leftCollected a b c c' x y)
      (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
    refine (leftEmbed_injective.hasSum_iff ?_).1 ?_
    · rintro ⟨⟨M, N⟩, ⟨⟨m, hm⟩, ⟨n, hn⟩⟩⟩ hz
      dsimp only at hm hn
      dsimp only [leftCollected]
      by_cases h1 : M - m ≤ n
      · by_cases h2 : N - n ≤ m
        · exfalso
          apply hz
          refine ⟨⟨(m, n), (⟨M - m, by dsimp; omega⟩, ⟨N - n, by dsimp; omega⟩)⟩, ?_⟩
          dsimp only [leftEmbed]
          have key : ∀ (M' N' : ℕ) (hm' : m < M' + 1) (hn' : n < N' + 1),
              M' = M → N' = N →
              (⟨(M', N'), (⟨m, hm'⟩, ⟨n, hn'⟩)⟩ : CL) =
                ⟨(M, N), (⟨m, hm⟩, ⟨n, hn⟩)⟩ := by
            intro M' N' hm' hn' eM eN
            subst eM eN
            rfl
          exact key _ _ _ _ (by omega) (by omega)
        · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h2)]
      · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h1)]
    · convert H using 1
      ext z
      dsimp only [Function.comp_apply, leftCollected, leftEmbed, leftExpanded]
      simp only [Nat.add_sub_cancel_left, pow_add]
      rw [show -x = (-1 : ℂ) * x by ring, show -y = (-1 : ℂ) * y by ring, mul_pow, mul_pow]
      ring
  refine HC.sigma fun p => ?_
  convert hasSum_fintype (fun mn : Fin (p.1 + 1) × Fin (p.2 + 1) =>
    leftCollected a b c c' x y ⟨p, mn⟩) using 1
  dsimp only [leftCollected]
  rw [sum_fin_pair (p.1 + 1) (p.2 + 1)
    (fun m n => (-1 : ℂ) ^ ((p.1 - m) + (p.2 - n)) * (n.choose (p.1 - m) : ℂ) *
      (m.choose (p.2 - n) : ℂ) * appellF4Coeff a b c c' m n * x ^ p.1 * y ^ p.2)]
  simp only [sum_mul]

private def bcw (a b c c' : ℂ) (k : ℕ) : ℂ :=
  (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
    (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ)

private def rc (a b c c' : ℂ) (k i j : ℕ) : ℂ :=
  bcw a b c c' k *
    (regularizedGaussHGFunSeries (a + k) (b + k) (c + k)).coeff i *
    (regularizedGaussHGFunSeries (a + k) (b + k) (c' + k)).coeff j

private def rt (a b c c' x y : ℂ) (z : ℕ × (ℕ × ℕ)) : ℂ :=
  rc a b c c' z.1 z.2.1 z.2.2 * x ^ (z.1 + z.2.1) * y ^ (z.1 + z.2.2)

private lemma exists_norm_rc_le (a b c c' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ k i j : ℕ,
      ‖rc a b c c' k i j‖ ≤
        C * σ ^ (4 * ((k + i) + (k + j))) * (2 : ℝ) ^ (k + i) * (2 : ℝ) ^ (k + j) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨A', hA0', hA''⟩ := TauCeti.exists_norm_ascPochhammer_eval_add_natCast_le a hσ
  obtain ⟨B', hB0', hB''⟩ := TauCeti.exists_norm_ascPochhammer_eval_add_natCast_le b hσ
  obtain ⟨D, hD, hD'⟩ := exists_norm_ascPochhammer_eval_le (a + b - c - c' + 1) hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  obtain ⟨G', hG0', hG''⟩ := exists_norm_inv_Gamma_add_natCast_le c' hσ
  refine ⟨A * A' * B * B' * D * G * G', by positivity, fun k i j => ?_⟩
  -- Combine the factors belonging to a along k + i and those belonging to b along k + j.
  have heq : rc a b c c' k i j =
      (ascPochhammer ℂ (k + i)).eval a * (ascPochhammer ℂ j).eval (a + k) *
      (ascPochhammer ℂ (k + j)).eval b * (ascPochhammer ℂ i).eval (b + k) *
      ((ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ)) *
      ((Gamma (c + ((k + i : ℕ) : ℂ)))⁻¹ / (i ! : ℂ)) *
      ((Gamma (c' + ((k + j : ℕ) : ℂ)))⁻¹ / (j ! : ℂ)) := by
    simp only [rc, bcw, coeff_regularizedGaussHGFunSeries]
    rw [TauCeti.ascPochhammer_add_eval a k i, TauCeti.ascPochhammer_add_eval b k j]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, add_assoc]
    ring
  rw [heq]
  -- Bound each factor separately; the remaining factorials are two binomial coefficients.
  simp only [norm_mul, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (A * σ ^ (k + i) * ((k + i)! : ℝ)) *
        (A' * σ ^ (k + j) * ((k + j)! : ℝ) / (k ! : ℝ)) *
        (B * σ ^ (k + j) * ((k + j)! : ℝ)) *
        (B' * σ ^ (k + i) * ((k + i)! : ℝ) / (k ! : ℝ)) *
        (D * σ ^ k * (k ! : ℝ) / (k ! : ℝ)) *
        ((G * σ ^ (k + i) / ((k + i)! : ℝ)) / (i ! : ℝ)) *
        ((G' * σ ^ (k + j) / ((k + j)! : ℝ)) / (j ! : ℝ)) := by
      gcongr
      · exact hA' _
      · exact hA'' _ _
      · exact hB' _
      · exact hB'' _ _
      · exact hD' _
      · exact hG' _
      · exact hG'' _
    _ = (A * A' * B * B' * D * G * G') *
        σ ^ (3 * ((k + i) + (k + j)) + k) *
        (((k + i).choose k : ℕ) : ℝ) * (((k + j).choose k : ℕ) : ℝ) := by
      have c1 : (((k + i).choose k : ℕ) : ℝ) * (k ! : ℝ) * (i ! : ℝ) = ((k + i)! : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k i)
        rw [Nat.add_sub_cancel_left] at this
        exact_mod_cast this
      have c2 : (((k + j).choose k : ℕ) : ℝ) * (k ! : ℝ) * (j ! : ℝ) = ((k + j)! : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
        rw [Nat.add_sub_cancel_left] at this
        exact_mod_cast this
      rw [← c1, ← c2]
      field_simp
      ring
    _ ≤ _ := by
      have c1 : (((k + i).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + i) := by
        exact_mod_cast Nat.choose_le_two_pow (k + i) k
      have c2 : (((k + j).choose k : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + j) := by
        exact_mod_cast Nat.choose_le_two_pow (k + j) k
      have he : 3 * ((k + i) + (k + j)) + k ≤ 4 * ((k + i) + (k + j)) := by omega
      have hp : σ ^ (3 * ((k + i) + (k + j)) + k) ≤
          σ ^ (4 * ((k + i) + (k + j))) := pow_le_pow_right₀ hσ.le he
      gcongr

private lemma summable_rt (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    Summable fun z => ‖rt a b c c' x y z‖ := by
  rw [mem_appellF4Polydisc] at h
  let m := max ‖x‖ ‖y‖
  have hm : 2 * m < 1 := by
    have : m < 1 / 5 := max_lt h.1 h.2
    linarith
  obtain ⟨σ, hσ, hσm⟩ := TauCeti.exists_one_lt_pow_mul_lt hm 4
  obtain ⟨C, hC, hC'⟩ := exists_norm_rc_le a b c c' hσ
  let r := σ ^ 4 * (2 * m)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr : r < 1 := hσm
  have hg : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr
  have hgn : Summable fun n : ℕ => ‖r ^ n‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _)] using hg
  have h2 := summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
    (g := fun n : ℕ => r ^ n) hgn hgn
  have h2n : Summable fun p : ℕ × ℕ => ‖r ^ p.1 * r ^ p.2‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 _)
      (pow_nonneg hr0 _))] using h2
  have h3 := summable_mul_of_summable_norm (f := fun n : ℕ => r ^ n)
    (g := fun p : ℕ × ℕ => r ^ p.1 * r ^ p.2) hgn h2n
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) (h3.mul_left C)
  rcases z with ⟨k, i, j⟩
  dsimp only [rt]
  simp only [norm_mul, norm_pow]
  have hx : ‖x‖ ≤ m := le_max_left _ _
  have hy : ‖y‖ ≤ m := le_max_right _ _
  have hr2 : r ^ 2 ≤ r := by nlinarith
  calc
    ‖rc a b c c' k i j‖ * ‖x‖ ^ (k + i) * ‖y‖ ^ (k + j)
      ≤ (C * σ ^ (4 * ((k + i) + (k + j))) * 2 ^ (k + i) * 2 ^ (k + j)) *
          m ^ (k + i) * m ^ (k + j) := by
        gcongr
        exact hC' k i j
    _ = C * ((r ^ 2) ^ k * (r ^ i * r ^ j)) := by
        dsimp [r]
        simp only [mul_pow, ← pow_mul, pow_add]
        ring_nf
    _ ≤ C * (r ^ k * (r ^ i * r ^ j)) := by gcongr

private lemma hasSum_rt_fiber (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc)
    (k : ℕ) :
    HasSum (fun p : ℕ × ℕ => rt a b c c' x y (k, p))
      (bcw a b c c' k * x ^ k * y ^ k *
        regularizedGaussHGFun (a + k) (b + k) (c + k) x *
        regularizedGaussHGFun (a + k) (b + k) (c' + k) y) := by
  rw [mem_appellF4Polydisc] at h
  have hx : ‖x‖ < 1 := by linarith [h.1]
  have hy : ‖y‖ < 1 := by linarith [h.2]
  have hp := tsum_mul_tsum_of_summable_norm
    (summable_norm_regularizedGaussHGFun (a + k) (b + k) (c + k) hx)
    (summable_norm_regularizedGaussHGFun (a + k) (b + k) (c' + k) hy)
  rw [(hasSum_regularizedGaussHGFun (a + k) (b + k) (c + k) hx).tsum_eq,
    (hasSum_regularizedGaussHGFun (a + k) (b + k) (c' + k) hy).tsum_eq] at hp
  have hs := summable_mul_of_summable_norm
    (summable_norm_regularizedGaussHGFun (a + k) (b + k) (c + k) hx)
    (summable_norm_regularizedGaussHGFun (a + k) (b + k) (c' + k) hy)
  have H := hs.hasSum.mul_left (bcw a b c c' k * x ^ k * y ^ k)
  rw [← hp] at H
  convert H using 1
  · ext p
    dsimp only [rt, rc]
    rw [pow_add, pow_add]
    ring
  · ring

/-- **The Burchnall–Chaundy expansion** (DLMF 16.16.7). For all complex parameters and
‖x‖, ‖y‖ < 1/5,
`𝐅₄(a, b; c, c′; x(1-y), y(1-x))` is the sum over k of
`(a)ₖ (b)ₖ (a+b-c-c′+1)ₖ / k! · xᵏ yᵏ · 𝐅(a+k, b+k; c+k; x) 𝐅(a+k, b+k; c′+k; y)`. -/
theorem hasSum_regularizedAppellF4_burchnallChaundy (a b c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (fun k : ℕ =>
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) * x ^ k * y ^ k *
        regularizedGaussHGFun (a + k) (b + k) (c + k) x *
        regularizedGaussHGFun (a + k) (b + k) (c' + k) y)
      (regularizedAppellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
  let T := ∑' z, rt a b c c' x y z
  have hs := (summable_rt a b c c' h).of_norm
  have HT : HasSum (rt a b c c' x y) T := hs.hasSum
  -- Reindex the absolutely convergent triple series by the exponents (M, N).
  let F : (ℕ × ℕ) × ℕ → ℂ := fun z =>
    if z.2 ≤ min z.1.1 z.1.2 then rt a b c c' x y (z.2, (z.1.1 - z.2, z.1.2 - z.2)) else 0
  let e : ℕ × (ℕ × ℕ) → (ℕ × ℕ) × ℕ := fun z => ((z.1 + z.2.1, z.1 + z.2.2), z.1)
  have he : Function.Injective e := by
    rintro ⟨k, i, j⟩ ⟨k', i', j'⟩ H
    simp only [e, Prod.mk.injEq] at H
    obtain ⟨⟨h1, h2⟩, h3⟩ := H
    subst h3
    simp only [Prod.mk.injEq, true_and]
    omega
  have HF : HasSum F T := by
    refine (he.hasSum_iff ?_).1 ?_
    · rintro ⟨⟨M, N⟩, k⟩ hz
      dsimp only [F]
      split_ifs with hk
      · exfalso
        apply hz
        refine ⟨(k, (M - k, N - k)), ?_⟩
        simp only [e, Prod.mk.injEq, and_true]
        omega
      · rfl
    · convert HT using 1
      ext z
      simp [F, e]
  have Hflat : HasSum (fun p : ℕ × ℕ =>
      (∑ k ∈ range (min p.1 p.2 + 1),
        (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) *
          ((ascPochhammer ℂ (p.1 - k)).eval (a + k) *
            (ascPochhammer ℂ (p.1 - k)).eval (b + k) /
            (Gamma (c + p.1) * ((p.1 - k)! : ℂ))) *
          ((ascPochhammer ℂ (p.2 - k)).eval (a + k) *
            (ascPochhammer ℂ (p.2 - k)).eval (b + k) /
            (Gamma (c' + p.2) * ((p.2 - k)! : ℂ)))) * x ^ p.1 * y ^ p.2) T := by
    refine HF.prod_fiberwise fun p => ?_
    have hzero : ∀ k ∉ range (min p.1 p.2 + 1), F (p, k) = 0 := by
      intro k hk
      simp only [mem_range] at hk
      simp only [F, ite_eq_right (show ¬ k ≤ min p.1 p.2 by omega)]
    suffices hs' : (∑ k ∈ range (min p.1 p.2 + 1),
        (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
          (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) *
          ((ascPochhammer ℂ (p.1 - k)).eval (a + k) *
            (ascPochhammer ℂ (p.1 - k)).eval (b + k) /
            (Gamma (c + p.1) * ((p.1 - k)! : ℂ))) *
          ((ascPochhammer ℂ (p.2 - k)).eval (a + k) *
            (ascPochhammer ℂ (p.2 - k)).eval (b + k) /
            (Gamma (c' + p.2) * ((p.2 - k)! : ℂ)))) * x ^ p.1 * y ^ p.2 =
        ∑ k ∈ range (min p.1 p.2 + 1), F (p, k) by
      rw [hs']
      exact hasSum_sum_of_ne_finset_zero hzero
    simp only [sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ min p.1 p.2 := Nat.lt_succ_iff.mp (mem_range.mp hk)
    dsimp only [F]
    rw [ite_eq_left hk']
    dsimp only [rt, rc, bcw]
    rw [coeff_regularizedGaussHGFunSeries, coeff_regularizedGaussHGFunSeries,
      Nat.add_sub_of_le (hk'.trans (min_le_left _ _)),
      Nat.add_sub_of_le (hk'.trans (min_le_right _ _))]
    simp only [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (hk'.trans (min_le_left _ _)),
      Nat.add_sub_of_le (hk'.trans (min_le_right _ _))]
    ring
  -- Compare coefficients with the expansion of F₄, then sum the triple series over k.
  have HL := hasSum_left_collected a b c c' h
  simp_rw [sum_choose_mul_appellF4Coeff a b c c'] at HL
  rw [HL.unique Hflat]
  exact HT.prod_fiberwise fun k => hasSum_rt_fiber a b c c' h k

/-- **DLMF 16.16.6**: when `c′ = a + b - c + 1`, Appell's 𝐅₄ reduces to a product of two
Gauss hypergeometric functions. -/
theorem regularizedAppellF4_reduction_16_16_6 (a b c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    regularizedAppellF4 a b c (a + b - c + 1) (x * (1 - y)) (y * (1 - x)) =
      regularizedGaussHGFun a b c x * regularizedGaussHGFun a b (a + b - c + 1) y := by
  have H := hasSum_regularizedAppellF4_burchnallChaundy a b c (a + b - c + 1) h
  have H0 : HasSum (fun k : ℕ =>
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - (a + b - c + 1) + 1) / (k ! : ℂ) *
        x ^ k * y ^ k *
        regularizedGaussHGFun (a + k) (b + k) (c + k) x *
        regularizedGaussHGFun (a + k) (b + k) (a + b - c + 1 + k) y)
      (regularizedGaussHGFun a b c x * regularizedGaussHGFun a b (a + b - c + 1) y) := by
    convert hasSum_single
      (f := fun k : ℕ =>
        (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - (a + b - c + 1) + 1) / (k ! : ℂ) *
        x ^ k * y ^ k *
        regularizedGaussHGFun (a + k) (b + k) (c + k) x *
        regularizedGaussHGFun (a + k) (b + k) (a + b - c + 1 + k) y) 0 ?_ using 1
    · simp
    · intro k hk
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [show a + b - c - (a + b - c + 1) + 1 = 0 by ring, ascPochhammer_succ_left]
      simp
  exact H.unique H0

private lemma cpow_neg_add_nat {z : ℂ} (hz : z ≠ 0) (a : ℂ) (k : ℕ) :
    z ^ (-(a + (k : ℂ))) = z ^ (-a) * (z⁻¹) ^ k := by
  rw [neg_add, cpow_add _ _ hz, cpow_neg z (k : ℂ), cpow_natCast, inv_pow]

private lemma transformed_mem_appellBidisc {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    (x / (x - 1), x * y / ((1 - x) * (1 - y))) ∈ appellBidisc := by
  rw [mem_appellF4Polydisc] at h
  have lx : 4 / 5 < ‖1 - x‖ := by
    have := norm_sub_norm_le (1 : ℂ) x
    simp only [norm_one] at this
    linarith
  have ly : 4 / 5 < ‖1 - y‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    simp only [norm_one] at this
    linarith
  rw [mem_appellBidisc]
  dsimp only
  constructor
  · rw [norm_div, norm_sub_rev, div_lt_one (by linarith)]
    linarith
  · rw [norm_div, norm_mul, norm_mul]
    apply (div_lt_one (by positivity)).2
    have p1 : ‖x‖ * ‖y‖ < (1 / 5) * (1 / 5) :=
      mul_lt_mul'' h.1 h.2 (norm_nonneg _) (norm_nonneg _)
    have p2 : (4 / 5 : ℝ) * (4 / 5) < ‖1 - x‖ * ‖1 - y‖ :=
      mul_lt_mul'' lx ly (by norm_num) (by norm_num)
    linarith

/-- **DLMF 16.16.5_5**: when `c′ = b`, Appell's 𝐅₄ reduces to Appell's 𝐅₁, for all complex
parameters. -/
theorem regularizedAppellF4_reduction_16_16_5_5 (a b c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    regularizedAppellF4 a b c b (x * (1 - y)) (y * (1 - x)) =
      (Gamma b)⁻¹ * (1 - x) ^ (-a) * (1 - y) ^ (-a) *
        regularizedAppellF1 a (c - b) (a - c + 1) c
          (x / (x - 1)) (x * y / ((1 - x) * (1 - y))) := by
  have H := hasSum_regularizedAppellF4_burchnallChaundy a b c b h
  have hd := transformed_mem_appellBidisc h
  have h' := mem_appellF4Polydisc.mp h
  have hx : ‖x‖ < 1 := by linarith [h'.1]
  have hy : ‖y‖ < 1 := by linarith [h'.2]
  have hx0 : 1 - x ≠ 0 := by
    intro he
    have : x = 1 := (sub_eq_zero.mp he).symm
    simp [this] at hx
  have hy0 : 1 - y ≠ 0 := by
    intro he
    have : y = 1 := (sub_eq_zero.mp he).symm
    simp [this] at hy
  rw [regularizedAppellF1_eq_series a (c - b) (a - c + 1) c hd]
  have F1 := (hasSum_regularizedAppellF1Series_fiber a (c - b) (a - c + 1) c hd).mul_left
    ((Gamma b)⁻¹ * (1 - x) ^ (-a) * (1 - y) ^ (-a))
  refine H.unique ?_
  convert F1 using 1
  ext k
  rw [regularizedGaussHGFun_eq_one_sub_cpow_neg_div_Gamma (a + k) (b + k) hy,
    regularizedGaussHGFun_pfaff_of_re_lt_half (a + k) (b + k) (c + k) hx (by
      have := re_le_norm x
      linarith [h'.1]),
    show (c + k) - (b + k) = c - b by ring,
    show a + b - c - b + 1 = a - c + 1 by ring,
    cpow_neg_add_nat hx0, cpow_neg_add_nat hy0,
    inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add b k]
  simp only [div_eq_mul_inv, mul_pow, mul_inv_rev]
  ring

private lemma gamma_mul_regularizedGaussHGFun_shift (a b : ℂ) {c : ℂ}
    (hc : ∀ m : ℕ, c ≠ -m) (k : ℕ) (z : ℂ) :
    Gamma c * regularizedGaussHGFun (a + k) (b + k) (c + k) z =
      ordinaryHypergeometric (a + k) (b + k) (c + k) z / (ascPochhammer ℂ k).eval c := by
  have hck : ∀ m : ℕ, c + k ≠ -m := by
    intro m hm
    apply hc (m + k)
    push_cast
    linear_combination hm
  have hp : (ascPochhammer ℂ k).eval c ≠ 0 := by
    rw [TauCeti.ascPochhammer_eval_eq_prod_range, prod_ne_zero_iff]
    intro j _ hj
    apply hc j
    linear_combination hj
  rw [← Gamma_mul_regularizedGaussHGFun hck,
    Gamma_add_natCast_eq_ascPochhammer_eval_mul hc k]
  field_simp

/-- The classical **Burchnall–Chaundy expansion** (DLMF 16.16.7), for lower parameters off the
poles of the Gamma function. -/
theorem hasSum_appellF4_burchnallChaundy (a b : ℂ) {c c' : ℂ}
    (hc : ∀ m : ℕ, c ≠ -m) (hc' : ∀ m : ℕ, c' ≠ -m) {x y : ℂ}
    (h : (x, y) ∈ appellF4Polydisc) :
    HasSum (fun k : ℕ =>
      (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) /
        ((k ! : ℂ) * (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ k).eval c') *
        x ^ k * y ^ k *
        ordinaryHypergeometric (a + k) (b + k) (c + k) x *
        ordinaryHypergeometric (a + k) (b + k) (c' + k) y)
      (appellF4 a b c c' (x * (1 - y)) (y * (1 - x))) := by
  have H := (hasSum_regularizedAppellF4_burchnallChaundy a b c c' h).mul_left (Gamma c * Gamma c')
  rw [appellF4_def]
  convert H using 1
  ext k
  calc
    _ = (ascPochhammer ℂ k).eval a * (ascPochhammer ℂ k).eval b *
        (ascPochhammer ℂ k).eval (a + b - c - c' + 1) / (k ! : ℂ) * x ^ k * y ^ k *
        (ordinaryHypergeometric (a + k) (b + k) (c + k) x / (ascPochhammer ℂ k).eval c) *
        (ordinaryHypergeometric (a + k) (b + k) (c' + k) y /
          (ascPochhammer ℂ k).eval c') := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [← gamma_mul_regularizedGaussHGFun_shift a b hc k x,
        ← gamma_mul_regularizedGaussHGFun_shift a b hc' k y]
      ring

/-- The classical form of **DLMF 16.16.6**: for `c` and `c′ = a + b - c + 1` off the poles of
the Gamma function, Appell's F₄ is a product of two Gauss hypergeometric functions. -/
theorem appellF4_reduction_16_16_6 (a b : ℂ) {c : ℂ} (hc : ∀ m : ℕ, c ≠ -m)
    (hc' : ∀ m : ℕ, a + b - c + 1 ≠ -m) {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    appellF4 a b c (a + b - c + 1) (x * (1 - y)) (y * (1 - x)) =
      ordinaryHypergeometric a b c x * ordinaryHypergeometric a b (a + b - c + 1) y := by
  rw [appellF4_def, regularizedAppellF4_reduction_16_16_6 a b c h,
    ← Gamma_mul_regularizedGaussHGFun hc, ← Gamma_mul_regularizedGaussHGFun hc']
  ring

/-- The classical form of **DLMF 16.16.5_5**: for `b` off the poles of the Gamma
function, Appell's F₄ reduces to Appell's F₁. -/
theorem appellF4_reduction_16_16_5_5 (a : ℂ) {b c : ℂ} (hb : ∀ m : ℕ, b ≠ -m)
    {x y : ℂ} (h : (x, y) ∈ appellF4Polydisc) :
    appellF4 a b c b (x * (1 - y)) (y * (1 - x)) =
      (1 - x) ^ (-a) * (1 - y) ^ (-a) *
        appellF1 a (c - b) (a - c + 1) c
          (x / (x - 1)) (x * y / ((1 - x) * (1 - y))) := by
  rw [appellF4_def, regularizedAppellF4_reduction_16_16_5_5 a b c h, appellF1_def]
  have := Gamma_ne_zero hb
  field_simp

end Complex
