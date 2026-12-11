/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Analysis.SpecialFunctions.Heun.Confluent
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The confluent Heun local solution as a limit of local Heun functions

When the singular point `a` of Heun's equation tends to `∞` with
`ε_H = −εa + o(a)`, `(αβ)_H = −αa + o(a)` and `q_H = −qa + o(a)`, while `γ` and `δ` stay fixed,
Heun's equation tends to the confluent Heun equation (DLMF 31.12.1) with parameters
`ε, α, q, γ, δ`. This file proves that the local solutions follow: the local Heun functions
`Hl(aₙ, qₙ; αₙ, βₙ, γ, δ; ·)` tend to `TauCeti.confluentHeunLocal ε α q γ δ` locally uniformly on
the unit disc.

## Main results

* `TauCeti.tendstoLocallyUniformlyOn_heunLocal_confluent`: the confluence limit.

## Implementation notes

Dividing the recurrence `Rⱼ cⱼ₊₁ = (Qⱼ + q) cⱼ − Pⱼ cⱼ₋₁` of the coefficients of `Hl` by `a`
writes the coefficients as a fixed recursion in the four parameters `s = 1/a`, `ε_H/a`,
`(αβ)_H/a`, `q_H/a`, with denominators `(j + 2)(j + 1 + γ)` independent of them; at the
parameters `(0, −ε, −α, −q)` this recursion is that of the confluent coefficients. So the
coefficients converge one by one. For `‖s‖ ≤ σ` and the other three parameters bounded, the ratio
`‖cⱼ₊₂‖ / max ‖cⱼ₊₁‖ ‖cⱼ‖` is at most `1 + 3σ` for all large `j`, uniformly; this gives a
geometric majorant `M (1 + 3σ)ʲ` uniform in `n`, and dominated convergence for series gives
uniform convergence on each disc `‖z‖ ≤ r < 1`. Junk values need no care: where `γ` is a
nonpositive integer both recursions divide by the same zero.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §2.7, (2.7.1)–(2.7.3), pp. 27–28.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, §8.5, p. 158.
* *NIST Digital Library of Mathematical Functions*, §31.12.
-/

public section

open Filter Metric
open scoped Topology

namespace TauCeti

/-- The coefficients of the local Heun function divided through by `a`, as a recursion in
`s = 1/a`, `e = ε_H/a`, `m = (αβ)_H/a` and `p = q_H/a`: `c₀ = 1`, `c₁ = p/γ` and
`c_{j+2} = (((j + 1)((j + γ)(s + 1) + δ + e) + p) c_{j+1}
  − (j² s + j(e − (1 − γ − δ)s) + m) cⱼ) / ((j + 2)(j + 1 + γ))`. -/
private noncomputable def confluenceCoeff (s e m p γ δ : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => p / γ
  | j + 2 =>
      ((((j : ℂ) + 1) * (((j : ℂ) + γ) * (s + 1) + δ + e) + p) * confluenceCoeff s e m p γ δ (j + 1)
        - ((j : ℂ) ^ 2 * s + j * (e - (1 - γ - δ) * s) + m) * confluenceCoeff s e m p γ δ j) /
        (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ))

/-- The defining recursion of `confluenceCoeff`. -/
private theorem confluenceCoeff_add_two (s e m p γ δ : ℂ) (j : ℕ) :
    confluenceCoeff s e m p γ δ (j + 2) =
      ((((j : ℂ) + 1) * (((j : ℂ) + γ) * (s + 1) + δ + e) + p) * confluenceCoeff s e m p γ δ (j + 1)
        - ((j : ℂ) ^ 2 * s + j * (e - (1 - γ - δ) * s) + m) * confluenceCoeff s e m p γ δ j) /
        (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ)) :=
  (rfl)

/-- For `a ≠ 0`, the coefficients of `Hl(a, q; α, β, γ, δ; ·)` are `confluenceCoeff` at
`(1/a, ε/a, αβ/a, q/a)`. -/
private theorem heunLocalCoeff_eq_confluenceCoeff {a q α β γ δ : ℂ} (ha : a ≠ 0) :
    ∀ j, heunLocalCoeff a q α β γ δ j =
      confluenceCoeff a⁻¹ (heunEps α β γ δ / a) (α * β / a) (q / a) γ δ j
  | 0 => by rw [heunLocalCoeff_zero]; rfl
  | 1 => by rw [heunLocalCoeff_one, ← div_div]; rfl
  | j + 2 => by
    rw [heunLocalCoeff_add_two, confluenceCoeff_add_two, ← heunLocalCoeff_eq_confluenceCoeff ha j,
      ← heunLocalCoeff_eq_confluenceCoeff ha (j + 1), heunR_def, heunQ_def, heunP_add_one,
      show a * ((((j + 1 : ℕ) : ℂ)) + 1) * (((j + 1 : ℕ) : ℂ) + γ) =
        (((j : ℂ) + 2) * ((j : ℂ) + 1 + γ)) * a by push_cast; ring, ← div_div, div_right_comm]
    congr 1
    rw [div_eq_iff ha]
    simp only [heunEps]
    field_simp
    push_cast
    ring

/-- The coefficients of the confluent local solution are `confluenceCoeff` at
`(0, −ε, −α, −q)`. -/
private theorem confluentHeunLocalCoeff_eq_confluenceCoeff (ε α q γ δ : ℂ) :
    ∀ j, confluentHeunLocalCoeff ε α q γ δ j = confluenceCoeff 0 (-ε) (-α) (-q) γ δ j
  | 0 => by rw [confluentHeunLocalCoeff_zero]; rfl
  | 1 => by rw [confluentHeunLocalCoeff_one]; rfl
  | j + 2 => by
    rw [confluentHeunLocalCoeff_add_two, confluenceCoeff_add_two,
      confluentHeunLocalCoeff_eq_confluenceCoeff ε α q γ δ j,
      confluentHeunLocalCoeff_eq_confluenceCoeff ε α q γ δ (j + 1)]
    congr 1
    ring

/-- Each coefficient `confluenceCoeff s e m p γ δ j` is continuous in `(s, e, m, p)`. -/
private theorem tendsto_confluenceCoeff {ι : Type*} {l : Filter ι} {s e m p : ι → ℂ}
    {s₀ e₀ m₀ p₀ : ℂ} (hs : Tendsto s l (𝓝 s₀)) (he : Tendsto e l (𝓝 e₀))
    (hm : Tendsto m l (𝓝 m₀)) (hp : Tendsto p l (𝓝 p₀)) (γ δ : ℂ) :
    ∀ j, Tendsto (fun i ↦ confluenceCoeff (s i) (e i) (m i) (p i) γ δ j) l
      (𝓝 (confluenceCoeff s₀ e₀ m₀ p₀ γ δ j))
  | 0 => tendsto_const_nhds
  | 1 => hp.div_const γ
  | j + 2 => by
    simp only [confluenceCoeff_add_two]
    refine Tendsto.div_const (Tendsto.sub (Tendsto.mul ?_
      (tendsto_confluenceCoeff hs he hm hp γ δ (j + 1))) (Tendsto.mul ?_
      (tendsto_confluenceCoeff hs he hm hp γ δ j))) _
    · exact (tendsto_const_nhds.mul (((tendsto_const_nhds.mul (hs.add tendsto_const_nhds)).add
        tendsto_const_nhds).add he)).add hp
    · exact ((tendsto_const_nhds.mul hs).add
        (tendsto_const_nhds.mul (he.sub (tendsto_const_nhds.mul hs)))).add hm

/-- The numerators of the ratio bound for `confluenceCoeff`: with `‖s‖ ≤ σ ≤ 1`,
`‖e‖, ‖m‖, ‖p‖ ≤ L` and `K ≤ σT`, the two remainders `X`, `Y` of
`c_{j+2} = ((j + 1)(s + 1)/(j + 2) + X/D) c_{j+1} − (s + Y/D) cⱼ` satisfy
`‖X‖ + ‖Y‖ ≤ (j + 2) σT`. -/
private theorem norm_add_norm_le_confluence {s e m p γ δ : ℂ} {σ L T : ℝ} (hσ1 : σ ≤ 1)
    (hs : ‖s‖ ≤ σ) (he : ‖e‖ ≤ L) (hm : ‖m‖ ≤ L) (hp : ‖p‖ ≤ L) (j : ℕ)
    (hj : 2 + ‖δ‖ + 4 * L + ‖3 + γ‖ + ‖1 + γ‖ + ‖1 - γ - δ‖ ≤ σ * T) :
    ‖-(((j : ℂ) + 1) * (s + 1)) + ((j : ℂ) + 1) * (δ + e) + p‖ +
      ‖-(s * ((j : ℂ) * (3 + γ) + 2 * (1 + γ))) + (j : ℂ) * (e - (1 - γ - δ) * s) + m‖ ≤
        (j + 2) * (σ * T) := by
  have hσ : 0 ≤ σ := (norm_nonneg s).trans hs
  have hj1 : ‖(j : ℂ) + 1‖ = j + 1 := by
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
  have hX : ‖-(((j : ℂ) + 1) * (s + 1)) + ((j : ℂ) + 1) * (δ + e) + p‖ ≤
      (j + 1) * (σ + 1) + (j + 1) * (‖δ‖ + L) + L := by
    refine norm_add₃_le.trans ?_
    rw [norm_neg, norm_mul, norm_mul, hj1]
    gcongr
    · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · exact (norm_add_le _ _).trans (by linarith)
  have hY : ‖-(s * ((j : ℂ) * (3 + γ) + 2 * (1 + γ))) + (j : ℂ) * (e - (1 - γ - δ) * s) + m‖ ≤
      σ * (j * ‖3 + γ‖ + 2 * ‖1 + γ‖) + j * (L + ‖1 - γ - δ‖ * σ) + L := by
    refine norm_add₃_le.trans ?_
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_natCast]
    gcongr
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      gcongr
  refine (add_le_add hX hY).trans ((le_trans ?_ (mul_le_mul_of_nonneg_left hj
    (by positivity : (0 : ℝ) ≤ j + 2))))
  have h1 : σ * (j * ‖3 + γ‖) ≤ (j + 2) * ‖3 + γ‖ := by
    nlinarith [norm_nonneg (3 + γ), mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      (norm_nonneg (3 + γ))]
  have h2 : σ * (2 * ‖1 + γ‖) ≤ (j + 2) * ‖1 + γ‖ := by nlinarith [norm_nonneg (1 + γ)]
  have h3 : j * (‖1 - γ - δ‖ * σ) ≤ (j + 2) * ‖1 - γ - δ‖ := by
    nlinarith [norm_nonneg (1 - γ - δ), mul_nonneg (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      (norm_nonneg (1 - γ - δ))]
  nlinarith [norm_nonneg δ, (norm_nonneg e).trans he]

/-- The ratio bound for `confluenceCoeff`: if `‖s‖ ≤ σ ≤ 1`, `‖e‖, ‖m‖, ‖p‖ ≤ L` and `‖j + 1 + γ‖`
is large compared with `1/σ`, then `‖c_{j+2}‖ ≤ (1 + 3σ) max ‖c_{j+1}‖ ‖cⱼ‖`. -/
private theorem norm_confluenceCoeff_add_two_le {s e m p γ δ : ℂ} {σ L : ℝ} (hσ1 : σ ≤ 1)
    (hs : ‖s‖ ≤ σ) (he : ‖e‖ ≤ L) (hm : ‖m‖ ≤ L) (hp : ‖p‖ ≤ L) {j : ℕ}
    (hj : 2 + ‖δ‖ + 4 * L + ‖3 + γ‖ + ‖1 + γ‖ + ‖1 - γ - δ‖ ≤ σ * ‖(j : ℂ) + 1 + γ‖) :
    ‖confluenceCoeff s e m p γ δ (j + 2)‖ ≤ (1 + 3 * σ) *
      max ‖confluenceCoeff s e m p γ δ (j + 1)‖ ‖confluenceCoeff s e m p γ δ j‖ := by
  set T := ‖(j : ℂ) + 1 + γ‖
  set c₁ := confluenceCoeff s e m p γ δ (j + 1)
  set c₀ := confluenceCoeff s e m p γ δ j
  have hσ : 0 ≤ σ := (norm_nonneg s).trans hs
  have hσT : 0 < σ * T := by
    linarith [norm_nonneg δ, norm_nonneg (3 + γ), norm_nonneg (1 + γ), norm_nonneg (1 - γ - δ),
      (norm_nonneg e).trans he]
  have hT : 0 < T := pos_of_mul_pos_right hσT hσ
  have hγ : (j : ℂ) + 1 + γ ≠ 0 := norm_ne_zero_iff.1 hT.ne'
  have hj2 : ‖(j : ℂ) + 2‖ = j + 2 := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
  have hj2' : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (j + 1).succ_ne_zero
  set X := -(((j : ℂ) + 1) * (s + 1)) + ((j : ℂ) + 1) * (δ + e) + p
  set Y := -(s * ((j : ℂ) * (3 + γ) + 2 * (1 + γ))) + (j : ℂ) * (e - (1 - γ - δ) * s) + m
  set D := ((j : ℂ) + 2) * ((j : ℂ) + 1 + γ)
  have hc : confluenceCoeff s e m p γ δ (j + 2) =
      (((j : ℂ) + 1) * (s + 1) / ((j : ℂ) + 2) + X / D) * c₁ - (s + Y / D) * c₀ := by
    rw [confluenceCoeff_add_two]
    simp only [X, Y, D]
    field_simp
    ring
  have hA : ‖((j : ℂ) + 1) * (s + 1) / ((j : ℂ) + 2)‖ ≤ σ + 1 := by
    rw [norm_div, norm_mul, hj2, div_le_iff₀ (by positivity), ← Nat.cast_add_one,
      Complex.norm_natCast, Nat.cast_add_one]
    have : ‖s + 1‖ ≤ σ + 1 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    nlinarith
  have hfrac : ‖X / D‖ + ‖Y / D‖ ≤ σ := by
    rw [norm_div, norm_div, norm_mul, hj2, ← add_div, div_le_iff₀ (by positivity)]
    linarith [norm_add_norm_le_confluence hσ1 hs he hm hp j hj]
  rw [hc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (le_max_left ‖c₁‖ ‖c₀‖) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (le_max_right ‖c₁‖ ‖c₀‖) (norm_nonneg _))).trans ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (le_max_of_le_left (norm_nonneg _))
  linarith [norm_add_le (((j : ℂ) + 1) * (s + 1) / ((j : ℂ) + 2)) (X / D), norm_add_le s (Y / D)]

/-- The geometric majorant for `confluenceCoeff`: under the bounds of
`norm_confluenceCoeff_add_two_le` for all `j ≥ J`, if `‖cₖ‖ ≤ M` for `k ≤ J + 1` then
`‖cⱼ‖ ≤ M (1 + 3σ)ʲ` for all `j`. -/
private theorem norm_confluenceCoeff_le {s e m p γ δ : ℂ} {σ L M : ℝ} (hσ1 : σ ≤ 1)
    (hs : ‖s‖ ≤ σ) (he : ‖e‖ ≤ L) (hm : ‖m‖ ≤ L) (hp : ‖p‖ ≤ L) {J : ℕ}
    (hJ : ∀ j, J ≤ j →
      2 + ‖δ‖ + 4 * L + ‖3 + γ‖ + ‖1 + γ‖ + ‖1 - γ - δ‖ ≤ σ * ‖(j : ℂ) + 1 + γ‖)
    (hM : ∀ k ≤ J + 1, ‖confluenceCoeff s e m p γ δ k‖ ≤ M) :
    ∀ j, ‖confluenceCoeff s e m p γ δ j‖ ≤ M * (1 + 3 * σ) ^ j
  | 0 => by simpa using hM 0 (Nat.zero_le _)
  | 1 => (hM 1 (by omega)).trans (le_mul_of_one_le_right ((norm_nonneg _).trans
      (hM 0 (Nat.zero_le _))) (by linarith [(norm_nonneg s).trans hs]))
  | j + 2 => by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Nat.zero_le _))
    have hρ : 1 ≤ 1 + 3 * σ := by linarith [(norm_nonneg s).trans hs]
    by_cases hj : j + 2 ≤ J + 1
    · exact (hM _ hj).trans (le_mul_of_one_le_right hM0 (one_le_pow₀ hρ))
    have h1 := norm_confluenceCoeff_le hσ1 hs he hm hp hJ hM (j + 1)
    have h0 := (norm_confluenceCoeff_le hσ1 hs he hm hp hJ hM j).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρ (Nat.le_succ j)) hM0)
    calc _ ≤ (1 + 3 * σ) * (M * (1 + 3 * σ) ^ (j + 1)) :=
          (norm_confluenceCoeff_add_two_le hσ1 hs he hm hp (hJ j (by omega))).trans
            (mul_le_mul_of_nonneg_left (max_le h1 h0) (by linarith))
      _ = M * (1 + 3 * σ) ^ (j + 2) := by ring

/-- A geometric majorant for `confluenceCoeff`, uniform near parameters `(0, e₀, m₀, p₀)`: for
`0 < r < 1` there are `M ≥ 0` and `ρ ≥ 0` with `ρr < 1` such that `‖cⱼ‖ ≤ M ρʲ` for all `j`, at the
limit parameters and eventually along the sequence. -/
private theorem exists_majorant_confluenceCoeff {ι : Type*} {l : Filter ι} {s e m p : ι → ℂ}
    {e₀ m₀ p₀ : ℂ} (hs : Tendsto s l (𝓝 0)) (he : Tendsto e l (𝓝 e₀))
    (hm : Tendsto m l (𝓝 m₀)) (hp : Tendsto p l (𝓝 p₀)) (γ δ : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∃ M ρ : ℝ, 0 ≤ M ∧ 0 ≤ ρ ∧ ρ * r < 1 ∧
      (∀ᶠ n in l, ∀ j, ‖confluenceCoeff (s n) (e n) (m n) (p n) γ δ j‖ ≤ M * ρ ^ j) ∧
      ∀ j, ‖confluenceCoeff 0 e₀ m₀ p₀ γ δ j‖ ≤ M * ρ ^ j := by
  set c₀ := confluenceCoeff 0 e₀ m₀ p₀ γ δ
  set σ := min 1 ((r⁻¹ - 1) / 6)
  have hr' : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
  have hσ0 : 0 < σ := lt_min one_pos (by linarith)
  set L := ‖e₀‖ + ‖m₀‖ + ‖p₀‖ + 1
  have hL : ‖e₀‖ < L ∧ ‖m₀‖ < L ∧ ‖p₀‖ < L := by
    refine ⟨?_, ?_, ?_⟩ <;> linarith [norm_nonneg e₀, norm_nonneg m₀, norm_nonneg p₀]
  set K := 2 + ‖δ‖ + 4 * L + ‖3 + γ‖ + ‖1 + γ‖ + ‖1 - γ - δ‖
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ j, J ≤ j → K ≤ σ * ‖(j : ℂ) + 1 + γ‖ := by
    obtain ⟨J, hJ⟩ := exists_nat_ge (K / σ + ‖γ‖)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 : ‖(j : ℂ) + 1‖ ≤ ‖(j : ℂ) + 1 + γ‖ + ‖γ‖ := by
      simpa using norm_sub_le ((j : ℂ) + 1 + γ) γ
    rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one] at h1
    have h2 : (J : ℝ) ≤ j := by exact_mod_cast hj
    rw [← div_le_iff₀' hσ0]
    push_cast at h1
    linarith
  set M := ∑ k ∈ Finset.range (J + 2), (‖c₀ k‖ + 1)
  have hM : ∀ k ≤ J + 1, ‖c₀ k‖ + 1 ≤ M := fun k hk ↦ Finset.single_le_sum
    (f := fun k ↦ ‖c₀ k‖ + 1) (fun k _ ↦ by positivity) (Finset.mem_range.2 (by omega))
  refine ⟨M, 1 + 3 * σ, Finset.sum_nonneg fun k _ ↦ by positivity, by positivity, ?_, ?_,
    norm_confluenceCoeff_le (min_le_left _ _) (by rw [norm_zero]; exact hσ0.le) hL.1.le hL.2.1.le
      hL.2.2.le hJ fun k hk ↦ (le_add_of_nonneg_right zero_le_one).trans (hM k hk)⟩
  · have h1 : σ ≤ (r⁻¹ - 1) / 6 := min_le_right _ _
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    nlinarith
  · have hc := tendsto_confluenceCoeff hs he hm hp γ δ
    filter_upwards [hs.norm.eventually (eventually_lt_nhds (by rwa [norm_zero])),
      he.norm.eventually (eventually_lt_nhds hL.1), hm.norm.eventually (eventually_lt_nhds hL.2.1),
      hp.norm.eventually (eventually_lt_nhds hL.2.2),
      (eventually_all_finset (Finset.range (J + 2))).2 fun k _ ↦
        (hc k).norm.eventually (eventually_lt_nhds (lt_add_one ‖c₀ k‖))]
      with n h1 h2 h3 h4 h5
    exact norm_confluenceCoeff_le (min_le_left _ _) h1.le h2.le h3.le h4.le hJ fun k hk ↦
      (h5 k (Finset.mem_range.2 (by omega))).le.trans (hM k hk)

/-- The sums `∑ cⱼ zʲ` of `confluenceCoeff` converge uniformly on `‖z‖ ≤ r < 1` as the parameters
tend to `(0, e₀, m₀, p₀)`. -/
private theorem tendstoUniformlyOn_tsum_confluenceCoeff {ι : Type*} {l : Filter ι}
    {s e m p : ι → ℂ} {e₀ m₀ p₀ : ℂ} (hs : Tendsto s l (𝓝 0)) (he : Tendsto e l (𝓝 e₀))
    (hm : Tendsto m l (𝓝 m₀)) (hp : Tendsto p l (𝓝 p₀)) (γ δ : ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    TendstoUniformlyOn (fun n z ↦ ∑' j, confluenceCoeff (s n) (e n) (m n) (p n) γ δ j * z ^ j)
      (fun z ↦ ∑' j, confluenceCoeff 0 e₀ m₀ p₀ γ δ j * z ^ j) l (closedBall 0 r) := by
  obtain ⟨M, ρ, hM0, hρ0, hρr, hmaj, hmaj₀⟩ :=
    exists_majorant_confluenceCoeff hs he hm hp γ δ hr0 hr1
  have hc := tendsto_confluenceCoeff hs he hm hp γ δ
  set c := fun n j ↦ confluenceCoeff (s n) (e n) (m n) (p n) γ δ j
  set c₀ := confluenceCoeff 0 e₀ m₀ p₀ γ δ
  set g : ℕ → ℝ := fun j ↦ 2 * M * (ρ * r) ^ j
  have hg : Summable g := (summable_geometric_of_lt_one (by positivity) hρr).mul_left _
  have hdiff : ∀ n, (∀ j, ‖c n j‖ ≤ M * ρ ^ j) → ∀ j, ‖c₀ j - c n j‖ * r ^ j ≤ g j :=
    fun n hn j ↦ by
      have := (norm_sub_le (c₀ j) (c n j)).trans (add_le_add (hmaj₀ j) (hn j))
      calc _ ≤ (M * ρ ^ j + M * ρ ^ j) * r ^ j := by gcongr
        _ = g j := by simp only [g, mul_pow]; ring
  have hS : Tendsto (fun n ↦ ∑' j, ‖c₀ j - c n j‖ * r ^ j) l (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (f := fun n j ↦ ‖c₀ j - c n j‖ * r ^ j)
      (g := fun _ ↦ 0) hg (fun j ↦ by
        simpa using (((tendsto_const_nhds (x := c₀ j)).sub (hc j)).norm.mul_const (r ^ j)))
      (hmaj.mono fun n hn j ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact hdiff n hn j)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  filter_upwards [hmaj, hS.eventually (eventually_lt_nhds hη)] with n hn hSn z hz
  have hz' : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 hz
  have hterm : ∀ b : ℕ → ℂ, (∀ j, ‖b j‖ ≤ M * ρ ^ j) → Summable (fun j ↦ b j * z ^ j) :=
    fun b hb ↦ Summable.of_norm_bounded hg fun j ↦ by
      rw [norm_mul, norm_pow]
      calc _ ≤ M * ρ ^ j * r ^ j :=
            mul_le_mul (hb j) (pow_le_pow_left₀ (norm_nonneg _) hz' j) (by positivity)
              (by positivity)
        _ ≤ g j := by
          simp only [g, mul_pow]
          have : 0 ≤ M * (ρ ^ j * r ^ j) := by positivity
          nlinarith
  rw [dist_eq_norm, ← (hterm c₀ hmaj₀).tsum_sub (hterm (c n) hn)]
  refine lt_of_le_of_lt (tsum_of_norm_bounded (Summable.of_nonneg_of_le (fun j ↦ by positivity)
    (hdiff n hn) hg).hasSum fun j ↦ ?_) hSn
  rw [← sub_mul, norm_mul, norm_pow]
  gcongr

/-- **The confluence limit** (Ronveaux Part A, §2.7, (2.7.1)–(2.7.3)). Let `‖aₙ‖ → ∞` with
`εₙ/aₙ → −ε`, `αₙβₙ/aₙ → −α` and `qₙ/aₙ → −q`, where `εₙ = αₙ + βₙ + 1 − γ − δ`, along any
filter. Then `Hl(aₙ, qₙ; αₙ, βₙ, γ, δ; ·)` tends to the confluent local solution
`confluentHeunLocal ε α q γ δ` locally uniformly on the unit disc. -/
theorem tendstoLocallyUniformlyOn_heunLocal_confluent {ι : Type*} {l : Filter ι}
    {ε α q γ δ : ℂ} {aₙ qₙ αₙ βₙ : ι → ℂ} (ha : Tendsto (fun n ↦ ‖aₙ n‖) l atTop)
    (hε : Tendsto (fun n ↦ heunEps (αₙ n) (βₙ n) γ δ / aₙ n) l (𝓝 (-ε)))
    (hα : Tendsto (fun n ↦ αₙ n * βₙ n / aₙ n) l (𝓝 (-α)))
    (hq : Tendsto (fun n ↦ qₙ n / aₙ n) l (𝓝 (-q))) :
    TendstoLocallyUniformlyOn (fun n z ↦ heunLocal (aₙ n) (qₙ n) (αₙ n) (βₙ n) γ δ z)
      (confluentHeunLocal ε α q γ δ) l (ball 0 1) := by
  have hev : ∀ᶠ n in l, aₙ n ≠ 0 := (ha.eventually_ge_atTop 1).mono fun n hn h ↦ by
    rw [h, norm_zero] at hn
    linarith
  have hs : Tendsto (fun n ↦ (aₙ n)⁻¹) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact ha.inv_tendsto_atTop.congr fun n ↦ (norm_inv (aₙ n)).symm
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx ↦ ?_
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.1 hx
  refine ⟨closedBall 0 ((‖x‖ + 1) / 2), mem_nhdsWithin_of_mem_nhds
    (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (by linarith))), ?_⟩
  refine ((tendstoUniformlyOn_tsum_confluenceCoeff hs hε hα hq γ δ (by positivity)
    (by linarith)).congr (hev.mono fun n han z _ ↦ ?_)).congr_right fun z _ ↦ ?_
  · simp only [heunLocal_def, heunLocalCoeff_eq_confluenceCoeff han]
  · simp only [confluentHeunLocal_def, confluentHeunLocalCoeff_eq_confluenceCoeff]

end TauCeti
