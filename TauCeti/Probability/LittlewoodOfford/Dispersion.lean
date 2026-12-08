/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import TauCeti.Probability.LittlewoodOfford.LevelSet
public import TauCeti.Probability.LittlewoodOfford.ProgressionLevelSet

/-!
# The forward Littlewood–Offord theorem

Let `x` be a complex random variable whose law `ν` has `κ`-controlled second moment, let
`0 ≤ μ ≤ 2`, and let `v : ι → ℂ` be weights, the weight `vᵢ` being repeated once for every element
of a finite type `η i`. For natural numbers `Nᵢ` with `Nᵢ² ≤ μ #(η i)`, consider the symmetric
progression `Q = Q(v, N) = {∑ᵢ nᵢ vᵢ : |nᵢ| ≤ Nᵢ}` and its dispersion
`D(Q) = #Q / #(Q ∩ B(0, 1))`. Tao and Vu's forward Littlewood–Offord theorem (Theorem 6.6) says
that the concentration probability of the repeated weights is at most `C D(Q)^{-1 + ε}`, with `C`
depending only on `ε`, the rank `r = #ι` and `κ`. In Tao and Vu's notation, `#(η i) = Lᵢ²` and
`Nᵢ = ⌊√μ Lᵢ⌋`, so that `Q = GAP(v, √μ L)`.

The proof follows Tao and Vu. The concentration probability is at most
`(2 e^π / π) (m + π e^{-4 K²})`, where `m` is the largest volume of the part of a closed unit disc
on which `μ #(η i) ‖ξ vᵢ‖ₓ² ≤ K²` for every `i`
(`TauCeti.Probability.ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add`). On that
set `Nᵢ ‖ξ vᵢ‖ₓ ≤ K`, so the level-set estimate
`TauCeti.Probability.HasControlledSecondMoment.measureReal_pow_mul_card_pow_le_of_mul_xNorm_le`
bounds `m`. Choosing `a ≥ 3 / ε` and `K` a large multiple of `D(Q)^{1 / e}` with
`e = 3 r a + 2 r + 1` makes `m ≪ D(Q)^{-1 + 3 / (a + 2)}` and `e^{-4 K²} ≤ D(Q)⁻¹`.

## Main results

* `TauCeti.Probability.HasControlledSecondMoment.concentrationProb_comp_sigmaFst_le`: the
  explicit form. If `K`, `k` and `a` satisfy the hypotheses of the level-set estimate and
  `X ≥ 0` has `(3 k)^{r a} (4 π)^{a + 2} 324² K^{2 r + 1} #(Q ∩ B(0, 1))^a ≤ X^{a + 2} #Q^a`,
  then the concentration probability is at most `(2 e^π / π) (X + π e^{-4 K²})`.
* `TauCeti.Probability.exists_concentrationProb_comp_sigmaFst_le_mul_rpow`: the forward
  Littlewood–Offord theorem, `P_μ(v ∘ Sigma.fst) ≤ C D(Q)^{ε - 1}`.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, §6 (Theorem 6.6 and its proof assuming Lemma 6.7), https://arxiv.org/abs/0708.2895.
-/

public section

open Finset MeasureTheory Metric Real
open scoped NNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : Measure ℂ} {κ : ℝ}

/-- **Forward Littlewood–Offord bound, explicit form** (Tao–Vu, proof of Theorem 6.6). Let `ν`
be a probability law with `κ`-controlled second moment, `μ ≤ 2`, and let the weight `vᵢ` be
repeated once for every element of `η i`. Let `Q = Q(v, N)` with `Nᵢ² ≤ μ #(η i)`. If `K ≥ 2 κ`,
`K ≥ M^{a + 2}` with `M = 10⁴ · 2^{2 (r + 5)²}`, `k ≥ 4 κ² K³ r` and `X ≥ 0` satisfies
`(3 k)^{r a} (4 π)^{a + 2} 324² K^{2 r + 1} #(Q ∩ B(0, 1))^a ≤ X^{a + 2} #Q^a`, then
`P_μ(v ∘ Sigma.fst) ≤ (2 e^π / π) (X + π e^{-4 K²})`. -/
theorem HasControlledSecondMoment.concentrationProb_comp_sigmaFst_le
    (h : HasControlledSecondMoment ν κ) [IsProbabilityMeasure ν] {μ : ℝ≥0} (hμ : μ ≤ 2)
    {η : ι → Type*} [∀ i, Fintype (η i)] (v : ι → ℂ) {N : ι → ℕ}
    (hN : ∀ i, (N i : ℝ) ^ 2 ≤ μ * Fintype.card (η i)) {K : ℝ} {k : ℕ} (a : ℕ)
    (hκK : 2 * κ ≤ K)
    (hK : ((10 : ℝ) ^ 4 * 2 ^ (2 * (Fintype.card ι + 5) ^ 2)) ^ (a + 2) ≤ K)
    (hk : 4 * κ ^ 2 * K ^ 3 * Fintype.card ι ≤ k) {X : ℝ} (hX : 0 ≤ X)
    (hXQ : (3 * k) ^ (Fintype.card ι * a) * ((4 * π) ^ (a + 2) * 324 ^ 2 *
        K ^ (2 * Fintype.card ι + 1) * (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a) ≤
      X ^ (a + 2) * (#(symmetricGAP v N) : ℝ) ^ a) :
    concentrationProb ν μ (v ∘ Sigma.fst : (i : ι) × η i → ℂ) ≤
      2 * rexp π / π * (X + π * rexp (-(4 * K ^ 2))) := by
  have hK0 : 0 ≤ K := by linarith [h.pos]
  have hQ : (0 : ℝ) < #(symmetricGAP v N) := by
    exact_mod_cast card_pos.2 ⟨0, zero_mem_symmetricGAP v N⟩
  set S := {ξ : ℂ | ∀ i, μ * Fintype.card (η i) * xNorm ν (ξ * v i) ^ 2 ≤ K ^ 2}
  -- Every part of the level set in a closed unit disc has volume at most `X`.
  have hvol (ξ₀ : ℂ) : volume (closedBall ξ₀ 1 ∩ S) ≤ ENNReal.ofReal X := by
    have hS : ∀ ξ ∈ closedBall ξ₀ 1 ∩ S, ∀ i, N i * xNorm ν (ξ * v i) ≤ K := by
      rintro ξ ⟨-, hξ⟩ i
      refine (pow_le_pow_iff_left₀ (mul_nonneg (Nat.cast_nonneg _) (xNorm_nonneg _ _)) hK0
        two_ne_zero).1 ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (hN i) (sq_nonneg _)).trans (hξ i)
    have hlev := h.measureReal_pow_mul_card_pow_le_of_mul_xNorm_le v N a hκK hK hk
      Set.inter_subset_left hS
    rw [ENNReal.le_ofReal_iff_toReal_le
      (measure_ne_top_of_subset Set.inter_subset_left measure_closedBall_lt_top.ne) hX]
    exact le_of_pow_le_pow_left₀ (by omega) hX
      (le_of_mul_le_mul_right (hlev.trans hXQ) (pow_pos hQ a))
  have hbound := ofReal_concentrationProb_comp_sigmaFst_le_mul_iSup_volume_add ν hμ (η := η) v
    (K ^ 2)
  have hR : 0 ≤ 2 * rexp π / π * (X + π * rexp (-(4 * K ^ 2))) :=
    mul_nonneg (by positivity) (add_nonneg hX (by positivity))
  refine (ENNReal.ofReal_le_ofReal_iff hR).1 (hbound.trans ?_)
  rw [ENNReal.ofReal_mul (show 0 ≤ 2 * rexp π / π by positivity),
    ENNReal.ofReal_add hX (by positivity)]
  gcongr
  exact iSup_le hvol

/-- The error term in the proof of the forward Littlewood–Offord theorem. If `D ≥ 1`, `e ≥ 1`,
`K₁ ≥ e` and `ε ≥ 0`, then `K = K₁ D^{1 / e}` has `e^{-4 K²} ≤ D^{ε - 1}`, since
`log D ≤ (e / 2) D^{2 / e} ≤ 4 K²`. -/
private theorem exp_neg_four_mul_sq_le_rpow {D K₁ ε : ℝ} {e : ℕ} (hD : 1 ≤ D) (he : 1 ≤ (e : ℝ))
    (hK₁ : (e : ℝ) ≤ K₁) (hε : 0 ≤ ε) :
    rexp (-(4 * (K₁ * D ^ (e : ℝ)⁻¹) ^ 2)) ≤ D ^ (ε - 1) := by
  have hD0 : 0 < D := by linarith
  have hK2 : (K₁ * D ^ (e : ℝ)⁻¹) ^ 2 = K₁ ^ 2 * D ^ (2 / e : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hD0.le]
    congr 2
    push_cast
    ring
  have hlog : Real.log D ≤ 4 * (K₁ * D ^ (e : ℝ)⁻¹) ^ 2 := by
    calc Real.log D ≤ D ^ (2 / e : ℝ) / (2 / e) := Real.log_le_rpow_div hD0.le (by positivity)
      _ = e / 2 * D ^ (2 / e : ℝ) := by rw [div_div_eq_mul_div]; ring
      _ ≤ 4 * K₁ ^ 2 * D ^ (2 / e : ℝ) := by gcongr; nlinarith
      _ = 4 * (K₁ * D ^ (e : ℝ)⁻¹) ^ 2 := by rw [hK2]; ring
  calc rexp (-(4 * (K₁ * D ^ (e : ℝ)⁻¹) ^ 2)) ≤ rexp (-Real.log D) :=
        Real.exp_le_exp.2 (by linarith)
    _ = D ^ (-1 : ℝ) := by rw [Real.exp_neg, Real.exp_log hD0, Real.rpow_neg_one]
    _ ≤ D ^ (ε - 1) := Real.rpow_le_rpow_of_exponent_le hD (by linarith)

/-- The choice of parameters in the proof of the forward Littlewood–Offord theorem. For `ε > 0`
there are `a` and `C ≥ 0` such that every `D ≥ 1` admits `K` and `k` satisfying the hypotheses of
the level-set estimate, with
`(3 k)^{r a} (4 π)^{a + 2} 324² K^{2 r + 1} ≤ (C D^{ε - 1})^{a + 2} D^a` and
`e^{-4 K²} ≤ D^{ε - 1}`. Here `a = ⌈3 / ε⌉` and `K = K₁ D^{1 / e}` with
`e = 3 r a + 2 r + 1` and `K₁ = max (2 κ) (M^{a + 2}) + e`. -/
private theorem exists_forall_one_le_exists_params (r : ℕ) (κ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ D : ℝ, 1 ≤ D → ∃ (K : ℝ) (k : ℕ), 2 * κ ≤ K ∧
      ((10 : ℝ) ^ 4 * 2 ^ (2 * (r + 5) ^ 2)) ^ (a + 2) ≤ K ∧ 4 * κ ^ 2 * K ^ 3 * r ≤ k ∧
      (3 * k) ^ (r * a) * ((4 * π) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1)) ≤
        (C * D ^ (ε - 1)) ^ (a + 2) * D ^ a ∧ rexp (-(4 * K ^ 2)) ≤ D ^ (ε - 1) := by
  set a : ℕ := ⌈3 / ε⌉₊
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = 3 * r * a + 2 * r + 1 := ⟨_, rfl⟩
  set M : ℝ := ((10 : ℝ) ^ 4 * 2 ^ (2 * (r + 5) ^ 2)) ^ (a + 2)
  set K₁ : ℝ := max (2 * κ) M + e
  set A : ℝ := (3 * (4 * κ ^ 2 * r + 1)) ^ (r * a) * ((4 * π) ^ (a + 2) * 324 ^ 2) with hA
  have hM : 1 ≤ M :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ one_le_two))
  have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he ▸ Nat.le_add_left 1 _
  have hK₁e : (e : ℝ) ≤ K₁ := by linarith [le_max_right (2 * κ) M]
  have hK₁ : 1 ≤ K₁ := he1.trans hK₁e
  refine ⟨a, (A * K₁ ^ e) ^ ((a + 2 : ℕ) : ℝ)⁻¹, by positivity, fun D hD ↦ ?_⟩
  have hD0 : 0 < D := by linarith
  set K := K₁ * D ^ (e : ℝ)⁻¹
  have hKK₁ : K₁ ≤ K := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hD (by positivity))
  have hK : 1 ≤ K := hK₁.trans hKK₁
  refine ⟨K, ⌈4 * κ ^ 2 * K ^ 3 * r⌉₊, by linarith [le_max_left (2 * κ) M],
    by linarith [le_max_right (2 * κ) M], Nat.le_ceil _, ?_, ?_⟩
  · -- The polynomial bound: `K^e = K₁^e D` absorbs one power of `D`.
    have hk : (⌈4 * κ ^ 2 * K ^ 3 * r⌉₊ : ℝ) ≤ (4 * κ ^ 2 * r + 1) * K ^ 3 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ 4 * κ ^ 2 * K ^ 3 * r by positivity)
      nlinarith [one_le_pow₀ (n := 3) hK]
    have hKe : K ^ e = K₁ ^ e * D := by
      rw [mul_pow, ← Real.rpow_mul_natCast hD0.le, inv_mul_cancel₀ (by positivity),
        Real.rpow_one]
    have hpow : K ^ e = (K ^ 3) ^ (r * a) * K ^ (2 * r + 1) := by
      rw [← pow_mul, ← pow_add, he]
      ring_nf
    have hD : D ≤ (D ^ (ε - 1)) ^ (a + 2) * D ^ a := by
      have ha : 3 ≤ a * ε := (div_le_iff₀ hε).1 (Nat.le_ceil _)
      rw [← Real.rpow_mul_natCast hD0.le, ← Real.rpow_natCast D a, ← Real.rpow_add hD0]
      conv_lhs => rw [← Real.rpow_one D]
      exact Real.rpow_le_rpow_of_exponent_le hD (by push_cast; nlinarith)
    calc (3 * (⌈4 * κ ^ 2 * K ^ 3 * r⌉₊ : ℝ)) ^ (r * a) *
          ((4 * π) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1))
        ≤ (3 * ((4 * κ ^ 2 * r + 1) * K ^ 3)) ^ (r * a) *
          ((4 * π) ^ (a + 2) * 324 ^ 2 * K ^ (2 * r + 1)) := by gcongr
      _ = A * K₁ ^ e * D := by rw [mul_assoc A, ← hKe, hpow, hA, ← mul_assoc 3, mul_pow]; ring
      _ ≤ A * K₁ ^ e * ((D ^ (ε - 1)) ^ (a + 2) * D ^ a) := by gcongr
      _ = ((A * K₁ ^ e) ^ ((a + 2 : ℕ) : ℝ)⁻¹ * D ^ (ε - 1)) ^ (a + 2) * D ^ a := by
        rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        ring
  · exact exp_neg_four_mul_sq_le_rpow hD he1 hK₁e hε.le

/-- **Forward Littlewood–Offord theorem** (Tao–Vu, Theorem 6.6). For every rank `r`, every
`κ` and every `ε > 0` there is a constant `C` with the following property. Let `ν` be a
probability law with `κ`-controlled second moment, let `μ ≤ 2`, let `v : ι → ℂ` be weights indexed
by a type with `#ι = r`, and repeat the weight `vᵢ` once for every element of a finite type
`η i`. If `Nᵢ² ≤ μ #(η i)` for every `i`, then the concentration probability is bounded by the
dispersion `D(Q) = #Q / #(Q ∩ B(0, 1))` of `Q = Q(v, N)`:
`P_μ(v ∘ Sigma.fst) ≤ C D(Q)^{ε - 1}`. -/
theorem exists_concentrationProb_comp_sigmaFst_le_mul_rpow (r : ℕ) (κ : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ C, ∀ {ι : Type*} [Fintype ι] [DecidableEq ι], Fintype.card ι = r →
      ∀ {ν : Measure ℂ} [IsProbabilityMeasure ν], HasControlledSecondMoment ν κ →
      ∀ {μ : ℝ≥0}, μ ≤ 2 → ∀ {η : ι → Type*} [∀ i, Fintype (η i)] (v : ι → ℂ) (N : ι → ℕ),
      (∀ i, (N i : ℝ) ^ 2 ≤ μ * Fintype.card (η i)) →
      concentrationProb ν μ (v ∘ Sigma.fst : (i : ι) × η i → ℂ) ≤
        C * ((#(symmetricGAP v N) : ℝ) / #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1}) ^ (ε - 1) := by
  obtain ⟨a, C, hC, hpar⟩ := exists_forall_one_le_exists_params r κ hε
  refine ⟨2 * rexp π / π * (C + π), fun {ι} _ _ hr ν _ h μ hμ η _ v N hN ↦ ?_⟩
  subst hr
  have hcB : (0 : ℝ) < #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} := by
    exact_mod_cast card_pos.2 ⟨0, mem_filter.2 ⟨zero_mem_symmetricGAP v N, by simp⟩⟩
  have hD : 1 ≤ (#(symmetricGAP v N) : ℝ) / #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} := by
    rw [one_le_div hcB]
    exact_mod_cast card_le_card (filter_subset _ _)
  set D := (#(symmetricGAP v N) : ℝ) / #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1}
  obtain ⟨K, k, hκK, hK, hk, hpoly, hexp⟩ := hpar D hD
  have hQ : (#(symmetricGAP v N) : ℝ) = D * #{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} :=
    (div_mul_cancel₀ _ hcB.ne').symm
  have hXQ : (3 * (k : ℝ)) ^ (Fintype.card ι * a) * ((4 * π) ^ (a + 2) * 324 ^ 2 *
      K ^ (2 * Fintype.card ι + 1) * (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a) ≤
      (C * D ^ (ε - 1)) ^ (a + 2) * (#(symmetricGAP v N) : ℝ) ^ a := by
    calc _ = (3 * (k : ℝ)) ^ (Fintype.card ι * a) * ((4 * π) ^ (a + 2) * 324 ^ 2 *
          K ^ (2 * Fintype.card ι + 1)) * (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a := by ring
      _ ≤ (C * D ^ (ε - 1)) ^ (a + 2) * D ^ a *
          (#{w ∈ symmetricGAP v N | ‖w‖ ≤ 1} : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right hpoly (pow_nonneg hcB.le a)
      _ = _ := by rw [hQ]; ring
  calc concentrationProb ν μ (v ∘ Sigma.fst : (i : ι) × η i → ℂ)
      ≤ 2 * rexp π / π * (C * D ^ (ε - 1) + π * rexp (-(4 * K ^ 2))) :=
        h.concentrationProb_comp_sigmaFst_le hμ v hN a hκK hK hk
          (mul_nonneg hC (Real.rpow_nonneg (by linarith) _)) hXQ
    _ ≤ 2 * rexp π / π * (C * D ^ (ε - 1) + π * D ^ (ε - 1)) := by gcongr
    _ = 2 * rexp π / π * (C + π) * D ^ (ε - 1) := by ring

end TauCeti.Probability
