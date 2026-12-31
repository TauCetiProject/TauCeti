/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Malliavin.Decomposition
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.Probability.Malliavin.Wick.Coordinates

/-!
# The Ornstein–Uhlenbeck semigroup on Wiener space and its generator

Let `W` be an isonormal Gaussian process on a real inner product space `H`, with chaos projections
`Jₙ` on `L²(P)`. The **Ornstein–Uhlenbeck semigroup** `P_t`, its **generator** `L` and the
**pseudo-inverse** `L⁻¹` act diagonally on the chaos expansion:

`P_t F = ∑ₙ e⁻ⁿᵗ Jₙ F`, `L F = -∑ₙ n Jₙ F`, `L⁻¹ F = -∑_{n ≥ 1} n⁻¹ Jₙ F`,

where `L` has the domain `∑ₙ n² ‖Jₙ F‖² < ∞` in the space `gaussianL2 W P` of square-integrable
functionals of `W`. This file proves the facts that can be read off the chaos expansion: `P_t`,
`t ≥ 0`, is a strongly continuous semigroup of symmetric contractions, `L` is its generator, and
`L⁻¹` inverts `L` on centred functionals. Mehler's formula, the positivity and the `Lᵖ`
contraction of `P_t`, and the relation of `L` to the Malliavin derivative are not treated here.

The definitions make sense on all of `L²(P)`, where the components `Jₙ F` see only the orthogonal
projection of `F` onto `gaussianL2 W P`; in particular `P_0` is that projection. They use `tsum`:
for `t < 0`, or for `F` outside the domain of `L`, the series need not converge, and then
`P_t F`, respectively `L F`, is `0`.

## Main definitions

* `TauCeti.ouSemigroup W P t F`: the semigroup `P_t F`.
* `TauCeti.ouGeneratorDom W P`, `TauCeti.ouGenerator W P F`: the generator and its domain.
* `TauCeti.ouPseudoInverse W P F`: the pseudo-inverse `L⁻¹ F`.

## Main results

* `TauCeti.IsIsonormal.chaosProj_ouSemigroup`, `TauCeti.IsIsonormal.chaosProj_ouGenerator` and
  `TauCeti.IsIsonormal.chaosProj_ouPseudoInverse`: the chaos components, by
  `TauCeti.IsIsonormal.chaosProj_tsum_smul` (in `Decomposition.lean`).
* `TauCeti.IsIsonormal.ouSemigroup_semigroup`: `P_t` is a strongly continuous semigroup of
  symmetric contractions; `TauCeti.IsIsonormal.continuousOn_ouSemigroup` is the strong continuity
  on `[0, ∞)`.
* `TauCeti.IsIsonormal.ouSemigroup_of_mem_wienerChaos`: `P_t` multiplies the chaos of order `n` by
  `e⁻ⁿᵗ`.
* `TauCeti.IsIsonormal.tendsto_ouSemigroup_iff`: the difference quotients `(P_t F - F) / t`
  converge as `t ↓ 0` exactly when `F` is in the domain of `L`, and then to `L F`.
* `TauCeti.IsIsonormal.ouPseudoInverse_spec`: `L L⁻¹ F = F - E F` for every square-integrable
  functional `F` of `W`, and `L⁻¹ L F = F - E F` for `F` in the domain of `L`.

## References

* D. Nualart, *The Malliavin Calculus and Related Topics*, 2nd ed., Springer, 2006,
  Definition 1.4.1, p. 54, Proposition 1.4.1, p. 57, and Proposition 1.4.2, pp. 58–59.
* I. Nourdin and G. Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge University
  Press, 2012, Definitions 2.8.1, 2.8.7 and 2.8.10 and Proposition 2.8.11, pp. 45–49.
* V. I. Bogachev, *Gaussian Measures*, American Mathematical Society, 1998, Theorem 2.9.1, p. 78.
-/

public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Definitions -/

section Norm

variable {H : Type*} [Norm H] {W : H → Ω → ℝ} {F G : Lp ℝ 2 P}

/-- The **Ornstein–Uhlenbeck semigroup** `P_t F = ∑ₙ e⁻ⁿᵗ Jₙ F`, where `Jₙ` is the projection onto
the Wiener chaos of order `n`. For `t < 0` the series need not converge, and then the value
is `0`. -/
noncomputable def ouSemigroup (W : H → Ω → ℝ) (P : Measure Ω) (t : ℝ) (F : Lp ℝ 2 P) : Lp ℝ 2 P :=
  ∑' n : ℕ, Real.exp (-(n * t)) • chaosProj W P n F

theorem ouSemigroup_def (W : H → Ω → ℝ) (P : Measure Ω) (t : ℝ) (F : Lp ℝ 2 P) :
    ouSemigroup W P t F = ∑' n : ℕ, Real.exp (-(n * t)) • chaosProj W P n F :=
  (rfl)

/-- The **domain of the Ornstein–Uhlenbeck generator**: the square-integrable functionals `F` of
`W` with `∑ₙ n² ‖Jₙ F‖² < ∞`. -/
noncomputable def ouGeneratorDom (W : H → Ω → ℝ) (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {F | F ∈ gaussianL2 W P ∧ Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖chaosProj W P n F‖ ^ 2}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' {F G} hF hG := ⟨add_mem hF.1 hG.1,
    ((hF.2.add hG.2).mul_left 2).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
      rw [map_add, ← mul_add, mul_left_comm]
      gcongr
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le⟩
  smul_mem' c F hF := ⟨Submodule.smul_mem _ c hF.1,
    (hF.2.mul_left (‖c‖ ^ 2)).congr fun n ↦ by rw [map_smul, norm_smul]; ring⟩

/-- `F` is in the domain of the generator exactly when it is a functional of `W` and
`∑ₙ n² ‖Jₙ F‖² < ∞`. -/
theorem mem_ouGeneratorDom_iff_summable :
    F ∈ ouGeneratorDom W P ↔
      F ∈ gaussianL2 W P ∧ Summable fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖chaosProj W P n F‖ ^ 2 :=
  Iff.rfl

/-- The **Ornstein–Uhlenbeck generator** `L F = -∑ₙ n Jₙ F`. It is meant for `F` in
`TauCeti.ouGeneratorDom W P`; where the series does not converge the value is `0`. -/
noncomputable def ouGenerator (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp ℝ 2 P :=
  -∑' n : ℕ, (n : ℝ) • chaosProj W P n F

theorem ouGenerator_def (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) :
    ouGenerator W P F = -∑' n : ℕ, (n : ℝ) • chaosProj W P n F :=
  (rfl)

/-- The **pseudo-inverse of the Ornstein–Uhlenbeck generator**, `L⁻¹ F = -∑_{n ≥ 1} n⁻¹ Jₙ F`. The
term of index `0` of the series vanishes because `0⁻¹ = 0`. -/
noncomputable def ouPseudoInverse (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) : Lp ℝ 2 P :=
  -∑' n : ℕ, (n : ℝ)⁻¹ • chaosProj W P n F

theorem ouPseudoInverse_def (W : H → Ω → ℝ) (P : Measure Ω) (F : Lp ℝ 2 P) :
    ouPseudoInverse W P F = -∑' n : ℕ, (n : ℝ)⁻¹ • chaosProj W P n F :=
  (rfl)

/-- `P_t` commutes with scalar multiplication, for every `t`. -/
theorem ouSemigroup_map_smul (t c : ℝ) (F : Lp ℝ 2 P) :
    ouSemigroup W P t (c • F) = c • ouSemigroup W P t F := by
  simp only [ouSemigroup_def, map_smul, smul_comm _ c, tsum_const_smul'']

/-- `L` commutes with scalar multiplication on all of `L²(P)`. -/
theorem ouGenerator_map_smul (c : ℝ) (F : Lp ℝ 2 P) :
    ouGenerator W P (c • F) = c • ouGenerator W P F := by
  simp only [ouGenerator_def, map_smul, smul_comm _ c, tsum_const_smul'', smul_neg]

/-- `L⁻¹` commutes with scalar multiplication. -/
theorem ouPseudoInverse_map_smul (c : ℝ) (F : Lp ℝ 2 P) :
    ouPseudoInverse W P (c • F) = c • ouPseudoInverse W P F := by
  simp only [ouPseudoInverse_def, map_smul, smul_comm _ c, tsum_const_smul'', smul_neg]

/-- `P_t F` depends only on the conditional expectation of `F` given `W`. -/
@[simp]
theorem ouSemigroup_toL2_condExp [IsFiniteMeasure P] (hW : isonormalSigma W ≤ mΩ)
    (t : ℝ) (F : Lp ℝ 2 P) :
    ouSemigroup W P t (toL2 P (P[F | isonormalSigma W])) = ouSemigroup W P t F := by
  simp only [ouSemigroup_def, chaosProj_toL2_condExp hW]

end Norm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {W : H → Ω → ℝ}

namespace IsIsonormal

/-! ### The semigroup -/

private theorem abs_exp_neg_mul_le_one {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    |Real.exp (-(n * t))| ≤ 1 := by
  rw [Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
  positivity

/-- The chaos components of `P_t F` are `e⁻ⁿᵗ Jₙ F`, for `t ≥ 0`. -/
@[simp]
theorem chaosProj_ouSemigroup (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 P) (n : ℕ) :
    chaosProj W P n (ouSemigroup W P t F) = Real.exp (-(n * t)) • chaosProj W P n F := by
  rw [ouSemigroup_def]
  exact hW.chaosProj_tsum_smul
    (hW.summable_smul_chaosProj_of_abs_le (abs_exp_neg_mul_le_one ht) F) n

/-- `P_t F` is a functional of `W`. -/
theorem ouSemigroup_mem_gaussianL2 (hW : IsIsonormal W P) (t : ℝ) (F : Lp ℝ 2 P) :
    ouSemigroup W P t F ∈ gaussianL2 W P := by
  rw [ouSemigroup_def]
  exact hW.tsum_smul_chaosProj_mem_gaussianL2 _ F

/-- `P_t` multiplies the chaos of order `n` by `e⁻ⁿᵗ`. -/
theorem ouSemigroup_of_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ wienerChaos W P n) (t : ℝ) : ouSemigroup W P t F = Real.exp (-(n * t)) • F := by
  rw [ouSemigroup_def]
  exact hW.tsum_smul_chaosProj_of_mem_wienerChaos (fun m ↦ Real.exp (-(m * t))) hF

/-- **The Ornstein–Uhlenbeck semigroup on Wick exponentials.** `P_t` maps the Wick exponential of
`h` to that of `e⁻ᵗ h`, for every real `t`. -/
theorem ouSemigroup_toL2_wickExp (hW : IsIsonormal W P) (t : ℝ) (h : H) :
    ouSemigroup W P t (toL2 P (wickExp W h)) = toL2 P (wickExp W (Real.exp (-t) • h)) := by
  have hs := (hW.hasSum_toL2_wickPower_div_factorial (Real.exp (-t) • h)).tsum_eq
  simp only [← wickExp_def] at hs
  rw [ouSemigroup_def, ← hs]
  refine tsum_congr fun n ↦ ?_
  have hpow : toL2 P (wickPower W n (Real.exp (-t) • h)) =
      Real.exp (-(n * t)) • toL2 P (wickPower W n h) := by
    rw [← toL2_smul, toL2_congr_ae (hW.wickPower_smul_ae_eq n (Real.exp (-t)) h),
      ← Real.exp_natCast_mul, mul_neg]
    simp only [Pi.smul_def, smul_eq_mul]
  rw [hW.chaosProj_toL2_wickExp, hpow, smul_comm]

/-- `P_0` is the identity on the functionals of `W`, and only there. -/
theorem ouSemigroup_zero_eq_self_iff (hW : IsIsonormal W P) {F : Lp ℝ 2 P} :
    ouSemigroup W P 0 F = F ↔ F ∈ gaussianL2 W P := by
  refine ⟨fun h ↦ h ▸ hW.ouSemigroup_mem_gaussianL2 0 F, fun hF ↦ ?_⟩
  simpa [ouSemigroup_def] using (hW.hasSum_chaosProj hF).tsum_eq

/-- The semigroup law `P_{s+t} = P_s P_t` for `t ≥ 0`. -/
theorem ouSemigroup_add (hW : IsIsonormal W P) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 P) :
    ouSemigroup W P (s + t) F = ouSemigroup W P s (ouSemigroup W P t F) := by
  rw [ouSemigroup_def, ouSemigroup_def W P s]
  refine tsum_congr fun n ↦ ?_
  rw [hW.chaosProj_ouSemigroup ht, smul_smul, ← Real.exp_add]
  ring_nf

/-- `P_t` is a contraction of `L²(P)` for `t ≥ 0`. -/
theorem norm_ouSemigroup_le (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) (F : Lp ℝ 2 P) :
    ‖ouSemigroup W P t F‖ ≤ ‖F‖ := by
  simpa [ouSemigroup_def] using hW.norm_tsum_smul_chaosProj_le (abs_exp_neg_mul_le_one ht) F

/-- `P_t` is symmetric on `L²(P)` for `t ≥ 0`. -/
theorem inner_ouSemigroup_left_eq_right (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t)
    (F G : Lp ℝ 2 P) :
    ⟪ouSemigroup W P t F, G⟫ = ⟪F, ouSemigroup W P t G⟫ := by
  have hsum (F : Lp ℝ 2 P) := hW.summable_smul_chaosProj_of_abs_le (abs_exp_neg_mul_le_one ht) F
  rw [ouSemigroup_def, ouSemigroup_def, ← innerSL_apply_apply ℝ F,
    ContinuousLinearMap.map_tsum _ (hsum G), real_inner_comm, ← innerSL_apply_apply ℝ G,
    ContinuousLinearMap.map_tsum _ (hsum F)]
  refine tsum_congr fun n ↦ ?_
  rw [innerSL_apply_apply, innerSL_apply_apply, inner_smul_right, inner_smul_right,
    chaosProj_def, real_inner_comm, Submodule.inner_starProjection_left_eq_right]

/-- For `t ≥ 0`, `P_t` is additive on `L²(P)`. -/
theorem ouSemigroup_map_add (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) (F G : Lp ℝ 2 P) :
    ouSemigroup W P t (F + G) = ouSemigroup W P t F + ouSemigroup W P t G := by
  refine hW.eq_of_forall_chaosProj_eq (hW.ouSemigroup_mem_gaussianL2 t _)
    (add_mem (hW.ouSemigroup_mem_gaussianL2 t F) (hW.ouSemigroup_mem_gaussianL2 t G)) fun n ↦ ?_
  simp only [map_add, hW.chaosProj_ouSemigroup ht, smul_add]

/-- For every `F ∈ L²(P)` the orbit `t ↦ P_t F` is continuous on `[0, ∞)`. -/
theorem continuousOn_ouSemigroup (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    ContinuousOn (fun t ↦ ouSemigroup W P t F) (Set.Ici 0) := fun t _ ↦ by
  simp only [ContinuousWithinAt, ouSemigroup_def]
  refine tendsto_tsum_smul_of_pairwise_inner_eq_zero (B := fun _ ↦ 1)
    (hW.pairwise_inner_chaosProj F) (by simpa using hW.summable_norm_sq_chaosProj F)
    (eventually_mem_nhdsWithin.mono fun s hs ↦ abs_exp_neg_mul_le_one hs) fun n ↦ ?_
  exact ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(n * s))).tendsto t).mono_left
    nhdsWithin_le_nhds

/-- **The Ornstein–Uhlenbeck semigroup.** For an isonormal process, `P_0` is the identity on the
functionals of `W`, and on `L²(P)` the operators `P_t`, `t ≥ 0`, satisfy `P_{s+t} = P_s P_t` and
are symmetric contractions; `P_t F → F` as `t ↓ 0` for every functional `F` of `W`. -/
theorem ouSemigroup_semigroup (hW : IsIsonormal W P) :
    (∀ F ∈ gaussianL2 W P, ouSemigroup W P 0 F = F) ∧
    (∀ s t, 0 ≤ s → 0 ≤ t → ∀ F,
      ouSemigroup W P (s + t) F = ouSemigroup W P s (ouSemigroup W P t F)) ∧
    (∀ t, 0 ≤ t → ∀ F, ‖ouSemigroup W P t F‖ ≤ ‖F‖) ∧
    (∀ t, 0 ≤ t → ∀ F G, ⟪ouSemigroup W P t F, G⟫ = ⟪F, ouSemigroup W P t G⟫) ∧
    (∀ F ∈ gaussianL2 W P, Tendsto (fun t ↦ ouSemigroup W P t F) (𝓝[≥] 0) (𝓝 F)) := by
  refine ⟨fun F hF ↦ hW.ouSemigroup_zero_eq_self_iff.2 hF,
    fun s t _ ht F ↦ hW.ouSemigroup_add s ht F, fun t ht F ↦ hW.norm_ouSemigroup_le ht F,
    fun t ht F G ↦ hW.inner_ouSemigroup_left_eq_right ht F G, fun F hF ↦ ?_⟩
  have h := hW.continuousOn_ouSemigroup F 0 Set.self_mem_Ici
  rwa [ContinuousWithinAt, hW.ouSemigroup_zero_eq_self_iff.2 hF] at h

/-! ### The generator -/

/-- The series defining `L F` converges for `F` in the domain of `L`. -/
private theorem summable_natCast_smul_chaosProj (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ ouGeneratorDom W P) : Summable fun n : ℕ ↦ (n : ℝ) • chaosProj W P n F :=
  hW.summable_smul_chaosProj_iff.2 (mem_ouGeneratorDom_iff_summable.1 hF).2

/-- The chaos components of `L F` are `-n Jₙ F`, for `F` in the domain of `L`. -/
@[simp]
theorem chaosProj_ouGenerator (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ ouGeneratorDom W P) (n : ℕ) :
    chaosProj W P n (ouGenerator W P F) = -((n : ℝ) • chaosProj W P n F) := by
  rw [ouGenerator_def, map_neg, hW.chaosProj_tsum_smul (hW.summable_natCast_smul_chaosProj hF)]

/-- `L F` is a functional of `W`. -/
theorem ouGenerator_mem_gaussianL2 (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    ouGenerator W P F ∈ gaussianL2 W P := by
  rw [ouGenerator_def]
  exact neg_mem (hW.tsum_smul_chaosProj_mem_gaussianL2 _ F)

/-- The domain of `L` contains every Wiener chaos. -/
theorem wienerChaos_le_ouGeneratorDom (hW : IsIsonormal W P) (n : ℕ) :
    wienerChaos W P n ≤ ouGeneratorDom W P := fun F hF ↦
  mem_ouGeneratorDom_iff_summable.2 ⟨wienerChaos_le_gaussianL2 hW.isonormalSigma_le n hF,
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
      rw [hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos (by simpa using hm) hF]
      simp⟩

/-- `L` multiplies the chaos of order `n` by `-n`. -/
theorem ouGenerator_of_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ wienerChaos W P n) : ouGenerator W P F = -((n : ℝ) • F) := by
  rw [ouGenerator_def, hW.tsum_smul_chaosProj_of_mem_wienerChaos (fun m ↦ (m : ℝ)) hF]

/-- `L` is additive on its domain. -/
theorem ouGenerator_map_add (hW : IsIsonormal W P) {F G : Lp ℝ 2 P} (hF : F ∈ ouGeneratorDom W P)
    (hG : G ∈ ouGeneratorDom W P) :
    ouGenerator W P (F + G) = ouGenerator W P F + ouGenerator W P G := by
  simp only [ouGenerator_def, map_add, smul_add]
  rw [(hW.summable_natCast_smul_chaosProj hF).tsum_add (hW.summable_natCast_smul_chaosProj hG),
    neg_add]

/-- The difference quotient of `t ↦ e⁻ⁿᵗ` at `0` is at most `n` in absolute value. -/
private theorem abs_inv_mul_exp_neg_mul_sub_one_le {t : ℝ} (ht : 0 < t) (n : ℕ) :
    |t⁻¹ * (Real.exp (-(n * t)) - 1)| ≤ n := by
  have h1 := Real.add_one_le_exp (-(n * t))
  have h2 : Real.exp (-(n * t)) ≤ 1 := (le_abs_self _).trans (abs_exp_neg_mul_le_one ht.le n)
  rw [abs_mul, abs_of_pos (inv_pos.2 ht), abs_of_nonpos (by linarith), inv_mul_le_iff₀ ht]
  linarith

private theorem tendsto_inv_mul_exp_neg_mul_sub_one (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-(n * t)) - 1)) (𝓝[>] 0) (𝓝 (-n)) := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-(n * t))) (-n) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).neg).exp
  simpa using h.tendsto_slope_zero_right

/-- **`L` is the generator of the Ornstein–Uhlenbeck semigroup.** For `F ∈ L²(P)`, the difference
quotients `(P_t F - F) / t` converge in `L²(P)` as `t ↓ 0` exactly when `F` is in the domain of
`L`, and then the limit is `L F`. -/
theorem tendsto_ouSemigroup_iff (hW : IsIsonormal W P) (F G : Lp ℝ 2 P) :
    Tendsto (fun t ↦ t⁻¹ • (ouSemigroup W P t F - F)) (𝓝[>] 0) (𝓝 G) ↔
      F ∈ ouGeneratorDom W P ∧ G = ouGenerator W P F := by
  constructor
  · intro h
    -- The differences tend to `0`, so `F` is a limit of functionals of `W`.
    have hF : F ∈ gaussianL2 W P := by
      have h0 := ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul h).add_const F
      rw [zero_smul, zero_add] at h0
      refine (isClosed_gaussianL2 hW.isonormalSigma_le).mem_of_tendsto (h0.congr' ?_)
        (.of_forall fun t ↦ hW.ouSemigroup_mem_gaussianL2 t F)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [id, smul_inv_smul₀ (ne_of_gt ht), sub_add_cancel]
    -- Project the limit onto each chaos: `Jₙ G = -n Jₙ F`.
    have hcomp (n : ℕ) : chaosProj W P n G = -(n : ℝ) • chaosProj W P n F := by
      refine tendsto_nhds_unique (((chaosProj W P n).continuous.tendsto G).comp h)
        (((tendsto_inv_mul_exp_neg_mul_sub_one n).smul_const _).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Function.comp_apply, map_smul, map_sub, hW.chaosProj_ouSemigroup (le_of_lt ht), mul_smul,
        sub_smul, one_smul]
    have hG : G ∈ gaussianL2 W P := (isClosed_gaussianL2 hW.isonormalSigma_le).mem_of_tendsto h
      (.of_forall fun t ↦ Submodule.smul_mem _ _ (sub_mem (hW.ouSemigroup_mem_gaussianL2 t F) hF))
    have hdom : F ∈ ouGeneratorDom W P := by
      refine mem_ouGeneratorDom_iff_summable.2 ⟨hF, (hW.summable_norm_sq_chaosProj G).congr
        fun n ↦ ?_⟩
      rw [hcomp, norm_smul, norm_neg, Real.norm_natCast, mul_pow]
    refine ⟨hdom, hW.eq_of_forall_chaosProj_eq hG (hW.ouGenerator_mem_gaussianL2 F) fun n ↦ ?_⟩
    rw [hcomp, hW.chaosProj_ouGenerator hdom, neg_smul]
  · rintro ⟨hdom, rfl⟩
    have hF := (mem_ouGeneratorDom_iff_summable.1 hdom).1
    have hlim := tendsto_tsum_smul_of_pairwise_inner_eq_zero (B := fun n : ℕ ↦ (n : ℝ))
      (hW.pairwise_inner_chaosProj F) (mem_ouGeneratorDom_iff_summable.1 hdom).2
      (eventually_mem_nhdsWithin.mono fun t ht ↦ abs_inv_mul_exp_neg_mul_sub_one_le ht)
      tendsto_inv_mul_exp_neg_mul_sub_one
    simp only [neg_smul, tsum_neg] at hlim
    rw [ouGenerator_def]
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hexp := (hW.summable_smul_chaosProj_of_abs_le (abs_exp_neg_mul_le_one (le_of_lt ht))
      F).hasSum.sub (hW.hasSum_chaosProj hF)
    rw [ouSemigroup_def, ← (hexp.const_smul t⁻¹).tsum_eq]
    simp only [mul_smul, sub_smul, one_smul]

/-! ### The pseudo-inverse -/

private theorem abs_inv_natCast_le_one (n : ℕ) : |(n : ℝ)⁻¹| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact Nat.cast_inv_le_one n

/-- The chaos components of `L⁻¹ F` are `-n⁻¹ Jₙ F`; that of order `0` vanishes. -/
@[simp]
theorem chaosProj_ouPseudoInverse (hW : IsIsonormal W P) (F : Lp ℝ 2 P) (n : ℕ) :
    chaosProj W P n (ouPseudoInverse W P F) = -((n : ℝ)⁻¹ • chaosProj W P n F) := by
  rw [ouPseudoInverse_def, map_neg,
    hW.chaosProj_tsum_smul (hW.summable_smul_chaosProj_of_abs_le abs_inv_natCast_le_one F)]

/-- `L⁻¹` multiplies the chaos of order `n` by `-n⁻¹`, and is `0` on constants. -/
theorem ouPseudoInverse_of_mem_wienerChaos (hW : IsIsonormal W P) {n : ℕ} {F : Lp ℝ 2 P}
    (hF : F ∈ wienerChaos W P n) : ouPseudoInverse W P F = -((n : ℝ)⁻¹ • F) := by
  rw [ouPseudoInverse_def, hW.tsum_smul_chaosProj_of_mem_wienerChaos (fun m ↦ (m : ℝ)⁻¹) hF]

/-- `L⁻¹` is bounded on `L²(P)`, with norm at most `1`. -/
theorem norm_ouPseudoInverse_le (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    ‖ouPseudoInverse W P F‖ ≤ ‖F‖ := by
  simpa [ouPseudoInverse_def] using hW.norm_tsum_smul_chaosProj_le abs_inv_natCast_le_one F

/-- `L⁻¹ F` is a functional of `W`. -/
theorem ouPseudoInverse_mem_gaussianL2 (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    ouPseudoInverse W P F ∈ gaussianL2 W P := by
  rw [ouPseudoInverse_def]
  exact neg_mem (hW.tsum_smul_chaosProj_mem_gaussianL2 _ F)

/-- `L⁻¹` is additive on `L²(P)`. -/
theorem ouPseudoInverse_map_add (hW : IsIsonormal W P) (F G : Lp ℝ 2 P) :
    ouPseudoInverse W P (F + G) = ouPseudoInverse W P F + ouPseudoInverse W P G := by
  refine hW.eq_of_forall_chaosProj_eq (hW.ouPseudoInverse_mem_gaussianL2 _)
    (add_mem (hW.ouPseudoInverse_mem_gaussianL2 F) (hW.ouPseudoInverse_mem_gaussianL2 G))
    fun n ↦ ?_
  simp only [map_add, hW.chaosProj_ouPseudoInverse, smul_add, neg_add]

/-- `L⁻¹ F` is in the domain of `L`, for every `F ∈ L²(P)`. -/
theorem ouPseudoInverse_mem_ouGeneratorDom (hW : IsIsonormal W P) (F : Lp ℝ 2 P) :
    ouPseudoInverse W P F ∈ ouGeneratorDom W P := by
  refine mem_ouGeneratorDom_iff_summable.2 ⟨hW.ouPseudoInverse_mem_gaussianL2 F, ?_⟩
  refine (hW.summable_norm_sq_chaosProj F).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  rw [hW.chaosProj_ouPseudoInverse, norm_neg, norm_smul, ← mul_pow, ← mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) ?_) 2
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_inv_le_one

/-- A functional of `W` whose chaos components are those of `F` in the orders `n ≥ 1`, and `0` in
the order `0`, is `F - E F`. -/
private theorem eq_sub_toL2_integral (hW : IsIsonormal W P) {F G : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) (hG : G ∈ gaussianL2 W P)
    (h : ∀ n : ℕ, chaosProj W P n G = ((n : ℝ) * (n : ℝ)⁻¹) • chaosProj W P n F) :
    G = F - toL2 P fun _ ↦ ∫ ω, F ω ∂P := by
  have := hW.isProbabilityMeasure
  have h0 := chaosProj_apply_mem W P 0 F
  rw [← chaosProj_zero (W := W)]
  refine hW.eq_of_forall_chaosProj_eq hG
    (sub_mem hF (wienerChaos_le_gaussianL2 hW.isonormalSigma_le 0 h0)) fun n ↦ ?_
  rw [h, map_sub]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [chaosProj_eq_self_iff.2 h0]
  · rw [hW.chaosProj_apply_eq_zero_of_ne_of_mem_wienerChaos hn h0,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul, sub_zero]

/-- `L L⁻¹ F = F - E F` for every square-integrable functional `F` of `W`. -/
theorem ouGenerator_ouPseudoInverse (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ gaussianL2 W P) :
    ouGenerator W P (ouPseudoInverse W P F) = F - toL2 P fun _ ↦ ∫ ω, F ω ∂P :=
  hW.eq_sub_toL2_integral hF (hW.ouGenerator_mem_gaussianL2 _) fun n ↦ by
    rw [hW.chaosProj_ouGenerator (hW.ouPseudoInverse_mem_ouGeneratorDom F),
      hW.chaosProj_ouPseudoInverse, smul_neg, neg_neg, smul_smul]

/-- `L⁻¹ L F = F - E F` for `F` in the domain of `L`. -/
theorem ouPseudoInverse_ouGenerator (hW : IsIsonormal W P) {F : Lp ℝ 2 P}
    (hF : F ∈ ouGeneratorDom W P) :
    ouPseudoInverse W P (ouGenerator W P F) = F - toL2 P fun _ ↦ ∫ ω, F ω ∂P :=
  hW.eq_sub_toL2_integral (mem_ouGeneratorDom_iff_summable.1 hF).1
    (hW.ouPseudoInverse_mem_gaussianL2 _) fun n ↦ by
      rw [hW.chaosProj_ouPseudoInverse, hW.chaosProj_ouGenerator hF, smul_neg, neg_neg, smul_smul,
        mul_comm]

/-- **The pseudo-inverse of the generator.** For a square-integrable functional `F` of `W`,
`L⁻¹ F` is in the domain of `L` and `L L⁻¹ F = F - E F`; if `F` is in the domain of `L`, then also
`L⁻¹ L F = F - E F`. -/
theorem ouPseudoInverse_spec (hW : IsIsonormal W P) {F : Lp ℝ 2 P} (hF : F ∈ gaussianL2 W P) :
    ouPseudoInverse W P F ∈ ouGeneratorDom W P ∧
      ouGenerator W P (ouPseudoInverse W P F) = F - toL2 P (fun _ ↦ ∫ ω, F ω ∂P) ∧
      (F ∈ ouGeneratorDom W P →
        ouPseudoInverse W P (ouGenerator W P F) = F - toL2 P (fun _ ↦ ∫ ω, F ω ∂P)) :=
  ⟨hW.ouPseudoInverse_mem_ouGeneratorDom F, hW.ouGenerator_ouPseudoInverse hF,
    hW.ouPseudoInverse_ouGenerator⟩

/-- `P_t` is `1`-Lipschitz on `L²(P)` for `t ≥ 0`. -/
theorem lipschitzWith_ouSemigroup (hW : IsIsonormal W P) {t : ℝ} (ht : 0 ≤ t) :
    LipschitzWith 1 (ouSemigroup W P t) :=
  LipschitzWith.mk_one fun F G ↦ by
    have h := hW.ouSemigroup_map_add ht (F - G) G
    rw [sub_add_cancel] at h
    rw [dist_eq_norm, dist_eq_norm, h, add_sub_cancel_right]
    exact hW.norm_ouSemigroup_le ht _

open ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- Along an orthonormal family, pulling back a function of the coordinates of `ℝⁿ` commutes with
the chaos semigroups. -/
theorem ouSemigroup_compMeasurePreserving (hW : IsIsonormal W P) {k : ι → H}
    (hk : Orthonormal ℝ k) (t : ℝ)
    (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
    ouSemigroup W P t (Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)) g) =
      Lp.compMeasurePreservingₗᵢ ℝ (wVec W k)
        ((hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k))
        (ouSemigroup (fun v x : EuclideanSpace ℝ ι ↦ ⟪v, x⟫) (stdGaussian _) t g) := by
  have hV := (hW.hasLaw_wVec hk).measurePreserving (hW.measurable_wVec k)
  set K : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι)) →ₗᵢ[ℝ] Lp ℝ 2 P :=
    Lp.compMeasurePreservingₗᵢ ℝ (wVec W k) hV with hK
  set W' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ℝ := fun v x ↦ ⟪v, x⟫
  have hW' : IsIsonormal W' (stdGaussian _) := isIsonormal_inner_stdGaussian
  -- `K` maps each chaos of `ℝⁿ` into the chaos of `W` of the same order.
  have hchaos (n : ℕ) (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      K (chaosProj W' (stdGaussian _) n g) ∈ wienerChaos W P n := by
    refine wienerChaos_le (K := (wienerChaos W P n).comap K.toLinearMap)
      ((isClosed_wienerChaos W P n).preimage K.continuous) (fun u ↦ ?_)
      (chaosProj_apply_mem W' _ n g)
    have hw := hW'.memLp_wickPower n u (p := 2) ENNReal.ofNat_ne_top
    have hKw : K (toL2 _ (wickPower W' n u)) = toL2 P (wickPower W n (∑ i, u i • k i)) := by
      rw [← toL2_congr_ae (hW.isLinearRandomField.wickPower_inner_wVec_ae_eq hk n u)]
      rw [hK, Lp.compMeasurePreservingₗᵢ_apply]
      exact hw.aestronglyMeasurable.compMeasurePreserving_toL2 hV
    rw [Submodule.mem_comap]
    exact hKw ▸ toL2_wickPower_mem_wienerChaos W P n _
  have hsum (g : Lp ℝ 2 (stdGaussian (EuclideanSpace ℝ ι))) :
      HasSum (fun n ↦ K (chaosProj W' (stdGaussian _) n g)) (K g) :=
    (hW'.hasSum_chaosProj (F := g) (by simp [W'])).mapL K.toContinuousLinearMap
  have hproj (n : ℕ) : chaosProj W P n (K g) = K (chaosProj W' (stdGaussian _) n g) :=
    hW.chaosProj_of_hasSum (hsum g) (fun m ↦ hchaos m g) n
  rw [ouSemigroup_def, ouSemigroup_def, K.isometry.isClosedEmbedding.map_tsum]
  simp only [hproj, map_smul]

end IsIsonormal

end TauCeti
