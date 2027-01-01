/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Arend Mellendijk, OpenAI Codex
-/
module

public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Contour.Residue.RegularPart

/-!
# The residue at a simple pole as a limit

For `f : ℂ → ℂ` with a **simple pole** at `z₀` (`meromorphicOrderAt f z₀ = −1`), the residue
`TauCeti.Contour.residue f z₀` is the elementary limit `lim_{z→z₀} (z − z₀) · f z` — the textbook
recipe for computing residues at simple poles. This file records that limit and its converse: the
residue *equals* the limit whenever `f` is meromorphic at `z₀` and the limit exists.

The order-`(−1)` Laurent coefficient of `f` at a simple pole is the trailing coefficient
`meromorphicTrailingCoeffAt f z₀` (via
`TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one`),
and Mathlib records that this trailing coefficient is the limit of `(· − z₀) ^ (−order) • f`
(`MeromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt`). Here we phrase the statement directly on
`(z − z₀) · f z`, valid whenever the pole order is at most `1` (`−1 ≤ order`, so no pole or a simple
pole): at a genuine simple pole the limit is the residue, and where `f` is analytic (or has a higher
zero) both the residue and the limit are `0`.

The converse `residue_eq_of_tendsto_sub_mul` turns the limit into a *computation* rule: if
`(z − z₀) · f z` converges as `z → z₀`, then the residue is exactly that limit. This is the
direction one uses in practice to read off a residue.

## Main results

* `TauCeti.Contour.tendsto_sub_mul_nhds_residue_of_order_eq_neg_one` — at a simple pole
  (`meromorphicOrderAt f z₀ = −1`), `(z − z₀) · f z → residue f z₀`.
* `TauCeti.Contour.tendsto_sub_mul_nhds_residue` — the same limit whenever `−1 ≤ meromorphicOrderAt
  f z₀` (at most a simple pole); the analytic case gives the limit `0 = residue f z₀`.
* `TauCeti.Contour.residue_eq_of_tendsto_sub_mul` — the converse: if `f` is meromorphic at `z₀` and
  `(z − z₀) · f z` converges to `L`, then `residue f z₀ = L`.
* `TauCeti.Contour.residue_mul_of_neg_one_le` — at most a simple pole weighted by a function `w`
  analytic at `z₀`: `residue (f · w) z₀ = residue f z₀ · w z₀`.
* `TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul` — if `f` is holomorphic on a punctured
  neighbourhood of `z₀` and `(z − z₀) · f z` converges, then `f` is meromorphic at `z₀`, so the
  converse applies without a separate meromorphy hypothesis.
* `TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul` — a punctured limit of
  `(z − z₀) · f z` forces `−1 ≤ meromorphicOrderAt f z₀`, with no meromorphy hypothesis: if `f` is
  not meromorphic at `z₀` the order is `0` by convention. When `MeromorphicAt f z₀` holds, this
  says the pole is at worst simple.
* `TauCeti.Contour.residue_sub_inv` — `residue (fun z => (z − z₀)⁻¹) z₀ = 1`, and
  `TauCeti.Contour.residue_const_mul_sub_inv` — `residue (fun z => c · (z − z₀)⁻¹) z₀ = c`: the
  elementary simple-pole residues, read off from the converse rule.
* `TauCeti.Contour.analyticAt_const_mul_sub_inv` — the principal part `A · (z − s)⁻¹` is analytic
  at every point where it is not a genuine pole: whenever `A = 0` or `z ≠ s`.
* `TauCeti.Contour.residue_eq_of_eventuallyEq_div_sub` — a function of the form `φ(z)/(z − z₀)`
  near `z₀`, with `φ` analytic at `z₀`, has residue `φ(z₀)`.
* `TauCeti.Contour.residue_add_div_sub_mul_of_analyticAt`: for `G` and `H` analytic at `z₀`, the
  residue of `(G(z) + r/(z − z₀)) · H(z)` at `z₀` is `r · H(z₀)`.
* `MeromorphicAt.isBigO_sub_inv_smul_residue` — for a function into a complex Banach space,
  subtracting the residue term leaves a bounded remainder whenever the meromorphic pole order is
  at most one, including removable points.

## Provenance

Adapted from the AINTLIB `LeanModularForms` project (the residue material of
`ForMathlib/GeneralizedResidueTheory/Residue.lean`), and built on Mathlib's trailing-coefficient
limit API (`MeromorphicAt.tendsto_nhds_meromorphicTrailingCoeffAt`) and the order/convergence
dictionary in `Mathlib/Analysis/Meromorphic/Order.lean`. The `div_sub` residue lemma follows the
lean-DLMF project (<https://github.com/bjbraams/lean-DLMF>), file
`DLMFMathlib/Analysis/Complex/VerticalResidues.lean`.

The bounded-remainder argument adapts `simplePole_sub_residue_isBigO_one` from
[Arend Mellendijk, PrimeNumberTheoremAnd, ResidueCalcOnRectangles.lean]
(https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/b97f1b43583156849d48c5615fa39a7090bf9133/PrimeNumberTheoremAnd/ResidueCalcOnRectangles.lean),
using the native residue and allowing a zero analytic numerator.

## References

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Asymptotics Filter Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {z₀ : ℂ}

/-- The order of `(z − z₀) · f z` at `z₀` is one more than the order of `f`: multiplying by the
simple factor `(· − z₀)` (order `1`) shifts the meromorphic order up by one. -/
private theorem meromorphicOrderAt_sub_mul (hf : MeromorphicAt f z₀) :
    meromorphicOrderAt (fun z => (z - z₀) * f z) z₀ = 1 + meromorphicOrderAt f z₀ := by
  have hid : MeromorphicAt (fun z : ℂ => z - z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h := meromorphicOrderAt_mul hid hf
  rwa [meromorphicOrderAt_id_sub_const] at h

/-- If `-1 ≤ x` in `WithTop ℤ`, then either `x = -1` (a simple pole) or `0 ≤ x` (no pole). -/
private theorem eq_neg_one_or_zero_le {x : WithTop ℤ} (h : -1 ≤ x) : x = -1 ∨ 0 ≤ x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact Or.inr le_top
  · lift x to ℤ using hx with n
    have hc1 : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
    have hc0 : (0 : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by norm_cast
    rw [hc1, WithTop.coe_le_coe] at h
    rcases eq_or_lt_of_le h with heq | hlt
    · exact Or.inl (by rw [hc1, ← heq])
    · exact Or.inr (by rw [hc0, WithTop.coe_le_coe]; omega)

/-- If `0 ≤ 1 + x` in `WithTop ℤ`, then `-1 ≤ x`. -/
private theorem neg_one_le_of_zero_le_one_add {x : WithTop ℤ} (h : 0 ≤ 1 + x) : -1 ≤ x := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · exact le_top
  · lift x to ℤ using hx with n
    have hc1 : (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) := by norm_cast
    have h' : (0 : ℤ) ≤ 1 + n := by exact_mod_cast h
    rw [hc1, WithTop.coe_le_coe]
    omega

/-- **A punctured limit of `(z − z₀) · f z` bounds the order of `f` below by `−1`.** If that
product converges, the order of `(z − z₀) · f z` is nonnegative, hence `−1 ≤ meromorphicOrderAt f
z₀` — the hypothesis the Hungerbühler–Wasem half-residue theorem consumes. No meromorphy of `f` is
assumed: when `f` is not meromorphic at `z₀` its order is `0` by convention, so the bound holds
there by that convention alone. Only when `MeromorphicAt f z₀` does it say the pole is at worst
simple, and only then does the same limit compute the residue, via
`residue_eq_of_tendsto_sub_mul`. -/
theorem neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul {L : ℂ}
    (h : Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 L)) :
    ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀ := by
  -- a function that is not meromorphic has order `0` by convention
  by_cases hf : MeromorphicAt f z₀
  swap
  · rw [meromorphicOrderAt_of_not_meromorphicAt hf]
    exact_mod_cast (by norm_num : (-1 : ℤ) ≤ 0)
  have hg : MeromorphicAt (fun z : ℂ => (z - z₀) * f z) z₀ :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul hf
  have hgnn : 0 ≤ meromorphicOrderAt (fun z => (z - z₀) * f z) z₀ :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hg).1 ⟨L, h⟩
  rw [meromorphicOrderAt_sub_mul hf] at hgnn
  simpa using neg_one_le_of_zero_le_one_add hgnn

/-- **The residue at a simple pole is `lim_{z→z₀} (z − z₀) · f z`.** If `f` has a simple pole at
`z₀` (`meromorphicOrderAt f z₀ = −1`), then `(z − z₀) · f z` converges to `residue f z₀` as
`z → z₀`. -/
theorem tendsto_sub_mul_nhds_residue_of_order_eq_neg_one (hord : meromorphicOrderAt f z₀ = -1) :
    Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (residue f z₀)) := by
  have hf : MeromorphicAt f z₀ :=
    meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [hord]; decide)
  have huntop : (meromorphicOrderAt f z₀).untop₀ = -1 := by rw [hord]; exact WithTop.untop₀_coe (-1)
  have h := hf.tendsto_nhds_meromorphicTrailingCoeffAt
  rw [huntop, ← residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one hord] at h
  refine h.congr fun z => ?_
  simp [Pi.smul_apply', neg_neg, smul_eq_mul]

/-- **The residue as a limit, at most a simple pole.** If `f` has at most a simple pole at `z₀`
(`−1 ≤ meromorphicOrderAt f z₀`), then `(z − z₀) · f z → residue f z₀` as `z → z₀`. In the analytic
case (order `≥ 0`) both the residue and the limit are `0`. -/
theorem tendsto_sub_mul_nhds_residue (hf : MeromorphicAt f z₀)
    (hord : -1 ≤ meromorphicOrderAt f z₀) :
    Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 (residue f z₀)) := by
  rcases eq_neg_one_or_zero_le hord with hpole | hge
  · exact tendsto_sub_mul_nhds_residue_of_order_eq_neg_one hpole
  · rw [residue_eq_zero_of_meromorphicOrderAt_nonneg hf hge]
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hf hge
    have hsub : Tendsto (fun z : ℂ => z - z₀) (𝓝[≠] z₀) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ => z - z₀) (𝓝 z₀) (𝓝 0) := by
        simpa using (continuous_sub_right z₀).tendsto z₀
      exact h0.mono_left nhdsWithin_le_nhds
    simpa using hsub.mul hc

/-- **Computing a residue as a limit (converse).** If `f` is meromorphic at `z₀` and the product
`(z − z₀) · f z` converges to `L` as `z → z₀`, then `residue f z₀ = L`. This is the direction used
in practice to read off a residue. -/
theorem residue_eq_of_tendsto_sub_mul {L : ℂ} (hf : MeromorphicAt f z₀)
    (h : Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 L)) :
    residue f z₀ = L := by
  exact tendsto_nhds_unique
    (tendsto_sub_mul_nhds_residue hf (neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul h)) h

/-- **Weighting a simple pole by an analytic function.** If `f` has at most a simple pole at `z₀`
(`−1 ≤ meromorphicOrderAt f z₀`) and `w` is analytic at `z₀`, then the residue of `f · w` at `z₀`
is `residue f z₀ · w z₀`. -/
theorem residue_mul_of_neg_one_le {w : ℂ → ℂ} (hf : MeromorphicAt f z₀)
    (hord : -1 ≤ meromorphicOrderAt f z₀) (hw : AnalyticAt ℂ w z₀) :
    residue (fun z => f z * w z) z₀ = residue f z₀ * w z₀ :=
  residue_eq_of_tendsto_sub_mul (hf.mul hw.meromorphicAt)
    (((tendsto_sub_mul_nhds_residue hf hord).mul
      (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr fun z => by ring)

/-- The reciprocal `(· − z₀)⁻¹` of the simple factor `(· − z₀)` is meromorphic at `z₀`. -/
theorem meromorphicAt_sub_inv (z₀ : ℂ) : MeromorphicAt (fun z => (z - z₀)⁻¹) z₀ :=
  ((analyticAt_id.sub analyticAt_const).meromorphicAt).inv

/-- **A punctured limit of `(z − z₀) · f z` makes `f` meromorphic.** If `f` is holomorphic on a
punctured neighbourhood of `z₀` and `(z − z₀) · f z` converges as `z → z₀`, then `f` is meromorphic
at `z₀`. By `residue_eq_of_tendsto_sub_mul`, the limit is then the residue. -/
theorem meromorphicAt_of_tendsto_sub_mul {L : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ f z)
    (h : Tendsto (fun z => (z - z₀) * f z) (𝓝[≠] z₀) (𝓝 L)) :
    MeromorphicAt f z₀ := by
  classical
  set g : ℂ → ℂ := Function.update (fun z => (z - z₀) * f z) z₀ L with hg_def
  have hg : AnalyticAt ℂ g z₀ := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
      (continuousAt_update_same.mpr h)
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hne
    have heq : (fun w => (w - z₀) * f w) =ᶠ[𝓝 z] g := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      rw [hg_def, Function.update_of_ne hw]
    exact ((differentiableAt_id.sub_const z₀).mul hz).congr_of_eventuallyEq heq.symm
  refine ((meromorphicAt_sub_inv z₀).mul hg.meromorphicAt).congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Pi.mul_apply, hg_def, Function.update_of_ne hz]
  rw [inv_mul_cancel_left₀ (sub_ne_zero.2 hz)]

/-- The residue of the elementary simple pole `(· − z₀)⁻¹` at `z₀` is `1`: since
`(z − z₀) · (z − z₀)⁻¹ → 1` as `z → z₀`, the simple-pole limit formula gives the residue. -/
@[simp]
theorem residue_sub_inv (z₀ : ℂ) : residue (fun z => (z - z₀)⁻¹) z₀ = 1 := by
  refine residue_eq_of_tendsto_sub_mul (meromorphicAt_sub_inv z₀) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (mul_inv_cancel₀ (sub_ne_zero.2 hz)).symm

/-- The residue of `c · (· − z₀)⁻¹` at `z₀` is `c`: scaling the elementary simple pole scales its
residue. -/
-- Deliberately not `@[simp]`: `simp` already derives this from the unconditional
-- `residue_const_mul` together with `residue_sub_inv`, so simpNF rejects the attribute as
-- redundant. Kept as named API because several proofs rewrite with it directly.
theorem residue_const_mul_sub_inv (c z₀ : ℂ) :
    residue (fun z => c * (z - z₀)⁻¹) z₀ = c := by
  rw [residue_const_mul c, residue_sub_inv, mul_one]

/-- A single principal part `A · (w − s)⁻¹` is analytic at `z` if it vanishes or `z ≠ s`. -/
theorem analyticAt_const_mul_sub_inv {A s z : ℂ} (h : A = 0 ∨ z ≠ s) :
    AnalyticAt ℂ (fun w => A * (w - s)⁻¹) z := by
  rcases h with rfl | h
  · simpa using analyticAt_const
  · fun_prop (disch := exact sub_ne_zero.2 h)

/-- At a simple pole written as `F(z) = φ(z)/(z - z₀)` with `φ` analytic at `z₀`, the residue of
`F` is `φ(z₀)`. Removable singularities are included, with `φ(z₀) = 0`. -/
theorem residue_eq_of_eventuallyEq_div_sub {F φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ z₀)
    (hF : ∀ᶠ z in 𝓝[≠] z₀, F z = φ z / (z - z₀)) : residue F z₀ = φ z₀ := by
  rw [residue_congr_nhdsNE hF]
  simpa using residue_div_sub_pow_of_analyticAt hφ 0

/-- For `G` and `H` analytic at `z₀`, the residue of `(G(z) + r/(z - z₀)) · H(z)` at `z₀` is
`r · H(z₀)`. -/
theorem residue_add_div_sub_mul_of_analyticAt {G H : ℂ → ℂ} {r : ℂ} (hG : AnalyticAt ℂ G z₀)
    (hH : AnalyticAt ℂ H z₀) :
    residue (fun z ↦ (G z + r / (z - z₀)) * H z) z₀ = r * H z₀ := by
  have hφ : AnalyticAt ℂ (fun z ↦ ((z - z₀) * G z + r) * H z) z₀ := by fun_prop
  refine (residue_eq_of_eventuallyEq_div_sub hφ
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)).trans (by simp)
  have hz' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  field_simp

open Complex Set

/-- Subtracting principal parts at the `β_k` keeps a function analytic off the `β_k`. -/
theorem analyticAt_sub_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : ℕ → ℂ} {n : ℕ} {b : ℕ → E} {G : ℂ → E} {z : ℂ} (hG : AnalyticAt ℂ G z)
    (hz : ∀ k < n, z ≠ β k) :
    AnalyticAt ℂ (fun z ↦ G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k) z := by
  refine hG.sub (Finset.analyticAt_fun_sum _ fun k hk ↦ ?_)
  have hks : z - β k ≠ 0 := sub_ne_zero.mpr (hz k (Finset.mem_range.mp hk))
  fun_prop (disch := exact hks)

/-- Subtracting principal parts from a function bounded on `U` keeps it bounded on the points of
`U` of large `|Im z|`. -/
theorem exists_norm_sub_sum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : ℂ → E} {U : Set ℂ} {C : ℝ}
    (hG : ∀ z ∈ U, ‖G z‖ ≤ C) (b : ℕ → E) (β : ℕ → ℂ) (n : ℕ) :
    ∃ C' T : ℝ, ∀ z ∈ U, T ≤ |z.im| →
      ‖G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k‖ ≤ C' := by
  refine ⟨C + ∑ k ∈ Finset.range n, ‖b k‖, ∑ k ∈ Finset.range n, |(β k).im| + 1,
    fun z hz hT ↦ (norm_sub_le _ _).trans (add_le_add (hG z hz) ?_)⟩
  refine norm_sum_le_of_le _ fun k hk ↦ ?_
  have h1 : 1 ≤ ‖z - β k‖ := by
    have hk' := Finset.single_le_sum (f := fun k ↦ |(β k).im|) (fun _ _ ↦ abs_nonneg _) hk
    have hi := abs_im_le_norm (z - β k)
    rw [sub_im] at hi
    linarith [abs_sub_abs_le_abs_sub z.im (β k).im]
  rw [norm_smul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h1)

/-- For `G` and `W` analytic at `s`, the residue at `s` of `W(z) (G(z) - ∑_{k<n} b_k/(z - β_k))` is
`-∑ b_k W(β_k)`, summed over the `k < n` with `β_k = s`. -/
theorem residue_mul_sub_sum {G W : ℂ → ℂ} (b β : ℕ → ℂ) (n : ℕ) {s : ℂ}
    (hG : AnalyticAt ℂ G s) (hW : AnalyticAt ℂ W s) :
    residue (fun z ↦ W z * (G z - ∑ k ∈ Finset.range n, (z - β k)⁻¹ • b k)) s =
      -∑ k ∈ Finset.range n with β k = s, b k * W (β k) := by
  have hH : AnalyticAt ℂ
      (fun z ↦ G z - ∑ k ∈ Finset.range n with β k ≠ s, (z - β k)⁻¹ • b k) s := by
    refine hG.sub (Finset.analyticAt_fun_sum _ fun k hk ↦ ?_)
    have hks : s - β k ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm
    fun_prop (disch := exact hks)
  have h := residue_add_div_sub_mul_of_analyticAt
    (r := -∑ k ∈ Finset.range n with β k = s, b k) hH hW
  rw [neg_mul, Finset.sum_mul] at h
  refine Eq.trans ?_ (h.trans (congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ by
    rw [(Finset.mem_filter.mp hk).2])))
  congr 1
  funext z
  have hk : ∑ k ∈ Finset.range n with β k = s, (z - β k)⁻¹ • b k =
      (z - s)⁻¹ * ∑ k ∈ Finset.range n with β k = s, b k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun k ↦ β k = s), hk]
  ring

end TauCeti.Contour

open TauCeti.Contour in
/-- Subtracting the simple residue term from a meromorphic function into a complex Banach space
with pole order at most one leaves a bounded remainder on a punctured neighbourhood. This includes
zero residue and removable points, and imposes no condition on the function's value at the centre.
Completeness is needed because `TauCeti.Contour.residue` is defined to be zero for incomplete
codomains, even at a nonzero simple pole. -/
theorem MeromorphicAt.isBigO_sub_inv_smul_residue {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {z₀ : ℂ} (hf : MeromorphicAt f z₀)
    (horder : ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt f z₀) :
    (f - fun z ↦ (z - z₀)⁻¹ • residue f z₀) =O[𝓝[≠] z₀] (1 : ℂ → ℂ) := by
  obtain ⟨h, hh, hfh⟩ :=
    hf.exists_analyticAt_eventuallyEq_inv_smul_residue_add (by simpa using horder)
  refine ((hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ).congr' ?_ .rfl
  filter_upwards [hfh] with z hz
  rw [Pi.sub_apply, hz, add_sub_cancel_left]

end
