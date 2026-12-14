/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Normalization
import TauCeti.Probability.Martingale.Transform.WeakOne
import TauCeti.Probability.Process.Filtration.BackwardLimit

/-!
# Weak `L¹` bounds for martingale transforms on windows of `ℤ`

Let `ℱ` be a filtration indexed by `ℤ` with σ-finite levels, let `z : Ω → E →L[ℝ] Y` be the
coefficient field of the initial value and let `v j : Ω → E →L[ℝ] Y` be predictable coefficient
fields: every orbit `ω ↦ v j ω x` is strongly `ℱ (j - 1)`-measurable. A *finite test* on the
window `[a, b]` is a martingale on a cover (`TauCeti.MartingaleOnCover`) that is constant up to
time `a` and from time `b` on. Its transform is

`T g = z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))`.

**Theorem** (`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le`). If, for some `1 ≤ q < ∞`,
the transform satisfies the weak-type bound `‖T g‖_{q, ∞} ≤ K ‖g b‖_q` on every finite test `g`
with `g b ∈ Lᵠ`, then it satisfies the weak-type `(1, 1)` bound

`‖T f‖_{1, ∞} ≤ 34 K ‖f b‖₁`

for every martingale on a cover `f` that is constant up to time `a` and has `f b ∈ L¹`. This is the
weak `(1, 1)` estimate for the terminal transform that Hytönen, van Neerven, Veraar and Weis
deduce from Gundy's decomposition. No bound on the coefficients is assumed, and no separability of
`E`: the coefficients enter through the transform alone.

## Implementation notes

The coefficients are first replaced by the normalized fields of
`TauCeti.exists_normalized_coefficients`, which define the same transform of every martingale on a
cover. Testing the weak bound on the finite tests with the single difference `d • x` revealed at
time `j`, where `d` is a real `ℱ j`-measurable function with `|d| ≤ 1` and `E[d | ℱ (j - 1)] = 0`,
bounds the normalized field by `‖v' j x‖ ≤ 2 ^ (1 / q) K ‖x‖` almost everywhere, for every vector
`x`.

The window is then shifted to the filtration `k ↦ ℱ (a + k)` indexed by `ℕ`, and the transform
is bounded by the `ℕ`-indexed estimate `MeasureTheory.Martingale.eLorentzNorm_transform_le`, with
constant `18 K + 8 · 2 ^ (1 / q) K ≤ 34 K`. That estimate applies its weak `(q, q)` hypothesis
to the good part of the Gundy decomposition of `f`, whose initial value `1_{‖f a‖ < t} f a` is
measurable for the tail σ-algebra `⨅ j, ℱ j` because `f` is constant before `a`. A martingale
indexed by `ℕ` with tail-measurable initial value extends, constant before `a` and after `b`, to a
finite test on `ℤ`, so the hypothesis on finite tests suffices.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I:
  Martingales and Littlewood–Paley Theory*, Springer (2016), Section 3.5.c, pp. 229–235.
* R. F. Gundy, *A decomposition for `L¹`-bounded martingales*, Ann. Math. Statist. 39 (1968),
  134–138.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti.MartingaleOnCover

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℤ m}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [CompleteSpace E] in
/-- The transform of a process `F'` indexed by `ℕ`, shifted to start at time `a`, is the transform
of any process `F` indexed by `ℤ` that agrees with it on the window `[a, a + n]`. -/
private theorem transform_shift_eq (z : Ω → E →L[ℝ] Y) (v : ℤ → Ω → E →L[ℝ] Y) {a : ℤ} {n : ℕ}
    {F : ℤ → Ω → E} {F' : ℕ → Ω → E} (hF : ∀ k ≤ n, F' k = F (a + k)) (ω : Ω) :
    z ω (F' 0 ω) + ∑ k ∈ range n, v (a + ((k + 1 : ℕ) : ℤ)) ω (F' (k + 1) ω - F' k ω) =
      z ω (F a ω) + ∑ j ∈ Ioc a (a + n), v j ω (F j ω - F (j - 1) ω) := by
  -- Reindex `(a, a + n]` as the translate of `(0, n]`.
  have hIoc := map_add_left_Ioc (0 : ℤ) n a
  rw [add_zero] at hIoc
  rw [← hIoc, sum_map, sum_Ioc_zero_natCast_eq_sum_range, hF 0 n.zero_le, Nat.cast_zero, add_zero]
  refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
  have hk := mem_range.1 hk
  rw [hF (k + 1) hk, hF k hk.le, addLeftEmbedding_apply, ← add_assoc, add_sub_cancel_right,
    Nat.cast_succ, add_assoc]

omit [CompleteSpace E] in
/-- Coefficient fields that agree almost everywhere on the differences of a martingale on a cover
give almost everywhere equal transforms of it. -/
private theorem transform_ae_eq {z : Ω → E →L[ℝ] Y} {v v' : ℤ → Ω → E →L[ℝ] Y}
    (hvv' : ∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → ∀ j,
      (fun ω ↦ v' j ω (f j ω - f (j - 1) ω)) =ᵐ[μ] fun ω ↦ v j ω (f j ω - f (j - 1) ω))
    {F : ℤ → Ω → E} (hF : MartingaleOnCover F ℱ μ) (a b : ℤ) :
    (fun ω ↦ z ω (F a ω) + ∑ j ∈ Ioc a b, v' j ω (F j ω - F (j - 1) ω)) =ᵐ[μ]
      fun ω ↦ z ω (F a ω) + ∑ j ∈ Ioc a b, v j ω (F j ω - F (j - 1) ω) := by
  filter_upwards [(eventually_all_finset (Ioc a b)).2 fun j _ ↦ hvv' F hF j] with ω hω
  exact congrArg _ (sum_congr rfl hω)

variable [SigmaFiniteFiltration μ ℱ]

/-- **A single martingale difference.** For a real `ℱ j`-measurable integrable `d` with
`E[d | ℱ (j - 1)] = 0` and a vector `x`, the process that vanishes before time `j` and equals
`d • x` from time `j` on is a martingale on a cover. -/
private theorem martingaleOnCover_ite_smul {j : ℤ} {d : Ω → ℝ} (hd : StronglyMeasurable[ℱ j] d)
    (hdi : Integrable d μ) (hd0 : μ[d | ℱ (j - 1)] =ᵐ[μ] 0) (x : E) :
    MartingaleOnCover (fun i ↦ if j ≤ i then fun ω ↦ d ω • x else 0) ℱ μ := by
  have hint (i : ℤ) : Integrable (if j ≤ i then fun ω ↦ d ω • x else 0) μ := by
    split_ifs
    exacts [hdi.smul_const x, integrable_zero Ω E μ]
  have had (i : ℤ) : StronglyMeasurable[ℱ i] (if j ≤ i then fun ω ↦ d ω • x else 0) := by
    split_ifs with h
    exacts [(hd.smul_const x).mono (ℱ.mono h), stronglyMeasurable_const]
  refine of_succ had (fun _ i _ ↦ (hint i).sigmaIntegrable) fun i ↦ ?_
  rw [Int.succ_eq_succ, Int.succ]
  by_cases hij : i + 1 = j
  · -- The step revealing `d • x`: its conditional expectation given `ℱ (j - 1)` vanishes.
    subst hij
    simp only [le_refl, ↓reduceIte, add_le_iff_nonpos_right, show ¬ (1 : ℤ) ≤ 0 by norm_num]
    have hc : μ[fun ω ↦ d ω • x | ℱ i] =ᵐ[μ] 0 := by
      have h := (ContinuousLinearMap.toSpanSingleton ℝ x).comp_condExp_comm (m := ℱ i) hdi
      have hfun : ⇑(ContinuousLinearMap.toSpanSingleton ℝ x) ∘ d = fun ω ↦ d ω • x := by
        funext ω
        simp
      have hi : i + 1 - 1 = i := by ring
      rw [hi] at hd0
      rw [hfun] at h
      filter_upwards [h, hd0] with ω hω h0
      simpa [h0] using hω.symm
    exact (hdi.smul_const x).isRelativeCondExp_condExp.congr_right hc
  · -- Every other step leaves the process unchanged.
    have heq : (if j ≤ i + 1 then fun ω ↦ d ω • x else 0) =
        (if j ≤ i then fun ω ↦ d ω • x else (0 : Ω → E)) := by
      by_cases h : j ≤ i
      · simp only [h, show j ≤ i + 1 by omega, ↓reduceIte]
      · simp only [h, show ¬ j ≤ i + 1 by omega, ↓reduceIte]
    rw [heq]
    exact (hint i).sigmaIntegrable.isRelativeCondExp_self (had i).aestronglyMeasurable

/-- **Extending a martingale from a window.** A martingale `g` for the shifted filtration
`k ↦ ℱ (a + k)` indexed by `ℕ`, whose initial value is measurable for the tail σ-algebra, extends
to a martingale on a cover for `ℱ` that is constant up to time `a` and from time `a + n` on. -/
private theorem martingaleOnCover_extend {a : ℤ} (n : ℕ) {g : ℕ → Ω → E}
    (hg : Martingale g (ℱ.comp (Nat.mono_cast.const_add a)) μ)
    (hg₀ : StronglyMeasurable[⨅ j, ℱ j] (g 0)) :
    MartingaleOnCover (fun j ↦ g (min (j - a).toNat n)) ℱ μ := by
  have had (j : ℤ) : StronglyMeasurable[ℱ j] (g (min (j - a).toNat n)) := by
    by_cases hj : j ≤ a
    · rw [show (j - a).toNat = 0 by omega, Nat.zero_min]
      exact hg₀.mono (iInf_le _ j)
    · have h := hg.stronglyAdapted (min (j - a).toNat n)
      rw [Filtration.comp_apply] at h
      exact h.mono (ℱ.mono (by omega))
  refine of_succ had (fun _ j _ ↦ (hg.integrable _).sigmaIntegrable) fun i ↦ ?_
  rw [Int.succ_eq_succ, Int.succ]
  by_cases hi : a ≤ i ∧ (i - a).toNat < n
  · -- Inside the window the extension takes one step of `g`.
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = a + k := ⟨(i - a).toNat, by omega⟩
    have hk : (a + k - a).toNat = k := by omega
    rw [hk] at hi
    rw [show (a + k + 1 - a).toNat = k + 1 by omega, hk, min_eq_left (by omega),
      min_eq_left hi.2.le]
    have h := hg.condExp_ae_eq k.le_succ
    rw [Filtration.comp_apply] at h
    exact (hg.integrable (k + 1)).isRelativeCondExp_condExp.congr_right h
  · -- Outside the window the extension does not move.
    have heq : min (i + 1 - a).toNat n = min (i - a).toNat n := by omega
    rw [heq]
    exact (hg.integrable _).sigmaIntegrable.isRelativeCondExp_self (had i).aestronglyMeasurable

/-- The weak `(q, q)` bound on finite tests, applied to the single difference `d • x` revealed at
time `j` (`martingaleOnCover_ite_smul`), bounds the transform of `d • x` by `v j`. These are the
tests that control the normalized coefficients of `TauCeti.exists_normalized_coefficients`. -/
private theorem eLorentzNorm_apply_smul_le {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ j ∈ Ioc a' b', v j ω (g j ω - g (j - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ)
    {j : ℤ} {d : Ω → ℝ} (hd : StronglyMeasurable[ℱ j] d) (hd1 : ∀ ω, |d ω| ≤ 1)
    (hdi : Integrable d μ) (hd0 : μ[d | ℱ (j - 1)] =ᵐ[μ] 0) (x : E) :
    eLorentzNorm (fun ω ↦ v j ω (d ω • x)) (ENNReal.ofReal q) ∞ μ ≤
      K * eLpNorm (fun ω ↦ d ω • x) (ENNReal.ofReal q) μ := by
  have hdx : Integrable (fun ω ↦ d ω • x) μ := hdi.smul_const x
  have hmem : MemLp (fun ω ↦ d ω • x) (ENNReal.ofReal q) μ :=
    (MeasureTheory.memLp_one_iff_integrable.2 hdx).of_le_of_le
      (memLp_top_of_bound hdx.aestronglyMeasurable ‖x‖ (.of_forall fun ω ↦ by
        rw [norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg x) (by simpa using hd1 ω)))
      one_ne_zero (ENNReal.one_le_ofReal.2 hq) le_top
  have h := hK (show j - 1 ≤ j by omega) (martingaleOnCover_ite_smul hd hdi hd0 x)
    (fun i hi ↦ by simp [show ¬ j ≤ i by omega, show ¬ j ≤ j - 1 by omega])
    (fun i hi ↦ by simp [hi]) (by simpa using hmem)
  have hIoc : Ioc (j - 1) j = {j} := by
    ext i
    simp only [mem_Ioc, mem_singleton]
    omega
  simpa [hIoc, show ¬ j ≤ j - 1 by omega] using h

/-- A martingale on a cover with `f b ∈ L¹`, stopped at time `b` and shifted to start at time `a`,
is a martingale for the shifted filtration `k ↦ ℱ (a + k)` indexed by `ℕ`. -/
private theorem martingale_min_add_natCast {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    {b : ℤ} (hfb : Integrable (f b) μ) (a : ℤ) :
    Martingale (fun k : ℕ ↦ f (min (a + k) b)) (ℱ.comp (Nat.mono_cast.const_add a)) μ := by
  have hfst : MartingaleOnCover (fun i ↦ f (min i b)) ℱ μ := by
    have hsp : MeasureTheory.stoppedProcess f (fun _ ↦ (b : WithTop ℤ)) =
        fun i ↦ f (min i b) := by
      funext i ω
      rcases le_total i b with h | h
      · rw [MeasureTheory.stoppedProcess_eq_of_le (τ := fun _ ↦ (b : WithTop ℤ)) (ω := ω)
          (WithTop.coe_le_coe.2 h), min_eq_left h]
      · rw [MeasureTheory.stoppedProcess_eq_of_ge (τ := fun _ ↦ (b : WithTop ℤ)) (ω := ω)
          (WithTop.coe_le_coe.2 h), min_eq_right h]
        simp
    exact hsp ▸ hf.stoppedProcess (isStoppingTime_const ℱ b)
  have hint (k : ℕ) : Integrable (f (min (a + k) b)) μ :=
    MeasureTheory.memLp_one_iff_integrable.1 <| hf.memLp_of_le (i := min (a + k) b)
      (min_le_right _ _) le_rfl (MeasureTheory.memLp_one_iff_integrable.2 hfb)
  exact (martingaleOnCover_iff hint).1 (hfst.comp _)

/-- The weak `(q, q)` bound on finite tests gives the weak `(q, q)` bound for the transform by
`v'` of every martingale `g` for the shifted filtration `k ↦ ℱ (a + k)` with tail-measurable
initial value, when `v'` agrees with `v` on martingale differences. The extension of `g` to a
finite test on `[a, b]` (`martingaleOnCover_extend`) has the same transform. -/
private theorem eLorentzNorm_shift_transform_le {z : Ω → E →L[ℝ] Y} {v v' : ℤ → Ω → E →L[ℝ] Y}
    (hv'v : ∀ f : ℤ → Ω → E, MartingaleOnCover f ℱ μ → ∀ j,
      (fun ω ↦ v' j ω (f j ω - f (j - 1) ω)) =ᵐ[μ] fun ω ↦ v j ω (f j ω - f (j - 1) ω))
    {q : ℝ} {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ j ∈ Ioc a' b', v j ω (g j ω - g (j - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ)
    {a b : ℤ} (hab : a ≤ b) {g : ℕ → Ω → E}
    (hg : Martingale g (ℱ.comp (Nat.mono_cast.const_add a)) μ)
    (hg₀ : StronglyMeasurable[⨅ j, ℱ j] (g 0))
    (hgn : MemLp (g (b - a).toNat) (ENNReal.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range (b - a).toNat,
        v' (a + ((k + 1 : ℕ) : ℤ)) ω (g (k + 1) ω - g k ω)) (ENNReal.ofReal q) ∞ μ ≤
      K * eLpNorm (g (b - a).toNat) (ENNReal.ofReal q) μ := by
  set n := (b - a).toNat with hndef
  have hn : a + n = b := by omega
  set G : ℤ → Ω → E := fun j ↦ g (min (j - a).toNat n)
  have hG : MartingaleOnCover G ℱ μ := martingaleOnCover_extend n hg hg₀
  have hGb : G b = g n := by simp only [G, ← hndef, min_self]
  have hGk : ∀ k ≤ n, g k = G (a + k) := fun k hk ↦ by
    simp only [G, add_sub_cancel_left, Int.toNat_natCast, min_eq_left hk]
  have hGa : ∀ j ≤ a, G j = G a := fun j hj ↦ by
    simp only [G, show (j - a).toNat = 0 by omega, sub_self, Int.toNat_zero]
  have hGb' : ∀ j, b ≤ j → G j = G b := fun j hj ↦ by
    rw [hGb]
    simp only [G, min_eq_right (show n ≤ (j - a).toNat by omega)]
  calc eLorentzNorm (fun ω ↦ z ω (g 0 ω) + ∑ k ∈ range n,
          v' (a + ((k + 1 : ℕ) : ℤ)) ω (g (k + 1) ω - g k ω)) (ENNReal.ofReal q) ∞ μ
      = eLorentzNorm (fun ω ↦ z ω (G a ω) + ∑ j ∈ Ioc a b, v' j ω (G j ω - G (j - 1) ω))
          (ENNReal.ofReal q) ∞ μ := by
        rw [← hn]
        exact congrArg (eLorentzNorm · _ ∞ μ) (funext (transform_shift_eq z v' hGk))
    _ = eLorentzNorm (fun ω ↦ z ω (G a ω) + ∑ j ∈ Ioc a b, v j ω (G j ω - G (j - 1) ω))
          (ENNReal.ofReal q) ∞ μ := eLorentzNorm_congr_ae (transform_ae_eq hv'v hG a b)
    _ ≤ K * eLpNorm (G b) (ENNReal.ofReal q) μ := hK hab hG hGa hGb' (hGb ▸ hgn)
    _ = K * eLpNorm (g n) (ENNReal.ofReal q) μ := by rw [hGb]

/-- **Weak `L¹` bound for martingale transforms on a window of `ℤ`.** Let `ℱ` be a filtration
indexed by `ℤ` with σ-finite levels, let `z` be a coefficient field with a.e. strongly measurable
orbits and `v` predictable coefficient fields, and let `1 ≤ q < ∞`. Suppose that on every finite
test `g` on a window `[a', b']`, a martingale on a cover constant up to time `a'` and from time
`b'` on with `g b' ∈ Lᵠ`, the transform satisfies

`‖z (g a') + ∑_{a' < j ≤ b'} v j (g j - g (j - 1))‖_{q, ∞} ≤ K ‖g b'‖_q`.

Then every martingale on a cover `f` constant up to time `a ≤ b`, with `f b ∈ L¹`, satisfies

`‖z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))‖_{1, ∞} ≤ 34 K ‖f b‖₁`. -/
theorem eLorentzNorm_transform_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ}
    (hab : a ≤ b) (hfa : ∀ j ≤ a, f j = f a) (hfb : Integrable (f b) μ)
    {z : Ω → E →L[ℝ] Y} (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    {v : ℤ → Ω → E →L[ℝ] Y} (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ j ∈ Ioc a' b', v j ω (g j ω - g (j - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) 1 ∞ μ ≤
      34 * K * eLpNorm (f b) 1 μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  -- Normalize the coefficients; the tests on single differences bound the normalized ones by
  -- `L = 2 ^ (1 / q) K`.
  obtain ⟨v', hv'm, -, -, hv'v, -, hv'w⟩ := exists_normalized_coefficients (μ := μ) v hv
  set L : ℝ≥0 := 2 ^ q⁻¹ * K with hLdef
  have hL (j : ℤ) (x : E) : ∀ᵐ ω ∂μ, ‖v' j ω x‖ₑ ≤ L * ‖x‖ₑ := by
    have hLp : (2 : ℝ≥0∞) ^ (ENNReal.ofReal q)⁻¹.toReal * K = L := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le, hLdef, ENNReal.coe_mul,
        ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hq0.le), ENNReal.coe_ofNat]
    exact hLp ▸ hv'w j x _ K (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      fun d hd hd1 hdi hd0 ↦ eLorentzNorm_apply_smul_le hq hK hd hd1 hdi hd0 x
  -- Shift the window to the filtration `k ↦ ℱ (a + k)` indexed by `ℕ`, on which `f` stopped at `b`
  -- is a martingale whose initial value `f a` is tail-measurable, as `f` is constant before `a`.
  set n := (b - a).toNat
  have hn : a + n = b := by omega
  set f' : ℕ → Ω → E := fun k ↦ f (min (a + k) b)
  have hf'f : ∀ k ≤ n, f' k = f (a + k) := fun k hk ↦ by
    simp only [f', min_eq_left (show a + (k : ℤ) ≤ b by omega)]
  have hf'₀ : StronglyMeasurable[⨅ j, ℱ j] (f' 0) := by
    have hlim (ω : Ω) : limUnder atBot (fun j ↦ f j ω) = f' 0 ω := by
      simp only [f', Nat.cast_zero, add_zero, min_eq_left hab]
      exact (tendsto_const_nhds.congr' ((eventually_le_atBot a).mono fun j hj ↦
        by rw [hfa j hj])).limUnder_eq
    simpa only [hlim] using hf.stronglyAdapted.stronglyMeasurable_iInf_limUnder_atBot
  -- The `ℕ`-indexed estimate, with the normalized coefficients bounded by `L`.
  have h := Martingale.eLorentzNorm_transform_le (n := n) (v := fun k ↦ v' (a + k))
    (martingale_min_add_natCast hf hfb a) hf'₀ hz
    (fun k _ x ↦ ((hv'm (a + ((k + 1 : ℕ) : ℤ)) x).mono (ℱ.le _)).aestronglyMeasurable)
    (fun k _ x ↦ hL _ x) hq
    fun g hg hg₀ hgn ↦ eLorentzNorm_shift_transform_le hv'v hK hab hg hg₀ hgn
  -- `18 K + 8 · 2 ^ (1 / q) K ≤ 34 K`.
  have hL2 : L ≤ 2 * K := by
    rw [hLdef]
    gcongr
    rw [← NNReal.coe_le_coe, NNReal.coe_rpow, NNReal.coe_ofNat]
    exact Real.rpow_le_self_of_one_le one_le_two (inv_le_one_of_one_le₀ hq)
  calc eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) 1 ∞ μ
      = eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v' j ω (f j ω - f (j - 1) ω)) 1 ∞ μ :=
        (eLorentzNorm_congr_ae (transform_ae_eq hv'v hf a b)).symm
    _ = eLorentzNorm (fun ω ↦ z ω (f' 0 ω) + ∑ k ∈ range n,
          v' (a + ((k + 1 : ℕ) : ℤ)) ω (f' (k + 1) ω - f' k ω)) 1 ∞ μ := by
        rw [← hn]
        exact (congrArg (eLorentzNorm · 1 ∞ μ) (funext (transform_shift_eq z v' hf'f))).symm
    _ ≤ (18 * K + 8 * L) * eLpNorm (f (min (a + n) b)) 1 μ := h
    _ ≤ (18 * K + 8 * (2 * K)) * eLpNorm (f b) 1 μ := by
        rw [hn, min_self]
        gcongr
        exact_mod_cast hL2
    _ = 34 * K * eLpNorm (f b) 1 μ := by ring

end TauCeti.MartingaleOnCover
