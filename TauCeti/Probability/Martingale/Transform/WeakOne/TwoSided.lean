/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lorentz
public import TauCeti.Probability.Martingale.OnCover
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.OnCover.TwoSidedStopping
import TauCeti.Probability.Martingale.Transform.Normalization
import TauCeti.Probability.Martingale.Transform.WeakOne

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

for every martingale on a cover `f` that is almost everywhere constant up to time `a` and has
`f b ∈ L¹`. This is the
weak `(1, 1)` estimate for the terminal transform that Hytönen, van Neerven, Veraar and Weis
deduce from Gundy's decomposition. No bound on the coefficients is assumed, and no separability of
`E`: the coefficients enter through the transform alone. For `q = 1` the constant is `1` instead of
`34` (`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le_ite`). If `f` is almost everywhere zero
up to time `a`, the initial term `z (f a)` vanishes and the weighted differences alone satisfy the
bound (`TauCeti.MartingaleOnCover.eLorentzNorm_sum_le_ite_of_ae_eq_zero`).

For arbitrary exponents `p` and `r`, an `L^{p,r}` bound `‖T g‖_{p,r} ≤ K ‖g b‖_p` on the finite
tests `g` on `[a, b]` extends with the same constant to every martingale on a cover that is almost
everywhere constant up to time `a`
(`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le_of_ae_eq`).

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
to the good part of the Gundy decomposition of `f`, whose initial value `1_{‖f a‖ < t} f a` must
be measurable for the tail σ-algebra `⨅ j, ℱ j`. As `f` is almost everywhere constant before `a`,
the backward limit `limUnder atBot (f · ω)`, which is tail-measurable, is a version of `f a`;
replacing `f` up to time `a` by it
(`TauCeti.MartingaleOnCover.exists_ae_eq_stronglyMeasurable_iInf`) changes neither the transform
nor `‖f b‖₁`. A martingale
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
  rw [sum_Ioc_add_eq_sum_range, hF 0 n.zero_le, Nat.cast_zero, add_zero]
  refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
  have hk := mem_range.1 hk
  rw [hF (k + 1) hk, hF k hk.le]
  simp [← add_assoc]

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

/-- The weak `(q, q)` bound on finite tests gives the weak `(q, q)` bound for the transform by
`v'` of every martingale `g` for the shifted filtration `k ↦ ℱ (a + k)` with tail-measurable
initial value, when `v'` agrees with `v` on martingale differences. The extension of `g` to a
finite test on `[a, b]` (`TauCeti.martingaleOnCover_extend`) has the same transform. -/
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
  have hG : MartingaleOnCover G ℱ μ := TauCeti.martingaleOnCover_extend n hg hg₀
  have hGb : G b = g n := by simp only [G, ← hndef, min_self]
  have hGk : ∀ k ≤ n, g k = G (a + k) := fun k hk ↦ by
    simp only [G, add_sub_cancel_left, Int.toNat_natCast, min_eq_left hk]
  have hGa : ∀ j ≤ a, G j = G a := fun j hj ↦ by
    have hj0 : (j - a).toNat = 0 := by omega
    simp only [G, hj0, sub_self, Int.toNat_zero]
  have hGb' : ∀ j, b ≤ j → G j = G b := fun j hj ↦ by
    have hnj : n ≤ (j - a).toNat := by omega
    rw [hGb]
    simp only [G, min_eq_right hnj]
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

/-- For arbitrary exponents `p` and `r`, an `L^{p,r}` bound `‖T g‖_{p,r} ≤ K ‖g b‖_p` for the
transform on the finite tests `g` on the window `[a, b]` extends with the same constant `K` to
every martingale on a cover `f` that is almost everywhere constant up to time `a`, with
`f b ∈ Lᵖ`. -/
theorem eLorentzNorm_transform_le_of_ae_eq {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    {a b : ℤ} (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) {p r : ℝ≥0∞} (hfb : MemLp (f b) p μ)
    {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {K : ℝ≥0}
    (hK : ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ → (∀ j ≤ a, g j = g a) →
      (∀ j, b ≤ j → g j = g b) → MemLp (g b) p μ →
      eLorentzNorm (fun ω ↦ z ω (g a ω) + ∑ j ∈ Ioc a b, v j ω (g j ω - g (j - 1) ω)) p r μ ≤
        K * eLpNorm (g b) p μ) :
    eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) p r μ ≤
      K * eLpNorm (f b) p μ := by
  -- The finite test `G` agrees with `f` a.e. on `[a, b]`, so it has a.e. the same transform and
  -- terminal value.
  obtain ⟨G, hG, hGa, hGb, hfG⟩ := exists_ae_eq_window hf hab hfa
  calc eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) p r μ
      = eLorentzNorm (fun ω ↦ z ω (G a ω) + ∑ j ∈ Ioc a b, v j ω (G j ω - G (j - 1) ω)) p r μ := by
        refine eLorentzNorm_congr_ae ?_
        have hfG' : ∀ᵐ ω ∂μ, ∀ j ∈ Icc a b, f j ω = G j ω :=
          (eventually_all_finset (Icc a b)).2 fun j hj ↦ hfG j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2
        filter_upwards [hfG'] with ω hω
        rw [hω a (left_mem_Icc.2 hab)]
        refine congrArg _ (sum_congr rfl fun j hj ↦ ?_)
        obtain ⟨haj, hjb⟩ := mem_Ioc.1 hj
        rw [hω j (mem_Icc.2 ⟨haj.le, hjb⟩), hω (j - 1) (mem_Icc.2 ⟨by omega, by omega⟩)]
    _ ≤ K * eLpNorm (G b) p μ := hK hG hGa hGb (hfb.ae_eq (hfG b hab le_rfl))
    _ = K * eLpNorm (f b) p μ := by rw [eLpNorm_congr_ae (hfG b hab le_rfl)]

/-- **Weak `L¹` bound for martingale transforms on a window of `ℤ`.** Let `ℱ` be a filtration
indexed by `ℤ` with σ-finite levels, let `z` be a coefficient field with a.e. strongly measurable
orbits and `v` predictable coefficient fields, and let `1 ≤ q < ∞`. Suppose that on every finite
test `g` on a window `[a', b']`, a martingale on a cover constant up to time `a'` and from time
`b'` on with `g b' ∈ Lᵠ`, the transform satisfies

`‖z (g a') + ∑_{a' < j ≤ b'} v j (g j - g (j - 1))‖_{q, ∞} ≤ K ‖g b'‖_q`.

Then every martingale on a cover `f` almost everywhere constant up to time `a ≤ b`, with
`f b ∈ L¹`, satisfies

`‖z (f a) + ∑_{a < j ≤ b} v j (f j - f (j - 1))‖_{1, ∞} ≤ 34 K ‖f b‖₁`. -/
theorem eLorentzNorm_transform_le {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ}
    (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : Integrable (f b) μ)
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
      simp [hLdef, ENNReal.toReal_ofReal hq0.le, ENNReal.coe_rpow_of_nonneg _ (inv_nonneg.2 hq0.le)]
    -- The bound by the terminal value is also a bound by the running maximum.
    exact hLp ▸ hv'w j x _ K (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top
      fun d hd hd1 hdi hd0 ↦ le_mul_eLpNorm_smul_of_transform_le (z := z)
        (N := (eLorentzNorm · (ENNReal.ofReal q) ∞ μ)) (ENNReal.one_le_ofReal.2 hq)
        (fun a' b' hab' g hg hga hgb hgq ↦ by
          rw [funext (martingaleTransform_apply z v a' g b')]
          exact (hK hab' hg hga hgb hgq).trans
            (mul_le_mul_right (eLpNorm_le_eLpNorm_runningMax le_rfl hgq.aestronglyMeasurable) _))
        hd (.of_forall hd1) hdi hd0 x
  -- Replace `f` by a version `g` whose value `g a` is tail-measurable.
  obtain ⟨g, hg, hfg, hga⟩ := exists_ae_eq_stronglyMeasurable_iInf hf hfa
  -- Shift the window to the filtration `k ↦ ℱ (a + k)` indexed by `ℕ`, on which `g` stopped at `b`
  -- is a martingale with tail-measurable initial value `g a`.
  set n := (b - a).toNat
  have hn : a + n = b := by omega
  set f' : ℕ → Ω → E := fun k ↦ g (min (a + k) b)
  have hf'f : ∀ k ≤ n, f' k = g (a + k) := fun k hk ↦ by
    have hkb : a + (k : ℤ) ≤ b := by omega
    simp only [f', min_eq_left hkb]
  have hf'₀ : StronglyMeasurable[⨅ j, ℱ j] (f' 0) := by
    simpa only [f', Nat.cast_zero, add_zero, min_eq_left hab] using hga
  -- The `ℕ`-indexed estimate, with the normalized coefficients bounded by `L`.
  have h := Martingale.eLorentzNorm_transform_le (n := n) (v := fun k ↦ v' (a + k))
    (martingale_min_add_natCast hg (hfb.congr (hfg b)) a) hf'₀ hz
    (fun k _ x ↦ ((hv'm (a + ((k + 1 : ℕ) : ℤ)) x).mono (ℱ.le _)).aestronglyMeasurable)
    (fun k _ x ↦ hL _ x) hq
    fun g hg hg₀ hgn ↦ eLorentzNorm_shift_transform_le hv'v hK hab hg hg₀ hgn
  -- `18 K + 8 · 2 ^ (1 / q) K ≤ 34 K`.
  have hL2 : L ≤ 2 * K := by
    rw [hLdef]
    gcongr
    simpa using NNReal.rpow_le_rpow_of_exponent_le one_le_two (inv_le_one_of_one_le₀ hq)
  calc eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) 1 ∞ μ
      = eLorentzNorm (fun ω ↦ z ω (g a ω) + ∑ j ∈ Ioc a b, v' j ω (g j ω - g (j - 1) ω)) 1 ∞ μ := by
        refine eLorentzNorm_congr_ae ?_
        filter_upwards [ae_all_iff.2 hfg, transform_ae_eq hv'v hg a b] with ω hω hω'
        simp only [hω]
        exact hω'.symm
    _ = eLorentzNorm (fun ω ↦ z ω (f' 0 ω) + ∑ k ∈ range n,
          v' (a + ((k + 1 : ℕ) : ℤ)) ω (f' (k + 1) ω - f' k ω)) 1 ∞ μ := by
        rw [← hn]
        exact (congrArg (eLorentzNorm · 1 ∞ μ) (funext (transform_shift_eq z v' hf'f))).symm
    _ ≤ (18 * K + 8 * L) * eLpNorm (g (min (a + n) b)) 1 μ := h
    _ ≤ (18 * K + 8 * (2 * K)) * eLpNorm (f b) 1 μ := by
        rw [hn, min_self, eLpNorm_congr_ae (hfg b).symm]
        gcongr
        exact_mod_cast hL2
    _ = 34 * K * eLpNorm (f b) 1 μ := by ring

/-- **Weak `L¹` bound from a weak `(q, q)` bound, for every `1 ≤ q < ∞`.** Under the hypotheses of
`TauCeti.MartingaleOnCover.eLorentzNorm_transform_le` the constant `34` can be replaced by `1` when
`q = 1`: the weak `(1, 1)` bound on finite tests then holds with the same constant for every
martingale on a cover `f` almost everywhere constant up to time `a`, with `f b ∈ L¹`. -/
theorem eLorentzNorm_transform_le_ite {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) {a b : ℤ}
    (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : Integrable (f b) μ)
    {z : Ω → E →L[ℝ] Y} (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    {v : ℤ → Ω → E →L[ℝ] Y} (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ j ∈ Ioc a' b', v j ω (g j ω - g (j - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ z ω (f a ω) + ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) 1 ∞ μ ≤
      ((if q = 1 then 1 else 34) * K : ℝ≥0) * eLpNorm (f b) 1 μ := by
  split_ifs with hq1
  · subst hq1
    simpa only [ENNReal.ofReal_one, one_mul] using eLorentzNorm_transform_le_of_ae_eq hf hab hfa
      (by simpa only [ENNReal.ofReal_one] using memLp_one_iff_integrable.2 hfb) (hK hab)
  · simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using
      eLorentzNorm_transform_le hf hab hfa hfb hz hv hq hK

/-- **Weak `L¹` bound for the weighted differences of a martingale started at zero.** Under the
hypotheses of `TauCeti.MartingaleOnCover.eLorentzNorm_transform_le_ite`, every martingale on a cover
`f` that is almost everywhere zero up to time `a`, with `f b ∈ L¹`, satisfies

`‖∑_{a < j ≤ b} v j (f j - f (j - 1))‖_{1, ∞} ≤ c_q K ‖f b‖₁`

with `c₁ = 1` and `c_q = 34` for `q > 1`: its initial term `z (f a)` is almost everywhere zero. -/
theorem eLorentzNorm_sum_le_ite_of_ae_eq_zero {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ)
    {a b : ℤ} (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] 0) (hfb : Integrable (f b) μ)
    {z : Ω → E →L[ℝ] Y} (hz : ∀ x, AEStronglyMeasurable (fun ω ↦ z ω x) μ)
    {v : ℤ → Ω → E →L[ℝ] Y} (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') (ENNReal.ofReal q) μ →
      eLorentzNorm (fun ω ↦ z ω (g a' ω) + ∑ j ∈ Ioc a' b', v j ω (g j ω - g (j - 1) ω))
        (ENNReal.ofReal q) ∞ μ ≤ K * eLpNorm (g b') (ENNReal.ofReal q) μ) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, v j ω (f j ω - f (j - 1) ω)) 1 ∞ μ ≤
      ((if q = 1 then 1 else 34) * K : ℝ≥0) * eLpNorm (f b) 1 μ := by
  refine (eLorentzNorm_congr_ae ?_).trans_le (eLorentzNorm_transform_le_ite hf hab
    (fun j hj ↦ (hfa j hj).trans (hfa a le_rfl).symm) hfb hz hv hq hK)
  filter_upwards [hfa a le_rfl] with ω hω
  rw [hω, Pi.zero_apply, map_zero, zero_add]

end TauCeti.MartingaleOnCover
