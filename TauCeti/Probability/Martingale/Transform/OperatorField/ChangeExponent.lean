/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
public import TauCeti.Probability.Martingale.Transform.Normalization
public import TauCeti.Probability.Martingale.Transform.OperatorField.FiniteTestDuality

/-!
# Changing the exponent of a strong bound for a martingale transform

Let `ℱ` be a filtration indexed by `ℤ` on whose levels the measure is σ-finite, and let
`z : Ω → E →L[ℝ] Y` and `v : ℤ → Ω → E →L[ℝ] Y` be coefficient fields whose orbits are measurable
for the tail σ-algebra `⨅ j, ℱ j` and predictable, respectively. A *finite test* on a window
`[a, b]` is a martingale on a cover (`TauCeti.MartingaleOnCover`) that is constant up to time `a`
and from time `b` on; its martingale transform (`TauCeti.martingaleTransform`) is
`T g = z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))`. This file shows that a strong bound
`‖T g‖_q ≤ K ‖g b‖_q` on finite tests at one exponent controls the transform at every other
interior exponent.

* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_weak_bound`: for `1 ≤ q` and
  `1 < p < ∞`, `‖T f‖_p ≤ 113 p (1 + p / q) p' K ‖f b‖_p`, where `p' = p / (p - 1)`, already
  under the weak-type bound `‖T g‖_{q, ∞} ≤ K ‖g★‖_q` from `H^q` to `L^{q, ∞}`.
* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_strong_bound_of_adjoint`: if the
  coefficients have essential bounds and the orbits of the pointwise adjoint coefficients
  `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` are also measurable for the tail σ-algebra and at time `j - 1`,
  respectively, then for `1 < p, q < ∞`, `‖T f‖_p ≤ 226 p p' K ‖f b‖_p`.

## Implementation notes

The first estimate replaces the coefficients by normalized ones
(`TauCeti.exists_normalized_transform_coefficients`). On every finite test whose terminal value
lies in `Lᵖ`, `1 ≤ p < ∞`, they define almost everywhere the same transform, and for each fixed
vector `x` they satisfy `‖z' ω x‖ ≤ K ‖x‖` and `‖v' j ω x‖ ≤ 2 ^ (1 / q) K ‖x‖` for almost every
`ω`, so maximal transform extrapolation applies with the constant `2 ^ (1 / q) K`
(`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le`).

In the comparison, `1 + p / q ≤ 2` when `p ≤ q`. When `q < p`, the bound passes to the adjoint at
`q'`, extrapolates there to `p'`, where `1 + p' / q' ≤ 2`, and returns to `p`, using `p'' = p`.
Both passages use the duality of martingale transforms on finite tests
(`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound` and
`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5, Theorem 3.5.4 and its proof, pp. 223–234.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y} {a b : ℤ} {f : ℤ → Ω → E}

/-- **Extrapolation of a weak Hardy bound on finite tests.** Let the orbits of `z` be measurable
for the tail σ-algebra and those of each `v j` at time `j - 1`, and let `1 ≤ q`. If the transform
satisfies the weak-type bound `‖T g‖_{q, ∞} ≤ K ‖g★‖_q` on every finite test `g` on a window
`[a, b]`, where `g★` is the running maximum (`TauCeti.runningMax`) up to time `b`, then the
transform of every finite test `f` on a window `[a, b]` with `f b ∈ Lᵖ`, `1 < p < ∞`, satisfies
`‖T f‖_p ≤ 113 p (1 + p / q) p' K ‖f b‖_p`, where `p' = p / (p - 1)`. No bounds on the
coefficients are assumed. A strong bound `‖T g‖_q ≤ K ‖g b‖_q` on finite tests is a special case
of the hypothesis. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_weak_bound
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    {q : ℝ} (hq : 1 ≤ q) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLorentzNorm (martingaleTransform z v a g b) (.ofReal q) ∞ μ ≤
        K * eLpNorm (runningMax g b) (.ofReal q) μ)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) {p : ℝ} (hp : 1 < p)
    (hfb : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (113 * p * (1 + p / q) * (p / (p - 1))) * K *
        eLpNorm (f b) (.ofReal p) μ := by
  obtain ⟨z', v', hz', hv', -, -, -, -, hzv, -, hbd⟩ :=
    exists_normalized_transform_coefficients (μ := μ) hz hv
  have hq' : (1 : ℝ≥0∞) ≤ .ofReal q := ENNReal.one_le_ofReal.2 hq
  have hL := hbd (.ofReal q) K hq' ENNReal.ofReal_ne_top hK
  -- The normalized coefficients are bounded by `L = 2 ^ (1 / q) K`.
  set L : ℝ≥0 := 2 ^ q⁻¹ * K
  have hKL : K ≤ L := le_mul_of_one_le_left zero_le (NNReal.one_le_rpow (by norm_num)
    (by positivity))
  have h2L : (2 : ℝ≥0∞) ^ (ENNReal.ofReal q)⁻¹.toReal * K = L := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith), ENNReal.coe_mul,
      ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]
  have hnorm {y : Y} {x : E} {c : ℝ≥0} (h : ‖y‖ₑ ≤ c * ‖x‖ₑ) : ‖y‖ ≤ c * ‖x‖ := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul c.coe_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  rw [eLpNorm_congr_ae (hzv f hf _ b (ENNReal.one_le_ofReal.2 hp.le) ENNReal.ofReal_ne_top hfb
    a ha b).symm]
  refine (hf.eLpNorm_martingaleTransform_le (z := z') (v := v') (L := L) hq (by simp [L]) ?_
    (fun x ↦ ((hz' x).mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable)
    (fun x ↦ (hL x).1.mono fun _ h ↦ hnorm (h.trans (by gcongr)))
    (fun j _ x ↦ (hv' j x).mono (ℱ.mono (by omega)))
    (fun j _ x ↦ ((hL x).2 j).mono fun _ h ↦ hnorm (h2L ▸ h)) hab ha hb hp)
  -- The normalized coefficients inherit the bound on tests vanishing up to their start.
  intro a b hab u hu hua hub huq
  have hu0 (j : ℤ) (hj : j ≤ a) : u j = u a := by rw [hua j hj, hua a le_rfl]
  have heq : (fun ω ↦ ∑ j ∈ Ioc a b, v' j ω (u j ω - u (j - 1) ω)) =
      martingaleTransform z' v' a u b := by
    ext ω
    simp [martingaleTransform_apply, hua a le_rfl]
  rw [heq, eLorentzNorm_congr_ae (hzv u hu _ b hq' ENNReal.ofReal_ne_top huq a
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hu0 j hj]) b)]
  exact hK hab hu hu0 hub huq

/-- The constant of extrapolating the adjoint from `q'` to `p'` and returning to `p`: when
`1 < q ≤ p`, `113 p' (1 + p' / q') p'' ≤ 226 p p'`, since `p' ≤ q'` and `p'' = p`. -/
private theorem adjoint_extrapolation_constant_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hqp : q ≤ p) :
    113 * (p / (p - 1)) * (1 + p / (p - 1) / (q / (q - 1))) * (p / (p - 1) / (p / (p - 1) - 1)) ≤
      226 * p * (p / (p - 1)) := by
  have hpp : p / (p - 1) / (p / (p - 1) - 1) = p :=
    (Real.HolderConjugate.conjExponent hp).symm.conjExponent_eq
  have hpq : p / (p - 1) / (q / (q - 1)) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (div_nonneg (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [hpp]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p) (div_nonneg (by linarith : (0 : ℝ) ≤ p)
    (by linarith : (0 : ℝ) ≤ p - 1))]

omit [CompleteSpace E] [SigmaFiniteFiltration μ ℱ] in
/-- A strong bound on finite tests by the `Lʳ` norm of the terminal value is a weak-type bound by
the `Lʳ` norm of the running maximum. -/
private theorem weak_of_strong {r : ℝ≥0∞} {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) r μ →
      eLpNorm (martingaleTransform z v a g b) r μ ≤ K * eLpNorm (g b) r μ) :
    ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) r μ →
      eLorentzNorm (martingaleTransform z v a g b) r ∞ μ ≤
        K * eLpNorm (runningMax g b) r μ := fun a b hab g hg hga hgb hgr ↦
  eLorentzNorm_top_le_eLpNorm.trans <| (hK hab hg hga hgb hgr).trans <| by
    gcongr
    exact eLpNorm_mono_eNorm hgr.aestronglyMeasurable fun ω ↦ by
      rw [eNorm_eq_self]; exact eNorm_le_runningMax le_rfl

/-- **Comparison of strong bounds at two interior exponents.** Let `1 < p, q < ∞`, and let the
orbits of `z` and of its pointwise adjoint `ℓ ↦ ℓ ∘ z` be measurable for the tail σ-algebra, and
those of each `v j` and of `ℓ ↦ ℓ ∘ v j` at time `j - 1`, with essential bounds on the orbits of
`z` and `v j` (those of the adjoints follow). If the
transform satisfies `‖T g‖_q ≤ K ‖g b‖_q` on every finite test `g` on a window `[a, b]`, then the
transform of every finite test `f` on a window `[a, b]` with `f b ∈ Lᵖ` satisfies
`‖T f‖_p ≤ 226 p p' K ‖f b‖_p`, where `p' = p / (p - 1)`.

For `p ≤ q` this is `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_weak_bound`,
since `1 + p / q ≤ 2`. For `q < p` the bound passes to the adjoint transform at `q'`, which
extrapolates to `p'` with `1 + p' / q' ≤ 2`, and then back to `p`. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_strong_bound_of_adjoint
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    {q : ℝ} (hq : 1 < q) {K : ℝ≥0}
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → E⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q) μ →
      eLpNorm (martingaleTransform z v a g b) (.ofReal q) μ ≤ K * eLpNorm (g b) (.ofReal q) μ)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) {p : ℝ} (hp : 1 < p)
    (hfb : MemLp (f b) (.ofReal p) μ) :
    eLpNorm (martingaleTransform z v a f b) (.ofReal p) μ ≤
      ENNReal.ofReal (226 * p * (p / (p - 1))) * K * eLpNorm (f b) (.ofReal p) μ := by
  have hp' : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  rcases le_total p q with hpq | hqp
  · refine (hf.eLpNorm_martingaleTransform_le_of_weak_bound hz hv hq.le (weak_of_strong hK) hab
      ha hb hp hfb).trans ?_
    gcongr ENNReal.ofReal ?_ * _ * _
    have : p / q ≤ 1 := div_le_one_of_le₀ hpq (by linarith)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ p) hp']
  -- For `q < p`, pass to the adjoint transform at the conjugate exponents `q' > p'`.
  set p' := p / (p - 1)
  set q' := q / (q - 1)
  have hpc : p.HolderConjugate p' := .conjExponent hp
  have hqc : q.HolderConjugate q' := .conjExponent hq
  have := hpc.ennrealOfReal
  have := hqc.ennrealOfReal
  have hp'1 : 1 < p' := hpc.symm.lt
  have hq'1 : 1 < q' := hqc.symm.lt
  -- The adjoint transform is bounded by `K` at `q'` on finite tests ...
  have hK' : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal q') μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) (.ofReal q') μ ≤
        K * eLpNorm (g b) (.ofReal q') μ := fun a b hab g hg hga hgb hgq ↦
    hg.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound
      (ENNReal.one_lt_ofReal.2 hq) ENNReal.ofReal_ne_top hz hzC hv hvC
      (fun l ↦ (hz' l).mono (iInf_le _ a)) (fun j _ l ↦ (hv' j l).mono (ℱ.mono (by omega))) hK hab
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hgq
  -- ... hence at `p'` ...
  set c := 113 * p' * (1 + p' / q') * (p' / (p' - 1))
  have hA : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal p') μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) (.ofReal p') μ ≤
        ↑(c.toNNReal * K) * eLpNorm (g b) (.ofReal p') μ := fun a b hab g hg hga hgb hgp ↦ by
    rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
    exact hg.eLpNorm_martingaleTransform_le_of_weak_bound (fun l ↦ by simpa using hz' l)
      (fun j l ↦ by simpa using hv' j l) hq'1.le (weak_of_strong hK') hab
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hp'1 hgp
  -- ... and back at `p`.
  refine (hf.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound
    (ENNReal.one_lt_ofReal.2 hp'1) ENNReal.ofReal_ne_top hz hzC hv hvC hA hab ha hb hfb).trans ?_
  rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]
  gcongr
  exact adjoint_extrapolation_constant_le hp hq hqp

end TauCeti
