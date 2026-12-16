/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
public import TauCeti.Probability.Martingale.Transform.Normalization
public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.Probability.Martingale.Convergence.Generated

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
* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound` and
  `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound`: a bound
  on finite tests for the transform with the pointwise adjoint coefficients `ℓ ↦ ℓ ∘ z` and
  `ℓ ↦ ℓ ∘ v j` gives the same bound on finite tests for the transform at the conjugate exponent,
  and conversely, when both exponents are finite.
* `TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le_of_strong_bound_of_adjoint`: if the
  pointwise adjoint coefficients are also measurable and bounded, then for `1 < p, q < ∞`,
  `‖T f‖_p ≤ 226 p p' K ‖f b‖_p`.

## Implementation notes

The first estimate replaces the coefficients by normalized ones
(`TauCeti.exists_normalized_transform_coefficients`), which define the same transform on finite
tests and are bounded by `2 ^ (1 / q) K`, so maximal transform extrapolation applies
(`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le`).

The duality statements cannot use the bounds of
`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound` and
`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound`, which need the bound for every
martingale on the window: the initial coefficient is only tested on tail-measurable initial
values by finite tests. Instead, the output is normed by simple functions, the test function is
conditioned onto the terminal level, and that conditional expectation is approximated in `Lʳ`,
`1 < r < ∞`, by terminal values of finite tests
(`MeasureTheory.MemLp.exists_martingaleOnCover_eLpNorm_sub_lt`), whose pairing with the output
is computed by the adjoint pairing (`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`)
on a window containing both.

In the comparison, `1 + p / q ≤ 2` when `p ≤ q`. When `q < p`, the bound passes to the adjoint at
`q'`, extrapolates there to `p'`, where `1 + p' / q' ≤ 2`, and returns to `p` by duality, using
`p'' = p`.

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

/-- Pairing a primal and a dual finite test on possibly different windows: both are padded to a
common window, on which `TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`
applies. -/
private theorem integral_martingaleTransform_adjoint_pairing_of_finite {p q : ℝ≥0∞}
    [p.HolderConjugate q]
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) (hfb : MemLp (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} {a' b' : ℤ} (hg : MartingaleOnCover g ℱ μ)
    (ha' : ∀ j ≤ a', g j =ᵐ[μ] g a') (hb' : ∀ j, b' ≤ j → g j =ᵐ[μ] g b')
    (hgb : MemLp (g b') q μ) :
    ∫ ω, g b' ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b' ω (f b ω) ∂μ := by
  set c := min a a'
  set d := max b b'
  have hcd : c ≤ d := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  -- Pad both transforms to the window `[c, d]`.
  have hTf : martingaleTransform z v a f b =ᵐ[μ] martingaleTransform z v c f d :=
    (martingaleTransform_ae_eq_of_constant_after (le_max_left b b')
      fun j hj ↦ hb j (mem_Icc.1 hj).1).symm.trans
    (martingaleTransform_ae_eq_of_constant_before (min_le_left a a')
      fun j hj ↦ ha j (mem_Icc.1 hj).2).symm
  have hTg : martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b' =ᵐ[μ]
      martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) c g d :=
    (martingaleTransform_ae_eq_of_constant_after (le_max_right b b')
      fun j hj ↦ hb' j (mem_Icc.1 hj).1).symm.trans
    (martingaleTransform_ae_eq_of_constant_before (min_le_right a a')
      fun j hj ↦ ha' j (mem_Icc.1 hj).2).symm
  have hfd := hb d (le_max_left b b')
  have hgd := hb' d (le_max_right b b')
  have hpair := integral_martingaleTransform_adjoint_pairing_of_memLp (p := p) (q := q) hf hg hcd
    (hfb.ae_eq hfd.symm) (hgb.ae_eq hgd.symm) (fun x ↦ (hz x).mono (iInf_le _ c)) hzC
    (fun j _ x ↦ hv j x) (fun j _ ↦ hvC j)
  calc ∫ ω, g b' ω (martingaleTransform z v a f b ω) ∂μ
      = ∫ ω, g d ω (martingaleTransform z v c f d ω) ∂μ :=
        integral_congr_ae (by filter_upwards [hTf, hgd] with ω h₁ h₂ using by rw [h₁, h₂])
    _ = _ := hpair
    _ = _ := integral_congr_ae (by filter_upwards [hTg, hfd] with ω h₁ h₂ using by rw [h₁, h₂])

/-- Finite tests norm the measurable functions of a fixed level: if pairing `w ∈ Lˢ` against the
terminal values of all finite tests with values in `W` is bounded by `M` times their `Lʳ` norm,
where `1 < r < ∞`, then the same holds for every integrable `u ∈ Lʳ`. The conditional
expectation of `u` onto the level of `w` has the same pairing, and it is approximated in `Lʳ` by
terminal values of finite tests
(`MeasureTheory.MemLp.exists_martingaleOnCover_eLpNorm_sub_lt`). -/
private theorem enorm_integral_le_of_forall_finiteTest {W V : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : W →L[ℝ] V →L[ℝ] ℝ) {r s : ℝ≥0∞} [r.HolderConjugate s] (hr : 1 < r) (hr_top : r ≠ ∞)
    {w : Ω → V} {n : ℤ} (hw : StronglyMeasurable[ℱ n] w) (hws : MemLp w s μ) {M : ℝ≥0∞}
    (hM_top : M ≠ ∞)
    (hM : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃G : ℤ → Ω → W⦄, MartingaleOnCover G ℱ μ →
      (∀ j ≤ a, G j = G a) → (∀ j, b ≤ j → G j = G b) → MemLp (G b) r μ →
      ‖∫ ω, B (G b ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm (G b) r μ)
    {u : Ω → W} (hu : Integrable u μ) (hur : MemLp u r μ) :
    ‖∫ ω, B (u ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm u r μ := by
  set e := μ[u | ℱ n]
  have hint {h : Ω → W} (hh : MemLp h r μ) : Integrable (fun ω ↦ B (h ω) (w ω)) μ :=
    (B.comp_memLp' hh).integrable_apply hws
  have hHolder {h : Ω → W} (hh : AEStronglyMeasurable h μ) :
      ‖∫ ω, B (h ω) (w ω) ∂μ‖ₑ ≤ ‖B‖ₑ * eLpNorm h r μ * eLpNorm w s μ :=
    enorm_integral_clm_apply_le.trans (by
      gcongr
      exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' r (B.continuous.comp_aestronglyMeasurable hh)
        (.of_forall fun ω ↦ B.le_opENorm (h ω)))
  have he : MemLp e r μ := hur.condExp hr.le
  -- The pairing only sees the conditional expectation of `u` onto the level of `w`.
  have hue : ∫ ω, B (u ω) (w ω) ∂μ = ∫ ω, B (e ω) (w ω) ∂μ := by
    have h0 := MeasureTheory.integral_bilin_sub_condExp B.flip (ℱ.le n) hw.aestronglyMeasurable hu
    simp only [ContinuousLinearMap.flip_apply, map_sub] at h0
    rwa [integral_sub (hint hur) (hint he), sub_eq_zero] at h0
  have hem : AEStronglyMeasurable[⨆ j, ℱ j] e μ :=
    (stronglyMeasurable_condExp.mono (le_iSup ℱ n)).aestronglyMeasurable
  rw [hue]
  suffices h : ‖∫ ω, B (e ω) (w ω) ∂μ‖ₑ ≤ M * eLpNorm e r μ from
    h.trans (by gcongr; exact eLpNorm_condExp_le_eLpNorm u hr.le)
  have hD : M + ‖B‖ₑ * eLpNorm w s μ ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨hM_top, ENNReal.mul_ne_top eNorm_ne_top hws.eLpNorm_ne_top⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδD⟩ := ENNReal.exists_pos_mul_lt hD (b := ε) (by exact_mod_cast hε.ne')
  obtain ⟨a, b, hab, G, hG, hGa, hGb, hGr, hGe⟩ :=
    he.exists_martingaleOnCover_eLpNorm_sub_lt hr hr_top hem hδ
  have hsplit : ∫ ω, B (e ω) (w ω) ∂μ =
      ∫ ω, B (G b ω) (w ω) ∂μ + ∫ ω, B ((e - G b) ω) (w ω) ∂μ := by
    rw [← integral_add (hint hGr) (hint (he.sub hGr))]
    congr 1 with ω
    simp
  calc ‖∫ ω, B (e ω) (w ω) ∂μ‖ₑ
      ≤ M * eLpNorm (G b) r μ + ‖B‖ₑ * eLpNorm (e - G b) r μ * eLpNorm w s μ := by
        rw [hsplit]
        exact (eNorm_add_le _ _).trans (add_le_add (hM hab hG hGa hGb hGr)
          (hHolder (he.sub hGr).aestronglyMeasurable))
    _ ≤ M * (eLpNorm e r μ + δ) + ‖B‖ₑ * δ * eLpNorm w s μ := by
        -- The approximation error `‖e - G b‖_r` is at most `δ` (`hGe`).
        gcongr
        calc eLpNorm (G b) r μ = eLpNorm (e - (e - G b)) r μ := by rw [sub_sub_cancel]
          _ ≤ eLpNorm e r μ + eLpNorm (e - G b) r μ := eLpNorm_sub_le hr.le
          _ ≤ _ := by gcongr
    _ = M * eLpNorm e r μ + δ * (M + ‖B‖ₑ * eLpNorm w s μ) := by ring
    _ ≤ M * eLpNorm e r μ + ε := by gcongr

/-- **Primal bounds from adjoint bounds on finite tests.** Let `1 < p < ∞`, let `q` be the
conjugate exponent, let the orbits of `z` be measurable for the tail σ-algebra and those of each
`v j` at time `j - 1`, all with essential bounds. If the transform with the pointwise adjoint
coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` satisfies `‖T* g‖_q ≤ C ‖g b‖_q` on every
dual-valued finite test `g` on a window `[a, b]`, then the transform of every finite test `f` on a
window `[a, b]` with `f b ∈ Lᵖ` satisfies `‖T f‖_p ≤ C ‖f b‖_p`.

Unlike `TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound`, only finite tests are used on
either side. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hq : 1 < q) (hq_top : q ≠ ∞) {C : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hC : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) q μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤ C * eLpNorm (g b) q μ)
    (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b) (ha : ∀ j ≤ a, f j =ᵐ[μ] f a)
    (hb : ∀ j, b ≤ j → f j =ᵐ[μ] f b) (hfb : MemLp (f b) p μ) :
    eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp := ENNReal.HolderConjugate.one_le p q
  have hm := stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
    (fun x ↦ (hz x).mono (iInf_le _ a)) (fun j _ x ↦ (hv j x).mono (ℱ.mono (by omega)))
  have hT := memLp_martingaleTransform (hf.memLp_of_le hab hp hfb)
    (fun j hj ↦ hf.memLp_of_le (mem_Ioc.1 hj).2 hp hfb)
    (fun x ↦ ((hz x).mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable) hzC
    (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) fun j _ ↦ hvC j
  refine (hm.mono (ℱ.le b)).aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (𝕜 := ℝ) (Y := ⊤) (q' := q) (fun y r hr ↦ ?_) fun u _ hu ↦ ?_
  · obtain ⟨l, hl, hly⟩ := exists_dual_vector'' ℝ y
    exact ⟨l, Submodule.mem_top, hl, by simpa [hly] using hr⟩
  have huq : MemLp u q μ := (u.memLp_iff_integrable hq_top).2 hu
  -- Each dual finite test pairs with the transform through the adjoint transform.
  refine enorm_integral_le_of_forall_finiteTest (ContinuousLinearMap.id ℝ (StrongDual ℝ Y))
    hq hq_top hm hT (ENNReal.mul_ne_top ENNReal.coe_ne_top hfb.eLpNorm_ne_top)
    (fun a' b' hab' g hg hga hgb hgq ↦ ?_) hu huq
  simp only [ContinuousLinearMap.id_apply]
  rw [integral_martingaleTransform_adjoint_pairing_of_finite hz hzC hv hvC hf hab ha hb hfb hg
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hgq]
  calc _ ≤ eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b') q μ * eLpNorm (f b) p μ :=
        enorm_integral_clm_apply_le
    _ ≤ C * eLpNorm (g b') q μ * eLpNorm (f b) p μ := by
        gcongr
        exact hC hab' hg hga hgb hgq
    _ = _ := by ring

/-- **Adjoint bounds from primal bounds on finite tests.** Let `1 < p < ∞`, let `q` be the
conjugate exponent, and let the orbits of `z`, `v j` and of their pointwise adjoints `ℓ ↦ ℓ ∘ z`,
`ℓ ↦ ℓ ∘ v j` be measurable for the tail σ-algebra and at time `j - 1` respectively, all with
essential bounds. If the transform satisfies `‖T f‖_p ≤ C ‖f b‖_p` on every finite test `f` on a
window `[a, b]`, then the adjoint transform of every dual-valued finite test `g` on a window
`[a, b]` with `g b ∈ L^q` satisfies `‖T* g‖_q ≤ C ‖g b‖_q`.

Unlike `TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound`, only finite tests are used on
either side. -/
theorem MartingaleOnCover.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : 1 < p) (hp_top : p ≠ ∞) {C : ℝ≥0}
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ l.comp (z ω))
    (hz'C : ∃ C, ∀ l : StrongDual ℝ Y, ∀ᵐ ω ∂μ, ‖l.comp (z ω)‖ ≤ C * ‖l‖)
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    (hv'C : ∀ j, ∃ C, ∀ l : StrongDual ℝ Y, ∀ᵐ ω ∂μ, ‖l.comp (v j ω)‖ ≤ C * ‖l‖)
    (hC : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a, f j = f a) → (∀ j, b ≤ j → f j = f b) → MemLp (f b) p μ →
      eLpNorm (martingaleTransform z v a f b) p μ ≤ C * eLpNorm (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b)
    (ha : ∀ j ≤ a, g j =ᵐ[μ] g a) (hb : ∀ j, b ≤ j → g j =ᵐ[μ] g b) (hgb : MemLp (g b) q μ) :
    eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤ C * eLpNorm (g b) q μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have : q.HolderConjugate p := ‹p.HolderConjugate q›.symm
  have hq := ENNReal.HolderConjugate.one_le q p
  have hm := stronglyMeasurable_martingaleTransform
    (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω))
    (fun j _ ↦ hg.stronglyAdapted j) hab
    (fun l ↦ by simpa using (hz' l).mono (iInf_le _ a))
    (fun j _ l ↦ by simpa using (hv' j l).mono (ℱ.mono (by omega)))
  have hT := memLp_martingaleTransform (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) (hg.memLp_of_le hab hq hgb)
    (fun j hj ↦ hg.memLp_of_le (mem_Ioc.1 hj).2 hq hgb)
    (fun l ↦ by simpa using ((hz' l).mono ((iInf_le _ 0).trans (ℱ.le 0))).aestronglyMeasurable)
    (by simpa using hz'C)
    (fun j _ l ↦ by simpa using ((hv' j l).mono (ℱ.le _)).aestronglyMeasurable)
    fun j _ ↦ by simpa using hv'C j
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p)
    (hm.mono (ℱ.le b)).aestronglyMeasurable fun u hu ↦ ?_
  have hup : MemLp u p μ := (u.memLp_iff_integrable hp_top).2 hu
  -- Each primal finite test pairs with the adjoint transform through the transform.
  refine enorm_integral_le_of_forall_finiteTest (ContinuousLinearMap.apply ℝ ℝ) hp hp_top hm hT
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hgb.eLpNorm_ne_top)
    (fun a' b' hab' f hf hfa hfb hfp ↦ ?_) hu hup
  simp only [ContinuousLinearMap.apply_apply]
  rw [← integral_martingaleTransform_adjoint_pairing_of_finite hz hzC hv hvC hf hab'
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hfa j hj])
    (fun j hj ↦ .of_forall fun ω ↦ by rw [hfb j hj]) hfp hg ha hb hgb]
  calc _ ≤ eLpNorm (g b) q μ * eLpNorm (martingaleTransform z v a' f b') p μ :=
        enorm_integral_clm_apply_le
    _ ≤ eLpNorm (g b) q μ * (C * eLpNorm (f b') p μ) := by
        gcongr
        exact hC hab' hf hfa hfb hfp
    _ = _ := by ring

/-- The constant of extrapolating the adjoint from `q'` to `p'` and returning to `p`: when
`1 < q ≤ p`, `113 p' (1 + p' / q') p'' ≤ 226 p p'`, since `p' ≤ q'` and `p'' = p`. -/
private theorem adjoint_extrapolation_constant_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hqp : q ≤ p) :
    113 * (p / (p - 1)) * (1 + p / (p - 1) / (q / (q - 1))) * (p / (p - 1) / (p / (p - 1) - 1)) ≤
      226 * p * (p / (p - 1)) := by
  have hpp : p / (p - 1) / (p / (p - 1) - 1) = p := by
    have : p - 1 ≠ 0 := by linarith
    field_simp
    ring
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
those of each `v j` and of `ℓ ↦ ℓ ∘ v j` at time `j - 1`, all with essential bounds. If the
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
    (hz'C : ∃ C, ∀ l : StrongDual ℝ Y, ∀ᵐ ω ∂μ, ‖l.comp (z ω)‖ ≤ C * ‖l‖)
    (hv' : ∀ j (l : StrongDual ℝ Y), StronglyMeasurable[ℱ (j - 1)] fun ω ↦ l.comp (v j ω))
    (hv'C : ∀ j, ∃ C, ∀ l : StrongDual ℝ Y, ∀ᵐ ω ∂μ, ‖l.comp (v j ω)‖ ≤ C * ‖l‖)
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
  have hpc : p.HolderConjugate p' := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqc : q.HolderConjugate q' := (Real.holderConjugate_iff_eq_conjExponent hq).2 rfl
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
      (ENNReal.one_lt_ofReal.2 hq) ENNReal.ofReal_ne_top hz hzC hv hvC hz' hz'C hv' hv'C hK hab
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hgq
  -- ... hence at `p'` ...
  set c := 113 * p' * (1 + p' / q') * (p' / (p' - 1))
  have hA : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a, g j = g a) → (∀ j, b ≤ j → g j = g b) → MemLp (g b) (.ofReal p') μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) (.ofReal p') μ ≤
        ↑(c.toNNReal * K) * eLpNorm (g b) (.ofReal p') μ := fun a b hab g hg hga hgb hgp ↦ by
    rw [ENNReal.coe_mul]
    exact hg.eLpNorm_martingaleTransform_le_of_weak_bound (fun l ↦ by simpa using hz' l)
      (fun j l ↦ by simpa using hv' j l) hq'1.le (weak_of_strong hK') hab
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hga j hj])
      (fun j hj ↦ .of_forall fun ω ↦ by rw [hgb j hj]) hp'1 hgp
  -- ... and back at `p`.
  refine (hf.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound
    (ENNReal.one_lt_ofReal.2 hp'1) ENNReal.ofReal_ne_top hz hzC hv hvC hA hab ha hb hfb).trans ?_
  rw [ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal']
  gcongr
  exact max_le (adjoint_extrapolation_constant_le hp hq hqp) (by positivity)

end TauCeti
