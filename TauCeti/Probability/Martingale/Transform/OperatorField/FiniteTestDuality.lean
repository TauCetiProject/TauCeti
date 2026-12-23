/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Transform.OperatorField.Adjoint
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.StronglyMeasurable.OperatorField
import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.LpSeminorm.OperatorField.Apply
import TauCeti.Probability.Martingale.Convergence.Tail
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Topology.Instances.ENNReal

/-!
# Duality of operator-valued martingale transforms on finite tests

A *finite test* on a window `[a, b]` is a martingale on a cover (`TauCeti.MartingaleOnCover`) that
is constant up to time `a` and from time `b` on; its transform is
`T g = z (g a) + ∑_{a < j ≤ b} v j (g j - g (j - 1))` (`TauCeti.martingaleTransform`). The
pointwise adjoint transform `T*` uses the coefficients `ℓ ↦ ℓ ∘ z` and `ℓ ↦ ℓ ∘ v j` on martingales
with values in the dual of `Y`.

For conjugate exponents `1 < p, q < ∞` this file proves that a terminal bound `K` on the finite
tests of one of the two transforms gives the same bound on the finite tests of the other:

* `TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound`: if
  `‖T f‖_p ≤ K ‖f b‖_p` for every finite test `f`, then `‖T* g‖_q ≤ K ‖g b‖_q` for every
  dual-valued martingale `g` that is almost everywhere constant up to the starting time;
* `TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound`: if
  `‖T* g‖_q ≤ K ‖g b‖_q` for every dual-valued finite test `g`, then `‖T f‖_p ≤ K ‖f b‖_p` for
  every martingale `f` that is almost everywhere constant up to the starting time.

The duality theorems `TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_bound` and
`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_bound` assume the bound for every martingale on
the window, which a bound on finite tests does not supply when the levels before the window are
nontrivial: a finite test starts from a value that is measurable for the tail σ-algebra
`⨅ j, ℱ j`. The coefficient `z` is measurable for the tail σ-algebra, and the orbits of all
coefficients obey essential bounds.

## Implementation notes

As in the duality theorems, the norm is tested against simple functions, whose conditional
expectations form a martingale `h`, and the transform is paired with `h` through
`TauCeti.integral_martingaleTransform_adjoint_pairing_of_memLp`. Since the martingale under test is
constant up to time `a`, its transform does not change when the window is extended to `[a', b]`
for `a' ≤ a`. On the extended window, `h` is replaced by the finite test
`n ↦ c + (h (min n b) - h (min n a'))`, where `c` is the tail-measurable backward limit of `h`
(`TauCeti.MartingaleOnCover.exists_stronglyMeasurable_iInf_tendsto_eLpNorm_atBot`). The pairing
changes by a term controlled by `‖h a' - c‖`, which tends to zero as `a' → -∞`. This is where
`1 < p, q < ∞` is used.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §3.5.a, especially Proposition 3.5.5.
-/

public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {Ω E Y : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
  {z : Ω → E →L[ℝ] Y} {v : ℤ → Ω → E →L[ℝ] Y}
  {a b : ℤ} {p q : ℝ≥0∞} [p.HolderConjugate q]

/-- **Finite tests approximating a martingale on long windows.** Let `g` be a martingale on a
cover with levels in `Lʳ`, `1 < r < ∞`, let `a ≤ b` and `ε > 0`. There are a time `a' ≤ a` and a
function `c ∈ Lʳ` with `‖g a' - c‖_r < ε` such that `n ↦ c + (g (min n b) - g (min n a'))`, which
is constant up to time `a'` and from time `b` on, is a martingale on a cover with levels in `Lʳ`
whose value at time `b` has norm at most `‖g b‖_r + ε`. -/
private theorem MartingaleOnCover.exists_finiteTest_eLpNorm_sub_lt {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {g : ℤ → Ω → W}
    (hg : MartingaleOnCover g ℱ μ) {r : ℝ≥0∞} (hr : 1 < r) (hr_top : r ≠ ∞)
    (hgr : ∀ j, MemLp (g j) r μ) (hab : a ≤ b) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ a' ≤ a, ∃ c : Ω → W, MemLp c r μ ∧ eLpNorm (g a' - c) r μ < ε ∧
      MartingaleOnCover (fun n ↦ c + (g (min n b) - g (min n a'))) ℱ μ ∧
      (∀ j, MemLp (c + (g (min j b) - g (min j a'))) r μ) ∧
      eLpNorm (c + (g b - g a')) r μ ≤ eLpNorm (g b) r μ + ε := by
  obtain ⟨c, hc, hcr, hlim⟩ :=
    hg.exists_stronglyMeasurable_iInf_tendsto_eLpNorm_atBot hr hr_top (hgr 0)
  obtain ⟨a', ha', hlt⟩ := ((eventually_le_atBot a).and (hlim.eventually (gt_mem_nhds hε))).exists
  refine ⟨a', ha', c, hcr, hlt,
    hg.add_sub_min (ha'.trans hab) hc fun i ↦ hcr.sigmaIntegrable (ℱ.le i) hr.le,
    fun j ↦ hcr.add ((hgr _).sub (hgr _)), ?_⟩
  rw [show c + (g b - g a') = g b + (c - g a') by abel]
  exact (eLpNorm_add_le hr.le).trans
    (add_le_add le_rfl ((eLpNorm_sub_comm c (g a') r μ).trans_lt hlt).le)

/-- **The adjoint pairing on a longer window.** If `g` is almost everywhere constant up to time
`a`, the adjoint transform of `g` on `[a, b]`, paired with `f b`, is the pairing of `g b` with the
transform of `f` on the longer window `[a', b]`. -/
private theorem integral_martingaleTransform_adjoint_apply_eq_of_le
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hfb : MemLp (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hgb : MemLp (g b) q μ)
    {a' : ℤ} (ha' : a' ≤ a) (hab : a ≤ b) (hga : ∀ j ≤ a, g j =ᵐ[μ] g a) :
    ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ =
      ∫ ω, g b ω (martingaleTransform z v a' f b ω) ∂μ := by
  refine (integral_congr_ae ?_).trans (integral_martingaleTransform_adjoint_pairing_of_memLp hf hg
    (ha'.trans hab) hfb hgb (fun x ↦ (hz x).mono (iInf_le _ a')) hzC (fun j _ x ↦ hv j x)
    fun j _ ↦ hvC j).symm
  filter_upwards [martingaleTransform_ae_eq_of_constant_before
    (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) (n := b) ha'
    fun j hj ↦ hga j (mem_Icc.1 hj).2] with ω hω
  rw [← hω]

/-- **The pairing on a longer window.** If `f` is almost everywhere constant up to time `a`, the
pairing of `g b` with the transform of `f` on `[a, b]` is the pairing of `f b` with the adjoint
transform of `g` on the longer window `[a', b]`. -/
private theorem integral_apply_martingaleTransform_eq_of_le
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hfb : MemLp (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hgb : MemLp (g b) q μ)
    {a' : ℤ} (ha' : a' ≤ a) (hab : a ≤ b) (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) :
    ∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ =
      ∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b ω (f b ω) ∂μ := by
  refine (integral_congr_ae ?_).trans (integral_martingaleTransform_adjoint_pairing_of_memLp hf hg
    (ha'.trans hab) hfb hgb (fun x ↦ (hz x).mono (iInf_le _ a')) hzC (fun j _ x ↦ hv j x)
    fun j _ ↦ hvC j)
  filter_upwards [martingaleTransform_ae_eq_of_constant_before (z := z) (v := v) (n := b) ha'
    fun j hj ↦ hfa j (mem_Icc.1 hj).2] with ω hω
  rw [← hω]

/-- The pairing estimate behind
`TauCeti.eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound`: the adjoint transform of `g`,
paired with the terminal value of a martingale `f` with levels in `Lᵖ`, is at most
`K ‖g b‖_q ‖f b‖_p`. -/
private theorem enorm_integral_martingaleTransform_adjoint_apply_le (hp : 1 < p)
    (hp_top : p ≠ ∞) (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a', f j = f a') → (∀ j, b' ≤ j → f j = f b') → MemLp (f b') p μ →
      eLpNorm (martingaleTransform z v a' f b') p μ ≤ K * eLpNorm (f b') p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b)
    (hga : ∀ j ≤ a, g j =ᵐ[μ] g a) (hgb : MemLp (g b) q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hfp : ∀ j, MemLp (f j) p μ) :
    ‖∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ‖ₑ ≤
        K * eLpNorm (g b) q μ * eLpNorm (f b) p μ := by
  obtain ⟨Cz, hCz⟩ := hzC
  have hzμ (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono (iInf_le_of_le 0 (ℱ.le 0))).aestronglyMeasurable
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := eLpNorm (g b) q μ * K +
    eLpNorm (g b) q μ * ENNReal.ofReal Cz) (by finiteness [hgb.eLpNorm_ne_top]) fun δ hδ ↦ ?_
  -- Replace `f` on a long window `[a', b]` by a finite test `k` started from `c`.
  obtain ⟨a', ha', c, hcp, hδc, hk, hkp, hkn⟩ :=
    hf.exists_finiteTest_eLpNorm_sub_lt hp hp_top hfp hab (ENNReal.ofReal_pos.2 hδ)
  have ha'b : a' ≤ b := ha'.trans hab
  set k : ℤ → Ω → E := fun n ↦ c + (f (min n b) - f (min n a'))
  have hkb : k b = c + (f b - f a') := by simp [k, min_eq_right ha'b]
  have hkK := hK ha'b hk (fun j hj ↦ add_sub_min_eq_of_le ha'b hj)
    (fun j hj ↦ add_sub_min_eq_of_ge ha'b hj) (hkp b)
  -- The transform of `f` is that of `k` plus `z (f a' - c)`.
  have hsplit (ω : Ω) : martingaleTransform z v a' f b ω =
      martingaleTransform z v a' k b ω + z ω (f a' ω - c ω) := by
    rw [martingaleTransform_add_sub_min z v c ha'b le_rfl, martingaleTransform_apply, map_sub]
    abel
  have hzw : MemLp (fun ω ↦ z ω (f a' ω - c ω)) p μ :=
    ((hfp a').sub hcp).clm_apply_of_forall hzμ hCz
  have hTk : MemLp (martingaleTransform z v a' k b) p μ :=
    memLp_martingaleTransform (hkp a') (fun j _ ↦ hkp j) hzμ ⟨Cz, hCz⟩
      (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) fun j _ ↦ hvC j
  have hzwC : eLpNorm (fun ω ↦ z ω (f a' ω - c ω)) p μ ≤
      ENNReal.ofReal Cz * ENNReal.ofReal δ :=
    (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hzw.aestronglyMeasurable
      (((hfp a').sub hcp).aestronglyMeasurable.ae_norm_clm_apply_le_of_forall
        (c := fun _ ↦ Cz) hCz) p).trans (by gcongr)
  calc ‖∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
          (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b ω (f b ω) ∂μ‖ₑ
      = ‖∫ ω, g b ω (martingaleTransform z v a' k b ω) ∂μ +
          ∫ ω, g b ω (z ω (f a' ω - c ω)) ∂μ‖ₑ := by
        -- Extend the window to `[a', b]`, pair, and split the transform of `f`.
        rw [integral_martingaleTransform_adjoint_apply_eq_of_le hz ⟨Cz, hCz⟩ hv hvC hf (hfp b) hg
          hgb ha' hab hga, ← integral_add (hgb.integrable_apply hTk) (hgb.integrable_apply hzw)]
        simp only [hsplit, map_add]
    _ ≤ eLpNorm (g b) q μ * (K * eLpNorm (k b) p μ) +
          eLpNorm (g b) q μ * (ENNReal.ofReal Cz * ENNReal.ofReal δ) :=
        (eNorm_add_le _ _).trans (add_le_add
          (enorm_integral_clm_apply_le.trans (by gcongr))
          (enorm_integral_clm_apply_le.trans (by gcongr)))
    _ ≤ eLpNorm (g b) q μ * (K * (eLpNorm (f b) p μ + ENNReal.ofReal δ)) +
          eLpNorm (g b) q μ * (ENNReal.ofReal Cz * ENNReal.ofReal δ) := by
        gcongr
        exact hkb ▸ hkn
    _ = K * eLpNorm (g b) q μ * eLpNorm (f b) p μ + ENNReal.ofReal δ *
          (eLpNorm (g b) q μ * K + eLpNorm (g b) q μ * ENNReal.ofReal Cz) := by ring

/-- **Adjoint bounds from finite tests.** Let `1 < p, q < ∞` be conjugate exponents, let the orbits
of `z` be strongly measurable for the tail σ-algebra and those of each `v j` at time `j - 1`, with
essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Suppose that the transform satisfies
`‖T f‖_p ≤ K ‖f b'‖_p` for every finite test `f` on a window `[a', b']`. Then for every martingale
on a cover `g` with values in the dual of `Y`, almost everywhere constant up to time `a ≤ b`, with
`g b ∈ L^q`, the transform with the pointwise adjoint coefficients satisfies
`‖T* g‖_q ≤ K ‖g b‖_q`. Only the evaluations of the adjoint coefficients used on the window need to
be strongly measurable. -/
theorem eLpNorm_martingaleTransform_adjoint_le_of_finiteTest_bound (hp : 1 < p) (hp_top : p ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖)
    (hz' : ∀ l : StrongDual ℝ Y, StronglyMeasurable[ℱ a] fun ω ↦ l.comp (z ω))
    (hv' : ∀ j ∈ Ioc a b, ∀ l : StrongDual ℝ Y,
      StronglyMeasurable[ℱ j] fun ω ↦ l.comp (v j ω))
    {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃f : ℤ → Ω → E⦄, MartingaleOnCover f ℱ μ →
      (∀ j ≤ a', f j = f a') → (∀ j, b' ≤ j → f j = f b') → MemLp (f b') p μ →
      eLpNorm (martingaleTransform z v a' f b') p μ ≤ K * eLpNorm (f b') p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hab : a ≤ b)
    (hga : ∀ j ≤ a, g j =ᵐ[μ] g a) (hgb : MemLp (g b) q μ) :
    eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
      (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a g b) q μ ≤
        K * eLpNorm (g b) q μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp1 := ENNReal.HolderConjugate.one_le p q
  have hq1 := ENNReal.HolderConjugate.one_le q p
  have hm := stronglyMeasurable_martingaleTransform
    (z := fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
    (v := fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω))
    (fun j _ ↦ hg.stronglyAdapted j) hab hz' hv'
  -- Pairings of the adjoint transform with `Lᵖ` functions are integrable.
  have hI {w : Ω → E} (hw : MemLp w p μ) :=
    hw.integrable_martingaleTransform_adjoint_apply (hg.memLp_of_le hab hq1 hgb)
      (fun j hj ↦ (hg.memLp_of_le (mem_Ioc.1 hj).2 hq1 hgb).sub
        (hg.memLp_of_le (by have := (mem_Ioc.1 hj).2; omega) hq1 hgb))
      (fun x ↦ ((hz x).mono (iInf_le_of_le 0 (ℱ.le 0))).aestronglyMeasurable) hzC
      (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) (fun j _ ↦ hvC j)
  refine AEStronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p)
    (hm.mono (ℱ.le b)).aestronglyMeasurable fun u hu ↦ ?_
  have hup : MemLp u p μ := (u.memLp_iff_integrable hp_top).2 hu
  -- Test against the terminal value of the martingale generated by `u`.
  have hres := MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.id ℝ (StrongDual ℝ E)) (ℱ.le b) hm.aestronglyMeasurable hu
  simp only [ContinuousLinearMap.id_apply, map_sub] at hres
  rw [integral_sub (hI hup) (hI (hup.condExp hp1)), sub_eq_zero] at hres
  rw [hres]
  exact (enorm_integral_martingaleTransform_adjoint_apply_le hp hp_top hz hzC hv hvC hK hg hab hga
    hgb (martingale_condExp u ℱ μ).martingaleOnCover fun _ ↦ hup.condExp hp1).trans
      (by gcongr; exact eLpNorm_condExp_le_eLpNorm _ hp1)

/-- The pairing estimate behind
`TauCeti.eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound`: the transform of `f`,
paired with the terminal value of a dual-valued martingale `g` with levels in `L^q`, is at
most `K ‖f b‖_p ‖g b‖_q`. -/
private theorem enorm_integral_apply_martingaleTransform_le (hq : 1 < q) (hq_top : q ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') q μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b') q μ ≤ K * eLpNorm (g b') q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : MemLp (f b) p μ)
    {g : ℤ → Ω → StrongDual ℝ Y} (hg : MartingaleOnCover g ℱ μ) (hgq : ∀ j, MemLp (g j) q μ) :
    ‖∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ‖ₑ ≤
      K * eLpNorm (f b) p μ * eLpNorm (g b) q μ := by
  obtain ⟨Cz, hCz⟩ := hzC
  have hzμ (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono (iInf_le_of_le 0 (ℱ.le 0))).aestronglyMeasurable
  have hzf : MemLp (fun ω ↦ z ω (f b ω)) p μ := hfb.clm_apply_of_forall hzμ hCz
  refine ENNReal.le_of_forall_pos_le_add_ofReal_mul (C := K * eLpNorm (f b) p μ +
    eLpNorm (fun ω ↦ z ω (f b ω)) p μ)
    (by finiteness [hfb.eLpNorm_ne_top, hzf.eLpNorm_ne_top]) fun δ hδ ↦ ?_
  -- Replace `g` on a long window `[a', b]` by a finite test `k` started from `c`.
  obtain ⟨a', ha', c, hcq, hδc, hk, hkq, hkn⟩ :=
    hg.exists_finiteTest_eLpNorm_sub_lt hq hq_top hgq hab (ENNReal.ofReal_pos.2 hδ)
  have ha'b : a' ≤ b := ha'.trans hab
  set k : ℤ → Ω → StrongDual ℝ Y := fun n ↦ c + (g (min n b) - g (min n a'))
  have hkb : k b = c + (g b - g a') := by simp [k, min_eq_right ha'b]
  have hkK := hK ha'b hk (fun j hj ↦ add_sub_min_eq_of_le ha'b hj)
    (fun j hj ↦ add_sub_min_eq_of_ge ha'b hj) (hkq b)
  -- The adjoint transform of `g` is that of `k` plus `(g a' - c) ∘ z`.
  have hsplit (ω : Ω) (x : E) :
      martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b ω x =
      martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' k b ω x +
        (g a' - c) ω (z ω x) := by
    rw [martingaleTransform_add_sub_min _ _ c ha'b le_rfl, martingaleTransform_apply]
    simp only [_root_.add_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, map_sub, Pi.sub_apply, _root_.sub_apply]
    abel
  have hTk := hfb.integrable_martingaleTransform_adjoint_apply (a := a') (b := b) (g := k)
    (hkq a') (fun j _ ↦ (hkq j).sub (hkq (j - 1))) hzμ ⟨Cz, hCz⟩
    (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) fun j _ ↦ hvC j
  calc ‖∫ ω, g b ω (martingaleTransform z v a f b ω) ∂μ‖ₑ
      = ‖∫ ω, martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
            (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' k b ω (f b ω) ∂μ +
          ∫ ω, (g a' - c) ω (z ω (f b ω)) ∂μ‖ₑ := by
        -- Extend the window to `[a', b]`, pair, and split the adjoint transform of `g`.
        rw [integral_apply_martingaleTransform_eq_of_le hz ⟨Cz, hCz⟩ hv hvC hf hfb hg (hgq b) ha'
          hab hfa, ← integral_add hTk (((hgq a').sub hcq).integrable_apply hzf)]
        simp only [hsplit]
    _ ≤ K * eLpNorm (k b) q μ * eLpNorm (f b) p μ +
          ENNReal.ofReal δ * eLpNorm (fun ω ↦ z ω (f b ω)) p μ :=
        (eNorm_add_le _ _).trans (add_le_add
          (enorm_integral_clm_apply_le.trans (by gcongr))
          (enorm_integral_clm_apply_le.trans (by gcongr)))
    _ ≤ K * (eLpNorm (g b) q μ + ENNReal.ofReal δ) * eLpNorm (f b) p μ +
          ENNReal.ofReal δ * eLpNorm (fun ω ↦ z ω (f b ω)) p μ := by
        gcongr
        exact hkb ▸ hkn
    _ = K * eLpNorm (f b) p μ * eLpNorm (g b) q μ + ENNReal.ofReal δ *
          (K * eLpNorm (f b) p μ + eLpNorm (fun ω ↦ z ω (f b ω)) p μ) := by ring

/-- **Bounds from adjoint finite tests.** Let `1 < p, q < ∞` be conjugate exponents, let the orbits
of `z` be strongly measurable for the tail σ-algebra and those of each `v j` at time `j - 1`, with
essential bounds `‖z ω x‖ ≤ C ‖x‖` and `‖v j ω x‖ ≤ C_j ‖x‖`. Suppose that the transform with the
pointwise adjoint coefficients satisfies `‖T* g‖_q ≤ K ‖g b'‖_q` for every finite test `g` on a
window `[a', b']` with values in the dual of `Y`. Then every martingale on a cover `f`, almost
everywhere constant up to time `a ≤ b`, with `f b ∈ Lᵖ`, satisfies `‖T f‖_p ≤ K ‖f b‖_p`. No
measurability of the adjoint coefficients is assumed. -/
theorem eLpNorm_martingaleTransform_le_of_adjoint_finiteTest_bound (hq : 1 < q) (hq_top : q ≠ ∞)
    (hz : ∀ x, StronglyMeasurable[⨅ j, ℱ j] fun ω ↦ z ω x)
    (hzC : ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖z ω x‖ ≤ C * ‖x‖)
    (hv : ∀ j x, StronglyMeasurable[ℱ (j - 1)] fun ω ↦ v j ω x)
    (hvC : ∀ j, ∃ C, ∀ x, ∀ᵐ ω ∂μ, ‖v j ω x‖ ≤ C * ‖x‖) {K : ℝ≥0}
    (hK : ∀ ⦃a' b' : ℤ⦄, a' ≤ b' → ∀ ⦃g : ℤ → Ω → StrongDual ℝ Y⦄, MartingaleOnCover g ℱ μ →
      (∀ j ≤ a', g j = g a') → (∀ j, b' ≤ j → g j = g b') → MemLp (g b') q μ →
      eLpNorm (martingaleTransform (fun ω ↦ ContinuousLinearMap.precomp ℝ (z ω))
        (fun j ω ↦ ContinuousLinearMap.precomp ℝ (v j ω)) a' g b') q μ ≤ K * eLpNorm (g b') q μ)
    {f : ℤ → Ω → E} (hf : MartingaleOnCover f ℱ μ) (hab : a ≤ b)
    (hfa : ∀ j ≤ a, f j =ᵐ[μ] f a) (hfb : MemLp (f b) p μ) :
    eLpNorm (martingaleTransform z v a f b) p μ ≤ K * eLpNorm (f b) p μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (ℱ.le a)
  have hp1 := ENNReal.HolderConjugate.one_le p q
  have hq1 := ENNReal.HolderConjugate.one_le q p
  obtain ⟨Cz, hCz⟩ := hzC
  have hzμ (x : E) : AEStronglyMeasurable (fun ω ↦ z ω x) μ :=
    ((hz x).mono (iInf_le_of_le 0 (ℱ.le 0))).aestronglyMeasurable
  have hm := stronglyMeasurable_martingaleTransform (fun j _ ↦ hf.stronglyAdapted j) hab
    (fun x ↦ (hz x).mono (iInf_le _ a)) (fun j _ x ↦ (hv j x).mono (ℱ.mono (by omega)))
  have hT := memLp_martingaleTransform (hf.memLp_of_le hab hp1 hfb)
    (fun j hj ↦ hf.memLp_of_le (mem_Ioc.1 hj).2 hp1 hfb) hzμ ⟨Cz, hCz⟩
    (fun j _ x ↦ ((hv j x).mono (ℱ.le _)).aestronglyMeasurable) fun j _ ↦ hvC j
  refine (hm.mono (ℱ.le b)).aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_apply_le
    (𝕜 := ℝ) (Y := ⊤) (q' := q) (fun y r hr ↦ ?_) fun u _ hu ↦ ?_
  · obtain ⟨l, hl, hly⟩ := exists_dual_vector'' ℝ y
    exact ⟨l, Submodule.mem_top, hl, by simpa [hly] using hr⟩
  have huq : MemLp u q μ := (u.memLp_iff_integrable hq_top).2 hu
  -- Test against the terminal value of the dual-valued martingale generated by `u`.
  have hres := MeasureTheory.integral_bilin_sub_condExp
    (ContinuousLinearMap.apply ℝ ℝ) (ℱ.le b) hm.aestronglyMeasurable hu
  simp only [ContinuousLinearMap.apply_apply, sub_apply] at hres
  rw [integral_sub (huq.integrable_apply hT) ((huq.condExp hq1).integrable_apply hT),
    sub_eq_zero] at hres
  rw [hres]
  exact (enorm_integral_apply_martingaleTransform_le hq hq_top hz ⟨Cz, hCz⟩ hv hvC hK hf hab hfa
    hfb (martingale_condExp u ℱ μ).martingaleOnCover fun _ ↦ huq.condExp hq1).trans
      (by gcongr; exact eLpNorm_condExp_le_eLpNorm _ hq1)

end TauCeti
