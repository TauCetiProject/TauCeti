/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Predictable.Differences
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
public import TauCeti.Probability.Martingale.PaleyWalsh.Symmetry

/-!
# Exchangeable martingale tests characterize real-sign UMD bounds

A terminal comparison for conditionally exchangeable martingale pairs on finite uniform
Boolean cubes is equivalent to the real-sign UMD cube bound, with exactly the same constant.
The comparison allows arbitrary filtrations and equal initial values. For the converse,
it suffices to use the coordinate filtration and a Paley–Walsh path together with its
deterministic sign transform. Their increment pairs are conditionally exchangeable.

Alternatively, a single Paley–Walsh filtration suffices. Here the tests compare sums
of finite difference sequences without any initial value or multiplier.

The scalar field in the cube bound is real: complex phases need not give exchangeable
pairs. Complex Banach spaces can be tested using their underlying real spaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] {p : ℝ≥0∞} {C : ℝ≥0}

/-- A real-sign cube bound is equivalent, with the same constant, to terminal comparison
of conditionally exchangeable martingale pairs on finite uniform Boolean cubes. The
filtration and horizon in each test are arbitrary, and the paths have equal initial
values almost everywhere. No separability assumption on the Banach space is needed. -/
theorem cubeBound_iff_exchangeable_martingale_comparison (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    CubeBound ℝ E p C ↔
      ∀ (N : ℕ) (F : Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)))
        (f g : ℕ → (Fin N → Bool) → E),
        Martingale f F (uniformOn univ) → Martingale g F (uniformOn univ) →
        ∀ n : ℕ, (∀ j < n, CondIdentDistrib (F j)
          (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
          (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) (uniformOn univ)) →
        f 0 =ᵐ[uniformOn univ] g 0 →
        eLpNorm (g n) p (uniformOn univ) ≤ C * eLpNorm (f n) p (uniformOn univ) := by
  refine ⟨fun h N F f g hf hg n hswap hstart ↦
    h.eLpNorm_le_of_exchangeable_martingaleOnCover hf.martingaleOnCover
      hg.martingaleOnCover n hswap hstart hp hptop, ?_⟩
  intro h
  refine cubeBound_iff.mpr fun N v c hc ↦ ?_
  let r := finiteWordBits N
  let hr : ∀ j, Measurable (r j) := fun _ ↦ .of_discrete
  let F := (binaryFiltration hr).comp (τ := fun j : ℕ ↦ (j : ℤ)) Nat.mono_cast
  let f (j : ℕ) := paleyWalshProcess r (0 : E) v ((min j N : ℕ) : ℤ)
  let g (j : ℕ) := paleyWalshProcess r (0 : E)
    (fun k a ↦ c k • v k a) ((min j N : ℕ) : ℤ)
  have hf : Martingale f F (uniformOn univ) :=
    martingale_paleyWalshProcess_min hr (iIndepFun_finiteWordBits N)
      (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) 0 v
  have hg : Martingale g F (uniformOn univ) :=
    martingale_paleyWalshProcess_min hr (iIndepFun_finiteWordBits N)
      (fun _ hk ↦ uniformOn_finiteWordBits_preimage_singleton hk) 0 _
  have hswap (j : ℕ) (hj : j < N) : CondIdentDistrib (F j)
      (fun ω ↦ (f (j + 1) ω - f j ω, g (j + 1) ω - g j ω))
      (fun ω ↦ (g (j + 1) ω - g j ω, f (j + 1) ω - f j ω)) (uniformOn univ) := by
    -- Before the stopping time, both jumps are the corresponding cube increments.
    simpa only [F, Filtration.comp_apply, binaryFiltration_apply, Int.toNat_natCast,
      f, g, Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_iff.2 hj),
      Nat.cast_add_one, paleyWalshProcess_natCast_add_one, add_sub_cancel_left,
      paleyWalshIncrement_apply, smul_ite, smul_neg, r] using
      condIdentDistrib_paleyWalshIncrement_smul_swap v ⟨j, hj⟩ (hc j)
  have hstart : f 0 =ᵐ[uniformOn univ] g 0 :=
    .of_forall fun ω ↦ by simp [f, g, paleyWalshProcess_of_nonpos]
  simpa only [f, g, Nat.min_self, r, paleyWalshProcess_finiteWordBits] using
    h N F f g hf hg N hswap hstart

/-- A single Paley–Walsh filtration detects the optimal real-sign bound by unweighted
terminal comparison of conditionally exchangeable differences. Only the first sequence
has to be given as Lᵖ differences. The second need only be adapted. The filtration may
agree with the bit-prefix filtration only modulo null sets. -/
theorem _root_.TauCeti.IsPaleyWalshFiltration.cubeBound_iff_exchangeable_lpDifferences
    {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {F : Filtration ℤ m} {r : ℕ → Ω → Bool}
    (hF : IsPaleyWalshFiltration μ F r) (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    CubeBound ℝ E p C ↔
      ∀ (n : ℕ) (d e : Fin n → Ω → E), LpDifferences μ (F.comp Nat.mono_cast) p d →
        (∀ i, AEStronglyMeasurable[F (i.val + 1 : ℕ)] (e i) μ) →
        (∀ i, CondIdentDistrib (F i.val)
          (fun ω ↦ (d i ω, e i ω)) (fun ω ↦ (e i ω, d i ω)) μ) →
        eLpNorm (fun ω ↦ ∑ i, e i ω) p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  have := hF.iIndepFun.isProbabilityMeasure
  constructor
  · intro h n d e hd he hswap
    simpa only [zero_add] using
      (h.eLpNorm_add_sum_comparison_of_exchangeable hd
        (fun i ↦ by rw [Filtration.comp_apply]; exact he i)
        (fun i ↦ by rw [Filtration.comp_apply]; exact hswap i) hp hptop
        (x := fun _ ↦ 0) aestronglyMeasurable_const).1
  · intro h
    refine (cubeBound_iff_paleyWalshProcess_transform_bound_zero_start_of_independent
      hF.measurable hF.iIndepFun hF.measure_preimage_singleton).mpr ?_
    intro n v c hc
    have hd := hF.lpDifferences_paleyWalshIncrement n v p
    have he := hd.smul (fun i ↦ c i)
    have ht := h n _ (fun i ω ↦ c i • paleyWalshIncrement r v i ω) hd
      (fun i ↦ by
        have hi := (lpDifferences_iff.mp he i).1
        rw [Filtration.comp_apply] at hi
        exact hi)
      (fun i ↦ hF.condIdentDistrib_paleyWalshIncrement_smul_swap v i (hc i))
    simpa only [paleyWalshProcess_zero_eq_sum, paleyWalshIncrement_smul] using ht

end TauCeti.UMD
