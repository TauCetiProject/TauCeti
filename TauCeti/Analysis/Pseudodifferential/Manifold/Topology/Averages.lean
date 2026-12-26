/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.BoundedContinuous
import TauCeti.Analysis.Pseudodifferential.OutputSupport.Basic
import TauCeti.Analysis.Pseudodifferential.Quantization.Continuity
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Montel

/-!
# Families of pseudodifferential operators whose averages are pseudodifferential

Let `y ↦ P y` be a family of classical pseudodifferential operators of order `m` on a manifold `M`,
such that `y ↦ (P y) f (x)` is continuous for every smooth function `f` and every point `x`. This
file gives two criteria for `P` to be continuous in the topology of the operators of order `m`, that
is, in every coefficient and remainder seminorm of the symbols in all charts:

* `TauCeti.classicalPseudodifferentialOperators.continuous_of_isVonNBounded_range`: it suffices
  that the family is bounded;
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_exists_apply_eq_integral`:
  if the parameter space `Y` is compact, it suffices that for every finite measure `ν` on `Y` the
  average `f ↦ ∫ (P y) f dν(y)` is a classical pseudodifferential operator of order `m`.

No symbol estimate is needed to apply the second criterion. For the conjugates of an operator by a
compact group of diffeomorphisms, for instance, the averages are classical by Kuranishi's trick.

## The argument

The classical symbols form a Montel space (`TauCeti.ClassicalSymbol.instMontelSpace`), so the chart
symbols of a bounded family stay in a compact set. On a compact set the topology of the symbols is
the coarser one of pointwise convergence of the quantizations, which separates the symbols.

Under the second hypothesis the family is bounded. For `c ∈ ℓ¹(Y)` the operator
`T c = ∑_y c(y) P y` is a linear combination of four averages over sums of point masses, so it is
classical of order `m`. By the closed graph theorem
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_apply`) the linear
map `T` is continuous on the Banach space `ℓ¹(Y)`. So it maps the unit vectors, whose images are the
`P y`, to a bounded set.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (conjugation continuity and averaging over a compact group).
* W. Rudin, *Functional Analysis*, 2nd ed., Theorem 2.15 (the closed graph theorem).
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 34.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Distributions SchwartzMap Topology

namespace TauCeti.classicalPseudodifferentialOperators

open OpenPartialHomeomorph

variable {n : ℕ} {m : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] {Y : Type*} [TopologicalSpace Y]
  {P : Y → classicalPseudodifferentialOperators (n := n) (M := M) m}

/-- **Bounded weakly continuous families are continuous.** Let `P y` be classical pseudodifferential
operators of order `m`, forming a bounded set. If `y ↦ (P y) f (x)` is continuous for every smooth
function `f` and every point `x`, then `y ↦ P y` is continuous: the symbol of `P y` in every chart
depends continuously on `y` in every coefficient and remainder seminorm. -/
theorem continuous_of_isVonNBounded_range (hb : IsVonNBounded ℂ (range P))
    (hP : ∀ f x, Continuous fun y ↦ (P y).val f x) : Continuous P := by
  refine continuous_iff.2 fun e he φ ψ ↦ ?_
  -- The chart symbols stay in a compact set `K`.
  let L : classicalPseudodifferentialOperators (n := n) (M := M) m →L[ℂ] ClassicalSymbol n ℂ ℂ m :=
    ⟨e.chartCompressionSymbol he φ ψ, continuous_chartCompressionSymbol he φ ψ⟩
  let K : Set (ClassicalSymbol n ℂ ℂ m) := closure (L '' range P)
  have hK : IsVonNBounded ℂ (L '' range P) :=
    IsVonNBounded.image (E := classicalPseudodifferentialOperators (n := n) (M := M) m) hb L
  have : CompactSpace K := isCompact_iff_compactSpace.1 <|
    MontelSpace.isCompact_of_isClosed_of_isVonNBounded ℂ isClosed_closure hK.closure
  -- The values of the quantization separate the points of `K`, so they define its topology.
  let q (a : K) (p : 𝓢(CoordinateSpace n, ℂ) × CoordinateSpace n) : ℂ :=
    quantizeSchwartzValue a.val.toSymbol.coefficient p.1 p.2
  have hq : Continuous q := continuous_pi fun p ↦
    ((Symbol.continuous_quantizeSchwartzValue_apply p.1 p.2).comp
      ClassicalSymbol.continuous_toSymbol).comp continuous_subtypeVal
  have hqi : Function.Injective q := fun a b h ↦ Subtype.ext <| ClassicalSymbol.ext <| Symbol.ext <|
    Symbol.coefficient_eq_of_forall_quantizeSchwartzValue_eq fun u _ ↦
      funext fun x ↦ congrFun h (u, x)
  have hS : Continuous fun y ↦
      (⟨L (P y), subset_closure (mem_image_of_mem _ (mem_range_self y))⟩ : K) := by
    refine (hq.isClosedEmbedding hqi).continuous_iff.2 (continuous_pi fun p ↦ ?_)
    refine ((hP (e.complexCutoffPullback he ψ (ContMDiffMap.ofContDiff p.1 (p.1.smooth ⊤)))
      (e.symm p.2)).const_smul (φ p.2)).congr fun y ↦ ?_
    simp [q, L, quantizeSchwartzValue_chartCompressionSymbol, complexChartCompression_apply]
  exact continuous_subtypeVal.comp hS

variable [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- If the averages of `P y` against finite measures are classical of order `m`, then so are the
sums `∑ w(y) P y` with nonnegative summable weights. -/
private theorem exists_eq_tsum_of_nonneg (hP : ∀ f x, Continuous fun y ↦ (P y).val f x)
    (h : ∀ (ν : Measure Y) [IsFiniteMeasure ν],
      ∃ Q : classicalPseudodifferentialOperators (n := n) (M := M) m,
        ∀ f x, Q.val f x = ∫ y, (P y).val f x ∂ν)
    {w : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (hws : Summable w) :
    ∃ Q : classicalPseudodifferentialOperators (n := n) (M := M) m,
      ∀ f x, Q.val f x = ∑' y, w y • (P y).val f x := by
  let ν : Measure Y := .sum fun y ↦ ENNReal.ofReal (w y) • .dirac y
  have : IsFiniteMeasure ν := ⟨by
    simp [ν, ← ENNReal.ofReal_tsum_of_nonneg hw hws]⟩
  obtain ⟨Q, hQ⟩ := h ν
  refine ⟨Q, fun f x ↦ ?_⟩
  have hi : Integrable (fun y ↦ (P y).val f x) ν :=
    (hP f x).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hQ, integral_sum_measure hi]
  refine tsum_congr fun y ↦ ?_
  rw [integral_smul_measure, integral_dirac' _ _ (hP f x).stronglyMeasurable,
    ENNReal.toReal_ofReal (hw y)]

/-- If the averages of `P y` against finite measures are classical of order `m`, then so are the
sums `∑ c(y) P y` with weights `c ∈ ℓ¹(Y)`. -/
private theorem exists_eq_tsum (hP : ∀ f x, Continuous fun y ↦ (P y).val f x)
    (h : ∀ (ν : Measure Y) [IsFiniteMeasure ν],
      ∃ Q : classicalPseudodifferentialOperators (n := n) (M := M) m,
        ∀ f x, Q.val f x = ∫ y, (P y).val f x ∂ν) (c : lp (fun _ : Y ↦ ℂ) 1) :
    ∃ Q : classicalPseudodifferentialOperators (n := n) (M := M) m,
      ∀ f x, Q.val f x = ∑' y, c y • (P y).val f x := by
  have hc : Summable fun y ↦ ‖c y‖ := (lp.hasSum_norm_one c).summable
  -- Split `c` into the positive and negative parts of its real and imaginary parts.
  have key (r : ℂ → ℝ) (hr : ∀ z, |r z| ≤ ‖z‖) :
      Summable (fun y ↦ max (r (c y)) 0) := hc.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
    fun y ↦ max_le ((le_abs_self _).trans (hr _)) (norm_nonneg _)
  have h₁ := key Complex.re Complex.abs_re_le_norm
  have h₂ := key (fun z ↦ -z.re) fun z ↦ by simpa using Complex.abs_re_le_norm z
  have h₃ := key Complex.im Complex.abs_im_le_norm
  have h₄ := key (fun z ↦ -z.im) fun z ↦ by simpa using Complex.abs_im_le_norm z
  obtain ⟨Q₁, hQ₁⟩ := exists_eq_tsum_of_nonneg hP h (fun _ ↦ le_max_right _ _) h₁
  obtain ⟨Q₂, hQ₂⟩ := exists_eq_tsum_of_nonneg hP h (fun _ ↦ le_max_right _ _) h₂
  obtain ⟨Q₃, hQ₃⟩ := exists_eq_tsum_of_nonneg hP h (fun _ ↦ le_max_right _ _) h₃
  obtain ⟨Q₄, hQ₄⟩ := exists_eq_tsum_of_nonneg hP h (fun _ ↦ le_max_right _ _) h₄
  refine ⟨Q₁ - Q₂ + Complex.I • (Q₃ - Q₄), fun f x ↦ ?_⟩
  let F : Y →ᵇ ℂ := .mkOfCompact ⟨_, hP f x⟩
  have hs {w : Y → ℝ} (hw : Summable w) (h0 : ∀ y, 0 ≤ w y) :
      HasSum (fun y ↦ w y • F y) (∑' y, w y • F y) :=
    (Summable.of_norm_bounded (hw.mul_right ‖F‖) fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (h0 y)]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm y) (h0 y)).hasSum
  have hsum := ((hs h₁ fun _ ↦ le_max_right _ _).sub (hs h₂ fun _ ↦ le_max_right _ _)).add
    (((hs h₃ fun _ ↦ le_max_right _ _).sub (hs h₄ fun _ ↦ le_max_right _ _)).mul_left Complex.I)
  have hval : (Q₁ - Q₂ + Complex.I • (Q₃ - Q₄)).val f x =
      Q₁.val f x - Q₂.val f x + Complex.I * (Q₃.val f x - Q₄.val f x) := by simp
  rw [hval, hQ₁, hQ₂, hQ₃, hQ₄]
  refine (hsum.congr_fun fun y ↦ ?_).tsum_eq.symm
  have hmax (t : ℝ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with ht | ht <;> simp [ht]
  simp only [F, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    Complex.real_smul, smul_eq_mul]
  conv_lhs => rw [← Complex.re_add_im (c y), ← hmax (c y).re, ← hmax (c y).im]
  push_cast
  ring

/-- **Families whose averages are pseudodifferential are continuous.** Let `P y` be classical
pseudodifferential operators of order `m`, indexed by a compact space `Y`, such that
`y ↦ (P y) f (x)` is continuous for every smooth function `f` and every point `x`. If for every
finite measure `ν` on `Y` the average `f ↦ ∫ (P y) f dν(y)` is a classical pseudodifferential
operator of order `m`, then `y ↦ P y` is continuous: the symbol of `P y` in every chart depends
continuously on `y` in every coefficient and remainder seminorm. -/
theorem continuous_of_forall_exists_apply_eq_integral (hP : ∀ f x, Continuous fun y ↦ (P y).val f x)
    (h : ∀ (ν : Measure Y) [IsFiniteMeasure ν],
      ∃ Q : classicalPseudodifferentialOperators (n := n) (M := M) m,
        ∀ f x, Q.val f x = ∫ y, (P y).val f x ∂ν) : Continuous P := by
  classical
  refine continuous_of_isVonNBounded_range ?_ hP
  let F (f) (x) : Y →ᵇ ℂ := .mkOfCompact ⟨_, hP f x⟩
  choose T hT using exists_eq_tsum hP h
  have hT' (c f x) : (T c).val f x = lp.bcfPairing ℂ Y ℂ c (F f x) := by
    rw [hT, lp.bcfPairing_apply]
    simp [F]
  -- The operators `∑ c(y) P y` depend linearly on `c ∈ ℓ¹(Y)`, hence continuously.
  let L : lp (fun _ : Y ↦ ℂ) 1 →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
    { toFun := T
      map_add' a b := Subtype.ext <| LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ by
        simp [hT']
      map_smul' a b := Subtype.ext <| LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ by
        simp [hT'] }
  have hL : Continuous L := continuous_of_forall_continuous_apply L fun f x ↦ by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, hT']
    fun_prop
  -- The `P y` are the images of the unit vectors.
  let L' : lp (fun _ : Y ↦ ℂ) 1 →L[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m :=
    ⟨L, hL⟩
  have hb : IsVonNBounded ℂ (L' '' Metric.closedBall 0 1) :=
    IsVonNBounded.image (F := classicalPseudodifferentialOperators (n := n) (M := M) m)
      (NormedSpace.isVonNBounded_closedBall ℂ _ 1) L'
  refine hb.subset ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨lp.single 1 y 1, ?_, ?_⟩
  · simp [lp.norm_single]
  · refine Subtype.ext <| LinearMap.ext fun f ↦ ContMDiffMap.ext fun x ↦ ?_
    simp [L', L, hT', F]

end TauCeti.classicalPseudodifferentialOperators
