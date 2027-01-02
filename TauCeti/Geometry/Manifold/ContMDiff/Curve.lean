/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Smooth curves joining points of a manifold

Any two points of a preconnected subset of a `C^n` manifold, for instance of one connected
component, are joined by a `C^n` curve `γ : ℝ → M` which is constant on `(-∞, 0]` and on `[1, ∞)`
(`IsPreconnected.exists_contMDiff_curve`), so a connected `C^n` manifold is `C^n`-path connected
(`TauCeti.exists_contMDiff_curve`). This holds over every model with corners, so manifolds with
boundary or corners are included. Points close to `x` are joined to `x` by such curves staying in
any prescribed neighbourhood of `x` (`TauCeti.eventually_exists_contMDiff_curve`): in the chart
at `x`, follow the segment to the chart point of `y`, reparametrized by `Real.smoothTransition`
(`TauCeti.chartSegment`).
Mathlib's `range I` is convex, so the segment stays in the model range.

Curves which are constant near their endpoints can be concatenated smoothly
(`TauCeti.curveConcat`, `ContMDiff.curveConcat`). The concatenation runs through `γ₁` on
`[0, 1/3]` and through `γ₂` on `[2/3, 1]`, and rests at the junction point in between, so that it
is locally a reparametrization of one of the two curves. Curves that are merely regular on
`[0, 1]` are first reparametrized by `Real.smoothTransition`, which makes them constant near their
ends (`TauCeti.curveConcatIcc`).

In a boundaryless `C^k` manifold (`k : ℕ`), a `C^k` curve on a closed real interval `[a, b]`
extends across both endpoints to a curve that is two-sided `C^k` at every point of `[a, b]`
(`ContMDiffOn.exists_contMDiffAt_Icc`).

These curves are the test curves of line integrals: a closed `1`-form whose integral along every
smooth loop vanishes is exact, with primitive the integral along smooth curves from a base point.

## Main declarations

* `TauCeti.curveConcat`: the concatenation of two curves `ℝ → X`.
* `Continuous.curveConcat`, `ContMDiff.curveConcat`: the concatenation of two continuous, or
  `C^n`, curves constant near the junction point is continuous, or `C^n`.
* `TauCeti.curveConcatIcc`: the concatenation of two curves parametrized by `[0, 1]`, after
  reparametrizing both by `Real.smoothTransition`.
* `ContMDiffOn.curveConcatIcc`: the concatenation of two curves that are `C^n` on `[0, 1]` and
  meet is `C^n`.
* `ContinuousOn.curveConcatIcc`: concatenating two continuous families of curves gives a
  continuous family.
* `ContMDiffOn.comp_neg`: precomposing a `C^n` map on a normed space with `x ↦ -x`, for instance
  reversing a `C^n` curve, gives a `C^n` map.
* `ContMDiff.curveConcat_reverse`: the loop out along one `C^n` curve and back along another is
  `C^n`.
* `ContMDiff.comp_smoothTransition`: reparametrizing a `C^n` curve by a smooth transition between
  two times gives a `C^n` curve at rest outside `[0, 1]`.
* `TauCeti.IsRestingCurve I n γ x y`: the curve `γ` is `C^n`, rests at `x` up to time `0` and rests
  at `y` from time `1` on. Such curves can be concatenated
  (`TauCeti.IsRestingCurve.curveConcat`) and reversed (`TauCeti.IsRestingCurve.reverse`).
* `TauCeti.chartSegment`: the segment in the chart at `x` from `x` to `y`, read back in `M`.
* `TauCeti.eventually_contMDiff_chartSegment`: for `y` near `x`, the chart segment is a short
  `C^n` curve from `x` to `y`, constant near its ends.
* `TauCeti.eventually_exists_contMDiff_curve`: nearby points are joined by short `C^n` curves.
* `IsPreconnected.exists_contMDiff_curve`: points of a preconnected subset, for instance of one
  connected component, are joined by `C^n` curves.
* `TauCeti.exists_contMDiff_curve`: a preconnected `C^n` manifold is `C^n`-path connected.
* `ContMDiffOn.exists_contMDiffAt_Icc`: two-sided `C^k` extension of a closed-interval curve
  across its endpoints in a boundaryless manifold.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Manifold Topology

namespace TauCeti

/-! ### Concatenation of curves -/

section Concat

variable {X : Type*}

/-- The concatenation of two curves `γ₁ γ₂ : ℝ → X`: it is `γ₁ (3 * t)` for `t ≤ 1/2` and
`γ₂ (3 * t - 2)` for `t > 1/2`. On `[0, 1]` it runs through `γ₁` on `[0, 1]` and then through `γ₂`
on `[0, 1]`. When `γ₁` is constant on `[1, ∞)` and `γ₂` on `(-∞, 0]` with the same value, it rests
at that point on `[1/3, 2/3]`, so near every parameter it agrees with a reparametrization of `γ₁`
or of `γ₂` (`TauCeti.eqOn_curveConcat_left`, `TauCeti.eqOn_curveConcat_right`). -/
def curveConcat (γ₁ γ₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ 1 / 2 then γ₁ (3 * t) else γ₂ (3 * t - 2)

variable {γ₁ γ₂ : ℝ → X} {t : ℝ}

@[simp]
theorem curveConcat_of_le (ht : t ≤ 2⁻¹) : curveConcat γ₁ γ₂ t = γ₁ (3 * t) := by
  simp only [curveConcat, one_div, ht, ↓reduceIte]

@[simp]
theorem curveConcat_of_lt (ht : 2⁻¹ < t) : curveConcat γ₁ γ₂ t = γ₂ (3 * t - 2) := by
  simp only [curveConcat, one_div, ht.not_ge, ↓reduceIte]

/-- The concatenation starts where the first curve starts. -/
theorem curveConcat_zero : curveConcat γ₁ γ₂ 0 = γ₁ 0 := by
  rw [curveConcat_of_le (by norm_num), mul_zero]

/-- The concatenation ends where the second curve ends. -/
@[simp]
theorem curveConcat_one : curveConcat γ₁ γ₂ 1 = γ₂ 1 := by
  rw [curveConcat_of_lt (by norm_num)]
  norm_num

variable {y : X}

/-- If `γ₁` rests at `y` from time `1` on and `γ₂` rests at `y` up to time `0`, then the
concatenation agrees with `γ₁` at triple speed before time `2/3`. -/
theorem eqOn_curveConcat_left (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) :
    EqOn (curveConcat γ₁ γ₂) (fun t ↦ γ₁ (3 * t)) (Iio (2 / 3)) := by
  intro t ht
  rcases le_or_gt t 2⁻¹ with h | h
  · exact curveConcat_of_le h
  · rw [curveConcat_of_lt h]
    exact (h₂ _ (by linarith [mem_Iio.mp ht])).trans (h₁ _ (by linarith)).symm

/-- If `γ₁` rests at `y` from time `1` on and `γ₂` rests at `y` up to time `0`, then the
concatenation agrees with `γ₂` at triple speed, shifted, after time `1/3`. -/
theorem eqOn_curveConcat_right (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) :
    EqOn (curveConcat γ₁ γ₂) (fun t ↦ γ₂ (3 * t - 2)) (Ioi (1 / 3)) := by
  intro t ht
  rcases le_or_gt t 2⁻¹ with h | h
  · rw [curveConcat_of_le h]
    exact (h₁ _ (by linarith [mem_Ioi.mp ht])).trans (h₂ _ (by linarith)).symm
  · exact curveConcat_of_lt h

/-- If `γ₁` rests at `y` from time `1` on and `γ₂` rests at `y` up to time `0`, then the
concatenation rests at `y` between times `1/3` and `2/3`. -/
theorem curveConcat_eq_of_mem_Icc (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y)
    (ht : t ∈ Icc (1 / 3) (2 / 3)) : curveConcat γ₁ γ₂ t = y := by
  rcases le_or_gt t 2⁻¹ with h | h
  · rw [curveConcat_of_le h, h₁ _ (by linarith [ht.1])]
  · rw [curveConcat_of_lt h, h₂ _ (by linarith [ht.2])]

/-- If `γ₁` rests at `y` up to time `0`, so does its concatenation with any curve. -/
theorem curveConcat_eq_of_nonpos (h₁ : ∀ t ≤ 0, γ₁ t = y) (ht : t ≤ 0) :
    curveConcat γ₁ γ₂ t = y := by
  rw [curveConcat_of_le (by linarith), h₁ _ (by linarith)]

/-- If `γ₂` rests at `y` from time `1` on, so does the concatenation of any curve with it. -/
theorem curveConcat_eq_of_one_le (h₂ : ∀ t, 1 ≤ t → γ₂ t = y) (ht : 1 ≤ t) :
    curveConcat γ₁ γ₂ t = y := by
  rw [curveConcat_of_lt (by linarith), h₂ _ (by linarith)]

/-- A concatenation stays in a set containing the two curves. -/
theorem curveConcat_mem {V : Set X} (h₁ : ∀ t, γ₁ t ∈ V) (h₂ : ∀ t, γ₂ t ∈ V) (t : ℝ) :
    curveConcat γ₁ γ₂ t ∈ V := by
  rcases le_or_gt t 2⁻¹ with h | h
  · rw [curveConcat_of_le h]
    exact h₁ _
  · rw [curveConcat_of_lt h]
    exact h₂ _

/-- Let `γ₁` rest at `y` from time `1` on and let `γ₂` rest at `y` up to time `0`. Between the times
`1/9` and `1/2`, the curve which runs along `γ₁`, along `γ₂` and back along `γ₁` is `γ₂` after a
change of time. -/
theorem curveConcat_curveConcat_comp_one_sub_apply (h₁ : ∀ t, 1 ≤ t → γ₁ t = y)
    (h₂ : ∀ t ≤ 0, γ₂ t = y) (ht : t ∈ Icc (1 / 9) (1 / 2)) :
    curveConcat (curveConcat γ₁ γ₂) (fun t ↦ γ₁ (1 - t)) t = γ₂ (max (9 * t - 2) 0) := by
  rw [curveConcat_of_le (by linarith [ht.2])]
  rcases le_or_gt (3 * t) 2⁻¹ with h | h
  · rw [curveConcat_of_le h, h₁ _ (by linarith [ht.1]), h₂ _ (max_le (by linarith) le_rfl)]
  rw [curveConcat_of_lt h]
  rcases le_total (9 * t - 2) 0 with h' | h'
  · rw [max_eq_right h', h₂ _ (by linarith), h₂ 0 le_rfl]
  · rw [max_eq_left h']
    congr 1
    ring

/-- The concatenation of two continuous curves, the first resting at `y` from time `1` on and the
second resting at `y` up to time `0`, is continuous. -/
theorem _root_.Continuous.curveConcat [TopologicalSpace X] (hγ₁ : Continuous γ₁)
    (hγ₂ : Continuous γ₂) (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) :
    Continuous (curveConcat γ₁ γ₂) :=
  Continuous.if_le (hγ₁.comp (by fun_prop)) (hγ₂.comp (by fun_prop)) continuous_id
    continuous_const fun t ht ↦ by
      rw [ht, h₁ _ (by norm_num), h₂ _ (by norm_num)]

/-! ### Concatenation of curves parametrized by `[0, 1]` -/

/-- The concatenation of two curves `γ₁ γ₂ : ℝ → X` parametrized by `[0, 1]`: both are first
reparametrized by `Real.smoothTransition`, which maps `ℝ` onto `[0, 1]`, is constant outside
`[0, 1]` and has vanishing derivatives at `0` and `1`, and the results are joined by
`TauCeti.curveConcat`. On `[0, 1]` it runs through `γ₁` on `[0, 1]` and then through `γ₂` on
`[0, 1]`, and it only depends on the values of `γ₁` and `γ₂` on `[0, 1]`
(`TauCeti.curveConcatIcc_congr`). When `γ₁ 1 = γ₂ 0`, it is near every parameter a
reparametrization of `γ₁` or of `γ₂` (`TauCeti.eqOn_curveConcatIcc_left`,
`TauCeti.eqOn_curveConcatIcc_right`), so it inherits the regularity of the two curves on
`[0, 1]` without these needing to be constant near their ends. -/
def curveConcatIcc (γ₁ γ₂ : ℝ → X) : ℝ → X :=
  curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)

/-- Up to time `1/2`, the concatenation runs through the reparametrized first curve. -/
theorem curveConcatIcc_of_le (ht : t ≤ 2⁻¹) :
    curveConcatIcc γ₁ γ₂ t = γ₁ (Real.smoothTransition (3 * t)) :=
  curveConcat_of_le ht

/-- After time `1/2`, the concatenation runs through the reparametrized second curve. -/
theorem curveConcatIcc_of_lt (ht : 2⁻¹ < t) :
    curveConcatIcc γ₁ γ₂ t = γ₂ (Real.smoothTransition (3 * t - 2)) :=
  curveConcat_of_lt ht

/-- The concatenation of two curves starts where the first one starts. -/
@[simp]
theorem curveConcatIcc_zero : curveConcatIcc γ₁ γ₂ 0 = γ₁ 0 := by
  rw [curveConcatIcc_of_le (by norm_num), mul_zero, Real.smoothTransition.zero]

/-- The concatenation of two curves ends where the second one ends. -/
@[simp]
theorem curveConcatIcc_one : curveConcatIcc γ₁ γ₂ 1 = γ₂ 1 := by
  rw [curveConcatIcc_of_lt (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]

/-- The concatenation of two curves only depends on their values on `[0, 1]`. -/
theorem curveConcatIcc_congr {γ₁' γ₂' : ℝ → X} (h₁ : EqOn γ₁ γ₁' (Icc 0 1))
    (h₂ : EqOn γ₂ γ₂' (Icc 0 1)) : curveConcatIcc γ₁ γ₂ = curveConcatIcc γ₁' γ₂' := by
  ext t
  rcases le_or_gt t 2⁻¹ with ht | ht
  · rw [curveConcatIcc_of_le ht, curveConcatIcc_of_le ht, h₁ (Real.smoothTransition.mem_Icc _)]
  · rw [curveConcatIcc_of_lt ht, curveConcatIcc_of_lt ht, h₂ (Real.smoothTransition.mem_Icc _)]

/-- If `γ₁` ends where `γ₂` starts, their concatenation agrees before time `2/3` with `γ₁`
reparametrized by `t ↦ Real.smoothTransition (3 * t)`. -/
theorem eqOn_curveConcatIcc_left (h : γ₁ 1 = γ₂ 0) :
    EqOn (curveConcatIcc γ₁ γ₂) (fun t ↦ γ₁ (Real.smoothTransition (3 * t))) (Iio (2 / 3)) :=
  eqOn_curveConcat_left (y := γ₁ 1)
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.one_of_one_le ht])
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.zero_of_nonpos ht, h])

/-- If `γ₁` ends where `γ₂` starts, their concatenation agrees after time `1/3` with `γ₂`
reparametrized by `t ↦ Real.smoothTransition (3 * t - 2)`. -/
theorem eqOn_curveConcatIcc_right (h : γ₁ 1 = γ₂ 0) :
    EqOn (curveConcatIcc γ₁ γ₂) (fun t ↦ γ₂ (Real.smoothTransition (3 * t - 2))) (Ioi (1 / 3)) :=
  eqOn_curveConcat_right (y := γ₁ 1)
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.one_of_one_le ht])
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.zero_of_nonpos ht, h])

/-- Concatenating a curve after the constant curve at its starting point reparametrizes it by
`t ↦ Real.smoothTransition (3 * t - 2)`. -/
theorem curveConcatIcc_const_left (γ : ℝ → X) :
    curveConcatIcc (fun _ ↦ γ 0) γ = γ ∘ fun t ↦ Real.smoothTransition (3 * t - 2) := by
  ext t
  rcases le_or_gt t 2⁻¹ with ht | ht
  · rw [curveConcatIcc_of_le ht, Function.comp_apply,
      Real.smoothTransition.zero_of_nonpos (by linarith)]
  · rw [curveConcatIcc_of_lt ht, Function.comp_apply]

/-- Concatenating the constant curve at the end point of a curve after it reparametrizes the curve
by `t ↦ Real.smoothTransition (3 * t)`. -/
theorem curveConcatIcc_const_right (γ : ℝ → X) :
    curveConcatIcc γ (fun _ ↦ γ 1) = γ ∘ fun t ↦ Real.smoothTransition (3 * t) := by
  ext t
  rcases le_or_gt t 2⁻¹ with ht | ht
  · rw [curveConcatIcc_of_le ht, Function.comp_apply]
  · rw [curveConcatIcc_of_lt ht, Function.comp_apply,
      Real.smoothTransition.one_of_one_le (by linarith)]

/-- **Concatenation of continuous families of curves.** Let `f z` and `g z` be families of
curves, jointly continuous on `U × [0, 1]`, such that `f z` ends where `g z` starts for every
`z ∈ U`. Then the concatenations `curveConcatIcc (f z) (g z)` form a family that is jointly
continuous on `U × ℝ`. -/
theorem _root_.ContinuousOn.curveConcatIcc [TopologicalSpace X] {Z : Type*} [TopologicalSpace Z]
    {f g : Z → ℝ → X} {U : Set Z} (hf : ContinuousOn (Function.uncurry f) (U ×ˢ Icc 0 1))
    (hg : ContinuousOn (Function.uncurry g) (U ×ˢ Icc 0 1)) (hfg : ∀ z ∈ U, f z 1 = g z 0) :
    ContinuousOn (fun p : Z × ℝ ↦ TauCeti.curveConcatIcc (f p.1) (g p.1) p.2) (U ×ˢ univ) := by
  have hmaps (a : ℝ → ℝ) : MapsTo (fun p : Z × ℝ ↦ (p.1, Real.smoothTransition (a p.2)))
      (U ×ˢ univ) (U ×ˢ Icc 0 1) := fun p hp ↦ ⟨hp.1, Real.smoothTransition.mem_Icc _⟩
  have hcont {a : ℝ → ℝ} (ha : Continuous a) :
      Continuous fun p : Z × ℝ ↦ (p.1, Real.smoothTransition (a p.2)) :=
    continuous_fst.prodMk (Real.smoothTransition.continuous.comp (ha.comp continuous_snd))
  have heq : (fun p : Z × ℝ ↦ TauCeti.curveConcatIcc (f p.1) (g p.1) p.2) = fun p ↦
      if p.2 ≤ 2⁻¹ then f p.1 (Real.smoothTransition (3 * p.2))
      else g p.1 (Real.smoothTransition (3 * p.2 - 2)) := by
    ext p
    split_ifs with hp
    · exact curveConcatIcc_of_le hp
    · exact curveConcatIcc_of_lt (not_le.1 hp)
  rw [heq]
  refine ContinuousOn.if (fun p hp ↦ ?_)
    ((hf.comp (hcont (a := fun s ↦ 3 * s) (by fun_prop)).continuousOn
      (hmaps fun s ↦ 3 * s)).mono inter_subset_left)
    ((hg.comp (hcont (a := fun s ↦ 3 * s - 2) (by fun_prop)).continuousOn
      (hmaps fun s ↦ 3 * s - 2)).mono inter_subset_left)
  -- On the frontier `p.2 = 1/2`, both pieces are at the junction point `f p.1 1 = g p.1 0`.
  have hp2 : p.2 = 2⁻¹ := frontier_le_subset_eq continuous_snd continuous_const hp.2
  simp only [hp2]
  rw [Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  exact hfg p.1 hp.1.1

end Concat

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve of nonzero regularity on an ordered open interval is manifold differentiable
on the corresponding unordered open interval. -/
theorem _root_.ContMDiffOn.mdifferentiableOn_uIoo_of_le {n : WithTop ℕ∞} {γ : ℝ → M}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) I n γ (Ioo a b)) (hn : n ≠ 0) (hab : a ≤ b) :
    MDifferentiableOn 𝓘(ℝ) I γ (uIoo a b) := by
  rw [uIoo_of_le hab]
  exact hγ.mdifferentiableOn hn

open scoped Pointwise in
/-- **Precomposition with negation.** If a map `f` from a normed space to a manifold is `C^n` on
`s`, then `x ↦ f (-x)` is `C^n` on `-s`. For a curve `f`, this is reversal in time. -/
theorem _root_.ContMDiffOn.comp_neg {𝕜 V E H M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : WithTop ℕ∞} {f : V → M} {s : Set V} (hf : ContMDiffOn 𝓘(𝕜, V) I n f s) :
    ContMDiffOn 𝓘(𝕜, V) I n (fun x ↦ f (-x)) (-s) :=
  hf.comp contDiff_neg.contMDiff.contMDiffOn fun _ hx ↦ hx

/-- The concatenation of two `C^n` curves, the first resting at `y` from time `1` on and the
second resting at `y` up to time `0`, is `C^n`. -/
theorem _root_.ContMDiff.curveConcat {n : WithTop ℕ∞} {γ₁ γ₂ : ℝ → M} {y : M}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t ≤ 0, γ₂ t = y) :
    ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.curveConcat γ₁ γ₂) := by
  have hs₁ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n fun s : ℝ ↦ 3 * s :=
    (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 3 * s).contMDiff
  have hs₂ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n fun s : ℝ ↦ 3 * s - 2 :=
    (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 3 * s - 2).contMDiff
  have heq : TauCeti.curveConcat γ₁ γ₂ =
      (Iic (1 / 2)).piecewise (fun t ↦ γ₁ (3 * t)) fun t ↦ γ₂ (3 * t - 2) := by
    ext t
    simp only [TauCeti.curveConcat, Set.piecewise, mem_Iic]
  rw [heq]
  refine (hγ₁.comp hs₁).piecewise_Iic (hγ₂.comp hs₂) ?_
  filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 3 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 2 / 3)] with t ht
  exact (h₁ _ (by linarith [ht.1])).trans (h₂ _ (by linarith [ht.2])).symm

/-- The concatenation of two curves which are `C^n` on `[0, 1]`, the first ending where the second
starts, is `C^n` on all of `ℝ`. -/
theorem _root_.ContMDiffOn.curveConcatIcc {n : ℕ∞} {γ₁ γ₂ : ℝ → M}
    (hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ₁ (Icc 0 1)) (hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I n γ₂ (Icc 0 1))
    (h : γ₁ 1 = γ₂ 0) : ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.curveConcatIcc γ₁ γ₂) := by
  have hρ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n Real.smoothTransition :=
    Real.smoothTransition.contDiff.contMDiff
  exact ContMDiff.curveConcat (y := γ₁ 1) (hγ₁.comp_contMDiff hρ Real.smoothTransition.mem_Icc)
    (hγ₂.comp_contMDiff hρ Real.smoothTransition.mem_Icc)
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.one_of_one_le ht])
    (fun _ ht ↦ by rw [Function.comp_apply, Real.smoothTransition.zero_of_nonpos ht, h])

/-- **The loop out along one curve and back along another.** If `γ₁` and `γ₂` are `C^n` curves
resting at `y` from time `1` on, then the curve running out along `γ₁` and back along the reversal
`t ↦ γ₂ (1 - t)` of `γ₂` is `C^n`. Its value at `0` is `γ₁ 0` and its value at `1` is `γ₂ 0`
(`TauCeti.curveConcat_zero`, `TauCeti.curveConcat_one`), so it is a loop when `γ₁` and `γ₂` start
at the same point. -/
theorem _root_.ContMDiff.curveConcat_reverse {n : WithTop ℕ∞} {γ₁ γ₂ : ℝ → M} {y : M}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) I n γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) I n γ₂)
    (h₁ : ∀ t, 1 ≤ t → γ₁ t = y) (h₂ : ∀ t, 1 ≤ t → γ₂ t = y) :
    ContMDiff 𝓘(ℝ, ℝ) I n (TauCeti.curveConcat γ₁ fun t ↦ γ₂ (1 - t)) :=
  hγ₁.curveConcat (hγ₂.comp (contMDiff_iff_contDiff.2 (by fun_prop))) h₁
    fun t ht ↦ h₂ _ (by linarith)

/-- **Reparametrization by a smooth transition.** Composing a `C^n` curve `γ` with the smooth
transition `τ ↦ s + smoothTransition τ * (t - s)` from `s` to `t` gives a `C^n` curve, which rests
at `γ s` up to time `0` and at `γ t` from time `1` on
(`TauCeti.comp_smoothTransition_of_nonpos`, `TauCeti.comp_smoothTransition_of_one_le`). -/
theorem _root_.ContMDiff.comp_smoothTransition {n : ℕ∞} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (s t : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) I n (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) :=
  hγ.comp (contMDiff_iff_contDiff.2
    (contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)))

/-- A curve reparametrized by the smooth transition from `s` to `t` rests at `γ s` up to
time `0`. -/
theorem comp_smoothTransition_of_nonpos {X : Type*} (γ : ℝ → X) (s t : ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) τ = γ s := by
  simp [Real.smoothTransition.zero_of_nonpos hτ]

/-- A curve reparametrized by the smooth transition from `s` to `t` rests at `γ t` from time `1`
on. -/
theorem comp_smoothTransition_of_one_le {X : Type*} (γ : ℝ → X) (s t : ℝ) {τ : ℝ} (hτ : 1 ≤ τ) :
    (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) τ = γ t := by
  simp [Real.smoothTransition.one_of_one_le hτ]

/-! ### Resting curves -/

variable (I) in
/-- A **resting curve** from `x` to `y`: a `C^n` curve which rests at `x` up to time `0` and at `y`
from time `1` on. -/
structure IsRestingCurve (n : WithTop ℕ∞) (γ : ℝ → M) (x y : M) : Prop where
  /-- The curve is `C^n`. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I n γ
  /-- The curve rests at `x` up to time `0`. -/
  eq_of_nonpos : ∀ t ≤ 0, γ t = x
  /-- The curve rests at `y` from time `1` on. -/
  eq_of_one_le : ∀ t, 1 ≤ t → γ t = y

namespace IsRestingCurve

variable {n : WithTop ℕ∞} {γ γ₁ γ₂ : ℝ → M} {x y z : M}

theorem apply_zero (h : IsRestingCurve I n γ x y) : γ 0 = x :=
  h.eq_of_nonpos 0 le_rfl

theorem apply_one (h : IsRestingCurve I n γ x y) : γ 1 = y :=
  h.eq_of_one_le 1 le_rfl

/-- A constant curve is a resting curve. -/
protected theorem const (x : M) : IsRestingCurve I n (fun _ ↦ x) x x :=
  ⟨contMDiff_const, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The concatenation of a resting curve from `x` to `y` and one from `y` to `z` is a resting curve
from `x` to `z`. -/
protected theorem curveConcat (h₁ : IsRestingCurve I n γ₁ x y) (h₂ : IsRestingCurve I n γ₂ y z) :
    IsRestingCurve I n (curveConcat γ₁ γ₂) x z :=
  ⟨h₁.contMDiff.curveConcat h₂.contMDiff h₁.eq_of_one_le h₂.eq_of_nonpos,
    fun _ ↦ curveConcat_eq_of_nonpos h₁.eq_of_nonpos,
    fun _ ↦ curveConcat_eq_of_one_le h₂.eq_of_one_le⟩

/-- A resting curve from `x` to `y` run backwards is a resting curve from `y` to `x`. -/
theorem reverse (h : IsRestingCurve I n γ x y) : IsRestingCurve I n (fun t ↦ γ (1 - t)) y x :=
  ⟨h.contMDiff.comp (contMDiff_iff_contDiff.2 (by fun_prop)),
    fun _ ht ↦ h.eq_of_one_le _ (by linarith), fun _ ht ↦ h.eq_of_nonpos _ (by linarith)⟩

end IsRestingCurve

/-- A `C^n` curve reparametrized by the smooth transition from `s` to `t` is a resting curve from
`γ s` to `γ t`. -/
theorem _root_.ContMDiff.isRestingCurve_comp_smoothTransition {n : ℕ∞} {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I n γ) (s t : ℝ) :
    IsRestingCurve I n (γ ∘ fun τ ↦ s + Real.smoothTransition τ * (t - s)) (γ s) (γ t) :=
  ⟨hγ.comp_smoothTransition s t, fun _ ↦ comp_smoothTransition_of_nonpos γ s t,
    fun _ ↦ comp_smoothTransition_of_one_le γ s t⟩

/-! ### Smooth path connectivity -/

variable (I) in
/-- The **chart segment** from `x` to `y`: in the extended chart at `x`, the segment from the
chart point of `x` to that of `y`, run at the speed of `Real.smoothTransition` and read back in
`M`. For `y` near `x` it is a smooth curve from `x` to `y`, constant on `(-∞, 0]` and on
`[1, ∞)`, which stays in any prescribed neighbourhood of `x`
(`TauCeti.eventually_contMDiff_chartSegment`). It is defined from the chart alone, so the same
curves can serve several constructions over `M` at once. -/
def chartSegment (x y : M) (t : ℝ) : M :=
  (extChartAt I x).symm
    (extChartAt I x x + Real.smoothTransition t • (extChartAt I x y - extChartAt I x x))

theorem chartSegment_apply (x y : M) (t : ℝ) :
    chartSegment I x y t = (extChartAt I x).symm
      (extChartAt I x x + Real.smoothTransition t • (extChartAt I x y - extChartAt I x x)) :=
  (rfl)

/-- The chart segment rests at its start `x` up to time `0`. -/
theorem chartSegment_of_nonpos (x y : M) {t : ℝ} (ht : t ≤ 0) : chartSegment I x y t = x := by
  simp [chartSegment, Real.smoothTransition.zero_of_nonpos ht]

/-- The chart segment starts at `x`. -/
@[simp]
theorem chartSegment_zero (x y : M) : chartSegment I x y 0 = x :=
  chartSegment_of_nonpos x y le_rfl

/-- The chart segment to a point `y` of the chart at `x` rests at `y` from time `1` on. -/
theorem chartSegment_of_one_le {x y : M} (hy : y ∈ (extChartAt I x).source) {t : ℝ} (ht : 1 ≤ t) :
    chartSegment I x y t = y := by
  have hy' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source (I := I)]
  simp [chartSegment, Real.smoothTransition.one_of_one_le ht, (chartAt H x).left_inv hy']

/-- The chart segment from `x` to itself is constant. -/
@[simp]
theorem chartSegment_self (x : M) (t : ℝ) : chartSegment I x x t = x := by
  simp [chartSegment]

variable {n : ℕ∞}

/-- Points `y` close to `x` are joined to `x` by the chart segment from `x` to `y`, a `C^n`
curve which is constant on `(-∞, 0]` and on `[1, ∞)` and stays in a prescribed neighbourhood `U`
of `x`. -/
theorem eventually_contMDiff_chartSegment [IsManifold I n M] {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ContMDiff 𝓘(ℝ, ℝ) I n (chartSegment I x y) ∧
      (∀ t ≤ 0, chartSegment I x y t = x) ∧ (∀ t, 1 ≤ t → chartSegment I x y t = y) ∧
      ∀ t, chartSegment I x y t ∈ U := by
  obtain ⟨ε, hε, hsub⟩ := exists_ball_inter_range_subset_extChartAt (I := I) hU
  obtain ⟨hconv, -, hx⟩ := convex_uniqueDiffOn_ball_inter_range_extChartAt (I := I) x hε
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (ball_mem_nhds _ hε)]
    with y hys hyb
  -- In the chart at `x`, follow the segment from the chart point of `x` to that of `y`.
  set c : ℝ → E := fun t ↦ extChartAt I x x +
    Real.smoothTransition t • (extChartAt I x y - extChartAt I x x)
  have hmem (t : ℝ) : c t ∈ ball (extChartAt I x x) ε ∩ range I :=
    hconv.add_smul_sub_mem hx
      ⟨hyb, extChartAt_target_subset_range x ((extChartAt I x).map_source hys)⟩
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c :=
    (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contMDiff
  have hcs : chartSegment I x y = (extChartAt I x).symm ∘ c := funext (chartSegment_apply x y)
  refine ⟨?_, fun t ht ↦ chartSegment_of_nonpos x y ht, fun t ht ↦ chartSegment_of_one_le hys ht,
    fun t ↦ by rw [hcs]; exact (hsub (hmem t)).2⟩
  rw [hcs]
  exact (contMDiffOn_extChartAt_symm x).comp_contMDiff hc fun t ↦ (hsub (hmem t)).1

/-- Points close to `x` are joined to `x` by `C^n` curves staying in a prescribed neighbourhood
`U` of `x`, which are constant on `(-∞, 0]` and on `[1, ∞)`. -/
theorem eventually_exists_contMDiff_curve [IsManifold I n M] {x : M} {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ (∀ t ≤ 0, γ t = x) ∧
      (∀ t, 1 ≤ t → γ t = y) ∧ ∀ t, γ t ∈ U :=
  (eventually_contMDiff_chartSegment hU).mono fun _ hy ↦ ⟨_, hy⟩

/-- **Smooth path connectivity of preconnected sets.** Any two points of a preconnected subset `s`
of a `C^n` manifold are joined by a `C^n` curve `γ : ℝ → M` which is constant on `(-∞, 0]` and on
`[1, ∞)`. The curve need not stay in `s`. -/
theorem _root_.IsPreconnected.exists_contMDiff_curve [IsManifold I n M] {s : Set M}
    (hs : IsPreconnected s) {x y : M} (hx : x ∈ s) (hy : y ∈ s) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ (∀ t ≤ 0, γ t = x) ∧ ∀ t, 1 ≤ t → γ t = y := by
  refine hs.induction₂'
    (fun x y ↦ ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ (∀ t ≤ 0, γ t = x) ∧
      ∀ t, 1 ≤ t → γ t = y) (fun x _ ↦ ?_)
    (fun x y z _ _ _ ⟨γ₁, hγ₁, h₁, h₁'⟩ ⟨γ₂, hγ₂, h₂, h₂'⟩ ↦ ?_) hx hy
  · refine nhdsWithin_le_nhds ?_
    filter_upwards [eventually_exists_contMDiff_curve (I := I) (n := n) (x := x) univ_mem]
      with y hy
    obtain ⟨γ, hγ, h₀, h₁, -⟩ := hy
    have hrev : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n fun s : ℝ ↦ 1 - s :=
      (by fun_prop : ContDiff ℝ n fun s : ℝ ↦ 1 - s).contMDiff
    exact ⟨⟨γ, hγ, h₀, h₁⟩, γ ∘ fun s ↦ 1 - s, hγ.comp hrev,
      fun t ht ↦ h₁ _ (by linarith), fun t ht ↦ h₀ _ (by linarith)⟩
  · exact ⟨curveConcat γ₁ γ₂, ContMDiff.curveConcat hγ₁ hγ₂ h₁' h₂,
      fun _ ↦ curveConcat_eq_of_nonpos h₁, fun _ ↦ curveConcat_eq_of_one_le h₂'⟩

/-- **Smooth path connectivity.** In a preconnected `C^n` manifold, any two points are joined by a
`C^n` curve `γ : ℝ → M` which is constant on `(-∞, 0]` and on `[1, ∞)`. -/
theorem exists_contMDiff_curve [IsManifold I n M] [PreconnectedSpace M] (x y : M) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I n γ ∧ (∀ t ≤ 0, γ t = x) ∧ ∀ t, 1 ≤ t → γ t = y :=
  isPreconnected_univ.exists_contMDiff_curve (mem_univ x) (mem_univ y)

/-! ### Extending a closed-interval curve across its endpoints -/

/-- Extend a `C^k` curve on `[a, b]` (`a < b`) in a boundaryless manifold across the left endpoint
`a`, keeping `C^k` regularity on `[a, b]` and achieving two-sided `ContMDiffAt` at `a`. -/
private theorem exists_contMDiffAt_left_Icc [I.Boundaryless] {k : ℕ} [IsManifold I k M]
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I k γ (Icc a b)) :
    ∃ δ : ℝ → M, ContMDiffAt 𝓘(ℝ, ℝ) I k δ a ∧ ContMDiffOn 𝓘(ℝ, ℝ) I k δ (Icc a b) ∧
      EqOn δ γ (Icc a b) := by
  let e := extChartAt I (γ a)
  have hpre : γ ⁻¹' e.source ∈ 𝓝[Icc a b] a :=
    hγ.continuousOn.continuousWithinAt ⟨le_rfl, hab.le⟩ (extChartAt_source_mem_nhds (I := I) (γ a))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set c := min b (a + r / 2)
  have hac : a < c := lt_min hab (by linarith)
  have hcb : c ≤ b := min_le_left _ _
  have hsub : MapsTo γ (Icc a c) e.source := fun t ht ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
    linarith [ht.2, min_le_right b (a + r / 2)], ht.1, ht.2.trans hcb⟩
  have hchart : ContDiffOn ℝ k (e ∘ γ) (Icc a c) :=
    contMDiffOn_iff_contDiffOn.1 <|
      (contMDiffOn_extChartAt (I := I) (x := γ a)).comp (hγ.mono (Icc_subset_Icc_right hcb))
        (fun t ht ↦ by simpa only [e, extChartAt_source, mem_preimage] using hsub ht)
  obtain ⟨g, hg, hgeq⟩ := TauCeti.exists_contDiff_extension_Icc (e ∘ γ) hchart
  have hga : g a = e (γ a) := hgeq ⟨le_rfl, hac.le⟩
  have hgtgt : g ⁻¹' e.target ∈ 𝓝 a := hg.continuous.continuousAt.preimage_mem_nhds <|
    hga ▸ (isOpen_extChartAt_target (I := I) (γ a)).mem_nhds (mem_extChartAt_target (I := I) (γ a))
  obtain ⟨ε, hε, -⟩ := Metric.mem_nhds_iff.1 hgtgt
  let δ : ℝ → M := fun t ↦ if t ≤ a then e.symm (g t) else γ t
  have hEqOn : EqOn δ γ (Icc a b) := fun t ht ↦ by
    by_cases hta : t ≤ a
    · simp only [δ, le_antisymm hta ht.1, le_refl, ↓reduceIte, hga,
        e.left_inv (mem_extChartAt_source (I := I) _)]
    · simp only [δ, hta, ↓reduceIte]
  have hnear : δ =ᶠ[𝓝 a] e.symm ∘ g := by
    refine eventuallyEq_of_mem
      (Ioo_mem_nhds (sub_lt_self a hε) (lt_min hac (lt_add_of_pos_right a hε))) fun t ht ↦ ?_
    by_cases hta : t ≤ a
    · simp only [δ, hta, ↓reduceIte, Function.comp_apply]
    · have htc : t ∈ Icc a c := ⟨le_of_not_ge hta, ht.2.le.trans (min_le_left _ _)⟩
      simp only [δ, hta, ↓reduceIte, Function.comp_apply, hgeq htc, e.left_inv (hsub htc)]
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I k e.symm (g a) :=
    (contMDiffOn_extChartAt_symm (I := I) (x := γ a)).contMDiffAt
      ((isOpen_extChartAt_target (I := I) (γ a)).mem_nhds
        (hga ▸ mem_extChartAt_target (I := I) (γ a)))
  exact ⟨δ, (hsymm.comp a hg.contMDiff.contMDiffAt).congr_of_eventuallyEq hnear, hγ.congr hEqOn,
    hEqOn⟩

/-- A `C^k` curve (`k : ℕ`) on a closed interval `[a, b]` in a boundaryless `C^k` manifold agrees on
`[a, b]` with a curve that is two-sided `C^k` at every point of `[a, b]`. -/
theorem _root_.ContMDiffOn.exists_contMDiffAt_Icc [I.Boundaryless] {k : ℕ} [IsManifold I k M]
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I k γ (Icc a b)) :
    ∃ δ : ℝ → M, (∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) I k δ t) ∧ EqOn δ γ (Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · obtain ⟨δ₁, hδ₁a, hδ₁, hEq₁⟩ := exists_contMDiffAt_left_Icc hab hγ
    have hrev : ContMDiffOn 𝓘(ℝ, ℝ) I k (fun t ↦ δ₁ (-t)) (Icc (-b) (-a)) := by
      simpa only [neg_Icc] using hδ₁.comp_neg
    obtain ⟨δ₂, hδ₂b, -, hEq₂⟩ := exists_contMDiffAt_left_Icc (neg_lt_neg hab) hrev
    let m := (a + b) / 2
    let δ : ℝ → M := fun t ↦ if t < m then δ₁ t else δ₂ (-t)
    have hEq : EqOn δ γ (Icc a b) := fun t ht ↦ by
      by_cases htm : t < m
      · simpa only [δ, htm, ↓reduceIte] using hEq₁ ht
      · have h2 := hEq₂ (x := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        simp only [neg_neg] at h2; simpa only [δ, htm, ↓reduceIte] using h2.trans (hEq₁ ht)
    refine ⟨δ, fun t ht ↦ ?_, hEq⟩
    rcases eq_or_lt_of_le ht.1 with rfl | hat
    · have ham : a < m := by dsimp only [m]; linarith
      exact hδ₁a.congr_of_eventuallyEq <| eventuallyEq_of_mem (Iio_mem_nhds ham)
        fun s hs ↦ by simp only [δ, mem_Iio.1 hs, ↓reduceIte]
    · rcases eq_or_lt_of_le ht.2 with rfl | htb
      · have hmt : m < t := by dsimp only [m]; linarith
        exact (hδ₂b.comp t contDiff_neg.contMDiff.contMDiffAt).congr_of_eventuallyEq <|
          eventuallyEq_of_mem (Ioi_mem_nhds hmt) fun s hs ↦ by
            simp only [δ, not_lt.2 (mem_Ioi.1 hs).le, ↓reduceIte, Function.comp_apply]
      · exact (hγ.contMDiffAt (Icc_mem_nhds hat htb)).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Icc_mem_nhds hat htb) hEq)
  · exact ⟨fun _ ↦ γ a, fun _ _ ↦ contMDiffAt_const, fun t ht ↦ by rw [le_antisymm ht.2 ht.1]⟩
  · exact ⟨γ, fun _ ht ↦ absurd (ht.1.trans ht.2) (not_le.2 hba), fun _ _ ↦ rfl⟩

end TauCeti
