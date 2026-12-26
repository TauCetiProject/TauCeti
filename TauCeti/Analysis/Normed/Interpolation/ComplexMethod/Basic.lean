/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.VerticalStrip.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Gaussian
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# The complex interpolation method

For a compatible couple `(X₀, X₁)` of complex normed spaces and `0 ≤ θ ≤ 1`, Calderón's complex
interpolation space `[X₀, X₁]_θ` consists of the values `F θ` of the *admissible* functions `F`:
bounded continuous functions on the closed strip `0 ≤ re z ≤ 1` with values in the sum `X₀ + X₁`,
holomorphic in the open strip, whose restrictions `t ↦ F (j + i t)` to the two boundary lines are
continuous functions into `X_j` vanishing at infinity. The norm of `u ∈ [X₀, X₁]_θ` is the
infimum of `max_j sup_t ‖F (j + i t)‖_{X_j}` over the admissible `F` with `F θ = u`.

By Hadamard's three-lines theorem
(`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`), an admissible
function is determined on the closed strip by its two boundary traces, and it is
bounded there in the sum norm by their sup norms. We therefore realise the Banach space of
admissible functions through their boundary traces:

* `CompatibleCouple.IsBoundedStripFunction F g` and `CompatibleCouple.IsStripFunction F g`:
  holomorphic bounded strip functions with bounded continuous boundary traces `g` (respectively,
  boundary traces in `C₀(ℝ, X₀) × C₀(ℝ, X₁)`). Both satisfy the three-lines bound
  `‖F z‖ ≤ ‖g₀‖ ^ (1 - re z) * ‖g₁‖ ^ re z` (`IsBoundedStripFunction.norm_le_rpow_mul_rpow`,
  `IsStripFunction.norm_le_rpow_mul_rpow`). The values of an admissible function on the boundary
  lines vanish at infinity (`IsStripFunction.tendsto_apply_mul_I`,
  `IsStripFunction.tendsto_apply_one_add_mul_I`), so a constant function is admissible only when
  it is zero (`CompatibleCouple.isStripFunction_const_iff`), although every constant with value in
  the intersection is a bounded-boundary strip function (`IsBoundedStripFunction.const`);
* `CompatibleCouple.stripTraces`: the submodule of `C₀(ℝ, X₀) × C₀(ℝ, X₁)` of the boundary
  traces of admissible functions, normed by `max ‖g₀‖ ‖g₁‖`. It is closed when `X₀` and `X₁` are
  complete (`CompatibleCouple.isClosed_stripTraces`), hence then a Banach space;
* `CompatibleCouple.stripFunction g`: the admissible function with traces `g`, extended by zero
  off the closed strip, and `CompatibleCouple.stripEval z`, the continuous linear evaluation
  `g ↦ F z`, of norm at most one;
* `CompatibleCouple.ComplexMethodSpace θ`: the quotient of `stripTraces` by the kernel of
  `stripEval θ`, with its quotient (infimum) norm, a Banach space when `X₀` and `X₁` are. The
  map `ComplexMethodSpace.toSum` embeds it injectively into the sum space without increasing
  norms, with image the values `F θ` of admissible functions
  (`ComplexMethodSpace.exists_toSum_eq_iff`), and each such `F` bounds the norm of `F θ` by the
  norm of its traces (`ComplexMethodSpace.norm_le_of_toSum_eq`);
* `CompatibleCouple.isStripFunction_stripGaussian_smul`: multiplying a bounded holomorphic
  function with boundary values `f₀ t ∈ X₀`, `f₁ t ∈ X₁` by the Gaussian factor
  `exp (δ (z - θ)²)` (`Complex.HadamardThreeLines.stripGaussian`), `δ > 0`, gives an admissible
  function with traces `Complex.HadamardThreeLines.stripGaussianSMul`; the factor is removed in
  the limit `δ → 0` (`Real.le_of_forall_pos_le_exp_mul`). The Gaussian-damped traces lie in
  `stripTraces` (`CompatibleCouple.stripGaussianSMul_mem_stripTraces`) and evaluate at `θ` to the
  undamped value (`CompatibleCouple.stripEval_stripGaussianSMul`). The same damping turns a
  bounded-boundary strip function into an admissible one
  (`CompatibleCouple.IsBoundedStripFunction.exists_isStripFunction_stripGaussian_smul_and_norm_le`),
  so bounded-boundary strip functions also bound the interpolation norm
  (`ComplexMethodSpace.norm_le_of_isBoundedStripFunction`);
* `ComplexMethodSpace.ofInter`, `ComplexMethodSpace.toFst`, `ComplexMethodSpace.toSnd`: the
  intersection embeds without increasing norms (`ComplexMethodSpace.norm_ofInter_le`), using the
  admissible functions `exp (δ (z - θ)²) x` with `δ → 0`
  (`ComplexMethodSpace.norm_le_of_isBoundedStripFunction`), and at `θ = 0, 1` evaluating the
  boundary traces `g₀, g₁` at `t = 0` (recovering `F 0` and `F 1`) gives contractive injections
  `[X₀, X₁]_0 →L[ℂ] X₀` and `[X₀, X₁]_1 →L[ℂ] X₁`;
* `ComplexMethodSpace.norm_refl`: for the couple `(X, X)`, the complex method gives back the norm
  of `X`.

Bounded analytic families, Stein's interpolation theorem, exact interpolation functoriality,
retracts, and endpoint isomorphisms are developed in
`TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map`.

## References

* A.-P. Calderón, *Intermediate spaces and interpolation, the complex method*, Studia Math. 24
  (1964), 113–190.
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, §4.1 (Lemma 4.1.1) and §4.2 (Lemma 4.2.1).
-/

public noncomputable section

open Complex Complex.HadamardThreeLines Filter Set Topology
open scoped BoundedContinuousFunction ZeroAtInfty

namespace TauCeti

open Complex.HadamardThreeLines

namespace CompatibleCouple

variable {X₀ X₁ V : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple ℂ X₀ X₁ V)

/-! ### Admissible functions on the strip -/

/-- `F` is a *bounded-boundary strip function* for `C`, with bounded continuous boundary traces
`g = (g₀, g₁) : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)` on `re z = 0` and `re z = 1`. -/
structure IsBoundedStripFunction (F : ℂ → C.SumSpace) (g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)) : Prop where
  /-- `F` is holomorphic on the open strip and continuous on its closure. -/
  diffContOnCl : DiffContOnCl ℂ F (verticalStrip 0 1)
  /-- `F` is bounded on the closed strip. -/
  isBounded : Bornology.IsBounded (F '' verticalClosedStrip 0 1)
  /-- On `re z = 0`, `F` takes the values of `g₀` in `X₀`. -/
  apply_mul_I (t : ℝ) : F (t * I) = C.fstToSum (g.1 t)
  /-- On `re z = 1`, `F` takes the values of `g₁` in `X₁`. -/
  apply_one_add_mul_I (t : ℝ) : F (1 + t * I) = C.sndToSum (g.2 t)

namespace IsBoundedStripFunction
variable {C} {F G : ℂ → C.SumSpace} {g h : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}

theorem exists_norm_le (hF : C.IsBoundedStripFunction F g) :
    ∃ M, ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M :=
  let ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hF.isBounded
  ⟨M, fun _ hz => hM _ (mem_image_of_mem F hz)⟩

theorem zero : C.IsBoundedStripFunction 0 0 :=
  ⟨diffContOnCl_const (c := 0),
    (Bornology.isBounded_singleton (x := 0)).subset fun _ ⟨_, _, h⟩ => h.symm,
    fun _ => by simp, fun _ => by simp⟩
theorem const (x : C.inter) : C.IsBoundedStripFunction (fun _ => C.fstToSum (C.interFst x))
    (.const ℝ (C.interFst x), .const ℝ (C.interSnd x)) :=
  ⟨diffContOnCl_const, (Bornology.isBounded_singleton (x := _)).subset fun _ ⟨_, _, h⟩ => h.symm,
    fun _ => by simp, fun _ => by simpa using C.fstToSum_interFst x⟩
theorem add (hF : C.IsBoundedStripFunction F g) (hG : C.IsBoundedStripFunction G h) :
    C.IsBoundedStripFunction (F + G) (g + h) := by
  obtain ⟨M, hM⟩ := hF.exists_norm_le; obtain ⟨N, hN⟩ := hG.exists_norm_le
  exact ⟨hF.diffContOnCl.add hG.diffContOnCl, isBounded_iff_forall_norm_le.2 ⟨M + N,
    by rintro _ ⟨z, hz, rfl⟩; exact (norm_add_le _ _).trans (add_le_add (hM z hz) (hN z hz))⟩,
    fun _ => by simp [hF.apply_mul_I, hG.apply_mul_I],
    fun _ => by simp [hF.apply_one_add_mul_I, hG.apply_one_add_mul_I]⟩
theorem const_smul (hF : C.IsBoundedStripFunction F g) (c : ℂ) :
    C.IsBoundedStripFunction (c • F) (c • g) := by
  obtain ⟨M, hM⟩ := hF.exists_norm_le
  exact ⟨hF.diffContOnCl.const_smul c, isBounded_iff_forall_norm_le.2 ⟨‖c‖ * M, by
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_smul c _).trans_le (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg c))⟩,
    fun _ => by simp [hF.apply_mul_I], fun _ => by simp [hF.apply_one_add_mul_I]⟩
theorem smul (hF : C.IsBoundedStripFunction F g) {c : ℂ → ℂ}
    (hc : DiffContOnCl ℂ c (verticalStrip 0 1)) {K : ℝ}
    (hK : ∀ z ∈ verticalClosedStrip 0 1, ‖c z‖ ≤ K) {g' : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}
    (hg'₀ : ∀ t, g'.1 t = c (t * I) • g.1 t) (hg'₁ : ∀ t, g'.2 t = c (1 + t * I) • g.2 t) :
    C.IsBoundedStripFunction (fun z => c z • F z) g' := by
  obtain ⟨M, hM⟩ := hF.exists_norm_le
  exact ⟨hc.smul hF.diffContOnCl, isBounded_iff_forall_norm_le.2 ⟨K * M, by
      rintro _ ⟨z, hz, rfl⟩; exact (norm_smul _ _).trans_le
        (mul_le_mul (hK z hz) (hM z hz) (norm_nonneg _) ((norm_nonneg _).trans (hK z hz)))⟩,
    fun _ => by simp [hF.apply_mul_I, hg'₀], fun _ => by simp [hF.apply_one_add_mul_I, hg'₁]⟩
theorem sub (hF : C.IsBoundedStripFunction F g) (hG : C.IsBoundedStripFunction G h) :
    C.IsBoundedStripFunction (F - G) (g - h) := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_smul (-1))

/-- **Three-lines bound** for bounded-boundary strip functions. -/
theorem norm_le_rpow_mul_rpow (hF : C.IsBoundedStripFunction F g) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖F z‖ ≤ ‖g.1‖ ^ (1 - z.re) * ‖g.2‖ ^ z.re := by
  have hB : BddAbove ((norm ∘ F) '' verticalClosedStrip 0 1) :=
    let ⟨M, hM⟩ := hF.exists_norm_le; ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact hM w hw⟩
  refine norm_le_interp_of_mem_verticalClosedStrip₀₁' F hz hF.diffContOnCl hB
    (fun w hw => ?_) (fun w hw => ?_)
  · rw [← re_add_im w, hw, ofReal_zero, zero_add, hF.apply_mul_I]
    exact (C.norm_fstToSum_le _).trans (g.1.norm_coe_le_norm _)
  · rw [← re_add_im w, hw, ofReal_one, hF.apply_one_add_mul_I]
    exact (C.norm_sndToSum_le _).trans (g.2.norm_coe_le_norm _)

/-- **Maximum principle** for bounded-boundary strip functions. -/
theorem norm_le (hF : C.IsBoundedStripFunction F g) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖F z‖ ≤ ‖g‖ :=
  (hF.norm_le_rpow_mul_rpow hz).trans (g.norm_fst_rpow_mul_norm_snd_rpow_le hz)

/-- A bounded-boundary strip function is determined on the closed strip by its boundary traces. -/
theorem eqOn (hF : C.IsBoundedStripFunction F g) (hG : C.IsBoundedStripFunction G g) :
    EqOn F G (verticalClosedStrip 0 1) := fun _ hz => by
  simpa [sub_eq_zero] using (hF.sub hG).norm_le hz
end IsBoundedStripFunction

/-- `F` is an *admissible function* for the complex method, with boundary traces
`g = (g₀, g₁)`: it is bounded on the closed strip `0 ≤ re z ≤ 1`, holomorphic on the open strip
and continuous up to its boundary, and its values on the boundary lines are
`F (t * I) = g₀ t ∈ X₀` and `F (1 + t * I) = g₁ t ∈ X₁`. The traces are continuous and vanish at
infinity since `g₀ : C₀(ℝ, X₀)` and `g₁ : C₀(ℝ, X₁)`. -/
structure IsStripFunction (F : ℂ → C.SumSpace) (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)) : Prop where
  /-- `F` is holomorphic on the open strip and continuous on the closed strip. -/
  diffContOnCl : DiffContOnCl ℂ F (verticalStrip 0 1)
  /-- `F` is bounded on the closed strip. -/
  isBounded : Bornology.IsBounded (F '' verticalClosedStrip 0 1)
  /-- On the line `re z = 0`, `F` takes the values of `g₀` in `X₀`. -/
  apply_mul_I (t : ℝ) : F (t * I) = C.fstToSum (g.1 t)
  /-- On the line `re z = 1`, `F` takes the values of `g₁` in `X₁`. -/
  apply_one_add_mul_I (t : ℝ) : F (1 + t * I) = C.sndToSum (g.2 t)

namespace IsStripFunction

variable {C} {F G : ℂ → C.SumSpace} {g h : C₀(ℝ, X₀) × C₀(ℝ, X₁)}

/-- `F` with boundary traces `g : C₀(ℝ, X₀) × C₀(ℝ, X₁)` is an admissible strip function if and
only if it is a bounded-boundary strip function for `(g.1.toBCF, g.2.toBCF)`. -/
theorem isBoundedStripFunction_iff :
    C.IsStripFunction F g ↔ C.IsBoundedStripFunction F (g.1.toBCF, g.2.toBCF) :=
  ⟨fun hF => ⟨hF.diffContOnCl, hF.isBounded, hF.apply_mul_I, hF.apply_one_add_mul_I⟩,
    fun hF => ⟨hF.diffContOnCl, hF.isBounded, hF.apply_mul_I, hF.apply_one_add_mul_I⟩⟩

/-- Every admissible strip function with traces in `C₀` is a bounded-boundary strip function. -/
theorem isBoundedStripFunction (hF : C.IsStripFunction F g) :
    C.IsBoundedStripFunction F (g.1.toBCF, g.2.toBCF) := isBoundedStripFunction_iff.1 hF

/-- An admissible function is bounded in norm on the closed strip. -/
theorem exists_norm_le (hF : C.IsStripFunction F g) :
    ∃ M, ∀ z ∈ verticalClosedStrip 0 1, ‖F z‖ ≤ M := hF.isBoundedStripFunction.exists_norm_le

theorem zero : C.IsStripFunction 0 0 :=
  isBoundedStripFunction_iff.2 (by convert IsBoundedStripFunction.zero (C := C) <;> ext <;> simp)

theorem add (hF : C.IsStripFunction F g) (hG : C.IsStripFunction G h) :
    C.IsStripFunction (F + G) (g + h) :=
  isBoundedStripFunction_iff.2
    (by convert hF.isBoundedStripFunction.add hG.isBoundedStripFunction <;> ext <;> simp)

theorem const_smul (hF : C.IsStripFunction F g) (c : ℂ) : C.IsStripFunction (c • F) (c • g) :=
  isBoundedStripFunction_iff.2 (by convert hF.isBoundedStripFunction.const_smul c <;> ext <;> simp)

/-- Multiplying an admissible function by a scalar function `c`, holomorphic on the open strip,
continuous up to its boundary and bounded on the closed strip, gives an admissible function. Its
boundary traces are any `g'` with `g'₀ t = c (t * I) • g₀ t` and `g'₁ t = c (1 + t * I) • g₁ t`;
they are supplied by the caller, since they vanish at infinity only as products. -/
theorem smul (hF : C.IsStripFunction F g) {c : ℂ → ℂ} (hc : DiffContOnCl ℂ c (verticalStrip 0 1))
    {K : ℝ} (hK : ∀ z ∈ verticalClosedStrip 0 1, ‖c z‖ ≤ K) {g' : C₀(ℝ, X₀) × C₀(ℝ, X₁)}
    (hg'₀ : ∀ t, g'.1 t = c (t * I) • g.1 t) (hg'₁ : ∀ t, g'.2 t = c (1 + t * I) • g.2 t) :
    C.IsStripFunction (fun z => c z • F z) g' :=
  isBoundedStripFunction_iff.2 (hF.isBoundedStripFunction.smul hc hK hg'₀ hg'₁)

theorem sub (hF : C.IsStripFunction F g) (hG : C.IsStripFunction G h) :
    C.IsStripFunction (F - G) (g - h) := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_smul (-1))

/-- **Three-lines bound.** On the closed strip, an admissible function with boundary traces
`(g₀, g₁)` satisfies `‖F z‖ ≤ ‖g₀‖ ^ (1 - re z) * ‖g₁‖ ^ re z`. -/
theorem norm_le_rpow_mul_rpow (hF : C.IsStripFunction F g) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : ‖F z‖ ≤ ‖g.1‖ ^ (1 - z.re) * ‖g.2‖ ^ z.re := by
  simpa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] using
    hF.isBoundedStripFunction.norm_le_rpow_mul_rpow hz

/-- **Maximum principle.** On the closed strip, an admissible function is bounded in the sum norm
by the norm `max ‖g₀‖ ‖g₁‖` of its boundary traces. -/
theorem norm_le (hF : C.IsStripFunction F g) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
    ‖F z‖ ≤ ‖g‖ :=
  (hF.norm_le_rpow_mul_rpow hz).trans (g.norm_fst_rpow_mul_norm_snd_rpow_le hz)

/-- An admissible function is determined on the closed strip by its boundary traces. -/
theorem eqOn (hF : C.IsStripFunction F g) (hG : C.IsStripFunction G g) :
    EqOn F G (verticalClosedStrip 0 1) :=
  hF.isBoundedStripFunction.eqOn hG.isBoundedStripFunction

/-- **Boundary vanishing on `re z = 0`.** The values `F (t * I)` of an admissible function on the
line `re z = 0` tend to `0` in the sum space as `|t| → ∞`, since they are the values of its trace
`g₀ ∈ C₀(ℝ, X₀)`. -/
theorem tendsto_apply_mul_I (hF : C.IsStripFunction F g) :
    Tendsto (fun t : ℝ => F (t * I)) (cocompact ℝ) (𝓝 0) := by
  have h := (C.fstToSum.continuous.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty g.1)
  rw [map_zero] at h
  exact h.congr fun t => (hF.apply_mul_I t).symm

/-- **Boundary vanishing on `re z = 1`.** The values `F (1 + t * I)` of an admissible function on
the line `re z = 1` tend to `0` in the sum space as `|t| → ∞`, since they are the values of its
trace `g₁ ∈ C₀(ℝ, X₁)`. -/
theorem tendsto_apply_one_add_mul_I (hF : C.IsStripFunction F g) :
    Tendsto (fun t : ℝ => F (1 + t * I)) (cocompact ℝ) (𝓝 0) := by
  have h := (C.sndToSum.continuous.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty g.2)
  rw [map_zero] at h
  exact h.congr fun t => (hF.apply_one_add_mul_I t).symm

end IsStripFunction

variable {C} in
/-- **Constant admissible functions.** A constant function `z ↦ v` on the strip is admissible
with boundary traces `g` only when `v = 0` and `g = 0`: its values on the boundary lines do not
vanish at infinity otherwise (`IsStripFunction.tendsto_apply_mul_I`). By contrast, the constant
function with value in the intersection is a bounded-boundary strip function
(`IsBoundedStripFunction.const`), whose traces need only be bounded. -/
@[simp]
theorem isStripFunction_const_iff {v : C.SumSpace} {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} :
    C.IsStripFunction (fun _ => v) g ↔ v = 0 ∧ g = 0 := by
  refine ⟨fun hF => ?_, fun ⟨hv, hg⟩ => hv ▸ hg ▸ IsStripFunction.zero⟩
  have hv : v = 0 := tendsto_nhds_unique tendsto_const_nhds hF.tendsto_apply_mul_I
  refine ⟨hv, Prod.ext (ZeroAtInftyContinuousMap.ext fun t => ?_)
    (ZeroAtInftyContinuousMap.ext fun t => ?_)⟩
  · exact C.fstToSum_injective (by simpa [hv] using (hF.apply_mul_I t).symm)
  · exact C.sndToSum_injective (by simpa [hv] using (hF.apply_one_add_mul_I t).symm)

variable {C} in
/-- **Gaussian damping of a bounded holomorphic function.** Let `Φ` be holomorphic on the strip,
continuous and bounded on its closure, with values `f₀ t ∈ X₀` on the line `re z = 0` and
`f₁ t ∈ X₁` on the line `re z = 1` for bounded continuous `f₀`, `f₁`. For `δ > 0` the function
`exp (δ (z - θ)²) Φ z` is admissible, with the damped boundary values as traces. -/
theorem isStripFunction_stripGaussian_smul {Φ : ℂ → C.SumSpace} {f₀ : ℝ →ᵇ X₀} {f₁ : ℝ →ᵇ X₁}
    {δ : ℝ} (hδ : 0 < δ) (θ : ℝ)
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hb : Bornology.IsBounded (Φ '' verticalClosedStrip 0 1))
    (h₀ : ∀ t : ℝ, Φ (t * I) = C.fstToSum (f₀ t))
    (h₁ : ∀ t : ℝ, Φ (1 + t * I) = C.sndToSum (f₁ t)) :
    C.IsStripFunction (fun z => stripGaussian δ θ z • Φ z)
      (stripGaussianSMul hδ θ 0 f₀, stripGaussianSMul hδ θ 1 f₁) where
  diffContOnCl := (differentiable_stripGaussian δ θ).diffContOnCl.smul hΦ
  isBounded := by
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hb
    refine isBounded_iff_forall_norm_le.2 ⟨Real.exp (δ * (|θ| + 1) ^ 2) * M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [norm_smul]
    exact mul_le_mul (norm_stripGaussian_le hδ.le θ hz) (hM _ (mem_image_of_mem Φ hz))
      (norm_nonneg _) (Real.exp_pos _).le
  apply_mul_I t := by simp [h₀]
  apply_one_add_mul_I t := by simp [h₁]

namespace IsBoundedStripFunction
variable {C} {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)}

/-- Damping a bounded-boundary strip function by `exp (δ (z - θ)²)` (`δ > 0`) yields an admissible
strip function with `C₀` boundary traces of norm at most `exp (δ (|θ| + 1)²) ‖g‖`. -/
theorem exists_isStripFunction_stripGaussian_smul_and_norm_le (hF : C.IsBoundedStripFunction F g)
    {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : ∃ g' : C₀(ℝ, X₀) × C₀(ℝ, X₁),
      C.IsStripFunction (fun z => stripGaussian δ θ z • F z) g' ∧
        ‖g'‖ ≤ Real.exp (δ * (|θ| + 1) ^ 2) * ‖g‖ :=
  ⟨_, isStripFunction_stripGaussian_smul hδ θ hF.diffContOnCl hF.isBounded hF.apply_mul_I
      hF.apply_one_add_mul_I,
    norm_prod_le_iff.2 ⟨(norm_stripGaussianSMul_le hδ θ ⟨le_rfl, zero_le_one⟩ g.1).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le g) (by positivity)),
      (norm_stripGaussianSMul_le hδ θ ⟨zero_le_one, le_rfl⟩ g.2).trans
        (mul_le_mul_of_nonneg_left (norm_snd_le g) (by positivity))⟩⟩
end IsBoundedStripFunction

/-! ### The space of boundary traces -/

/-- The boundary traces `(g₀, g₁)` of the admissible functions of the complex method, a submodule
of `C₀(ℝ, X₀) × C₀(ℝ, X₁)`. With the induced norm `max ‖g₀‖ ‖g₁‖` it is isometric to the space of
admissible functions with the norm `max_j sup_t ‖F (j + i t)‖_{X_j}`, since an admissible function
is determined by its traces (`CompatibleCouple.IsStripFunction.eqOn`). -/
def stripTraces : Submodule ℂ (C₀(ℝ, X₀) × C₀(ℝ, X₁)) where
  carrier := {g | ∃ F, C.IsStripFunction F g}
  add_mem' := fun ⟨F, hF⟩ ⟨G, hG⟩ => ⟨F + G, hF.add hG⟩
  zero_mem' := ⟨0, IsStripFunction.zero⟩
  smul_mem' c _ := fun ⟨F, hF⟩ => ⟨c • F, hF.const_smul c⟩

variable {C} in
theorem mem_stripTraces_iff {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} :
    g ∈ C.stripTraces ↔ ∃ F, C.IsStripFunction F g :=
  Iff.rfl
/-- The values of the trace `g₀` on the line `re z = 0` are bounded by `‖g‖`. -/
theorem norm_stripTraces_fst_apply_le (g : C.stripTraces) (t : ℝ) : ‖g.val.1 t‖ ≤ ‖g‖ :=
  (g.val.1.norm_coe_le_norm t).trans (norm_fst_le _)
/-- The values of the trace `g₁` on the line `re z = 1` are bounded by `‖g‖`. -/
theorem norm_stripTraces_snd_apply_le (g : C.stripTraces) (t : ℝ) : ‖g.val.2 t‖ ≤ ‖g‖ :=
  (g.val.2.norm_coe_le_norm t).trans (norm_snd_le _)

/-- The admissible function with boundary traces `g`, extended by zero off the closed strip. On
the closed strip it agrees with every admissible function with these traces
(`CompatibleCouple.stripFunction_eq`). -/
def stripFunction (g : C.stripTraces) : ℂ → C.SumSpace :=
  (verticalClosedStrip 0 1).indicator (mem_stripTraces_iff.1 g.property).choose

theorem isStripFunction_stripFunction (g : C.stripTraces) :
    C.IsStripFunction (C.stripFunction g) g := by
  have hF := (mem_stripTraces_iff.1 g.property).choose_spec
  have hEq : EqOn (C.stripFunction g) (mem_stripTraces_iff.1 g.property).choose
      (verticalClosedStrip 0 1) := fun z hz => indicator_of_mem hz _
  exact
    { diffContOnCl :=
        ⟨hF.diffContOnCl.differentiableOn.congr
            (hEq.mono (verticalStrip_subset_verticalClosedStrip 0 1)),
          hF.diffContOnCl.continuousOn.congr (hEq.mono (closure_verticalStrip_subset 0 1))⟩
      isBounded := by
        rw [hEq.image_eq]
        exact hF.isBounded
      apply_mul_I t :=
        (hEq (by simp)).trans (hF.apply_mul_I t)
      apply_one_add_mul_I t :=
        (hEq (by simp)).trans (hF.apply_one_add_mul_I t) }

variable {C} in
theorem stripFunction_eq {g : C.stripTraces} {F : ℂ → C.SumSpace} (hF : C.IsStripFunction F g)
    {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : C.stripFunction g z = F z :=
  (C.isStripFunction_stripFunction g).eqOn hF hz

@[simp]
theorem stripFunction_mul_I (g : C.stripTraces) (t : ℝ) :
    C.stripFunction g (t * I) = C.fstToSum ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 t) :=
  (C.isStripFunction_stripFunction g).apply_mul_I t

@[simp]
theorem stripFunction_one_add_mul_I (g : C.stripTraces) (t : ℝ) :
    C.stripFunction g (1 + t * I) = C.sndToSum ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 t) :=
  (C.isStripFunction_stripFunction g).apply_one_add_mul_I t

@[simp] theorem stripFunction_apply_zero (g : C.stripTraces) :
    C.stripFunction g 0 = C.fstToSum ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 0) := by
  simpa using C.stripFunction_mul_I g 0

@[simp] theorem stripFunction_apply_one (g : C.stripTraces) :
    C.stripFunction g 1 = C.sndToSum ((g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 0) := by
  simpa using C.stripFunction_one_add_mul_I g 0

@[simp]
theorem stripFunction_eq_zero (g : C.stripTraces) {z : ℂ} (hz : z ∉ verticalClosedStrip 0 1) :
    C.stripFunction g z = 0 :=
  indicator_of_notMem hz _

@[simp]
theorem stripFunction_zero : C.stripFunction 0 = 0 := by
  ext z
  by_cases hz : z ∈ verticalClosedStrip 0 1
  · exact stripFunction_eq IsStripFunction.zero hz
  · exact C.stripFunction_eq_zero _ hz

@[simp]
theorem stripFunction_add (g h : C.stripTraces) :
    C.stripFunction (g + h) = C.stripFunction g + C.stripFunction h := by
  ext z
  by_cases hz : z ∈ verticalClosedStrip 0 1
  · exact stripFunction_eq
      ((C.isStripFunction_stripFunction g).add (C.isStripFunction_stripFunction h)) hz
  · simp [C.stripFunction_eq_zero _ hz]

@[simp]
theorem stripFunction_smul (c : ℂ) (g : C.stripTraces) :
    C.stripFunction (c • g) = c • C.stripFunction g := by
  ext z
  by_cases hz : z ∈ verticalClosedStrip 0 1
  · exact stripFunction_eq ((C.isStripFunction_stripFunction g).const_smul c) hz
  · simp [C.stripFunction_eq_zero _ hz]

/-- The admissible function with traces `g` is bounded by `‖g‖` everywhere. -/
theorem norm_stripFunction_le (g : C.stripTraces) (z : ℂ) : ‖C.stripFunction g z‖ ≤ ‖g‖ := by
  by_cases hz : z ∈ verticalClosedStrip 0 1
  · exact (C.isStripFunction_stripFunction g).norm_le hz
  · simp [C.stripFunction_eq_zero _ hz]

/-- Evaluation `g ↦ F z` of the admissible function with traces `g` at a point `z`, a continuous
linear map of norm at most one. It vanishes for `z` off the closed strip
(`CompatibleCouple.stripEval_eq_zero`). -/
def stripEval (z : ℂ) : C.stripTraces →L[ℂ] C.SumSpace :=
  LinearMap.mkContinuous
    { toFun g := C.stripFunction g z
      map_add' g h := by rw [stripFunction_add, Pi.add_apply]
      map_smul' c g := by rw [stripFunction_smul, Pi.smul_apply, RingHom.id_apply] }
    1 fun g => by simpa using C.norm_stripFunction_le g z

@[simp]
theorem stripEval_apply (z : ℂ) (g : C.stripTraces) : C.stripEval z g = C.stripFunction g z :=
  (rfl)

/-- Evaluation off the closed strip vanishes. -/
@[simp]
theorem stripEval_eq_zero {z : ℂ} (hz : z ∉ verticalClosedStrip 0 1) : C.stripEval z = 0 :=
  ContinuousLinearMap.ext fun g => C.stripFunction_eq_zero g hz

theorem norm_stripEval_le (z : ℂ) : ‖C.stripEval z‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => by
    simpa using C.norm_stripFunction_le g z

/-- The boundary traces of the admissible functions form a closed subspace when `X₀` and `X₁` are
complete: a uniform limit of admissible functions on the closed strip is admissible. -/
theorem isClosed_stripTraces [CompleteSpace X₀] [CompleteSpace X₁] :
    IsClosed (C.stripTraces : Set (C₀(ℝ, X₀) × C₀(ℝ, X₁))) := by
  refine IsSeqClosed.isClosed fun {u g} hu hlim => ?_
  set F : ℕ → ℂ → C.SumSpace := fun n => C.stripFunction ⟨u n, hu n⟩
  have hF (n : ℕ) : C.IsStripFunction (F n) (u n) := C.isStripFunction_stripFunction _
  have hdist (n m : ℕ) {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
      ‖F n z - F m z‖ ≤ ‖u n - u m‖ :=
    ((hF n).sub (hF m)).norm_le hz
  -- on the closed strip, `F n` converges pointwise, since the traces form a Cauchy sequence
  have hcauchy {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : CauchySeq fun n => F n z := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
    exact ⟨N, fun n hn => by
      rw [dist_eq_norm]
      exact (hdist n N hz).trans_lt (by simpa [dist_eq_norm] using hN n hn)⟩
  set F' : ℂ → C.SumSpace := fun z => limUnder atTop fun n => F n z
  have hlimz {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) :
      Tendsto (fun n => F n z) atTop (𝓝 (F' z)) :=
    (hcauchy hz).tendsto_limUnder
  -- the convergence is uniform on the closed strip, with rate `‖u n - g‖`
  have hunif : TendstoUniformlyOn F F' atTop (verticalClosedStrip 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    have hg : Tendsto (fun n => ‖u n - g‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hlim
    filter_upwards [hg.eventually (gt_mem_nhds hε)] with n hn z hz
    rw [dist_eq_norm, norm_sub_rev]
    refine lt_of_le_of_lt ?_ hn
    exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub (hlimz hz)).norm
      (tendsto_const_nhds.sub hlim).norm fun m => hdist n m hz
  have hbound {z : ℂ} (hz : z ∈ verticalClosedStrip 0 1) : ‖F' z‖ ≤ ‖g‖ :=
    le_of_tendsto_of_tendsto' (hlimz hz).norm hlim.norm fun n => (hF n).norm_le hz
  have hfst (t : ℝ) : Tendsto (fun n => (u n).1 t) atTop (𝓝 (g.1 t)) := by
    simpa [Function.comp_def] using
      ((ZeroAtInftyContinuousMap.evalCLM ℂ t).continuous.tendsto _).comp
        ((continuous_fst.tendsto g).comp hlim)
  have hsnd (t : ℝ) : Tendsto (fun n => (u n).2 t) atTop (𝓝 (g.2 t)) := by
    simpa [Function.comp_def] using
      ((ZeroAtInftyContinuousMap.evalCLM ℂ t).continuous.tendsto _).comp
        ((continuous_snd.tendsto g).comp hlim)
  -- the limit `F'` is admissible with traces `g`
  refine ⟨F', ⟨⟨?_, ?_⟩, ?_, fun t => ?_, fun t => ?_⟩⟩
  · exact (hunif.mono (verticalStrip_subset_verticalClosedStrip 0 1)).tendstoLocallyUniformlyOn
      |>.differentiableOn (.of_forall fun n => (hF n).diffContOnCl.differentiableOn)
        (isOpen_verticalStrip 0 1)
  · exact (hunif.mono (closure_verticalStrip_subset 0 1)).continuousOn
      (.of_forall fun n => (hF n).diffContOnCl.continuousOn)
  · refine isBounded_iff_forall_norm_le.2 ⟨‖g‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hbound hz
  · refine tendsto_nhds_unique (hlimz (by simp)) ?_
    simp_rw [(hF _).apply_mul_I]
    exact (C.fstToSum.continuous.tendsto _).comp (hfst t)
  · refine tendsto_nhds_unique (hlimz (by simp)) ?_
    simp_rw [(hF _).apply_one_add_mul_I]
    exact (C.sndToSum.continuous.tendsto _).comp (hsnd t)

instance [CompleteSpace X₀] [CompleteSpace X₁] : CompleteSpace C.stripTraces :=
  C.isClosed_stripTraces.completeSpace_coe

instance (z : ℂ) : IsClosed ((C.stripEval z).ker : Set C.stripTraces) :=
  (C.stripEval z).isClosed_ker

/-! ### The complex interpolation space -/

/-- The complex interpolation space `[X₀, X₁]_θ` of the couple, for `0 ≤ θ ≤ 1`: the quotient of
the space of admissible functions (realised by their boundary traces, `stripTraces`) by those
vanishing at `θ`, with the quotient norm
`‖u‖_θ = inf {‖g‖ | F θ = u for the admissible function F with traces g}`
(`ComplexMethodSpace.norm_lt_iff`). It is a Banach space when `X₀` and `X₁` are, and it embeds
injectively into the sum space by `ComplexMethodSpace.toSum`. For `θ` outside `[0, 1]` the
evaluation `stripEval θ` vanishes, so the space is zero
(`ComplexMethodSpace.eq_zero_of_notMem`). -/
def ComplexMethodSpace (θ : ℝ) : Type _ :=
  C.stripTraces ⧸ (C.stripEval θ).ker

namespace ComplexMethodSpace

variable {C} {θ : ℝ}

instance : NormedAddCommGroup (C.ComplexMethodSpace θ) :=
  inferInstanceAs (NormedAddCommGroup (C.stripTraces ⧸ (C.stripEval θ).ker))

instance : NormedSpace ℂ (C.ComplexMethodSpace θ) :=
  inferInstanceAs (NormedSpace ℂ (C.stripTraces ⧸ (C.stripEval θ).ker))

instance [CompleteSpace X₀] [CompleteSpace X₁] : CompleteSpace (C.ComplexMethodSpace θ) :=
  inferInstanceAs (CompleteSpace (C.stripTraces ⧸ (C.stripEval θ).ker))

variable (θ) in
/-- The class in `[X₀, X₁]_θ` of the admissible function with boundary traces `g`. -/
def mk : C.stripTraces →L[ℂ] C.ComplexMethodSpace θ :=
  (C.stripEval θ).ker.mkQL

theorem mk_surjective : Function.Surjective (mk θ : C.stripTraces → C.ComplexMethodSpace θ) :=
  Submodule.mkQ_surjective _

theorem mk_eq_mk_iff {g h : C.stripTraces} :
    mk θ g = mk θ h ↔ C.stripEval θ g = C.stripEval θ h := by
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (a := C.stripEval θ g), ← map_sub]
  exact Submodule.Quotient.mk_eq_zero _

/-- The quotient norm of `[X₀, X₁]_θ`: `‖u‖_θ < r` exactly when `u` is the class of boundary
traces of norm less than `r`. -/
theorem norm_lt_iff {u : C.ComplexMethodSpace θ} {r : ℝ} :
    ‖u‖ < r ↔ ∃ g, mk θ g = u ∧ ‖g‖ < r :=
  QuotientAddGroup.norm_lt_iff

theorem norm_mk_le (g : C.stripTraces) : ‖mk θ g‖ ≤ ‖g‖ :=
  Submodule.Quotient.norm_mk_le _ g

section Lift

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- A continuous linear map on admissible traces descends to the interpolation space when it
vanishes on the traces whose value at `θ` is zero. -/
def lift (A : C.stripTraces →L[ℂ] E) (hA : ∀ g, C.stripEval θ g = 0 → A g = 0) :
    C.ComplexMethodSpace θ →L[ℂ] E :=
  (C.stripEval θ).ker.liftQL A hA

@[simp]
theorem lift_mk (A : C.stripTraces →L[ℂ] E) (hA : ∀ g, C.stripEval θ g = 0 → A g = 0)
    (g : C.stripTraces) : lift A hA (mk θ g) = A g := (rfl)

/-- A map from the interpolation space is determined by its values on admissible traces. -/
theorem lift_unique (A : C.stripTraces →L[ℂ] E) (hA : ∀ g, C.stripEval θ g = 0 → A g = 0)
    {T : C.ComplexMethodSpace θ →L[ℂ] E} (hT : ∀ g, T (mk θ g) = A g) : T = lift A hA := by
  ext u
  obtain ⟨g, rfl⟩ := mk_surjective u
  simpa using hT g

end Lift

theorem norm_lift {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (A : C.stripTraces →L[ℂ] E) (hA : ∀ g, C.stripEval θ g = 0 → A g = 0) :
    ‖lift A hA‖ = ‖A‖ := (C.stripEval θ).ker.norm_liftQL A hA

/-- A map from `[X₀, X₁]_θ` has norm at most `K ≥ 0` when `‖T (mk θ g)‖ ≤ K ‖g‖` for all traces
`g`, the norm of `[X₀, X₁]_θ` being the quotient norm. -/
theorem opNorm_le_of_norm_apply_mk_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {T : C.ComplexMethodSpace θ →L[ℂ] E} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ g, ‖T (mk θ g)‖ ≤ K * ‖g‖) : ‖T‖ ≤ K := by
  rw [lift_unique (T.comp (mk θ)) (fun g hg ↦ by
    simpa using congrArg T ((mk_eq_mk_iff (h := 0)).2 (by simpa using hg))) fun _ ↦ rfl, norm_lift]
  exact (T.comp (mk θ)).opNorm_le_bound hK h

/-- The inclusion of `[X₀, X₁]_θ` into the sum space, `F ↦ F θ`. -/
def toSum : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace :=
  (C.stripEval θ).ker.liftQL (C.stripEval θ) le_rfl

@[simp]
theorem toSum_mk (g : C.stripTraces) : toSum (mk θ g) = C.stripEval θ g :=
  (rfl)

theorem toSum_injective : Function.Injective (toSum : C.ComplexMethodSpace θ → C.SumSpace) := by
  intro u v huv
  obtain ⟨g, rfl⟩ := mk_surjective u
  obtain ⟨h, rfl⟩ := mk_surjective v
  exact mk_eq_mk_iff.2 (by simpa using huv)

/-- Elements of `[X₀, X₁]_θ` are determined by their images in the sum space. -/
@[ext]
theorem ext {u v : C.ComplexMethodSpace θ} (h : toSum u = toSum v) : u = v :=
  toSum_injective h

/-- For `θ` outside `[0, 1]`, the space `[X₀, X₁]_θ` is zero. -/
theorem eq_zero_of_notMem (hθ : θ ∉ Icc 0 1) (u : C.ComplexMethodSpace θ) : u = 0 := by
  ext
  obtain ⟨g, rfl⟩ := mk_surjective u
  rw [toSum_mk, C.stripEval_eq_zero (by simpa using hθ), map_zero, zero_apply]

/-- If one of the two boundary traces of `g` vanishes, then the class of `g` in `[X₀, X₁]_θ` is
zero. -/
theorem mk_eq_zero_of_fst_eq_zero_or_snd_eq_zero (θ : ℝ) {g : C.stripTraces}
    (hg : (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 = 0 ∨ (g : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 = 0) :
    mk θ g = (0 : C.ComplexMethodSpace θ) := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · exact eq_zero_of_notMem hθ _
  have hF := C.isStripFunction_stripFunction g
  -- By the three-lines bound `F` vanishes on the open strip, and by continuity on the closed strip.
  have hopen : EqOn (C.stripFunction g) 0 (verticalStrip 0 1) := fun z hz => by
    have h := hF.norm_le_rpow_mul_rpow (z := z) ⟨hz.1.le, hz.2.le⟩
    refine norm_le_zero_iff.1 (h.trans_eq ?_)
    rcases hg with hg | hg <;>
      simp [hg, Real.zero_rpow (sub_pos.2 hz.2).ne', Real.zero_rpow hz.1.ne']
  have hcl := hopen.of_subset_closure hF.diffContOnCl.continuousOn continuousOn_const
    subset_closure le_rfl
  rw [TauCeti.Complex.HadamardThreeLines.closure_verticalStrip zero_lt_one] at hcl
  apply toSum_injective
  rw [toSum_mk, map_zero, stripEval_apply]
  exact hcl (by simpa [verticalClosedStrip] using hθ)

/-- If `X₀ = 0`, then `[X₀, X₁]_θ = 0` for every `θ`. -/
theorem subsingleton_of_subsingleton_fst [Subsingleton X₀] (θ : ℝ) :
    Subsingleton (C.ComplexMethodSpace θ) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨g, rfl⟩ := mk_surjective u
  exact mk_eq_zero_of_fst_eq_zero_or_snd_eq_zero θ
    (Or.inl (ZeroAtInftyContinuousMap.ext fun _ => Subsingleton.elim _ _))

/-- If `X₁ = 0`, then `[X₀, X₁]_θ = 0` for every `θ`. -/
theorem subsingleton_of_subsingleton_snd [Subsingleton X₁] (θ : ℝ) :
    Subsingleton (C.ComplexMethodSpace θ) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨g, rfl⟩ := mk_surjective u
  exact mk_eq_zero_of_fst_eq_zero_or_snd_eq_zero θ
    (Or.inr (ZeroAtInftyContinuousMap.ext fun _ => Subsingleton.elim _ _))

/-- A nonzero element of `[X₀, X₁]_θ` forces both endpoint spaces `X₀`, `X₁` to be
nontrivial. -/
theorem nontrivial_of_ne_zero {u : C.ComplexMethodSpace θ} (hu : u ≠ 0) :
    Nontrivial X₀ ∧ Nontrivial X₁ := by
  refine ⟨not_subsingleton_iff_nontrivial.1 fun _ => hu ?_,
    not_subsingleton_iff_nontrivial.1 fun _ => hu ?_⟩
  · have := subsingleton_of_subsingleton_fst (C := C) θ
    exact Subsingleton.elim _ _
  · have := subsingleton_of_subsingleton_snd (C := C) θ
    exact Subsingleton.elim _ _

/-- The inclusion of `[X₀, X₁]_θ` into the sum space does not increase norms. -/
theorem norm_toSum_le (u : C.ComplexMethodSpace θ) : ‖toSum u‖ ≤ ‖u‖ := by
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨g, rfl, hg⟩ := norm_lt_iff.1 hr
  rw [toSum_mk]
  exact ((C.stripEval θ).le_of_opNorm_le (C.norm_stripEval_le θ) g).trans_lt (by simpa using hg)

/-- The inclusion of `[X₀, X₁]_θ` into the sum space has operator norm at most one. -/
theorem opNorm_toSum_le : ‖(toSum : C.ComplexMethodSpace θ →L[ℂ] C.SumSpace)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by simpa using norm_toSum_le u

/-- An element of the sum space lies in `[X₀, X₁]_θ` exactly when it is the value at `θ` of an
admissible function. -/
theorem exists_toSum_eq_iff (hθ : θ ∈ Icc 0 1) {u : C.SumSpace} :
    (∃ v : C.ComplexMethodSpace θ, toSum v = u) ↔
      ∃ F g, C.IsStripFunction F g ∧ F θ = u := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨g, rfl⟩ := mk_surjective v
    exact ⟨_, g, C.isStripFunction_stripFunction g, rfl⟩
  · rintro ⟨F, g, hF, rfl⟩
    exact ⟨mk θ ⟨g, F, hF⟩, by
      simpa using stripFunction_eq hF (by simpa using hθ)⟩

/-- An admissible function `F` with boundary traces `g` and `F θ = u` bounds the norm of `u` by the
norm of `g`. For `θ` outside `[0, 1]` this is trivial, since `u = 0`. -/
theorem norm_le_of_toSum_eq {u : C.ComplexMethodSpace θ}
    {F : ℂ → C.SumSpace} {g : C₀(ℝ, X₀) × C₀(ℝ, X₁)} (hF : C.IsStripFunction F g)
    (hu : toSum u = F θ) : ‖u‖ ≤ ‖g‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · simp [eq_zero_of_notMem hθ u]
  have : u = mk θ ⟨g, F, hF⟩ := ext <| by
    rw [hu, toSum_mk, stripEval_apply, stripFunction_eq hF (by simpa using hθ)]
  exact this ▸ norm_mk_le _

/-- **Bergh–Löfström, Lemma 4.2.1.** A bounded-boundary strip function `F` with traces `g` and
`F θ = toSum u` bounds `‖u‖_θ` by `‖g‖`. For `θ` outside `[0, 1]` this is trivial, since
`u = 0`. -/
theorem norm_le_of_isBoundedStripFunction {u : C.ComplexMethodSpace θ}
    {F : ℂ → C.SumSpace} {g : (ℝ →ᵇ X₀) × (ℝ →ᵇ X₁)} (hF : C.IsBoundedStripFunction F g)
    (hu : toSum u = F θ) : ‖u‖ ≤ ‖g‖ := by
  refine Real.le_of_forall_pos_le_exp_mul (c := (|θ| + 1) ^ 2) fun δ hδ => ?_
  obtain ⟨g', hg', hnorm⟩ := hF.exists_isStripFunction_stripGaussian_smul_and_norm_le hδ θ
  exact (norm_le_of_toSum_eq hg' (by simp [hu])).trans hnorm

end ComplexMethodSpace

/-! ### The intersection embeds into the complex interpolation space -/

section Inter

section StripGaussianSMul

variable {Φ : ℂ → C.SumSpace} {f₀ : ℝ →ᵇ X₀} {f₁ : ℝ →ᵇ X₁}

variable {C} in
/-- The Gaussian-damped traces of a bounded holomorphic function are the traces of an admissible
function. -/
theorem stripGaussianSMul_mem_stripTraces {δ : ℝ} (hδ : 0 < δ) (θ : ℝ)
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hb : Bornology.IsBounded (Φ '' verticalClosedStrip 0 1))
    (h₀ : ∀ t : ℝ, Φ (t * I) = C.fstToSum (f₀ t))
    (h₁ : ∀ t : ℝ, Φ (1 + t * I) = C.sndToSum (f₁ t)) :
    (stripGaussianSMul hδ θ 0 f₀, stripGaussianSMul hδ θ 1 f₁) ∈ C.stripTraces :=
  mem_stripTraces_iff.2 ⟨_, isStripFunction_stripGaussian_smul hδ θ hΦ hb h₀ h₁⟩

variable {C} in
/-- For `0 ≤ θ ≤ 1`, the Gaussian-damped traces of `Φ` evaluate at `θ` to `Φ θ`. -/
theorem stripEval_stripGaussianSMul {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hΦ : DiffContOnCl ℂ Φ (verticalStrip 0 1))
    (hb : Bornology.IsBounded (Φ '' verticalClosedStrip 0 1))
    (h₀ : ∀ t : ℝ, Φ (t * I) = C.fstToSum (f₀ t))
    (h₁ : ∀ t : ℝ, Φ (1 + t * I) = C.sndToSum (f₁ t)) :
    C.stripEval θ ⟨_, stripGaussianSMul_mem_stripTraces hδ θ hΦ hb h₀ h₁⟩ = Φ θ := by
  rw [stripEval_apply, stripFunction_eq (isStripFunction_stripGaussian_smul hδ θ hΦ hb h₀ h₁)
    (by simpa using hθ)]
  simp

end StripGaussianSMul

omit [T1Space V] in
private theorem isBounded_image_const (x : C.inter) :
    Bornology.IsBounded ((fun _ : ℂ => C.fstToSum (C.interFst x)) '' verticalClosedStrip 0 1) :=
  isBounded_iff_forall_norm_le.2 ⟨_, by rintro _ ⟨z, -, rfl⟩; rfl⟩

/-- The continuous linear map sending `x ∈ X₀ ∩ X₁` to the admissible boundary trace of
`z ↦ exp (δ (z - θ)²) x` (`δ > 0`, `θ : ℝ`). -/
def gaussianTrace {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) : C.inter →L[ℂ] C.stripTraces :=
  (LinearMap.mkContinuous
      { toFun x := (stripGaussianSMul hδ θ 0 (.const ℝ (C.interFst x)),
          stripGaussianSMul hδ θ 1 (.const ℝ (C.interSnd x)))
        map_add' _ _ := Prod.ext (ZeroAtInftyContinuousMap.ext fun _ => by simp [smul_add])
          (ZeroAtInftyContinuousMap.ext fun _ => by simp [smul_add])
        map_smul' c _ := Prod.ext
          (ZeroAtInftyContinuousMap.ext fun _ => by simpa using smul_comm _ c _)
          (ZeroAtInftyContinuousMap.ext fun _ => by simpa using smul_comm _ c _) }
      (Real.exp (δ * (|θ| + 1) ^ 2)) fun x => norm_prod_le_iff.2
        ⟨(norm_stripGaussianSMul_le hδ θ (by simp) _).trans (mul_le_mul_of_nonneg_left
          ((BoundedContinuousFunction.norm_const_le _).trans (C.norm_interFst_le x))
          (by positivity)),
        (norm_stripGaussianSMul_le hδ θ (by simp) _).trans (mul_le_mul_of_nonneg_left
          ((BoundedContinuousFunction.norm_const_le _).trans (C.norm_interSnd_le x))
          (by positivity))⟩).codRestrict C.stripTraces fun x =>
    stripGaussianSMul_mem_stripTraces hδ θ diffContOnCl_const (C.isBounded_image_const x)
      (fun _ => rfl) fun _ => C.fstToSum_interFst x

@[simp] theorem gaussianTrace_apply_fst {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (x : C.inter) (t : ℝ) :
    (C.gaussianTrace hδ θ x : C₀(ℝ, X₀) × C₀(ℝ, X₁)).1 t =
      exp ((δ : ℂ) * (t * I - θ) ^ 2) • C.interFst x := by
  simp [gaussianTrace, stripGaussian_apply]

@[simp] theorem gaussianTrace_apply_snd {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (x : C.inter) (t : ℝ) :
    (C.gaussianTrace hδ θ x : C₀(ℝ, X₀) × C₀(ℝ, X₁)).2 t =
      exp ((δ : ℂ) * (1 + t * I - θ) ^ 2) • C.interSnd x := by
  simp [gaussianTrace, stripGaussian_apply]

/-- `C.gaussianTrace hδ θ x` is the admissible boundary trace of `z ↦ exp (δ (z - θ)²) x`. -/
theorem isStripFunction_gaussianTrace {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (x : C.inter) :
    C.IsStripFunction (fun z => stripGaussian δ θ z • C.fstToSum (C.interFst x))
      (C.gaussianTrace hδ θ x) :=
  isStripFunction_stripGaussian_smul hδ θ diffContOnCl_const (C.isBounded_image_const x)
    (fun _ => rfl) fun _ => C.fstToSum_interFst x

/-- Evaluating `C.gaussianTrace hδ θ x` at `z` on the closed strip yields `exp (δ (z - θ)²) x`. -/
theorem stripEval_gaussianTrace {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (x : C.inter) {z : ℂ}
    (hz : z ∈ verticalClosedStrip 0 1) : C.stripEval z (C.gaussianTrace hδ θ x) =
      exp ((δ : ℂ) * (z - θ) ^ 2) • C.fstToSum (C.interFst x) := by
  rw [stripEval_apply, stripFunction_eq (C.isStripFunction_gaussianTrace hδ θ x) hz,
    stripGaussian_apply]

namespace ComplexMethodSpace

variable {C}

variable (θ : ℝ) in
/-- The canonical map of the intersection `X₀ ∩ X₁` into `[X₀, X₁]_θ`, sending `x` to the class of
the admissible function `exp ((z - θ)²) x`. For `0 ≤ θ ≤ 1` it is an inclusion, lying over the
inclusion of the intersection into the sum space (`ComplexMethodSpace.toSum_ofInter`); for other
`θ` it is zero. It does not increase norms (`ComplexMethodSpace.norm_ofInter_le`). -/
def ofInter : C.inter →L[ℂ] C.ComplexMethodSpace θ := (mk θ).comp (C.gaussianTrace one_pos θ)

/-- For `0 ≤ θ ≤ 1`, the inclusion of the intersection into `[X₀, X₁]_θ` lies over its inclusion
into the sum space. -/
@[simp]
theorem toSum_ofInter {θ : ℝ} (hθ : θ ∈ Icc 0 1) (x : C.inter) :
    toSum (ofInter θ x) = C.fstToSum (C.interFst x) := by
  simpa [ofInter] using C.stripEval_gaussianTrace one_pos θ x (z := θ) (by simpa using hθ)

/-- The canonical map of the intersection into `[X₀, X₁]_θ` does not increase norms:
`‖x‖_θ ≤ max ‖x‖_{X₀} ‖x‖_{X₁}`. For `θ` outside `[0, 1]` the left-hand side is zero. -/
theorem norm_ofInter_le (θ : ℝ) (x : C.inter) : ‖ofInter θ x‖ ≤ ‖x‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  swap
  · simp [eq_zero_of_notMem hθ (ofInter θ x)]
  exact (norm_le_of_isBoundedStripFunction (IsBoundedStripFunction.const x)
    (toSum_ofInter hθ x)).trans
    (norm_prod_le_iff.2 ⟨(BoundedContinuousFunction.norm_const_le _).trans (C.norm_interFst_le x),
      (BoundedContinuousFunction.norm_const_le _).trans (C.norm_interSnd_le x)⟩)

/-- The canonical map of the intersection into `[X₀, X₁]_θ` has operator norm at most one. -/
theorem opNorm_ofInter_le (θ : ℝ) :
    ‖(ofInter θ : C.inter →L[ℂ] C.ComplexMethodSpace θ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simpa using norm_ofInter_le θ x

/-- The contractive injection `[X₀, X₁]_0 →L[ℂ] X₀`, sending the class of `g` to `g₀ 0`. -/
def toFst : C.ComplexMethodSpace 0 →L[ℂ] X₀ :=
  lift ((ZeroAtInftyContinuousMap.evalCLM ℂ 0).comp
      ((ContinuousLinearMap.fst ℂ C₀(ℝ, X₀) C₀(ℝ, X₁)).comp C.stripTraces.subtypeL))
    fun _ hg => C.fstToSum_injective (by simpa using hg)

@[simp] theorem toFst_mk (g : C.stripTraces) : toFst (mk 0 g) = g.val.1 0 := by
  simp [toFst, ZeroAtInftyContinuousMap.evalCLM_apply]
@[simp] theorem fstToSum_toFst (u : C.ComplexMethodSpace 0) : C.fstToSum (toFst u) = toSum u := by
  obtain ⟨g, rfl⟩ := mk_surjective u; simp
theorem toFst_injective : Function.Injective (toFst (C := C)) := fun _ _ huv =>
  toSum_injective <| by rw [← fstToSum_toFst, ← fstToSum_toFst, huv]
theorem opNorm_toFst_le : ‖(toFst : C.ComplexMethodSpace 0 →L[ℂ] X₀)‖ ≤ 1 :=
  opNorm_le_of_norm_apply_mk_le zero_le_one fun g => by
    simpa using C.norm_stripTraces_fst_apply_le g 0
theorem norm_toFst_le (u : C.ComplexMethodSpace 0) : ‖toFst u‖ ≤ ‖u‖ :=
  (toFst.le_of_opNorm_le opNorm_toFst_le u).trans_eq (one_mul _)
@[simp] theorem toFst_ofInter (x : C.inter) : toFst (ofInter 0 x) = C.interFst x :=
  C.fstToSum_injective <| by rw [fstToSum_toFst, toSum_ofInter ⟨le_rfl, zero_le_one⟩]

/-- The contractive injection `[X₀, X₁]_1 →L[ℂ] X₁`, sending the class of `g` to `g₁ 0`. -/
def toSnd : C.ComplexMethodSpace 1 →L[ℂ] X₁ :=
  lift ((ZeroAtInftyContinuousMap.evalCLM ℂ 0).comp
      ((ContinuousLinearMap.snd ℂ C₀(ℝ, X₀) C₀(ℝ, X₁)).comp C.stripTraces.subtypeL))
    fun _ hg => C.sndToSum_injective (by simpa using hg)

@[simp] theorem toSnd_mk (g : C.stripTraces) : toSnd (mk 1 g) = g.val.2 0 := by
  simp [toSnd, ZeroAtInftyContinuousMap.evalCLM_apply]
@[simp] theorem sndToSum_toSnd (u : C.ComplexMethodSpace 1) : C.sndToSum (toSnd u) = toSum u := by
  obtain ⟨g, rfl⟩ := mk_surjective u; simp
theorem toSnd_injective : Function.Injective (toSnd (C := C)) := fun _ _ huv =>
  toSum_injective <| by rw [← sndToSum_toSnd, ← sndToSum_toSnd, huv]
theorem opNorm_toSnd_le : ‖(toSnd : C.ComplexMethodSpace 1 →L[ℂ] X₁)‖ ≤ 1 :=
  opNorm_le_of_norm_apply_mk_le zero_le_one fun g => by
    simpa using C.norm_stripTraces_snd_apply_le g 0
theorem norm_toSnd_le (u : C.ComplexMethodSpace 1) : ‖toSnd u‖ ≤ ‖u‖ :=
  (toSnd.le_of_opNorm_le opNorm_toSnd_le u).trans_eq (one_mul _)
@[simp] theorem toSnd_ofInter (x : C.inter) : toSnd (ofInter 1 x) = C.interSnd x :=
  C.sndToSum_injective <| by
    rw [sndToSum_toSnd, toSum_ofInter ⟨zero_le_one, le_rfl⟩, C.fstToSum_interFst]

/-- For the couple `(X, X)`, the norm of `[X, X]_θ` is the norm of `X`: the inclusion into the sum
space, which is `X`, is an isometry. -/
theorem norm_refl {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {θ : ℝ}
    (u : (refl ℂ X).ComplexMethodSpace θ) : ‖u‖ = ‖toSum u‖ := by
  by_cases hθ : θ ∈ Icc 0 1
  · refine le_antisymm ?_ (norm_toSum_le u)
    set x := (refl ℂ X).sumSpaceEmbed (toSum u)
    have hx : (x, x) ∈ (refl ℂ X).inter := by simp
    have hu : ofInter θ ⟨(x, x), hx⟩ = u := by
      ext
      simp [x, toSum_ofInter hθ]
    calc ‖u‖ = ‖ofInter θ ⟨(x, x), hx⟩‖ := by rw [hu]
      _ ≤ ‖(⟨(x, x), hx⟩ : (refl ℂ X).inter)‖ := norm_ofInter_le θ _
      _ = ‖toSum u‖ := by simp [x, norm_refl_sumSpaceEmbed]
  · simp [eq_zero_of_notMem hθ u]

/-- For `0 ≤ θ ≤ 1`, the complex interpolation space of the couple `(X, X)` is `X` itself:
`[X, X]_θ ≃ₗᵢ[ℂ] X`, sending `u` to the element of `X` that it represents
(`ComplexMethodSpace.reflEquiv_apply`). -/
def reflEquiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) : (refl ℂ X).ComplexMethodSpace θ ≃ₗᵢ[ℂ] X :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := ((refl ℂ X).sumSpaceEmbed.comp toSum :
        (refl ℂ X).ComplexMethodSpace θ →L[ℂ] X).toLinearMap
      norm_map' := fun u => by simp [norm_refl_sumSpaceEmbed, ← norm_refl] }
    fun x => ⟨ofInter θ ⟨(x, x), by simp⟩, by simp [toSum_ofInter hθ]⟩

@[simp]
theorem reflEquiv_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) (u : (refl ℂ X).ComplexMethodSpace θ) :
    reflEquiv hθ u = (refl ℂ X).sumSpaceEmbed (toSum u) :=
  (rfl)

/-- The inverse of `ComplexMethodSpace.reflEquiv` sends `x` to the class of `x` in the sum space. -/
@[simp]
theorem toSum_reflEquiv_symm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {θ : ℝ}
    (hθ : θ ∈ Icc 0 1) (x : X) :
    toSum ((reflEquiv hθ).symm x) = (refl ℂ X).fstToSum x :=
  (refl ℂ X).sumSpace_ext (by
    rw [← reflEquiv_apply hθ, LinearIsometryEquiv.apply_symm_apply]
    simp)

end ComplexMethodSpace

end Inter

end CompatibleCouple

end TauCeti
