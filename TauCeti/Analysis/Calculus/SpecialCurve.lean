/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.LocallyConvex.BalancedCoreHull

/-!
# The special curve lemma

Let `X` be a real topological vector space that is first countable, for instance a Fréchet space,
and let `xₙ → x₀` in `X`. A subsequence of `(xₙ)` lies on a smooth curve through `x₀`: there are
times `τⱼ → 0` and a curve `c : ℝ → X`, differentiable to all orders, with `c 0 = x₀` and
`c (τⱼ) = x_{φ j}` (`TauCeti.exists_curve_of_tendsto`). Differentiability to all orders is stated by
curves `c 0 = c, c 1, c 2, …` such that the difference quotients of `c i` at every time `s` converge
to `c (i + 1) s`; no norm, completeness or local convexity is needed. The curve is

`c s = x₀ + ∑ⱼ ψⱼ(s) • (x_{φ j} - x₀)`

for smooth bump functions `ψⱼ` with values in `[0, 1]` and disjoint supports shrinking to `0`. At
every time at most one of them is nonzero, so `c s` is on the segment from `x₀` to a single term of
the sequence. The statement records this, as it keeps the curve inside every set that is star-shaped
about `x₀` and contains the sequence, such as a cone of positive definite forms.

The lemma reduces continuity to smooth curves. Let `z : Y → X` be a map from any topological space
that is continuous at `y₀`. A function `f` on `Y` is continuous at `y₀` as soon as `f (yⱼ) → f y₀`
for the sequences `(yⱼ)` whose images `z (yⱼ)` lie on such a curve through `z y₀`
(`TauCeti.continuousAt_of_forall_curve`). In this way a theorem on families depending smoothly on a
real parameter gives the theorem on families that are only continuous in a parameter from any
topological space. Several data are treated together by taking for `X` a product.

For the spaces of `C^k` sections of a vector bundle, `k` finite, the same construction with a
jointly `C¹` conclusion is `ContMDiffSection.exists_contMDiff_family_of_tendsto_frameTopology`.

## Main results

* `TauCeti.exists_curve_of_tendsto`: the special curve lemma.
* `TauCeti.continuousAt_of_forall_curve`: continuity is tested along smooth curves.

## References

* A. Kriegl and P. W. Michor, *The Convenient Setting of Global Analysis*, Mathematical Surveys
  and Monographs 53, AMS, 1997, §2.8 (the special curve lemma).
-/

public section

open Filter Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace TauCeti

/-! ### The bump functions -/

/-- A smooth function on the line, equal to `1` at `0`, supported in `[-3/8, 3/8]`. -/
private def curveBump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩

/-- The `i`-th derivative of the bump function `s ↦ χ (4ʲ s - 1)`, centred at `4⁻ʲ`. -/
private def bumpDeriv (i j : ℕ) (s : ℝ) : ℝ :=
  (4 ^ j) ^ i * iteratedDeriv i curveBump (4 ^ j * s - 1)

private theorem hasDerivAt_bumpDeriv (i j : ℕ) (s : ℝ) :
    HasDerivAt (bumpDeriv i j) (bumpDeriv (i + 1) j s) s := by
  have h : HasDerivAt (iteratedDeriv i curveBump) (iteratedDeriv (i + 1) curveBump (4 ^ j * s - 1))
      (4 ^ j * s - 1) := by
    rw [iteratedDeriv_succ]
    exact ((curveBump.contDiff (n := ⊤)).differentiable_iteratedDeriv i
      (by exact_mod_cast WithTop.coe_lt_top i) _).hasDerivAt
  have h' : HasDerivAt (fun s : ℝ ↦ 4 ^ j * s - 1) (4 ^ j) s := by
    simpa using ((hasDerivAt_id s).const_mul ((4 : ℝ) ^ j)).sub_const 1
  refine ((h.comp s h').const_mul (((4 : ℝ) ^ j) ^ i)).congr_deriv ?_
  rw [bumpDeriv, pow_succ]
  ring

private theorem bumpDeriv_eq_zero (i : ℕ) {j : ℕ} {s : ℝ} (h : 1 / 2 ≤ |4 ^ j * s - 1|) :
    bumpDeriv i j s = 0 := by
  have hz : (curveBump : ℝ → ℝ) =ᶠ[𝓝 (4 ^ j * s - 1)] fun _ ↦ 0 := by
    refine (isOpen_lt (continuous_const (y := (3 / 8 : ℝ))) continuous_abs).eventually_mem
      (lt_of_lt_of_le (by norm_num) h) |>.mono fun x hx ↦ curveBump.zero_of_le_dist ?_
    rw [Real.dist_0_eq_abs]
    exact le_of_lt hx
  rw [bumpDeriv, hz.iteratedDeriv_eq, iteratedDeriv_const]
  simp

private theorem exists_abs_bumpDeriv_le (i : ℕ) :
    ∃ C, ∀ j s, |bumpDeriv i j s| ≤ (4 ^ j) ^ i * C := by
  obtain ⟨C, hC⟩ := ((curveBump.contDiff (n := ⊤)).continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (curveBump.hasCompactSupport.iteratedFDeriv i)
  refine ⟨C, fun j s ↦ ?_⟩
  rw [bumpDeriv, abs_mul, abs_of_nonneg (by positivity)]
  gcongr
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact hC _

/-- On the support of the `j`-th bump function, `s` is comparable to `4⁻ʲ`. -/
private theorem lt_and_lt_of_abs_lt {j : ℕ} {s : ℝ} (h : |4 ^ j * s - 1| < 1 / 2) :
    1 / 2 < 4 ^ j * s ∧ 4 ^ j * s < 3 / 2 := by
  rw [abs_lt] at h
  constructor <;> linarith

/-- The supports of the bump functions are disjoint. -/
private theorem eq_of_abs_lt {j k : ℕ} {s : ℝ} (hj : |4 ^ j * s - 1| < 1 / 2)
    (hk : |4 ^ k * s - 1| < 1 / 2) : j = k := by
  wlog h : j < k generalizing j k
  · rcases not_lt.1 h |>.lt_or_eq with h' | h'
    · exact (this hk hj h').symm
    · exact h'.symm
  obtain ⟨hj, -⟩ := lt_and_lt_of_abs_lt hj
  obtain ⟨-, hk⟩ := lt_and_lt_of_abs_lt hk
  have hs : 0 < s := by
    by_contra! hs
    have : (4 : ℝ) ^ j * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hs
    linarith
  have : (4 : ℝ) ^ (j + 1) * s ≤ 4 ^ k * s := by gcongr <;> [norm_num; exact h]
  rw [pow_succ] at this
  linarith

/-- An index `j` with `s` in the support of the `j`-th bump function, if there is one. -/
private def bumpIndex (s : ℝ) : ℕ :=
  open scoped Classical in if h : ∃ j : ℕ, |4 ^ j * s - 1| < 1 / 2 then h.choose else 0

private theorem bumpIndex_eq {j : ℕ} {s : ℝ} (h : |4 ^ j * s - 1| < 1 / 2) : bumpIndex s = j := by
  have h' : ∃ j : ℕ, |4 ^ j * s - 1| < 1 / 2 := ⟨j, h⟩
  rw [bumpIndex, dite_eq_left h']
  exact eq_of_abs_lt h'.choose_spec h

/-! ### The curve -/

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [ContinuousSMul ℝ X]

/-- The `i`-th derivative of the curve `s ↦ ∑ⱼ ψⱼ(s) • zⱼ`. At most one term is nonzero. -/
private def curveDeriv (z : ℕ → X) (i : ℕ) (s : ℝ) : X :=
  bumpDeriv i (bumpIndex s) s • z (bumpIndex s)

omit [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X] in
/-- If only the first `N` bump functions can be nonzero at `s`, the curve is a finite sum. -/
private theorem curveDeriv_eq_sum (z : ℕ → X) (i : ℕ) {N : ℕ} {s : ℝ}
    (hs : ∀ j, N ≤ j → 1 / 2 ≤ |4 ^ j * s - 1|) :
    curveDeriv z i s = ∑ j ∈ Finset.range N, bumpDeriv i j s • z j := by
  by_cases h : |4 ^ bumpIndex s * s - 1| < 1 / 2
  · rw [Finset.sum_eq_single_of_mem (bumpIndex s) ?_ fun j _ hj ↦ ?_, curveDeriv]
    · exact Finset.mem_range.2 (not_le.1 fun hN ↦ (hs _ hN).not_gt h)
    · rw [bumpDeriv_eq_zero i (not_lt.1 fun h' ↦ hj (bumpIndex_eq h').symm), zero_smul]
  · rw [curveDeriv, bumpDeriv_eq_zero i (not_lt.1 h), zero_smul]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [bumpDeriv_eq_zero i (not_lt.1 fun h' ↦ h (by rwa [bumpIndex_eq h'])), zero_smul]

/-- Near a time `t ≠ 0` only finitely many bump functions are nonzero. -/
private theorem exists_eventually_forall_le_abs {t : ℝ} (ht : t ≠ 0) :
    ∃ N : ℕ, ∀ᶠ s in 𝓝 t, ∀ j, N ≤ j → 1 / 2 ≤ |4 ^ j * s - 1| := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (3 / |t|) (by norm_num : (1 : ℝ) < 4)
  have ht' : 0 < |t| := abs_pos.2 ht
  refine ⟨N, ((isOpen_lt continuous_const continuous_abs).eventually_mem
    (half_lt_self ht')).mono fun s hs j hj ↦ ?_⟩
  have h₁ : (3 : ℝ) < 4 ^ j * |t| := (div_lt_iff₀ ht').1 <|
    hN.trans_le (pow_le_pow_right₀ (by norm_num) hj)
  have h₂ : (4 : ℝ) ^ j * (|t| / 2) ≤ 4 ^ j * |s| := by gcongr; exact le_of_lt hs
  have h₃ := abs_sub_abs_le_abs_sub ((4 : ℝ) ^ j * s) 1
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 ^ j), abs_one] at h₃
  linarith

/-- Away from the time `0`, the difference quotients of the curves converge. -/
private theorem tendsto_slope_curveDeriv_of_ne_zero (z : ℕ → X) (i : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (slope (curveDeriv z i) t) (𝓝[≠] t) (𝓝 (curveDeriv z (i + 1) t)) := by
  obtain ⟨N, hN⟩ := exists_eventually_forall_le_abs ht
  rw [curveDeriv_eq_sum z (i + 1) hN.self_of_nhds]
  refine (tendsto_finsetSum (Finset.range N) fun j _ ↦
    (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_bumpDeriv i j t)).smul_const (z j)).congr' ?_
  filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with s hs
  rw [slope_def_module, curveDeriv_eq_sum z i hs, curveDeriv_eq_sum z i hN.self_of_nhds,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, smul_smul, slope_def_module, smul_eq_mul]

omit [IsTopologicalAddGroup X] in
/-- If `4^{kj} • zⱼ → 0` for every `k`, then the difference quotients of the curves at the time `0`
converge to `0`. -/
private theorem tendsto_slope_curveDeriv_zero {z : ℕ → X}
    (hz : ∀ k : ℕ, Tendsto (fun j ↦ ((4 : ℝ) ^ (k * j)) • z j) atTop (𝓝 0)) (i : ℕ) :
    Tendsto (slope (curveDeriv z i) 0) (𝓝[≠] 0) (𝓝 (curveDeriv z (i + 1) 0)) := by
  have h0 (i : ℕ) : curveDeriv z i 0 = 0 := by
    rw [curveDeriv, bumpDeriv_eq_zero i (by norm_num), zero_smul]
  obtain ⟨C, hC⟩ := exists_abs_bumpDeriv_le i
  rw [h0, (nhds_basis_balanced ℝ X).tendsto_right_iff]
  rintro U ⟨hU, hbal⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (((hz (i + 1)).const_smul (2 * C)).eventually_mem (by simpa using hU))
  have hsmall : ∀ᶠ s in 𝓝 (0 : ℝ), |s| < 2⁻¹ * (4 ^ N)⁻¹ :=
    (isOpen_lt continuous_abs continuous_const).eventually_mem (by simp)
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0
  have hs0' : 0 < |s| := abs_pos.2 hs0
  rw [slope_def_module, h0, sub_zero, sub_zero, curveDeriv, id]
  set j := bumpIndex s
  by_cases h : |4 ^ j * s - 1| < 1 / 2
  · obtain ⟨h₁, -⟩ := lt_and_lt_of_abs_lt h
    have h₁' : 1 / 2 < (4 : ℝ) ^ j * |s| := h₁.trans_le (by gcongr; exact le_abs_self s)
    have hj : N ≤ j := by
      by_contra! hj
      have : (4 : ℝ) ^ j * |s| ≤ 4 ^ N * (2⁻¹ * (4 ^ N)⁻¹) := by gcongr; norm_num
      have h4 : (4 : ℝ) ^ N * (2⁻¹ * (4 ^ N)⁻¹) = 1 / 2 := by field_simp
      linarith
    have hinv : |s|⁻¹ ≤ 2 * 4 ^ j := by
      rw [inv_le_iff_one_le_mul₀ hs0']
      linarith
    have key : |s⁻¹ * bumpDeriv i j s| ≤ |2 * C * 4 ^ ((i + 1) * j)| := by
      refine le_trans ?_ (le_abs_self _)
      rw [abs_mul, abs_inv]
      calc |s|⁻¹ * |bumpDeriv i j s| ≤ 2 * 4 ^ j * ((4 ^ j) ^ i * C) := by
            gcongr
            exact hC j s
        _ = 2 * C * 4 ^ ((i + 1) * j) := by
            rw [mul_comm (i + 1) j, pow_mul, pow_succ]
            ring
    rw [smul_smul]
    exact hbal.smul_mem_mono (by simpa only [smul_smul] using hN j hj) (by simpa using key)
  · rw [bumpDeriv_eq_zero i (not_lt.1 h), zero_smul, smul_zero]
    exact mem_of_mem_nhds hU

omit [IsTopologicalAddGroup X] in
/-- A null sequence in a first-countable topological vector space has a subsequence converging to
`0` faster than all powers of `4⁻ʲ`. -/
private theorem exists_strictMono_forall_tendsto_smul [FirstCountableTopology X] {z : ℕ → X}
    (hz : Tendsto z atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k : ℕ, Tendsto (fun j ↦ ((4 : ℝ) ^ (k * j)) • z (φ j)) atTop (𝓝 0) := by
  obtain ⟨U, hU, hbasis⟩ := (nhds_basis_balanced ℝ X).exists_antitone_subbasis
  obtain ⟨φ, hφ, hφU⟩ := extraction_forall_of_eventually (P := fun j m ↦
      ((4 : ℝ) ^ (j * j)) • z m ∈ U j) fun j ↦
    (hz.const_smul ((4 : ℝ) ^ (j * j))).eventually_mem (by simpa using (hU j).1)
  refine ⟨φ, hφ, fun k ↦ hbasis.tendsto_right_iff.2 fun m _ ↦ ?_⟩
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with j hk hm
  refine hbasis.antitone hm ((hU j).2.smul_mem_mono (hφU j) ?_)
  simp only [norm_pow]
  gcongr
  norm_num

/-- **The special curve lemma.** In a first-countable real topological vector space, let
`xₙ → x₀`. There are a subsequence `x_{φ j}`, times `τⱼ → 0` and a curve `c 0 : ℝ → X`,
differentiable to all orders, with `c 0 0 = x₀` and `c 0 (τⱼ) = x_{φ j}`. Differentiability is
stated by curves `c i`, the difference quotients of `c i` at every time `s` converging to
`c (i + 1) s`.
Moreover, every value `c 0 s` lies on the segment from `x₀` to a term `x_{k s}` of the sequence, at
the parameter `θ s ∈ [0, 1]`; the values at `0` and `τⱼ` are the cases `θ 0 = 0` and `θ (τⱼ) = 1`,
`k (τⱼ) = φ j`. -/
theorem exists_curve_of_tendsto [FirstCountableTopology X] {x : ℕ → X} {x₀ : X}
    (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (k : ℝ → ℕ) (θ : ℝ → I) (c : ℕ → ℝ → X),
      StrictMono φ ∧ Tendsto τ atTop (𝓝 0) ∧ θ 0 = 0 ∧ (∀ j, k (τ j) = φ j ∧ θ (τ j) = 1) ∧
      (∀ s, c 0 s = AffineMap.lineMap x₀ (x (k s)) (θ s : ℝ)) ∧
      ∀ i s, Tendsto (slope (c i) s) (𝓝[≠] s) (𝓝 (c (i + 1) s)) := by
  obtain ⟨φ, hφ, hfast⟩ := exists_strictMono_forall_tendsto_smul
    (z := fun j ↦ x j - x₀) (by simpa using hx.sub_const x₀)
  set z : ℕ → X := fun j ↦ x (φ j) - x₀
  have hτ (j : ℕ) : (4 : ℝ) ^ j * (4 ^ j)⁻¹ - 1 = 0 := by field_simp; simp
  have hτk (j : ℕ) : bumpIndex ((4 : ℝ) ^ j)⁻¹ = j := bumpIndex_eq (by rw [hτ]; norm_num)
  have hθ (s : ℝ) : bumpDeriv 0 (bumpIndex s) s ∈ I := by
    simpa [bumpDeriv] using ⟨curveBump.nonneg, curveBump.le_one⟩
  refine ⟨φ, fun j ↦ (4 ^ j)⁻¹, φ ∘ bumpIndex, fun s ↦ ⟨_, hθ s⟩,
    fun i s ↦ (if i = 0 then x₀ else 0) + curveDeriv z i s, hφ,
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).inv_tendsto_atTop,
    Subtype.ext (bumpDeriv_eq_zero 0 (by norm_num)), fun j ↦ ⟨by simp [hτk], Subtype.ext ?_⟩,
    fun s ↦ ?_, fun i s ↦ ?_⟩
  · simpa [hτk, bumpDeriv, hτ] using curveBump.one_of_mem_closedBall (by simp [curveBump])
  · simp [curveDeriv, z, AffineMap.lineMap_apply_module', add_comm]
  · have h : Tendsto (slope (curveDeriv z i) s) (𝓝[≠] s) (𝓝 (curveDeriv z (i + 1) s)) := by
      rcases eq_or_ne s 0 with rfl | hs
      · exact tendsto_slope_curveDeriv_zero hfast i
      · exact tendsto_slope_curveDeriv_of_ne_zero z i hs
    have hadd : slope (fun s ↦ (if i = 0 then x₀ else 0) + curveDeriv z i s) s =
        slope (curveDeriv z i) s := by
      ext t
      simp only [slope_def_module, add_sub_add_left_eq_sub]
    simpa [hadd] using h

/-- **Continuity is tested along smooth curves.** Let `X` be a first-countable real topological
vector space, `z : Y → X` a map from a topological space that is continuous at `y₀`, and `f` a map
from `Y` to a topological space. Suppose that `f (k (τⱼ)) → f y₀` whenever `τⱼ → 0` are times and
`k s` points of `Y` such that `c 0 s = (1 - θ s) z y₀ + θ s z (k s)`, with `θ s ∈ [0, 1]`, `θ 0 = 0`
and `θ (τⱼ) = 1`, is a curve in `X` that is differentiable to all orders, `c i` being its `i`-th
derivative. Then `f` is continuous at `y₀`. The curve passes through `z y₀` at the time `0` and
through `z (k (τⱼ))` at the time `τⱼ`. -/
theorem continuousAt_of_forall_curve [FirstCountableTopology X] {Y W : Type*} [TopologicalSpace Y]
    [TopologicalSpace W] {z : Y → X} {y₀ : Y} (hz : ContinuousAt z y₀) {f : Y → W}
    (hf : ∀ (τ : ℕ → ℝ) (k : ℝ → Y) (θ : ℝ → I) (c : ℕ → ℝ → X), Tendsto τ atTop (𝓝 0) →
      θ 0 = 0 → (∀ j, θ (τ j) = 1) →
      (∀ s, c 0 s = AffineMap.lineMap (z y₀) (z (k s)) (θ s : ℝ)) →
      (∀ i s, Tendsto (slope (c i) s) (𝓝[≠] s) (𝓝 (c (i + 1) s))) →
      Tendsto (fun j ↦ f (k (τ j))) atTop (𝓝 (f y₀))) :
    ContinuousAt f y₀ := by
  -- Only the topology that `z` induces from `X` near `y₀` matters, and it is first countable.
  refine Tendsto.mono_left (tendsto_of_subseq_tendsto fun y hy ↦ ?_) (tendsto_iff_comap.1 hz)
  obtain ⟨φ, τ, k, θ, c, -, hτ, hθ, hkθ, hc, hcs⟩ :=
    exists_curve_of_tendsto (tendsto_comap_iff.1 hy)
  refine ⟨φ, (hf τ (y ∘ k) θ c hτ hθ (fun j ↦ (hkθ j).2) hc hcs).congr fun j ↦ ?_⟩
  rw [Function.comp_apply, (hkθ j).1]

end TauCeti
