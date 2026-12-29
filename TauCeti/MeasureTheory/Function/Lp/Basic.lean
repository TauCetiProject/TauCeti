/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Function.Lp.LinearIsometry
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.Topology.Algebra.InfiniteSum.Finsupp

/-!
# Sums, linear combinations, semilinear compositions, and `RCLike` coordinates in `Lᵖ`

Mathlib provides `MeasureTheory.MemLp.toLp_zero`, `MeasureTheory.MemLp.toLp_add`, and
`MeasureTheory.Lp.coeFn_finsetSum`, as well as `MeasureTheory.memLp_finsetSum` and
`MeasureTheory.memLp_finsetSum'`. This file records the companion identities identifying the `Lp`
class of a finite sum of `Lᵖ` functions with the sum of their `Lp` classes, for any `MemLp`
witness on the sum, and registers `Unique (Lp E p (0 : Measure α))` on the zero measure. More
generally, for `p < ∞`, `Lp E p μ` is zero exactly when `E` is zero or every measurable set of
finite measure is null; the nontriviality criterion adapts Mathlib's
`MeasureTheory.nontrivial_Lp_real_of_nontrivial_Lp`.

Mathlib describes the representatives of sums, negatives and scalar multiples in `Lᵖ` almost
everywhere (`MeasureTheory.Lp.coeFn_add` and its siblings); this file records the forms that
transport almost-everywhere descriptions `⇑u =ᵐ[μ] g` of the summands, which compute the
representatives of linear combinations. With them, approximation of a function in `Lᵖ` seminorm by
finite linear combinations of a family of `Lᵖ` functions is membership of its class in the
closure of their span.

Mathlib composes `f : Lp E p μ` with `L : E →SL[σ] F` both as an element `L.compLp f` and through
the bundled continuous semilinear map `L.compLpL p μ`; this file records that the two agree, their
composition and identity laws, their independence of the scalars
(`ContinuousLinearMap.restrictScalars_compLp`), and that for `1 ≤ p` the postcomposition
`LinearIsometry.compLpₗᵢ` by a semilinear isometry underlies `ContinuousLinearMap.compLpL`.
Specializing `compLpₗᵢ` and `compLpL` to `RCLike.ofRealLI`, `RCLike.reCLM`, and `RCLike.imCLM`
defines the scalar inclusion `MeasureTheory.Lp.ofRealLI` and the real and imaginary coordinate
operators `MeasureTheory.Lp.reCLM` and `MeasureTheory.Lp.imCLM` between `Lp ℝ p μ` and `Lp 𝕜 p μ`.

## Main declarations

* `MeasureTheory.MemLp.toLp_count_apply`: over counting measure, `MemLp.toLp` evaluates
  pointwise.
* `MeasureTheory.MemLp.toLp_finsetSum'`: `hsum.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.MemLp.toLp_finsetSum`:
  `hsum.toLp (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, (hf i).toLp (f i)`.
* `MeasureTheory.Lp.coeFn_add_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_sub_ae_eq_of_ae_eq`,
  `MeasureTheory.Lp.coeFn_neg_ae_eq_of_ae_eq`, `MeasureTheory.Lp.coeFn_smul_ae_eq_of_ae_eq`: if
  `⇑u =ᵐ[μ] g` and `⇑v =ᵐ[μ] h`, then `⇑(u + v) =ᵐ[μ] g + h`, and similarly for `-` and `•`.
* `MeasureTheory.Lp.coeFn_finsetSum_smul`: the finite linear combination `∑ i ∈ s, c i • f i` in
  `Lᵖ` is almost everywhere `fun x ↦ ∑ i ∈ s, c i • f i x`.
* `MeasureTheory.Lp.coeFn_finsetSum_smul_toLp`: the finite linear combination
  `∑ i ∈ s, c i • (hf i).toLp (f i)` is almost everywhere `fun x ↦ ∑ i ∈ s, c i • f i x`.
* `MeasureTheory.Lp.dist_toLp_finsetSum_smul_toLp`: the distance from `hf.toLp f` to a finite
  linear combination `∑ i ∈ s, c i • (hg i).toLp (g i)` is the `Lᵖ` seminorm of the pointwise
  difference.
* `MeasureTheory.Lp.forall_exists_eLpNorm_sub_lt_iff_mem_closure_span`: `f` is approximated in
  `Lᵖ` seminorm by finite linear combinations of the `g i` exactly when `hf.toLp f` lies in the
  closure of the span of the `(hg i).toLp (g i)`.
* `MeasureTheory.Lp.topologicalClosure_span_range_toLp_eq_top_iff`: the span of the
  `(hg i).toLp (g i)` is dense in `Lᵖ` exactly when every `Lᵖ` function is approximated in `Lᵖ`
  seminorm by finite linear combinations of the `g i`.
* `MeasureTheory.Lp.coeFn_finsetSum_toLp`: the finite sum `∑ i ∈ s, (hf i).toLp (f i)` is
  almost everywhere `fun x ↦ ∑ i ∈ s, f i x`.
* `MeasureTheory.Lp.eLpNorm_smul_add_smul_coeFn`: the `Lᵖ` seminorm of
  `fun x ↦ a • u x + b • v x` is the extended norm of `a • u + b • v`.
* `MeasureTheory.Lp.eNorm_sum_smul_eq_eLpNorm`, `MeasureTheory.Lp.norm_sum_smul_eq_toReal_eLpNorm`:
  the norm of `∑ i ∈ s, c i • g i` in `Lᵖ` is the `Lᵖ` seminorm of the pointwise linear
  combination.
* `MeasureTheory.Lp.exists_sigmaFinite_restrict_sum_smul_eq`: a finite family in `Lᵖ`, for
  `p ≠ ∞`, has one measurable carrier with σ-finite restricted measure, off which the whole
  family vanishes almost everywhere and on which every linear combination keeps its full norm.
* `MeasureTheory.Lp.aestronglyMeasurable_sqrt_sum_sq`: the square function
  `(∑ i, ‖φ i‖ ^ 2)^{1/2}` of a finite family in `Lᵖ` is almost everywhere strongly measurable.
* `MeasureTheory.Lp.coeFn_sub_ae_eq_zero_iff`: `⇑(u - v)` vanishes almost everywhere on `s`
  exactly when `⇑u` and `⇑v` agree almost everywhere on `s`.
* `MeasureTheory.Lp.coeFn_map_sub`: an additive map `T` between `Lp` spaces sends `u - v` to a
  class almost everywhere equal to `T u - T v`.
* `ContinuousLinearMap.compLp_comp_linear`, `ContinuousLinearMap.compLp_comp_toSpanSingleton`:
  simplification laws for linear composition and scalar-functional reconstruction at every
  exponent.
* `ContinuousLinearMap.compLpL_toSpanSingleton`: a scalar functional after rank-one
  reconstruction is scalar multiplication.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_smul_const`: the `Lᵖ` seminorm of `t ↦ f t • x` is
  `eLpNorm f p μ * ‖x‖ₑ`.
* `MeasureTheory.Lp.eLpNorm_toSpanSingleton_compLp`, `MeasureTheory.Lp.norm_toSpanSingleton_compLp`:
  the seminorms and the norm of the elementary tensor `φ ⊗ x`, the class of `s ↦ φ(s) x`.
* `MeasureTheory.Lp.coeFn_sum_toSpanSingleton_compLp`: a finite sum of elementary tensors is
  represented almost everywhere by the pointwise sum.
* `MeasureTheory.Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum`: an unconditional expansion
  in elementary tensors lies in the closed span of their finite sums.
* `ContinuousLinearMap.compLpL_apply`: the bundled composition applied to `f` is `L.compLp f`.
* `ContinuousLinearMap.zero_compLp`: composing an `Lp` class with the zero map gives zero.
* `ContinuousLinearMap.compLp_zero`, `ContinuousLinearMap.compLp_add`,
  `ContinuousLinearMap.compLp_smul`: composition with a continuous semilinear map is semilinear
  on `Lp` classes.
* `ContinuousLinearMap.compLp_compLp`, `ContinuousLinearMap.compLpL_comp_compLpL`,
  `ContinuousLinearMap.compLpL_compLpL`: composition laws for `compLp` and `compLpL`.
* `ContinuousLinearMap.compLpL_comp_compLpL_eq`: two composites of `compLpL` operators agree when
  the composites of the underlying maps do.
* `ContinuousLinearMap.id_compLp`, `ContinuousLinearMap.id_compLpL`: identity laws for `compLp` and
  `compLpL`.
* `TauCeti.coeFn_sum_compLp`: a finite sum `∑ᵢ Mᵢ ∘ W` of postcompositions with continuous
  semilinear maps is represented by the pointwise sum `x ↦ ∑ᵢ Mᵢ (W x)`.
* `TauCeti.enorm_compLp_apply_le`: the column `x ↦ D x e` of an `Lᵖ` field `D` of continuous
  linear maps, along a vector `e` of norm at most one, has `Lᵖ` norm at most that of `D`.
* `LinearIsometry.toContinuousLinearMap_compLpₗᵢ`: postcomposition of `Lp` classes by a
  semilinear isometry (`LinearIsometry.compLpₗᵢ`) underlies `ContinuousLinearMap.compLpL`.
* `LinearIsometry.toContinuousLinearMap_compLp`: postcomposition with a semilinear isometry `L`,
  regarded as a continuous semilinear map, is `L.compLpₗᵢ p μ`.
* `MeasureTheory.Lp.instUniqueZero`: `Unique (Lp E p (0 : Measure α))`.
* `TauCeti.subsingleton_Lp_restrict_of_measure_eq_zero`: `Lᵖ` on a null set, such as `∅`, is the
  zero space.
* `TauCeti.nontrivial_Lp_iff`, `TauCeti.subsingleton_Lp_iff`: for `p < ∞`, `Lp E p μ` is
  nonzero exactly when `E` is nonzero and some measurable set has finite positive measure.
* `TauCeti.nontrivial_Lp_prod`: for `p < ∞`, if `Lᵖ(μ; E)` and `Lᵖ(ν; E)` are nonzero, then so is
  `Lᵖ(μ ⊗ ν; E)`.
* `MeasureTheory.MemLp.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`: for `p < ∞`,
  an `Lᵖ` function vanishes almost everywhere on a set whose measurable subsets all have measure
  `0` or `∞`.
* `MeasureTheory.Lp.ofRealLI`, `MeasureTheory.Lp.reCLM`, `MeasureTheory.Lp.imCLM`: scalar inclusion
  and real/imaginary parts on `Lp 𝕜 p μ` for an `RCLike` field `𝕜`.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MemLp

/-- Evaluating the `Lp` class of a function on counting measure at any point returns its
pointwise value. -/
@[simp]
theorem toLp_count_apply {α E : Type*} {_ : MeasurableSpace α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p (Measure.count : Measure α))
    (x : α) :
    hf.toLp f x = f x :=
  Measure.ae_count_iff.mp hf.coeFn_toLp x

variable {α E ι : Type*} {_ : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p : ℝ≥0∞} {s : Finset ι} {f : ι → α → E}

/-- The `Lp` class of a finite sum of `Lᵖ` functions is the sum of their `Lp` classes. -/
theorem toLp_finsetSum' (hsum : MemLp (∑ i ∈ s, f i) p μ) (hf : ∀ i, MemLp (f i) p μ) :
    hsum.toLp (∑ i ∈ s, f i) = ∑ i ∈ s, (hf i).toLp (f i) :=
  Lp.ext_iff.2 <| hsum.coeFn_toLp.trans <|
    (eventuallyEq_sum fun i _ ↦ (hf i).coeFn_toLp.symm).trans
      (Lp.coeFn_finsetSum s fun i ↦ (hf i).toLp (f i)).symm

/-- The `Lp` class of a pointwise finite sum `fun x ↦ ∑ i ∈ s, f i x` of `Lᵖ` functions is the
sum of their `Lp` classes. -/
theorem toLp_finsetSum (hsum : MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ) (hf : ∀ i, MemLp (f i) p μ) :
    hsum.toLp (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, (hf i).toLp (f i) := by
  convert (memLp_finsetSum' s fun i _ ↦ hf i).toLp_finsetSum' hf using 1
  exact toLp_congr _ _ (.of_forall fun x ↦ (Finset.sum_apply x s f).symm)

end MeasureTheory.MemLp

namespace MeasureTheory.Lp

variable {α E 𝕜 : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] {u v : Lp E p μ} {g h : α → E}

/-- If `u` and `v` are almost everywhere `g` and `h`, then `u + v` is almost everywhere `g + h`. -/
theorem coeFn_add_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) (hv : ⇑v =ᵐ[μ] h) : ⇑(u + v) =ᵐ[μ] g + h :=
  (coeFn_add u v).trans (hu.add hv)

/-- If `u` and `v` are almost everywhere `g` and `h`, then `u - v` is almost everywhere `g - h`. -/
theorem coeFn_sub_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) (hv : ⇑v =ᵐ[μ] h) : ⇑(u - v) =ᵐ[μ] g - h :=
  (coeFn_sub u v).trans (hu.sub hv)

/-- Two `Lᵖ` functions agree almost everywhere on `s` exactly when their difference vanishes
almost everywhere on `s`. -/
theorem coeFn_sub_ae_eq_zero_iff {s : Set α} (u v : Lp E p μ) :
    ⇑(u - v) =ᵐ[μ.restrict s] 0 ↔ ⇑u =ᵐ[μ.restrict s] ⇑v :=
  (Filter.EventuallyEq.congr_left (ae_restrict_of_ae (coeFn_sub u v))).trans
    Filter.eventuallyEq_iff_sub.symm

/-- An additive map `T` between `Lp` spaces, such as a bounded operator, sends `u - v` to a class
almost everywhere equal to `T u - T v`. -/
theorem coeFn_map_sub {β F G : Type*} {_ : MeasurableSpace β} {ν : Measure β} {q : ℝ≥0∞}
    [NormedAddCommGroup F] [FunLike G (Lp E p μ) (Lp F q ν)]
    [AddMonoidHomClass G (Lp E p μ) (Lp F q ν)] (T : G) (u v : Lp E p μ) :
    ⇑(T (u - v)) =ᵐ[ν] ⇑(T u) - ⇑(T v) :=
  map_sub T u v ▸ coeFn_sub (T u) (T v)

/-- If `u` is almost everywhere `g`, then `-u` is almost everywhere `-g`. -/
theorem coeFn_neg_ae_eq_of_ae_eq (hu : ⇑u =ᵐ[μ] g) : ⇑(-u) =ᵐ[μ] -g :=
  (coeFn_neg u).trans hu.neg

/-- If `u` is almost everywhere `g`, then `c • u` is almost everywhere `c • g`. -/
theorem coeFn_smul_ae_eq_of_ae_eq [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (c : 𝕜)
    (hu : ⇑u =ᵐ[μ] g) : ⇑(c • u) =ᵐ[μ] c • g :=
  (coeFn_smul c u).trans (hu.const_smul c)

/-- The `Lᵖ` seminorm of the pointwise combination `fun x ↦ a • u x + b • v x` is the extended
norm of `a • u + b • v` in `Lᵖ`. -/
theorem eLpNorm_smul_add_smul_coeFn [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] (a b : 𝕜)
    (u v : Lp E p μ) : eLpNorm (fun x ↦ a • u x + b • v x) p μ = ‖a • u + b • v‖ₑ := by
  rw [eNorm_def]
  exact eLpNorm_congr_ae (coeFn_add_ae_eq_of_ae_eq (coeFn_smul _ _) (coeFn_smul _ _)).symm

/-- A finite linear combination `∑ i ∈ s, c i • f i` in `Lᵖ` is almost everywhere the pointwise
linear combination `fun x ↦ ∑ i ∈ s, c i • f i x`. -/
theorem coeFn_finsetSum_smul [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*}
    (s : Finset ι) (c : ι → 𝕜) (f : ι → Lp E p μ) :
    ⇑(∑ i ∈ s, c i • f i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • f i x :=
  (coeFn_finsetSum s _).trans <| (eventuallyEq_sum fun i _ ↦ coeFn_smul (c i) (f i)).trans
    (.of_forall fun x ↦ by simp [Finset.sum_apply])

/-- A finite linear combination `∑ i ∈ s, c i • (hf i).toLp (f i)` of `Lp` classes is almost
everywhere the pointwise linear combination `fun x ↦ ∑ i ∈ s, c i • f i x`. -/
theorem coeFn_finsetSum_smul_toLp [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*}
    {s : Finset ι} {f : ι → α → E} (hf : ∀ i, MemLp (f i) p μ) (c : ι → 𝕜) :
    ⇑(∑ i ∈ s, c i • (hf i).toLp (f i)) =ᵐ[μ] fun x ↦ ∑ i ∈ s, c i • f i x :=
  (coeFn_finsetSum s _).trans <|
    (eventuallyEq_sum fun i _ ↦ coeFn_smul_ae_eq_of_ae_eq (c i) (hf i).coeFn_toLp).trans
      (.of_forall fun x ↦ by simp [Finset.sum_apply])

/-- The distance in `Lᵖ` from the class of `f` to a finite linear combination of the classes of
the `g i` is the `Lᵖ` seminorm of the pointwise difference `fun x ↦ f x - ∑ i ∈ s, c i • g i x`. -/
theorem dist_toLp_finsetSum_smul_toLp [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {ι : Type*} {f : α → E} (hf : MemLp f p μ) {g : ι → α → E}
    (hg : ∀ i, MemLp (g i) p μ) (s : Finset ι) (c : ι → 𝕜) :
    dist (hf.toLp f) (∑ i ∈ s, c i • (hg i).toLp (g i)) =
      (eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • g i x) p μ).toReal := by
  rw [dist_def]
  exact congrArg ENNReal.toReal
    (eLpNorm_congr_ae (hf.coeFn_toLp.sub (coeFn_finsetSum_smul_toLp hg c)))

/-- An `Lᵖ` function `f` is approximated in `Lᵖ` seminorm by finite linear combinations of the
`g i` exactly when its class lies in the closure of the linear span of the classes of the `g i`. -/
theorem forall_exists_eLpNorm_sub_lt_iff_mem_closure_span [Fact (1 ≤ p)] [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*} {f : α → E} (hf : MemLp f p μ)
    {g : ι → α → E} (hg : ∀ i, MemLp (g i) p μ) :
    (∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → 𝕜,
        eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • g i x) p μ < ENNReal.ofReal ε) ↔
      hf.toLp f ∈ closure
        (Submodule.span 𝕜 (Set.range fun i ↦ (hg i).toLp (g i)) : Set (Lp E p μ)) := by
  rw [Metric.mem_closure_iff]
  refine forall₂_congr fun ε _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, c, h⟩
    refine ⟨∑ i ∈ s, c i • (hg i).toLp (g i), Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i)), ?_⟩
    rw [dist_toLp_finsetSum_smul_toLp hf hg]
    exact ENNReal.toReal_lt_of_lt_ofReal h
  · rintro ⟨b, hb, h⟩
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hb
    refine ⟨c.support, c, ?_⟩
    rw [Finsupp.sum, dist_toLp_finsetSum_smul_toLp hf hg] at h
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (hf.sub (memLp_finsetSum _ fun i _ ↦ (hg i).const_smul (c i))).eLpNorm_ne_top).2 h

/-- The span of the classes of the `g i` is dense in `Lᵖ` if and only if every `Lᵖ` function is
within every `ε > 0` of a finite linear combination of the `g i` in the `Lᵖ` seminorm. -/
theorem topologicalClosure_span_range_toLp_eq_top_iff [Fact (1 ≤ p)] [NormedRing 𝕜]
    [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {ι : Type*} {g : ι → α → E} (hg : ∀ i, MemLp (g i) p μ) :
    (Submodule.span 𝕜 (Set.range fun i ↦ (hg i).toLp (g i))).topologicalClosure = ⊤ ↔
      ∀ f : α → E, MemLp f p μ → ∀ ε > (0 : ℝ), ∃ s : Finset ι, ∃ c : ι → 𝕜,
        eLpNorm (fun x ↦ f x - ∑ i ∈ s, c i • g i x) p μ < ENNReal.ofReal ε := by
  rw [Submodule.eq_top_iff']
  simp_rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine ⟨fun h f hf ↦ (forall_exists_eLpNorm_sub_lt_iff_mem_closure_span hf hg).2 (h _),
    fun h u ↦ ?_⟩
  rw [← toLp_coeFn u (Lp.memLp u), ← forall_exists_eLpNorm_sub_lt_iff_mem_closure_span]
  exact h u (Lp.memLp u)

/-- A finite sum `∑ i ∈ s, (hf i).toLp (f i)` of `Lp` classes is almost everywhere the pointwise
sum `fun x ↦ ∑ i ∈ s, f i x`. -/
theorem coeFn_finsetSum_toLp {ι : Type*} {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i, MemLp (f i) p μ) :
    ⇑(∑ i ∈ s, (hf i).toLp (f i)) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  rw [← MemLp.toLp_finsetSum (memLp_finsetSum s fun i _ ↦ hf i) hf]
  exact MemLp.coeFn_toLp _

/-- The extended norm of a finite linear combination of elements of `Lᵖ` is the `Lᵖ` seminorm of
the pointwise linear combination of their representatives. -/
theorem eNorm_sum_smul_eq_eLpNorm [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {ι : Type*} (g : ι → Lp E p μ) (s : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ s, c i • g i‖ₑ = eLpNorm (fun x ↦ ∑ i ∈ s, c i • g i x) p μ := by
  rw [eNorm_def, eLpNorm_congr_ae ((coeFn_finsetSum _ _).trans
    (eventuallyEq_sum fun i _ ↦ coeFn_smul _ _))]
  simp only [Finset.sum_fn, Pi.smul_apply]

/-- The norm of a finite linear combination of elements of `Lᵖ` is the `Lᵖ` seminorm of the
pointwise linear combination of their representatives. -/
theorem norm_sum_smul_eq_toReal_eLpNorm [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    {ι : Type*} (g : ι → Lp E p μ) (s : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ s, c i • g i‖ = (eLpNorm (fun x ↦ ∑ i ∈ s, c i • g i x) p μ).toReal := by
  rw [norm_def, ← eNorm_def, eNorm_sum_smul_eq_eLpNorm]

/-- A finite family in a finite-exponent Bochner space is carried by one measurable
set with σ-finite restricted measure. Almost everywhere off that set the whole family
vanishes, and every linear combination has its full norm on it. -/
theorem exists_sigmaFinite_restrict_sum_smul_eq [NormedRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] {ι : Type*} [Fintype ι]
    (f : ι → Lp E p μ) (hp : p ≠ ∞) :
    ∃ A, MeasurableSet A ∧ SigmaFinite (μ.restrict A) ∧
      (∀ᵐ t ∂μ, t ∉ A → ∀ i, f i t = 0) ∧
      ∀ c : ι → 𝕜, eLpNorm (fun t ↦ ∑ i, c i • f i t) p (μ.restrict A) =
        ‖∑ i, c i • f i‖ₑ := by
  have hf : MemLp (fun t i ↦ f i t) p μ := memLp_pi_iff.mpr fun i ↦ Lp.memLp (f i)
  obtain ⟨A, hA, hz, hσ⟩ := (hf.aefinStronglyMeasurable hp).exists_set_sigmaFinite
  have hzero : ∀ᵐ t ∂μ, t ∉ A → ∀ i, f i t = 0 :=
    ((ae_restrict_iff' hA.compl).mp hz).mono fun t ht htA i ↦ congrFun (ht htA) i
  refine ⟨A, hA, hσ, hzero, fun c ↦ ?_⟩
  rw [eNorm_sum_smul_eq_eLpNorm]
  apply eLpNorm_restrict_eq_of_ae_compl_eq_zero
  filter_upwards [hzero] with t ht htA
  simp [ht htA]

/-- The square function `s ↦ (∑ i, ‖φ i s‖ ^ 2)^{1/2}` of a finite family in `Lᵖ` is almost
everywhere strongly measurable. -/
theorem aestronglyMeasurable_sqrt_sum_sq {ι : Type*} [Fintype ι] (φ : ι → Lp E p μ) :
    AEStronglyMeasurable (fun s ↦ √(∑ i, ‖φ i s‖ ^ 2)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum _ fun _ _ ↦ (Lp.aestronglyMeasurable _).norm.pow 2)

end MeasureTheory.Lp

namespace ContinuousLinearMap

open MeasureTheory

section Apply

variable {α E F 𝕜 𝕜' : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F]

/-- The bundled composition `L.compLpL p μ` applied to `f` is the composition `L.compLp f`. -/
@[simp]
theorem compLpL_apply [Fact (1 ≤ p)] (L : E →SL[σ] F) (f : Lp E p μ) :
    L.compLpL p μ f = L.compLp f :=
  rfl

/-- Composing an `Lp` class with the zero map gives the zero class. -/
@[simp]
theorem zero_compLp (f : Lp E p μ) : (0 : E →SL[σ] F).compLp f = 0 := by
  ext1
  filter_upwards [(0 : E →SL[σ] F).coeFn_compLp f, Lp.coeFn_zero F p μ] with x hx h0
  rw [hx, h0, zero_apply, Pi.zero_apply]

/-- Composing the zero `Lp` class with a continuous semilinear map gives zero. -/
@[simp]
theorem compLp_zero (L : E →SL[σ] F) : L.compLp (0 : Lp E p μ) = 0 :=
  map_zero (L.compLpₗ p μ)

/-- Composition with a continuous semilinear map is additive on `Lp` classes. -/
@[simp]
theorem compLp_add (L : E →SL[σ] F) (f g : Lp E p μ) :
    L.compLp (f + g) = L.compLp f + L.compLp g :=
  map_add (L.compLpₗ p μ) f g

/-- Composition with a continuous semilinear map commutes with subtraction of `Lp` classes. -/
@[simp]
theorem compLp_sub (L : E →SL[σ] F) (f g : Lp E p μ) :
    L.compLp (f - g) = L.compLp f - L.compLp g :=
  map_sub (L.compLpₗ p μ) f g

/-- Composition with a `σ`-semilinear map sends `c • f` to `σ c • L.compLp f`. -/
@[simp]
theorem compLp_smul (L : E →SL[σ] F) (c : 𝕜) (f : Lp E p μ) :
    L.compLp (c • f) = σ c • L.compLp f :=
  map_smulₛₗ (L.compLpₗ p μ) c f

/-- Composition with an injective continuous semilinear map is injective on `Lp` classes. -/
theorem compLp_injective (L : E →SL[σ] F) (hL : Function.Injective L) :
    Function.Injective (L.compLp : Lp E p μ → Lp F p μ) := fun f g h => by
  have hfg : ⇑(L.compLp f) =ᵐ[μ] ⇑(L.compLp g) := by rw [h]
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp f, L.coeFn_compLp g, hfg] with a hf hg ha
  exact hL (hf.symm.trans (ha.trans hg))

end Apply

/-- Composing an `Lp` class with a continuous linear map does not depend on the scalars for which
the map is regarded as linear. -/
@[simp]
theorem restrictScalars_compLp {α E F 𝕜 𝕜' : Type*} {_ : MeasurableSpace α} {μ : Measure α}
    {p : ℝ≥0∞} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedSpace 𝕜' F] [LinearMap.CompatibleSMul E F 𝕜 𝕜'] (L : E →L[𝕜'] F) (f : Lp E p μ) :
    (L.restrictScalars 𝕜).compLp f = L.compLp f := by
  ext1
  filter_upwards [(L.restrictScalars 𝕜).coeFn_compLp f, L.coeFn_compLp f] with x h₁ h₂
  rw [h₁, h₂, coe_restrictScalars']

section Comp

variable {α E F G 𝕜₁ 𝕜₂ 𝕜₃ : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] [NontriviallyNormedField 𝕜₃]
  [NormedSpace 𝕜₁ E] [NormedSpace 𝕜₂ F] [NormedSpace 𝕜₃ G]
  {σ₁₂ : 𝕜₁ →+* 𝕜₂} {σ₂₃ : 𝕜₂ →+* 𝕜₃} {σ₁₃ : 𝕜₁ →+* 𝕜₃}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomIsometric σ₁₂] [RingHomIsometric σ₂₃]
  [RingHomIsometric σ₁₃]

/-- Composing `Lp` pushforwards of continuous semilinear maps agrees with the pushforward of their
composition. -/
theorem compLp_compLp (L : F →SL[σ₂₃] G) (M : E →SL[σ₁₂] F) (f : Lp E p μ) :
    L.compLp (M.compLp f) = (L.comp M).compLp f := by
  ext1
  filter_upwards [L.coeFn_compLp (M.compLp f), M.coeFn_compLp f, (L.comp M).coeFn_compLp f] with
    x hx1 hx2 hx3
  rw [hx1, hx2, hx3, comp_apply]

/-- Composing `compLpL` operators agrees with `compLpL` of the composed continuous semilinear
operator. -/
theorem compLpL_comp_compLpL [Fact (1 ≤ p)] (L : F →SL[σ₂₃] G) (M : E →SL[σ₁₂] F) :
    (L.compLpL p μ).comp (M.compLpL p μ) = (L.comp M).compLpL p μ := by
  ext1 f
  exact L.compLp_compLp M f

/-- Applying `compLpL` in succession agrees with `compLpL` of the composed continuous semilinear
operator. -/
theorem compLpL_compLpL [Fact (1 ≤ p)] (L : F →SL[σ₂₃] G) (M : E →SL[σ₁₂] F) (f : Lp E p μ) :
    L.compLpL p μ (M.compLpL p μ f) = (L.comp M).compLpL p μ f :=
  L.compLp_compLp M f

/-- Two composites of `compLpL` operators agree when the composites of the underlying continuous
semilinear maps do. -/
theorem compLpL_comp_compLpL_eq [Fact (1 ≤ p)] {H 𝕜₄ : Type*} [NormedAddCommGroup H]
    [NontriviallyNormedField 𝕜₄] [NormedSpace 𝕜₄ H] {σ₁₄ : 𝕜₁ →+* 𝕜₄} {σ₄₃ : 𝕜₄ →+* 𝕜₃}
    [RingHomCompTriple σ₁₄ σ₄₃ σ₁₃] [RingHomIsometric σ₁₄] [RingHomIsometric σ₄₃]
    {L : F →SL[σ₂₃] G} {M : E →SL[σ₁₂] F} {L' : H →SL[σ₄₃] G} {M' : E →SL[σ₁₄] H}
    (h : L.comp M = L'.comp M') :
    (L.compLpL p μ).comp (M.compLpL p μ) = (L'.compLpL p μ).comp (M'.compLpL p μ) := by
  rw [compLpL_comp_compLpL, compLpL_comp_compLpL, h]

end Comp

section Id

variable {α E 𝕜 : Type*} {_ : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [NormedAddCommGroup E] [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- Pushing an `Lp` function forward along the identity map returns it unchanged. -/
@[simp]
theorem id_compLp (f : Lp E p μ) : (ContinuousLinearMap.id 𝕜 E).compLp f = f := by
  ext1
  exact (ContinuousLinearMap.id 𝕜 E).coeFn_compLp f

/-- The `compLpL` operator of the identity map is the identity operator on `Lp`. -/
@[simp]
theorem id_compLpL [Fact (1 ≤ p)] :
    (ContinuousLinearMap.id 𝕜 E).compLpL p μ = ContinuousLinearMap.id 𝕜 (Lp E p μ) := by
  ext1 f
  exact id_compLp f

end Id

end ContinuousLinearMap

namespace TauCeti

open MeasureTheory ContinuousLinearMap

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

/-- A finite sum of postcompositions is the pointwise sum. -/
theorem coeFn_sum_compLp {ι 𝕜 𝕜' G H : Type*} [Fintype ι] [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜' H] (M : ι → G →SL[σ] H)
    (W : Lp G p μ) :
    ⇑(∑ i, (M i).compLp W : Lp H p μ) =ᵐ[μ] fun x ↦ ∑ i, M i (W x) := by
  filter_upwards [Lp.coeFn_finsetSum Finset.univ fun i ↦ (M i).compLp W,
    ae_all_iff.2 fun i ↦ (M i).coeFn_compLp W] with x h₁ h₂
  rw [h₁, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h₂ i

/-- The column `x ↦ D x e` of an `Lᵖ` field of continuous linear maps along a vector of norm at
most one has at most the norm of the field. -/
theorem enorm_compLp_apply_le {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [Fact (1 ≤ p)] {e : V} (he : ‖e‖ ≤ 1) (D : Lp (V →L[𝕜] W) p μ) :
    ‖(apply 𝕜 W e).compLp D‖ₑ ≤ ‖D‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((norm_compLp_le _ D).trans
    (mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun T ↦ ?_)))
  rw [apply_apply, one_mul]
  exact (T.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 E F G : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {μ : Measure α} {p : ℝ≥0∞}

/-- Composition of continuous linear maps acts functorially on `Lp` classes. -/
@[simp]
theorem compLp_comp_linear (g : F →L[𝕜] G) (f : E →L[𝕜] F) (u : Lp E p μ) :
    g.compLp (f.compLp u) = (g.comp f).compLp u :=
  compLp_compLp g f u

end ContinuousLinearMap

namespace ContinuousLinearMap

open MeasureTheory

variable {α 𝕜 F : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure α} {p : ENNReal} [Fact (1 ≤ p)]

/-- A scalar functional after rank-one `Lp` reconstruction is scalar multiplication. -/
theorem compLpL_toSpanSingleton (ℓ : F →L[𝕜] 𝕜) (v : F) (u : Lp 𝕜 p μ) :
    ℓ.compLpL p μ ((ContinuousLinearMap.toSpanSingleton 𝕜 v).compLpL p μ u) = ℓ v • u := by
  apply Lp.ext
  filter_upwards [ℓ.coeFn_compLpL
    ((ContinuousLinearMap.toSpanSingleton 𝕜 v).compLpL p μ u),
    (ContinuousLinearMap.toSpanSingleton 𝕜 v).coeFn_compLpL u,
    Lp.coeFn_smul (ℓ v) u] with x hℓ hv hs
  simp only [hℓ, hv, hs, ContinuousLinearMap.toSpanSingleton_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

omit [Fact (1 ≤ p)] in
/-- A scalar functional on rank-one reconstructed `Lp` data is scalar multiplication. -/
@[simp]
theorem compLp_comp_toSpanSingleton (ℓ : F →L[𝕜] 𝕜) (v : F) (u : Lp 𝕜 p μ) :
    (ℓ.comp (ContinuousLinearMap.toSpanSingleton 𝕜 v)).compLp u = ℓ v • u := by
  apply Lp.ext
  filter_upwards [(ℓ.comp (ContinuousLinearMap.toSpanSingleton 𝕜 v)).coeFn_compLp u,
    Lp.coeFn_smul (ℓ v) u] with x hℓ hs
  simp only [hℓ, hs, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

end ContinuousLinearMap

namespace MeasureTheory

variable {α 𝕜 E : Type*} [MeasurableSpace α] [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {μ : Measure α}

omit [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] in
/-- The `Lᵖ` seminorm of `t ↦ f t • x`, for an almost everywhere strongly measurable scalar
function `f` and a fixed vector `x`, is the `Lᵖ` seminorm of `f` times `‖x‖`. -/
theorem AEStronglyMeasurable.eLpNorm_smul_const [NormedField 𝕜] [NormedSpace 𝕜 E]
    {f : α → 𝕜} (hf : AEStronglyMeasurable f μ)
    (x : E) (p : ℝ≥0∞) : eLpNorm (fun t ↦ f t • x) p μ = eLpNorm f p μ * ‖x‖ₑ := by
  rw [eLpNorm_congr_norm_ae (g := ‖x‖ • fun t ↦ ‖f t‖) (hf.smul_const x)
      (hf.norm.const_smul ‖x‖) (.of_forall fun t ↦ by simp [norm_smul, mul_comm]),
    eLpNorm_const_smul, eLpNorm_norm f hf, eNorm_norm, mul_comm]

/-- The `L^q` seminorm of the elementary tensor `φ ⊗ x`, the class of `s ↦ φ(s) x`, is the `L^q`
seminorm of `φ` times `‖x‖`, at every exponent `q`. -/
theorem Lp.eLpNorm_toSpanSingleton_compLp {p : ℝ≥0∞} (φ : Lp 𝕜 p μ) (x : E) (q : ℝ≥0∞) :
    eLpNorm ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ) q μ = eLpNorm φ q μ * ‖x‖ₑ := by
  rw [eLpNorm_congr_ae ((ContinuousLinearMap.toSpanSingleton 𝕜 x).coeFn_compLp φ)]
  exact (Lp.aestronglyMeasurable φ).eLpNorm_smul_const x q

/-- The `Lᵖ` norm of the elementary tensor `φ ⊗ x`, the class of `s ↦ φ(s) x`, is `‖φ‖ ‖x‖`. -/
@[simp]
theorem Lp.norm_toSpanSingleton_compLp {p : ℝ≥0∞} (φ : Lp 𝕜 p μ) (x : E) :
    ‖(ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp φ‖ = ‖φ‖ * ‖x‖ := by
  simp [Lp.norm_def, Lp.eLpNorm_toSpanSingleton_compLp, ENNReal.toReal_mul]

/-- A finite sum of elementary tensors has the pointwise sum as an a.e. representative. -/
theorem Lp.coeFn_sum_toSpanSingleton_compLp {ι : Type*} {p : ℝ≥0∞}
    (s : Finset ι) (a : ι → Lp 𝕜 p μ) (x : ι → E) :
    ⇑(∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) =ᵐ[μ]
      fun ω ↦ ∑ i ∈ s, a i ω • x i := by
  filter_upwards [Lp.coeFn_fun_finsetSum s
    (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)),
    (Filter.eventually_all_finset s).2
      (fun i _ ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).coeFn_compLp (a i))]
    with ω hsum hterm
  exact hsum.trans (Finset.sum_congr rfl fun i hi ↦
    (hterm i hi).trans (ContinuousLinearMap.toSpanSingleton_apply 𝕜 _ _))

/-- An unconditional expansion with scalar `Lᵖ` coordinates lies in the closed span of the finite
sums with those coordinates, for an arbitrary family of coordinates. -/
theorem Lp.mem_closure_range_compLp_toSpanSingleton_of_hasSum {ι : Type*} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {a : ι → Lp 𝕜 p μ} {x : ι → E} {F : Lp E p μ}
    (h : HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F) :
    F ∈ closure (Set.range (fun b : ι →₀ E ↦
      b.sum fun i x ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i))) := by
  let T (i : ι) : E →L[𝕜] Lp E p μ :=
    ((ContinuousLinearMap.lsmul 𝕜 𝕜).flip.compLpL₂ p μ).flip (a i)
  have hT (i : ι) (v : E) :
      T i v = (ContinuousLinearMap.toSpanSingleton 𝕜 v).compLp (a i) := by
    dsimp only [T]
    rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.compLpL₂_apply_apply,
      ContinuousLinearMap.lsmul_flip_apply]
  simpa only [Finsupp.coe_lsum, ContinuousLinearMap.coe_coe, Finsupp.sum, hT] using
    Finsupp.mem_closure_range_lsum_of_hasSum (fun i ↦ (T i).toLinearMap)
      (by simpa only [ContinuousLinearMap.coe_coe, hT] using h)

end MeasureTheory

noncomputable section

namespace LinearIsometry

variable {α 𝕜₁ 𝕜₂ E F : Type*} {m : MeasurableSpace α}
  [NontriviallyNormedField 𝕜₁] [NontriviallyNormedField 𝕜₂] {σ : 𝕜₁ →+* 𝕜₂} [RingHomIsometric σ]
  [NormedAddCommGroup E] [NormedSpace 𝕜₁ E] [NormedAddCommGroup F] [NormedSpace 𝕜₂ F]

/-- The continuous linear map underlying `LinearIsometry.compLpₗᵢ` is
`ContinuousLinearMap.compLpL`. -/
@[simp]
theorem toContinuousLinearMap_compLpₗᵢ (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : MeasureTheory.Measure α)
    (L : E →ₛₗᵢ[σ] F) :
    (L.compLpₗᵢ p μ).toContinuousLinearMap = L.toContinuousLinearMap.compLpL p μ := by
  ext1 f
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [L.coeFn_compLpₗᵢ (p := p) (μ := μ) f,
    L.toContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ) f] with x h₁ h₂
  rw [coe_toContinuousLinearMap, h₁, h₂, coe_toContinuousLinearMap]

/-- Postcomposition with a linear isometry `L`, regarded as a continuous linear map, is the
isometry `L.compLpₗᵢ p μ`. -/
@[simp]
theorem toContinuousLinearMap_compLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : MeasureTheory.Measure α}
    (L : E →ₛₗᵢ[σ] F) (f : MeasureTheory.Lp E p μ) :
    L.toContinuousLinearMap.compLp f = L.compLpₗᵢ p μ f :=
  MeasureTheory.Lp.ext (Filter.EventuallyEq.trans (L.toContinuousLinearMap.coeFn_compLp f)
    (L.coeFn_compLpₗᵢ f).symm)

end LinearIsometry

namespace MeasureTheory.Lp

/-- On the zero measure, `Lp E p 0` has `0` as its unique element. -/
instance instUniqueZero {α E : Type*} {_ : MeasurableSpace α} [NormedAddCommGroup E]
    {p : ℝ≥0∞} : Unique (Lp E p (0 : Measure α)) where
  default := 0
  uniq _ := Lp.ext (by rw [Filter.EventuallyEq, ae_zero]; exact Filter.eventually_bot)

end MeasureTheory.Lp

namespace TauCeti

open MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

/-- For `p < ∞`, the Bochner space `Lᵖ(μ; E)` is nonzero exactly when `E` is nonzero and some
measurable set has finite positive measure. -/
theorem nontrivial_Lp_iff (hp : p ≠ ∞) :
    Nontrivial (Lp E p μ) ↔ Nontrivial E ∧ ∃ s, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ∞ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      obtain ⟨f, g, hfg⟩ := h
      exact hfg (Lp.ext (.of_forall fun _ ↦ Subsingleton.elim _ _))
    obtain ⟨f, hf⟩ := exists_ne (0 : Lp E p μ)
    obtain ⟨s, hs, hμs0, hμs⟩ := ((Lp.memLp f).aefinStronglyMeasurable hp)
      |>.exists_measurableSet_measure_pos_lt_top fun h ↦ hf (Lp.eq_zero_iff_ae_eq_zero.2 h)
    exact ⟨s, hs, hμs0.ne', hμs.ne⟩
  · rintro ⟨_, s, hs, hμs0, hμs⟩
    obtain ⟨c, hc⟩ := exists_ne (0 : E)
    refine ⟨indicatorConstLp p hs hμs c, indicatorConstLp p .empty (by simp) c, ?_⟩
    rwa [Ne, indicatorConstLp_inj hs hμs .empty (by simp) hc, ae_eq_empty]

/-- For `p < ∞`, the Bochner space `Lᵖ(μ; E)` is zero exactly when `E` is zero or every
measurable set of finite measure is null. -/
theorem subsingleton_Lp_iff (hp : p ≠ ∞) :
    Subsingleton (Lp E p μ) ↔
      Subsingleton E ∨ ∀ s, MeasurableSet s → μ s ≠ ∞ → μ s = 0 := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_Lp_iff hp]
  push Not
  rw [imp_iff_not_or, not_nontrivial_iff_subsingleton]
  exact or_congr_right (forall₂_congr fun _ _ ↦ not_imp_comm)

/-- For `p < ∞`, if `Lᵖ(μ; E)` and `Lᵖ(ν; E)` are nonzero, then so is `Lᵖ(μ ⊗ ν; E)`: a product of
measurable sets of finite positive measure has finite positive measure. -/
theorem nontrivial_Lp_prod {β : Type*} [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    (hp : p ≠ ∞) [Nontrivial (Lp E p μ)] [Nontrivial (Lp E p ν)] :
    Nontrivial (Lp E p (μ.prod ν)) := by
  obtain ⟨hE, s, hs, hμs₀, hμs⟩ := (nontrivial_Lp_iff (E := E) (μ := μ) hp).1 inferInstance
  obtain ⟨-, t, ht, hνt₀, hνt⟩ := (nontrivial_Lp_iff (E := E) (μ := ν) hp).1 inferInstance
  refine (nontrivial_Lp_iff hp).2 ⟨hE, s ×ˢ t, hs.prod ht, ?_, ?_⟩ <;> rw [Measure.prod_prod]
  · exact mul_ne_zero hμs₀ hνt₀
  · exact ENNReal.mul_ne_top hμs hνt

/-- `Lᵖ(μ.restrict s)` is the zero space when `s` is `μ`-null, for instance when `s = ∅`: the
restricted measure is `0` (`MeasureTheory.Lp.instUniqueZero`). -/
theorem subsingleton_Lp_restrict_of_measure_eq_zero {s : Set α} (hs : μ s = 0) :
    Subsingleton (Lp E p (μ.restrict s)) :=
  Measure.restrict_eq_zero.2 hs ▸ inferInstance

end TauCeti

namespace MeasureTheory.MemLp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

/-- **Purely infinite sets carry no `Lᵖ` functions for finite `p`.** A function in `Lᵖ`,
`p < ∞`, vanishes almost everywhere on a null-measurable set `s` whose measurable subsets all
have measure `0` or `∞`. -/
theorem ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top {f : α → E} (hf : MemLp f p μ)
    (hp : p ≠ ∞) {s : Set α} (hs : NullMeasurableSet s μ)
    (h : ∀ t ⊆ s, MeasurableSet t → μ t = 0 ∨ μ t = ∞) : f =ᵐ[μ.restrict s] 0 := by
  -- A nonzero `Lᵖ` function on `s` sees a measurable set of finite positive measure in `s`.
  by_contra hne
  obtain ⟨t, ht, ht0, htfin⟩ :=
    ((hf.restrict s).aefinStronglyMeasurable hp).exists_measurableSet_measure_pos_lt_top hne
  rw [Measure.restrict_apply ht] at ht0 htfin
  obtain ⟨u, hut, hu, hμu⟩ := (ht.nullMeasurableSet.inter hs).exists_measurable_subset_ae_eq
  rw [← measure_congr hμu] at ht0 htfin
  exact (h u (hut.trans Set.inter_subset_right) hu).elim ht0.ne' htfin.ne

end MeasureTheory.MemLp

namespace MeasureTheory.Lp

section RCLike

variable {α : Type*} {m : MeasurableSpace α} (𝕜 : Type*) [RCLike 𝕜]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α)

/-- Isometric scalar inclusion `Lp ℝ p μ →ₗᵢ[ℝ] Lp 𝕜 p μ` for an `RCLike` scalar field `𝕜`. -/
def ofRealLI : Lp ℝ p μ →ₗᵢ[ℝ] Lp 𝕜 p μ :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).compLpₗᵢ p μ

/-- Pointwise real-part operator `Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ`. -/
def reCLM : Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).compLpL p μ

/-- Pointwise imaginary-part operator `Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ`. -/
def imCLM : Lp 𝕜 p μ →L[ℝ] Lp ℝ p μ :=
  (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).compLpL p μ

variable {𝕜 p μ}

/-- `Lp.ofRealLI` casts representatives from `ℝ` to `𝕜` almost everywhere. -/
theorem coeFn_ofRealLI (f : Lp ℝ p μ) :
    ofRealLI 𝕜 p μ f =ᵐ[μ] fun x ↦ (f x : 𝕜) :=
  (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).coeFn_compLpₗᵢ f

/-- `Lp.reCLM` takes the real part almost everywhere. -/
theorem coeFn_reCLM (f : Lp 𝕜 p μ) :
    reCLM 𝕜 p μ f =ᵐ[μ] fun x ↦ RCLike.re (f x) :=
  (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL f

/-- `Lp.imCLM` takes the imaginary part almost everywhere. -/
theorem coeFn_imCLM (f : Lp 𝕜 p μ) :
    imCLM 𝕜 p μ f =ᵐ[μ] fun x ↦ RCLike.im (f x) :=
  (RCLike.imCLM : 𝕜 →L[ℝ] ℝ).coeFn_compLpL f

/-- Real part is a left inverse to `Lp.ofRealLI`. -/
@[simp]
theorem reCLM_ofRealLI (f : Lp ℝ p μ) : reCLM 𝕜 p μ (ofRealLI 𝕜 p μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM (ofRealLI 𝕜 p μ f), coeFn_ofRealLI (𝕜 := 𝕜) f] with x h₁ h₂
  rw [h₁, h₂, RCLike.ofReal_re]

/-- Imaginary part vanishes on `Lp.ofRealLI`. -/
@[simp]
theorem imCLM_ofRealLI (f : Lp ℝ p μ) : imCLM 𝕜 p μ (ofRealLI 𝕜 p μ f) = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imCLM (ofRealLI 𝕜 p μ f), coeFn_ofRealLI (𝕜 := 𝕜) f,
    coeFn_zero ℝ p μ] with x h₁ h₂ h₀
  rw [h₁, h₂, h₀, Pi.zero_apply, RCLike.ofReal_im]

/-- Over `ℝ`, `Lp.ofRealLI` is the identity linear isometry. -/
@[simp]
theorem ofRealLI_real : ofRealLI ℝ p μ = LinearIsometry.id := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_ofRealLI (𝕜 := ℝ) f] with x hx
  simpa using hx

/-- Over `ℝ`, `Lp.reCLM` is the identity continuous linear map. -/
@[simp]
theorem reCLM_real : reCLM ℝ p μ = ContinuousLinearMap.id ℝ (Lp ℝ p μ) := by
  ext f : 1
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM f] with x hx
  simpa using hx

/-- When `(RCLike.I : 𝕜) = 0`, `Lp.imCLM` is the zero operator. -/
theorem imCLM_eq_zero_of_I_eq_zero (hI : (RCLike.I : 𝕜) = 0) : imCLM 𝕜 p μ = 0 := by
  have him0 : (RCLike.imCLM : 𝕜 →L[ℝ] ℝ) = (0 : ℝ) • RCLike.imCLM := by
    ext z
    simp [RCLike.im_eq_zero hI]
  rw [imCLM, him0, ContinuousLinearMap.smul_compLpL]
  ext f : 1
  simp

/-- Over `ℝ`, `Lp.imCLM` is the zero operator. -/
@[simp]
theorem imCLM_real : imCLM ℝ p μ = 0 :=
  imCLM_eq_zero_of_I_eq_zero RCLike.I_to_real

/-- Multiplying by `RCLike.I` sends the real part to minus the imaginary part. -/
@[simp]
theorem reCLM_I_smul (f : Lp 𝕜 p μ) :
    reCLM 𝕜 p μ ((RCLike.I : 𝕜) • f) = -imCLM 𝕜 p μ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reCLM ((RCLike.I : 𝕜) • f), coeFn_smul (RCLike.I : 𝕜) f,
    coeFn_neg (imCLM 𝕜 p μ f), coeFn_imCLM f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.neg_apply, h₄, smul_eq_mul, RCLike.I_mul_re]

/-- Real part vanishes on `I • ofRealLI g`. -/
theorem reCLM_I_smul_ofRealLI (g : Lp ℝ p μ) :
    reCLM 𝕜 p μ ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ g) = 0 := by
  simp

/-- Multiplying by `RCLike.I` scales the real part by `RCLike.im (RCLike.I : 𝕜)` in the imaginary
coordinate. -/
@[simp]
theorem imCLM_I_smul (f : Lp 𝕜 p μ) :
    imCLM 𝕜 p μ ((RCLike.I : 𝕜) • f) = RCLike.im (RCLike.I : 𝕜) • reCLM 𝕜 p μ f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_imCLM ((RCLike.I : 𝕜) • f), coeFn_smul (RCLike.I : 𝕜) f,
    coeFn_smul (RCLike.im (RCLike.I : 𝕜)) (reCLM 𝕜 p μ f), coeFn_reCLM f] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄]
  simp [RCLike.mul_im]

/-- When `RCLike.im (RCLike.I : 𝕜) = 1`, `Lp.imCLM` recovers `g` from `I • ofRealLI g`. -/
theorem imCLM_I_smul_ofRealLI (hI : RCLike.im (RCLike.I : 𝕜) = 1) (g : Lp ℝ p μ) :
    imCLM 𝕜 p μ ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ g) = g := by
  simp [hI]

/-- Every `f : Lp 𝕜 p μ` decomposes into real and imaginary parts in `Lp ℝ p μ`. -/
theorem ofRealLI_reCLM_add_I_smul_imCLM (f : Lp 𝕜 p μ) :
    ofRealLI 𝕜 p μ (reCLM 𝕜 p μ f) + (RCLike.I : 𝕜) • ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_add (ofRealLI 𝕜 p μ (reCLM 𝕜 p μ f))
      ((RCLike.I : 𝕜) • ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f)),
    coeFn_ofRealLI (𝕜 := 𝕜) (reCLM 𝕜 p μ f), coeFn_reCLM f,
    coeFn_smul (RCLike.I : 𝕜) (ofRealLI 𝕜 p μ (imCLM 𝕜 p μ f)),
    coeFn_ofRealLI (𝕜 := 𝕜) (imCLM 𝕜 p μ f), coeFn_imCLM f] with x hadd hre₁ hre₂ hsmul him₁ him₂
  simp only [hadd, Pi.add_apply, hre₁, hre₂, hsmul, Pi.smul_apply, him₁, him₂, smul_eq_mul]
  rw [mul_comm, RCLike.re_add_im]

end RCLike

end MeasureTheory.Lp

end
