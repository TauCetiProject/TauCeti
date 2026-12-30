/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Choquet.Order
public import TauCeti.Analysis.Convex.Choquet.Simplex
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Sub
import TauCeti.Analysis.Convex.Choquet.Barycenter
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.Analysis.LocallyConvex.WeakSpace.Compact
import TauCeti.MeasureTheory.Function.MeasurableSelection
import TauCeti.MeasureTheory.Integral.Bochner.Fintype
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Uniqueness of representing measures and Choquet simplices

Let `K` be a compact convex set in a real topological vector space `V`. A probability measure `μ` on
`K` represents the point `x` if `φ x = ∫ φ dμ` for every continuous linear functional `φ`. This file
relates Choquet simplices (`TauCeti.IsChoquetSimplex`) to the uniqueness of the representing
measures carried by the extreme points of `K`.

* If the continuous linear functionals separate the points of `V` and `K` is a Choquet simplex, then
  each point of `K` is represented by at most one probability measure that is inner regular for
  compact sets and carried by the extreme points. The inner regularity is automatic
  when `K` is metrizable with its Borel σ-algebra.
* If the continuous linear functionals separate the points of `V` and each point of `K` is
  represented by exactly one probability measure carried by the extreme points, then `K` is a
  Choquet simplex. Neither local convexity nor metrizability is assumed.

That every point of a metrizable compact convex set is represented by some probability measure
carried by the extreme points is Choquet's theorem,
`IsCompact.exists_probabilityMeasure_barycenter_extremePoints`. It is not used here, and the first
statement does not assert it.

A measure `μ` on `K` is carried by the extreme points if
`μ {y : K | y.val ∉ K.extremePoints ℝ} = 0`.

## Main results

* `TauCeti.IsChoquetSimplex.eq_of_forall_integral_eq`: on a compact convex Choquet simplex, two
  finite inner regular measures carried by the extreme points with the same mass and the same
  integrals of continuous linear functionals are equal, if these functionals separate points.
* `TauCeti.isChoquetSimplex_of_forall_existsUnique`: existence and uniqueness of the representing
  measures carried by the extreme points imply that `K` is a Choquet simplex.
* `TauCeti.IsChoquetSimplex.choquetLE_of_forall_integral_eq`: on a compact Choquet simplex,
  if the continuous linear functionals separate points, a finite measure that is carried by the
  extreme points and inner regular for compact sets is above every finite measure with the same mass
  and the same integrals of these functionals in the Choquet order `TauCeti.ChoquetLE`. The inner
  regularity is automatic when `K` is metrizable with its Borel σ-algebra.
* `IsCompact.exists_mk_mem_coneOver_forall_apply_eq_integral`: a finite measure on a nonempty
  compact convex set is represented by a point of the cone over the set.

## References

* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge Tracts in Mathematics 187, Cambridge
  University Press, 2011, Chapter 11.
* R. R. Phelps, *Lectures on Choquet's Theorem*, second edition, Lecture Notes in Mathematics 1757,
  Springer, 2001, Section 10.
-/

public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TauCeti

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {K : Set V}
  [MeasurableSpace K]

section Cone

variable [OpensMeasurableSpace K]

/-- Every finite measure on a nonempty compact convex set `K` is represented by a point `(v, μ K)`
of the cone over `K`: `φ v = ∫ φ dμ` for every continuous linear functional `φ`. -/
theorem _root_.IsCompact.exists_mk_mem_coneOver_forall_apply_eq_integral (hK : IsCompact K)
    (hKc : Convex ℝ K) (hne : K.Nonempty) (μ : Measure K) [IsFiniteMeasure μ] :
    ∃ v : V, (v, μ.real univ) ∈ coneOver K ∧ ∀ φ : StrongDual ℝ V, φ v = ∫ y, φ y ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | hμ
  · exact ⟨0, by rw [measureReal_zero_apply]; exact zero_mem_coneOver_iff.2 hne, by simp⟩
  obtain ⟨x, hxK, hx⟩ := hK.exists_forall_apply_eq_integral hKc ((μ univ)⁻¹ • μ)
  refine ⟨μ.real univ • x, smul_mk_mem_coneOver hxK measureReal_nonneg, fun φ ↦ ?_⟩
  rw [map_smul, hx φ, ← average_eq', measure_smul_average]

/-- For a measurable partition of a compact convex set `K` into the fibres of `p`, the integrals of
the continuous affine functions over the pieces are given by points of the cone over `K`, which add
up to the point representing the measure. -/
private theorem exists_cone_partition [SeparatingDual ℝ V] (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) {n : ℕ} {p : K → Fin n} (hp : Measurable p) (μ : Measure K)
    [IsFiniteMeasure μ] {v : V} (hv : ∀ φ : StrongDual ℝ V, φ v = ∫ y, φ y ∂μ) :
    ∃ u : Fin n → V × ℝ, (∀ i, u i ∈ coneOver K) ∧ ∑ i, u i = (v, μ.real univ) ∧
      ∀ i (φ : StrongDual ℝ V) (c : ℝ),
        ∫ y in p ⁻¹' {i}, (φ y + c) ∂μ = φ (u i).1 + c * (u i).2 := by
  choose u hu huφ using fun i ↦
    hK.exists_mk_mem_coneOver_forall_apply_eq_integral hKc hne (μ.restrict (p ⁻¹' {i}))
  refine ⟨fun i ↦ (u i, (μ.restrict (p ⁻¹' {i})).real univ), hu, Prod.ext ?_ ?_, fun i φ c ↦ ?_⟩
  · refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
    rw [Prod.fst_sum, map_sum, hv φ,
      integral_apply_eq_sum_setIntegral_preimage_singleton (Y := p) (F := fun _ (y : K) ↦ φ y)
        (fun i ↦ hp (measurableSet_singleton i))
        fun _ ↦ (hK.integrable_strongDual μ φ).integrableOn]
    exact Finset.sum_congr rfl fun i _ ↦ huφ i φ
  · simpa [Prod.snd_sum] using sum_measureReal_preimage_singleton (μ := μ) Finset.univ
      fun i _ ↦ hp (measurableSet_singleton i)
  · rw [integral_add (hK.integrable_strongDual _ φ) (integrable_const c), huφ i φ,
      integral_const, smul_eq_mul, mul_comm]

private theorem integrable_affine (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (a : StrongDual ℝ V × ℝ) : Integrable (fun y : K ↦ a.1 y + a.2) μ :=
  (hK.integrable_strongDual μ a.1).add (integrable_const a.2)

private theorem integrable_affine_selection (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    {n : ℕ} {p : K → Fin n} (hp : Measurable p) (a : Fin n → StrongDual ℝ V × ℝ) :
    Integrable (fun y ↦ (a (p y)).1 y + (a (p y)).2) μ :=
  (integrable_apply_iff_forall_integrableOn_preimage_singleton (Y := p)
    (F := fun i (y : K) ↦ (a i).1 y + (a i).2)
    fun i ↦ hp (measurableSet_singleton i)).2 fun i ↦ (integrable_affine hK μ (a i)).integrableOn

/-- Let the points `u i` of `V × ℝ` give the integrals of the continuous affine functions over the
fibres of `p`, and let `u i = ∑ j, z i j`. Then the integral of `a (p y) y` is the sum over `i` and
`j` of the homogenization of `a i` at `z i j`. -/
private theorem integral_selection_eq_sum_sum (hK : IsCompact K) {μ : Measure K}
    [IsFiniteMeasure μ] {n : ℕ} {p : K → Fin n} (hp : Measurable p)
    (a : Fin n → StrongDual ℝ V × ℝ) {u : Fin n → V × ℝ}
    (hu : ∀ i (φ : StrongDual ℝ V) (c : ℝ),
      ∫ y in p ⁻¹' {i}, (φ y + c) ∂μ = φ (u i).1 + c * (u i).2)
    {κ : Type*} [Fintype κ] {z : Fin n → κ → V × ℝ} (hz : ∀ i, ∑ j, z i j = u i) :
    ∫ y, ((a (p y)).1 y + (a (p y)).2) ∂μ =
      ∑ i, ∑ j, ((a i).1 (z i j).1 + (a i).2 * (z i j).2) := by
  rw [integral_apply_eq_sum_setIntegral_preimage_singleton (Y := p)
    (F := fun i (y : K) ↦ (a i).1 y + (a i).2)
    (fun i ↦ hp (measurableSet_singleton i)) fun i ↦ (integrable_affine hK μ (a i)).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hu, ← hz i, Prod.fst_sum, Prod.snd_sum, map_sum, Finset.mul_sum, Finset.sum_add_distrib]

/-- On a simplex, let `ν` and `μ` have the same mass and the same integrals of continuous linear
functionals, and let the continuous affine functions `a i` lie below the continuous affine functions
`b j`. Then the integral of `a (p y) y` against `ν` is at most that of `b (q y) y` against `μ`, for
all measurable choices `p` and `q` of the indices. -/
private theorem IsChoquetSimplex.integral_selection_le_integral_selection [SeparatingDual ℝ V]
    (h : IsChoquetSimplex K) (hK : IsCompact K) (hKc : Convex ℝ K) (hne : K.Nonempty)
    {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (huniv : ν univ = μ univ)
    (hνμ : ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂ν = ∫ y, φ y ∂μ) {m n : ℕ} {p : K → Fin m}
    {q : K → Fin n} (hp : Measurable p) (hq : Measurable q) {a : Fin m → StrongDual ℝ V × ℝ}
    {b : Fin n → StrongDual ℝ V × ℝ}
    (hab : ∀ i j, ∀ x ∈ K, (a i).1 x + (a i).2 ≤ (b j).1 x + (b j).2) :
    ∫ y, ((a (p y)).1 y + (a (p y)).2) ∂ν ≤ ∫ y, ((b (q y)).1 y + (b (q y)).2) ∂μ := by
  obtain ⟨v, -, hv⟩ := hK.exists_mk_mem_coneOver_forall_apply_eq_integral hKc hne μ
  obtain ⟨u, huK, husum, hu⟩ := exists_cone_partition hK hKc hne hp ν
    fun φ ↦ (hv φ).trans (hνμ φ).symm
  obtain ⟨w, hwK, hwsum, hw⟩ := exists_cone_partition hK hKc hne hq μ hv
  have huniv' : ν.real univ = μ.real univ := congrArg ENNReal.toReal huniv
  obtain ⟨z, hzK, hzu, hzw⟩ := h.exists_refinement_sum hKc Finset.univ Finset.univ
    (fun i _ ↦ huK i) (fun j _ ↦ hwK j) (by rw [husum, hwsum, huniv'])
  calc ∫ y, ((a (p y)).1 y + (a (p y)).2) ∂ν
      = ∑ i, ∑ j, ((a i).1 (z i j).1 + (a i).2 * (z i j).2) :=
        integral_selection_eq_sum_sum hK hp a hu fun i ↦ hzu i (Finset.mem_univ i)
    _ ≤ ∑ i, ∑ j, ((b j).1 (z i j).1 + (b j).2 * (z i j).2) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          add_mul_le_add_mul_of_mem_coneOver (f := (a i).1.toLinearMap)
            (g := (b j).1.toLinearMap) (hab i j) (hzK i hi j hj)
    _ = ∑ j, ∑ i, ((b j).1 (z i j).1 + (b j).2 * (z i j).2) := Finset.sum_comm
    _ = ∫ y, ((b (q y)).1 y + (b (q y)).2) ∂μ :=
        (integral_selection_eq_sum_sum hK hq b hw fun j ↦ hzw j (Finset.mem_univ j)).symm

end Cone

section Comparison

variable [OpensMeasurableSpace K] {f : V → ℝ}

variable [SeparatingDual ℝ V]

/-- A continuous convex function on `K` has continuous affine minorants, chosen measurably from a
finite family, that differ from it by less than `ε`. -/
private theorem exists_minorant_selection (hK : IsCompact K)
    (hf : ConvexOn ℝ K f) (hfc : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → StrongDual ℝ V × ℝ) (p : K → Fin m), Measurable p ∧
      (∀ i, ∀ x ∈ K, (a i).1 x + (a i).2 ≤ f x) ∧
      ∀ y : K, f y - ε < (a (p y)).1 y + (a (p y)).2 := by
  rcases isEmpty_or_nonempty K with _ | ⟨⟨x₀⟩⟩
  · exact ⟨0, Fin.elim0, isEmptyElim, measurable_of_empty _, fun i ↦ i.elim0, isEmptyElim⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hmin (x : K) : ∃ a : StrongDual ℝ V × ℝ, (∀ y ∈ K, a.1 y + a.2 ≤ f y) ∧
      f x - ε < a.1 x + a.2 := by
    obtain ⟨l, c, hl, hlx⟩ := hf.exists_affine_le_of_lt_of_isCompact hK hfc.lowerSemicontinuousOn
      (sub_lt_self (f x) (half_pos hε))
    exact ⟨(l, c), hl, by linarith⟩
  obtain ⟨a₀, ha₀, -⟩ := hmin x₀
  obtain ⟨m, a, p, hp, ha, hap⟩ := (isCompact_univ (X := K)).exists_measurable_mem_open_cover
    (S := {a : StrongDual ℝ V × ℝ | ∀ y ∈ K, a.1 y + a.2 ≤ f y})
    (U := fun a ↦ {y | f y - ε < a.1 y + a.2})
    (fun a _ ↦ isOpen_lt ((continuousOn_iff_continuous_domRestrict.1 hfc).sub continuous_const)
      ((a.1.continuous.comp continuous_subtypeVal).add_const _))
    (fun y _ ↦ hmin y) a₀
  exact ⟨m, a, p, hp, fun i ↦ (ha i).elim (fun h ↦ h ▸ ha₀) id,
    fun y ↦ ((hap y).resolve_right fun h ↦ h.2 (mem_univ y)).2⟩

/-- A continuous function on `K` has continuous affine majorants, chosen measurably from a finite
family, that exceed it by less than `ε` off a set of measure at most `ε`, provided the measure is
carried by the extreme points and is inner regular for compact sets. -/
private theorem exists_majorant_selection (hK : IsCompact K) (hKc : Convex ℝ K)
    (hfc : ContinuousOn f K) {M : ℝ} (hM : ∀ x ∈ K, f x ≤ M) (μ : Measure K)
    [μ.InnerRegularCompactLTTop] (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → StrongDual ℝ V × ℝ) (q : K → Fin n) (C : Set K), Measurable q ∧
      (∀ j, ∀ x ∈ K, f x ≤ (a j).1 x + (a j).2) ∧ MeasurableSet C ∧ μ.real Cᶜ ≤ ε ∧
      ∀ y : K, (a (q y)).1 y + (a (q y)).2 < f y + ε ∨ (a (q y) = (0, M) ∧ y ∉ C) := by
  by_cases hfin : IsFiniteMeasure μ
  -- If `μ` is infinite, then `μ.real univ = 0`, and `C = ∅` will do.
  swap
  · refine ⟨1, fun _ ↦ (0, M), fun _ ↦ 0, ∅, measurable_const, fun _ x hx ↦ by simpa using hM x hx,
      .empty, ?_, fun y ↦ Or.inr ⟨rfl, notMem_empty y⟩⟩
    rw [compl_empty, measureReal_def, not_isFiniteMeasure_iff.1 hfin, ENNReal.toReal_top]
    exact hε.le
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  let S : Set (StrongDual ℝ V × ℝ) := {a | ∀ x ∈ K, f x ≤ a.1 x + a.2}
  let U (a : StrongDual ℝ V × ℝ) : Set K := {y | a.1 y + a.2 < f y + ε}
  have hU (a : StrongDual ℝ V × ℝ) : IsOpen (U a) :=
    isOpen_lt ((a.1.continuous.comp continuous_subtypeVal).add_const _)
      ((continuousOn_iff_continuous_domRestrict.1 hfc).add_const _)
  -- The sets `U a` with `a ∈ S` cover the extreme points, so a compact subset `C` of their union
  -- carries all but `ε` of the mass.
  have hcover : (⋃ a ∈ S, U a)ᶜ ⊆ {y : K | y.val ∉ K.extremePoints ℝ} := by
    intro y hy hyK
    obtain ⟨l, c, hl, hly⟩ := hK.exists_affine_ge_of_mem_extremePoints hKc
      hfc.upperSemicontinuousOn hyK (lt_add_of_pos_right (f y) (half_pos hε))
    refine hy (mem_iUnion₂.2 ⟨(l, c), hl, ?_⟩)
    simp only [U, mem_ofPred_eq]
    linarith
  have hW : μ (⋃ a ∈ S, U a)ᶜ = 0 := measure_mono_null hcover hμ
  have hWm : MeasurableSet (⋃ a ∈ S, U a) := (isOpen_biUnion fun a _ ↦ hU a).measurableSet
  obtain ⟨C, hCW, hC, hμC⟩ := hWm.exists_isCompact_sdiff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
  have hCε : μ.real Cᶜ ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    rw [← measure_sdiff_null hW, compl_sdiff_compl]
    exact hμC.le
  obtain ⟨n, a, q, hq, ha, haq⟩ := hC.exists_measurable_mem_open_cover
    (fun a _ ↦ hU a) (fun y hy ↦ by simpa using hCW hy) (0, M)
  exact ⟨n, a, q, C, hq, fun j ↦ (ha j).elim (fun h ↦ by simpa [h] using hM) id,
    hC.measurableSet, hCε, fun y ↦ (haq y).imp_left And.right⟩

/-- The integral form of `exists_majorant_selection`. -/
private theorem exists_majorant_selection_integral_le (hK : IsCompact K) (hKc : Convex ℝ K)
    (hfc : ContinuousOn f K) (μ : Measure K) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → StrongDual ℝ V × ℝ) (q : K → Fin n), Measurable q ∧
      (∀ j, ∀ x ∈ K, f x ≤ (a j).1 x + (a j).2) ∧
      ∫ y, ((a (q y)).1 y + (a (q y)).2) ∂μ ≤ ∫ y, f y ∂μ + ε := by
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, |f x| ≤ M := by
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfc
    exact ⟨|M|, abs_nonneg M, fun x hx ↦ (hM x hx).trans (le_abs_self M)⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (μ.real univ + 2 * M)
  obtain ⟨n, a, q, C, hq, ha, hC, hCε, haq⟩ := exists_majorant_selection hK hKc hfc
    (fun x hx ↦ (le_abs_self _).trans (hM x hx)) μ hμ hδ
  refine ⟨n, a, q, hq, ha, ?_⟩
  have hfμ := hfc.integrable_subtype_of_isCompact (μ := μ) hK
  have hint : Integrable (Cᶜ.indicator fun _ ↦ 2 * M) μ :=
    (integrable_const (2 * M)).indicator hC.compl
  have hpt (y : K) :
      (a (q y)).1 y + (a (q y)).2 ≤ f y + δ + Cᶜ.indicator (fun _ ↦ 2 * M) y := by
    rcases haq y with h | ⟨h, hy⟩
    · exact h.le.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) y))
    · have h₁ : -M ≤ f y := (abs_le.1 (hM y y.property)).1
      rw [h, indicator_of_mem (mem_compl hy), zero_apply]
      linarith
  calc ∫ y, ((a (q y)).1 y + (a (q y)).2) ∂μ
      ≤ ∫ y, (f y + δ + Cᶜ.indicator (fun _ ↦ 2 * M) y) ∂μ :=
        integral_mono (integrable_affine_selection hK μ hq a)
          ((hfμ.add (integrable_const δ)).add hint) hpt
    _ = ∫ y, f y ∂μ + μ.real univ * δ + μ.real Cᶜ * (2 * M) := by
        have hfδ : Integrable (fun y : K ↦ f y + δ) μ := hfμ.add (integrable_const δ)
        rw [integral_add hfδ hint, integral_add hfμ (integrable_const δ),
          integral_indicator_const _ hC.compl, integral_const, smul_eq_mul, smul_eq_mul]
    _ ≤ ∫ y, f y ∂μ + ε := by
        have h : μ.real Cᶜ * (2 * M) ≤ δ * (2 * M) := by gcongr
        linarith

/-- **Measures carried by the extreme points dominate on a simplex.** Let `K` be a compact Choquet
simplex in a space whose continuous linear functionals separate points, and let `μ` and `ν` be
finite measures on `K` with the same mass and the same integral of every continuous linear
functional. If `μ` is carried by the extreme points and is inner regular for compact sets, then `ν`
precedes `μ` in the Choquet order: `∫ f dν ≤ ∫ f dμ` for every function `f` that is convex and
continuous on `K`. If `K` is not convex, there is no such `f` and the statement is void. The inner
regularity is automatic when `K` is metrizable with its Borel σ-algebra. -/
theorem IsChoquetSimplex.choquetLE_of_forall_integral_eq (h : IsChoquetSimplex K)
    (hK : IsCompact K) {μ ν : Measure K} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (huniv : ν univ = μ univ)
    (hνμ : ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂ν = ∫ y, φ y ∂μ)
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) : ChoquetLE ν μ := by
  have : IsFiniteMeasure ν := ⟨huniv ▸ measure_lt_top μ univ⟩
  refine choquetLE_iff.2 fun f hf hfc ↦ ?_
  have hKc : Convex ℝ K := hf.1
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [Subsingleton.elim ν μ]
  have hfν := hfc.integrable_subtype_of_isCompact (μ := ν) hK
  -- The inequality holds up to `ε * (ν(K) + 1)` for every `ε > 0`.
  have key (ε : ℝ) (hε : 0 < ε) : ∫ y, f y ∂ν ≤ ∫ y, f y ∂μ + ε * (ν.real univ + 1) := by
    obtain ⟨m, a, p, hp, ha, hap⟩ := exists_minorant_selection hK hf hfc hε
    obtain ⟨n, b, q, hq, hb, hbq⟩ := exists_majorant_selection_integral_le hK hKc hfc μ hμ hε
    have h₁ : ∫ y, (f y - ε) ∂ν ≤ ∫ y, ((a (p y)).1 y + (a (p y)).2) ∂ν :=
      integral_mono (hfν.sub (integrable_const ε))
        (integrable_affine_selection hK ν hp a) fun y ↦ (hap y).le
    have h₂ := h.integral_selection_le_integral_selection hK hKc hne huniv hνμ hp hq
      fun i j x hx ↦ (ha i x hx).trans (hb j x hx)
    rw [integral_sub hfν (integrable_const ε), integral_const, smul_eq_mul] at h₁
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨ε, hε, hεδ⟩ := exists_pos_mul_lt hδ (ν.real univ + 1)
  linarith [key ε hε]

/-- The Choquet order is antisymmetric on the finite measures that are inner regular for compact
sets, also if the σ-algebra is larger than the Borel σ-algebra: such a measure is determined by its
restriction to the Borel sets, to which `ChoquetLE.antisymm` applies. -/
private theorem eq_of_choquetLE_of_choquetLE (hK : IsCompact K) (hKc : Convex ℝ K)
    {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.InnerRegularCompactLTTop]
    [ν.InnerRegularCompactLTTop] (h : ChoquetLE μ ν) (h' : ChoquetLE ν μ) : μ = ν := by
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hle := OpensMeasurableSpace.borel_le (X := K)
  have hb : @BorelSpace K _ (borel K) := @BorelSpace.mk K _ (borel K) rfl
  have hC {C : Set K} (hC : IsCompact C) : MeasurableSet[borel K] C :=
    @IsClosed.measurableSet K C _ (borel K) (@BorelSpace.opensMeasurable K _ (borel K) hb)
      hC.isClosed
  have hreg (ρ : Measure K) [IsFiniteMeasure ρ] [ρ.InnerRegularCompactLTTop] :
      @Measure.Regular K (borel K) _ (ρ.trim hle) := by
    have : @Measure.InnerRegularCompactLTTop K (borel K) _ (ρ.trim hle) := by
      refine @Measure.InnerRegularCompactLTTop.mk K (borel K) _ _ fun U hU r hr ↦ ?_
      rw [trim_measurableSet_eq hle hU.1] at hr
      obtain ⟨C, hCU, hCc, hrC⟩ := Measure.InnerRegularCompactLTTop.innerRegular
        (μ := ρ) ⟨hle _ hU.1, measure_ne_top ρ U⟩ r hr
      exact ⟨C, hCU, hCc, by rwa [trim_measurableSet_eq hle (hC hCc)]⟩
    have := isFiniteMeasure_trim (μ := ρ) hle
    infer_instance
  have hint (ρ : Measure K) {f : V → ℝ} (hf : ContinuousOn f K) :
      ∫ y : K, f y ∂(ρ.trim hle) = ∫ y : K, f y ∂ρ :=
    (integral_trim hle (@Continuous.stronglyMeasurable K ℝ (borel K) _ _ _ _ _ _
      hf.domRestrict)).symm
  have htrim {ρ σ : Measure K} (h : ChoquetLE ρ σ) :
      @ChoquetLE V _ _ _ K (borel K) (ρ.trim hle) (σ.trim hle) :=
    (@choquetLE_iff V _ _ _ K (borel K) _ _).2 fun f hf hfc ↦ by
      simpa only [hint _ hfc] using choquetLE_iff.1 h f hf hfc
  have heq : μ.trim hle = ν.trim hle :=
    @ChoquetLE.antisymm V _ _ _ K (borel K) _ _ _ hb (hreg μ) (hreg ν)
      (htrim h) (htrim h') hK hKc
  ext s hs
  refine Measure.InnerRegularWRT.eq_of_innerRegularWRT_of_forall_eq (μ := μ) (ν := ν)
    Measure.InnerRegular.innerRegular Measure.InnerRegular.innerRegular (fun C hCc ↦ ?_) hs
  rw [← trim_measurableSet_eq hle (hC hCc), heq, trim_measurableSet_eq hle (hC hCc)]

/-- **Uniqueness of representing measures on a simplex** (Choquet–Meyer). Let `K` be a compact
convex set that is a Choquet simplex, in a space whose continuous linear functionals separate
points. Two finite measures on `K` that are inner regular for compact sets, are carried by the
extreme points, have the same mass and give the same integral to every continuous linear functional
are equal. In particular a point of `K` is the barycenter of at most one such probability measure.
The σ-algebra on `K` is the Borel σ-algebra or a larger one. If it is the Borel σ-algebra and `K` is
metrizable, the inner regularity is automatic: it is found by instance inference once
`CompactSpace K` is available. -/
theorem IsChoquetSimplex.eq_of_forall_integral_eq (h : IsChoquetSimplex K)
    (hK : IsCompact K) (hKc : Convex ℝ K) {μ ν : Measure K} [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] [ν.InnerRegularCompactLTTop] (huniv : μ univ = ν univ)
    (hμν : ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂μ = ∫ y, φ y ∂ν)
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0)
    (hν : ν {y : K | y.val ∉ K.extremePoints ℝ} = 0) : μ = ν := by
  have : T2Space V := SeparatingDual.t2Space (R := ℝ)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : IsFiniteMeasure ν := ⟨huniv ▸ measure_lt_top μ univ⟩
  exact eq_of_choquetLE_of_choquetLE hK hKc (h.choquetLE_of_forall_integral_eq hK huniv hμν hν)
    (h.choquetLE_of_forall_integral_eq hK huniv.symm (fun φ ↦ (hμν φ).symm) hμ)

end Comparison

section Converse

/-- The finite measure `μ` on `K` is carried by the extreme points and represents the point `p` of
`V × ℝ`: its mass is `p.2`, and the integral of a continuous linear functional is its value at
`p.1`. -/
private structure Represents (μ : Measure K) (p : V × ℝ) : Prop where
  isFiniteMeasure : IsFiniteMeasure μ
  null : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0
  mass : μ.real univ = p.2
  integral (φ : StrongDual ℝ V) : ∫ y, φ y ∂μ = φ p.1

variable [OpensMeasurableSpace K] {μ ν : Measure K} {p q : V × ℝ}

private theorem Represents.add (hK : IsCompact K) (hμ : Represents μ p) (hν : Represents ν q) :
    Represents (μ + ν) (p + q) := by
  have := hμ.isFiniteMeasure
  have := hν.isFiniteMeasure
  refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
  · rw [add_apply, hμ.null, hν.null, add_zero]
  · rw [measureReal_add_apply, hμ.mass, hν.mass, Prod.snd_add]
  · rw [integral_add_measure (hK.integrable_strongDual μ φ) (hK.integrable_strongDual ν φ),
      hμ.integral, hν.integral, Prod.fst_add, map_add]

private theorem Represents.sub (hK : IsCompact K) (hμ : Represents μ p) (hν : Represents ν q)
    (hle : μ ≤ ν) : Represents (ν - μ) (q - p) := by
  have := hμ.isFiniteMeasure
  have := hν.isFiniteMeasure
  have hadd : ν - μ + μ = ν := Measure.sub_add_cancel_of_le hle
  refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
  · exact le_antisymm ((Measure.sub_le _).trans hν.null.le) zero_le
  · have h := hν.mass
    rw [← hadd, measureReal_add_apply, hμ.mass] at h
    rw [Prod.snd_sub, ← h, add_sub_cancel_right]
  · have h := hν.integral φ
    rw [← hadd, integral_add_measure (hK.integrable_strongDual _ φ)
      (hK.integrable_strongDual μ φ), hμ.integral] at h
    rw [Prod.fst_sub, map_sub, ← h, add_sub_cancel_right]

omit [OpensMeasurableSpace K] in
private theorem Represents.smul (hμ : Represents μ p) {t : ℝ} (ht : 0 ≤ t) :
    Represents (ENNReal.ofReal t • μ) (t • p) := by
  have := hμ.isFiniteMeasure
  refine ⟨Measure.smul_finite μ ENNReal.ofReal_ne_top, ?_, ?_, fun φ ↦ ?_⟩
  · rw [smul_apply, hμ.null, smul_zero]
  · rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal ht, hμ.mass, Prod.smul_snd,
      smul_eq_mul]
  · rw [integral_smul_measure, ENNReal.toReal_ofReal ht, hμ.integral, Prod.smul_fst, map_smul]

private theorem Represents.mem_coneOver [SeparatingDual ℝ V] (hK : IsCompact K) (hKc : Convex ℝ K)
    (hne : K.Nonempty) (hμ : Represents μ p) : p ∈ coneOver K := by
  have := hμ.isFiniteMeasure
  obtain ⟨v, hv, hvφ⟩ := hK.exists_mk_mem_coneOver_forall_apply_eq_integral hKc hne μ
  have h : v = p.1 := (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦
    (hvφ φ).trans (hμ.integral φ)
  rwa [h, hμ.mass] at hv

/-- The hypothesis of the converse: every point of `K` is the barycenter of exactly one probability
measure carried by the extreme points. -/
private def UniquelyRepresented (K : Set V) [MeasurableSpace K] : Prop :=
  ∀ x ∈ K, ∃! μ : Measure K, IsProbabilityMeasure μ ∧
    μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 ∧ ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂μ = φ x

omit [OpensMeasurableSpace K] in
private theorem UniquelyRepresented.exists_represents (h : UniquelyRepresented K)
    (hp : p ∈ coneOver K) : ∃ μ : Measure K, Represents μ p := by
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_coneOver_iff.1 hp
  obtain ⟨μ, ⟨hμ, hnull, hint⟩, -⟩ := h x hx
  have hμx : Represents μ (x, 1) := ⟨inferInstance, hnull, probReal_univ, hint⟩
  exact ⟨_, by simpa using hμx.smul ht⟩

omit [OpensMeasurableSpace K] in
private theorem UniquelyRepresented.eq (h : UniquelyRepresented K) (hp : p ∈ coneOver K)
    (hμ : Represents μ p) (hν : Represents ν p) : μ = ν := by
  obtain ⟨t, ht, x, hx, rfl⟩ := mem_coneOver_iff.1 hp
  have := hμ.isFiniteMeasure
  have := hν.isFiniteMeasure
  rcases ht.eq_or_lt with rfl | ht
  · rw [Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 hμ.mass),
      Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 hν.mass)]
  -- After division by `t` both measures are probability measures representing `x`.
  have hprob {σ : Measure K} (hσ : Represents σ (t • x, t)) :
      IsProbabilityMeasure (ENNReal.ofReal t⁻¹ • σ) ∧
        (ENNReal.ofReal t⁻¹ • σ) {y : K | y.val ∉ K.extremePoints ℝ} = 0 ∧
        ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂(ENNReal.ofReal t⁻¹ • σ) = φ x := by
    have h' := hσ.smul (inv_nonneg.2 ht.le)
    rw [Prod.smul_mk, inv_smul_smul₀ ht.ne', smul_eq_mul, inv_mul_cancel₀ ht.ne'] at h'
    have := h'.isFiniteMeasure
    exact ⟨isProbabilityMeasure_iff_real.2 h'.mass, h'.null, h'.integral⟩
  have h' := (h x hx).unique (hprob hμ) (hprob hν)
  have hcancel (σ : Measure K) : ENNReal.ofReal t • ENNReal.ofReal t⁻¹ • σ = σ := by
    rw [smul_smul, ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, one_smul]
  rw [← hcancel μ, h', hcancel ν]

private theorem UniquelyRepresented.le (h : UniquelyRepresented K) (hK : IsCompact K)
    (hμ : Represents μ p) (hν : Represents ν q) (hq : q ∈ coneOver K) (hpq : q - p ∈ coneOver K) :
    μ ≤ ν := by
  obtain ⟨σ, hσ⟩ := h.exists_represents hpq
  have hadd : Represents (μ + σ) q := by simpa using hμ.add hK hσ
  rw [h.eq hq hν hadd]
  exact Measure.le_add_right le_rfl

/-- **Existence and uniqueness of representing measures imply that the set is a simplex**
(Choquet–Meyer, converse half). Let `K` be a compact convex set in a space whose continuous linear
functionals separate points. If every point of `K` is the barycenter of exactly one probability
measure carried by the extreme points, then `K` is a Choquet simplex. -/
theorem isChoquetSimplex_of_forall_existsUnique [SeparatingDual ℝ V] (hK : IsCompact K)
    (hKc : Convex ℝ K)
    (h : ∀ x ∈ K, ∃! μ : Measure K, IsProbabilityMeasure μ ∧
      μ {y : K | y.val ∉ K.extremePoints ℝ} = 0 ∧ ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂μ = φ x) :
    IsChoquetSimplex K := by
  replace h : UniquelyRepresented K := h
  refine isChoquetSimplex_iff.2 fun a ha b hb ↦ ?_
  have hne := coneOver_nonempty_iff.1 ⟨a, ha⟩
  obtain ⟨μ, hμ⟩ := h.exists_represents ha
  obtain ⟨ν, hν⟩ := h.exists_represents hb
  -- The least upper bound is the point represented by the supremum of the two measures.
  have hsup : μ ⊔ ν ≤ μ + ν :=
    sup_le (Measure.le_add_right le_rfl) (Measure.le_add_left le_rfl)
  have hadd := hμ.add hK hν
  have := hadd.isFiniteMeasure
  have := isFiniteMeasure_of_le _ hsup
  obtain ⟨v, hv, hvφ⟩ := hK.exists_mk_mem_coneOver_forall_apply_eq_integral hKc hne (μ ⊔ ν)
  have hc : Represents (μ ⊔ ν) (v, (μ ⊔ ν).real univ) :=
    ⟨this, le_antisymm ((hsup _).trans hadd.null.le) zero_le, rfl, fun φ ↦ (hvφ φ).symm⟩
  refine ⟨_, hv, (hμ.sub hK hc le_sup_left).mem_coneOver hK hKc hne,
    (hν.sub hK hc le_sup_right).mem_coneOver hK hKc hne, fun d hd hda hdb ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := h.exists_represents hd
  exact (hc.sub hK hδ (sup_le (h.le hK hμ hδ hd hda) (h.le hK hν hδ hd hdb))).mem_coneOver
    hK hKc hne

end Converse

end TauCeti
