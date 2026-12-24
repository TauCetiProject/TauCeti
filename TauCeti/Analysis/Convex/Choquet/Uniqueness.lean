/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Choquet.Simplex
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Convex.Approximation
import TauCeti.Analysis.Convex.Choquet.Barycenter
import TauCeti.Analysis.Convex.KreinMilman
import TauCeti.MeasureTheory.Function.MeasurableSelection
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext

/-!
# Uniqueness of representing measures and Choquet simplices

Let `K` be a compact convex set in a real topological vector space `V`. A probability measure `μ` on
`K` represents the point `x` if `φ x = ∫ φ dμ` for every continuous linear functional `φ`. This file
relates Choquet simplices (`TauCeti.IsChoquetSimplex`) to the uniqueness of the representing
measures carried by the extreme points of `K`.

* If `V` is a locally convex Hausdorff space, `K` is metrizable and `K` is a Choquet simplex, then
  each point of `K` is represented by at most one probability measure carried by the extreme points.
* If the continuous linear functionals separate the points of `V` and each point of `K` is
  represented by exactly one probability measure carried by the extreme points, then `K` is a
  Choquet simplex. Neither local convexity nor metrizability is assumed.

That every point of a metrizable compact convex set is represented by some probability measure
carried by the extreme points is Choquet's theorem. It is not proved here, and the first statement
does not assert it.

A measure `μ` on `K` is carried by the extreme points if
`μ {y : K | y.val ∉ K.extremePoints ℝ} = 0`.

## Main results

* `TauCeti.IsChoquetSimplex.eq_of_forall_integral_eq`: on a metrizable compact Choquet simplex, two
  finite measures carried by the extreme points with the same mass and the same integrals of
  continuous linear functionals are equal.
* `TauCeti.isChoquetSimplex_of_forall_existsUnique`: existence and uniqueness of the representing
  measures carried by the extreme points imply that `K` is a Choquet simplex.
* `TauCeti.IsChoquetSimplex.integral_le_integral_of_convexOn`: on a compact Choquet simplex, a
  finite measure carried by the extreme points gives a continuous convex function at least the
  integral that any other finite measure with the same mass and the same integrals of continuous
  linear functionals gives it.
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
  have h0 : μ.real univ ≠ 0 := measureReal_univ_ne_zero
  rw [map_smul, hx φ, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def, smul_smul,
    mul_inv_cancel₀ h0, one_smul]

/-- For a measurable `p` with values in `Fin n` and integrable functions `F i`, the function
`y ↦ F (p y) y` is integrable. -/
private theorem integrable_selection {X : Type*} [MeasurableSpace X] {n : ℕ} {p : X → Fin n}
    (hp : Measurable p) {μ : Measure X} {F : Fin n → X → ℝ} (hF : ∀ i, Integrable (F i) μ) :
    Integrable (fun y ↦ F (p y) y) μ := by
  have h : (fun y ↦ F (p y) y) = fun y ↦ ∑ i, (p ⁻¹' {i}).indicator (F i) y := by
    funext y
    classical
    rw [Finset.sum_eq_single (p y)
      (fun i _ hi ↦ indicator_of_notMem (s := p ⁻¹' {i}) (Ne.symm hi) _)
      fun h ↦ (h (Finset.mem_univ _)).elim]
    exact (indicator_of_mem rfl _).symm
  rw [h]
  exact integrable_finsetSum _ fun i _ ↦ (hF i).indicator (hp (measurableSet_singleton i))

/-- The integral of `y ↦ F (p y) y`, for a measurable `p` with values in `Fin n`, is the sum of the
integrals of `F i` over the fibres of `p`. -/
private theorem integral_selection {X : Type*} [MeasurableSpace X] {n : ℕ} {p : X → Fin n}
    (hp : Measurable p) {μ : Measure X} {F : Fin n → X → ℝ} (hF : ∀ i, Integrable (F i) μ) :
    ∫ y, F (p y) y ∂μ = ∑ i, ∫ y in p ⁻¹' {i}, F i y ∂μ := by
  rw [← setIntegral_univ, ← preimage_univ (f := p), ← iUnion_of_singleton, preimage_iUnion,
    integral_iUnion_fintype (fun i ↦ hp (measurableSet_singleton i))
      (fun i j hij ↦ Disjoint.preimage p (by simpa using hij))
      fun _ ↦ (integrable_selection hp hF).integrableOn]
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun (hp (measurableSet_singleton i)) ?_
  rintro y rfl
  rfl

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
      integral_selection hp (F := fun _ y ↦ φ y) fun _ ↦ hK.integrable_strongDual μ φ]
    exact Finset.sum_congr rfl fun i _ ↦ huφ i φ
  · have h := integral_selection hp (μ := μ) (F := fun _ _ ↦ 1) fun _ ↦ integrable_const _
    simpa [Prod.snd_sum] using h.symm
  · rw [integral_add (hK.integrable_strongDual _ φ) (integrable_const c), huφ i φ,
      integral_const, smul_eq_mul, mul_comm]

private theorem integrable_affine (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (a : StrongDual ℝ V × ℝ) : Integrable (fun y : K ↦ a.1 y + a.2) μ :=
  (hK.integrable_strongDual μ a.1).add (integrable_const a.2)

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
      = ∑ i, ((a i).1 (u i).1 + (a i).2 * (u i).2) := by
        rw [integral_selection hp (F := fun i y ↦ (a i).1 y + (a i).2)
          fun i ↦ integrable_affine hK ν (a i)]
        exact Finset.sum_congr rfl fun i _ ↦ hu i _ _
    _ = ∑ i, ∑ j, ((a i).1 (z i j).1 + (a i).2 * (z i j).2) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← hzu i hi, Prod.fst_sum, Prod.snd_sum, map_sum, Finset.mul_sum,
          Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ j, ((b j).1 (z i j).1 + (b j).2 * (z i j).2) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          add_mul_le_add_mul_of_mem_coneOver (f := (a i).1.toLinearMap)
            (g := (b j).1.toLinearMap) (hab i j) (hzK i hi j hj)
    _ = ∑ j, ∑ i, ((b j).1 (z i j).1 + (b j).2 * (z i j).2) := Finset.sum_comm
    _ = ∑ j, ((b j).1 (w j).1 + (b j).2 * (w j).2) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← hzw j hj, Prod.fst_sum, Prod.snd_sum, map_sum, Finset.mul_sum,
          Finset.sum_add_distrib]
    _ = ∫ y, ((b (q y)).1 y + (b (q y)).2) ∂μ := by
        rw [integral_selection hq (F := fun j y ↦ (b j).1 y + (b j).2)
          fun j ↦ integrable_affine hK μ (b j)]
        exact Finset.sum_congr rfl fun j _ ↦ (hw j _ _).symm

end Cone

section Comparison

/-- Let the open sets `U a`, `a ∈ S`, cover the compact set `C`. Then an index `a` with `y ∈ U a`
can be chosen for `y ∈ C` measurably and from finitely many values. For `y ∉ C` the choice is either
such an index or a given `a₀`. -/
private theorem exists_measurable_fin_selection {X α : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} (hC : IsCompact C)
    (hCm : MeasurableSet C) {S : Set α} {U : α → Set X} (hU : ∀ a ∈ S, IsOpen (U a))
    (hCU : ∀ y ∈ C, ∃ a ∈ S, y ∈ U a) (a₀ : α) :
    ∃ (n : ℕ) (a : Fin n → α) (p : X → Fin n), Measurable p ∧ (∀ i, a i = a₀ ∨ a i ∈ S) ∧
      ∀ y, y ∈ U (a (p y)) ∨ (a (p y) = a₀ ∧ y ∉ C) := by
  classical
  obtain ⟨t, htS, ht, hCt⟩ := hC.elim_finite_subcover_image hU
    (fun y hy ↦ by simpa using hCU y hy)
  have := ht.fintype
  let e := Fintype.equivFin (Option t)
  let F (i : Fin (Fintype.card (Option t))) : Set X := (e.symm i).elim Cᶜ fun a ↦ U a
  obtain ⟨p, hp, hpF⟩ := MeasureTheory.exists_measurable_mem_fin_cover (F := F)
    (fun i ↦ by
      rcases h : e.symm i with _ | a
      · simpa [F, h] using hCm.compl
      · simpa [F, h] using (hU a (htS a.property)).measurableSet)
    fun y ↦ by
      by_cases hy : y ∈ C
      · obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hCt hy)
        exact ⟨e (some ⟨a, ha⟩), by simpa [F] using hya⟩
      · exact ⟨e none, by simpa [F] using hy⟩
  refine ⟨_, fun i ↦ (e.symm i).elim a₀ Subtype.val, p, hp, fun i ↦ ?_, fun y ↦ ?_⟩
  · rcases h : e.symm i with _ | a
    · simp [h]
    · simpa [h] using Or.inr (htS a.property)
  · have h := hpF y
    rcases h' : e.symm (p y) with _ | a
    · right
      simpa [F, h'] using h
    · left
      simpa [F, h'] using h

variable [OpensMeasurableSpace K] {f : V → ℝ}

omit [AddCommGroup V] [Module ℝ V] in
private theorem integrable_of_continuousOn (hK : IsCompact K) (hf : ContinuousOn f K)
    (μ : Measure K) [IsFiniteMeasure μ] : Integrable (fun y : K ↦ f y) μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact (continuousOn_iff_continuous_domRestrict.1 hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]

/-- A continuous convex function on `K` has continuous affine minorants, chosen measurably from a
finite family, that differ from it by less than `ε`. -/
private theorem exists_minorant_selection (hK : IsCompact K) (hne : K.Nonempty)
    (hf : ConvexOn ℝ K f) (hfc : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (a : Fin m → StrongDual ℝ V × ℝ) (p : K → Fin m), Measurable p ∧
      (∀ i, ∀ x ∈ K, (a i).1 x + (a i).2 ≤ f x) ∧
      ∀ y : K, f y - ε < (a (p y)).1 y + (a (p y)).2 := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hmin (x : K) : ∃ a : StrongDual ℝ V × ℝ, (∀ y ∈ K, a.1 y + a.2 ≤ f y) ∧
      f x - ε < a.1 x + a.2 := by
    obtain ⟨l, c, hl, hlx⟩ := hf.exists_affine_le_of_lt (𝕜 := ℝ) x.property
      (sub_lt_self (f x) (half_pos hε)) hK.isClosed hfc.lowerSemicontinuousOn
    refine ⟨(l, c), fun y hy ↦ by simpa using hl ⟨y, hy⟩, ?_⟩
    have hlx' : l x + c = f x - ε / 2 := by simpa using hlx
    linarith
  obtain ⟨a₀, ha₀, -⟩ := hmin ⟨_, hne.some_mem⟩
  obtain ⟨m, a, p, hp, ha, hap⟩ := exists_measurable_fin_selection (X := K) isCompact_univ
    MeasurableSet.univ (S := {a : StrongDual ℝ V × ℝ | ∀ y ∈ K, a.1 y + a.2 ≤ f y})
    (U := fun a ↦ {y | f y - ε < a.1 y + a.2})
    (fun a _ ↦ isOpen_lt ((continuousOn_iff_continuous_domRestrict.1 hfc).sub continuous_const)
      ((a.1.continuous.comp continuous_subtypeVal).add_const _))
    (fun y _ ↦ hmin y) a₀
  exact ⟨m, a, p, hp, fun i ↦ (ha i).elim (fun h ↦ h ▸ ha₀) id,
    fun y ↦ (hap y).resolve_right fun h ↦ h.2 (mem_univ y)⟩

/-- A continuous function on `K` has continuous affine majorants, chosen measurably from a finite
family, that exceed it by less than `ε` off a set of measure at most `ε`, provided the measure is
carried by the extreme points. -/
private theorem exists_majorant_selection (hK : IsCompact K) (hKc : Convex ℝ K)
    (hfc : ContinuousOn f K) {M : ℝ} (hM : ∀ x ∈ K, f x ≤ M) (μ : Measure K) [IsFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → StrongDual ℝ V × ℝ) (q : K → Fin n) (C : Set K), Measurable q ∧
      (∀ j, ∀ x ∈ K, f x ≤ (a j).1 x + (a j).2) ∧ MeasurableSet C ∧ μ.real Cᶜ ≤ ε ∧
      ∀ y : K, (a (q y)).1 y + (a (q y)).2 < f y + ε ∨ (a (q y) = (0, M) ∧ y ∉ C) := by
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
    have : l y + c < f y + ε := by linarith
    exact this
  have hW : μ (⋃ a ∈ S, U a)ᶜ = 0 := measure_mono_null hcover hμ
  have hWm : MeasurableSet (⋃ a ∈ S, U a) := (isOpen_biUnion fun a _ ↦ hU a).measurableSet
  obtain ⟨C, hCW, hC, hμC⟩ := hWm.exists_isCompact_sdiff_lt (μ := μ)
    (measure_ne_top _ _) (ENNReal.ofReal_pos.2 hε).ne'
  have hCε : μ.real Cᶜ ≤ ε := by
    refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
    calc μ Cᶜ ≤ μ (Cᶜ ∩ ⋃ a ∈ S, U a) + μ (Cᶜ \ ⋃ a ∈ S, U a) := measure_le_inter_add_sdiff ..
      _ ≤ ENNReal.ofReal ε + 0 := by
        gcongr
        · rw [inter_comm, ← sdiff_eq]
          exact hμC.le
        · exact (measure_mono_null (by rw [sdiff_eq]; exact inter_subset_right) hW).le
      _ = ENNReal.ofReal ε := add_zero _
  obtain ⟨n, a, q, hq, ha, haq⟩ := exists_measurable_fin_selection hC hC.measurableSet
    (fun a _ ↦ hU a) (fun y hy ↦ by simpa using hCW hy) (0, M)
  exact ⟨n, a, q, C, hq, fun j ↦ (ha j).elim (fun h ↦ by simpa [h] using hM) id,
    hC.measurableSet, hCε, haq⟩

/-- The integral form of `exists_majorant_selection`, for a function with `|f| ≤ M` on `K`. -/
private theorem exists_majorant_selection_integral_le (hK : IsCompact K) (hKc : Convex ℝ K)
    (hfc : ContinuousOn f K) {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ x ∈ K, |f x| ≤ M) (μ : Measure K)
    [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → StrongDual ℝ V × ℝ) (q : K → Fin n), Measurable q ∧
      (∀ j, ∀ x ∈ K, f x ≤ (a j).1 x + (a j).2) ∧
      ∫ y, ((a (q y)).1 y + (a (q y)).2) ∂μ ≤ ∫ y, f y ∂μ + ε * (μ.real univ + 2 * M) := by
  obtain ⟨n, a, q, C, hq, ha, hC, hCε, haq⟩ := exists_majorant_selection hK hKc hfc
    (fun x hx ↦ (le_abs_self _).trans (hM x hx)) μ hμ hε
  refine ⟨n, a, q, hq, ha, ?_⟩
  have hfμ := integrable_of_continuousOn hK hfc μ
  have hint : Integrable (Cᶜ.indicator fun _ ↦ 2 * M) μ :=
    (integrable_const (2 * M)).indicator hC.compl
  have hpt (y : K) :
      (a (q y)).1 y + (a (q y)).2 ≤ f y + ε + Cᶜ.indicator (fun _ ↦ 2 * M) y := by
    rcases haq y with h | ⟨h, hy⟩
    · exact h.le.trans (le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ by positivity) y))
    · have h₁ : -M ≤ f y := (abs_le.1 (hM y y.property)).1
      rw [h, indicator_of_mem (show y ∈ Cᶜ from hy), zero_apply]
      linarith
  calc ∫ y, ((a (q y)).1 y + (a (q y)).2) ∂μ
      ≤ ∫ y, (f y + ε + Cᶜ.indicator (fun _ ↦ 2 * M) y) ∂μ :=
        integral_mono (integrable_selection hq (F := fun j y ↦ (a j).1 y + (a j).2)
          fun j ↦ integrable_affine hK μ (a j)) ((hfμ.add (integrable_const ε)).add hint) hpt
    _ = ∫ y, f y ∂μ + μ.real univ * ε + μ.real Cᶜ * (2 * M) := by
        have hfε : Integrable (fun y : K ↦ f y + ε) μ := hfμ.add (integrable_const ε)
        rw [integral_add hfε hint, integral_add hfμ (integrable_const ε),
          integral_indicator_const _ hC.compl, integral_const, smul_eq_mul, smul_eq_mul]
    _ ≤ ∫ y, f y ∂μ + ε * (μ.real univ + 2 * M) := by
        have h : μ.real Cᶜ * (2 * M) ≤ ε * (2 * M) := by gcongr
        linarith

/-- **Measures carried by the extreme points dominate on a simplex.** Let `K` be a compact convex
set that is a Choquet simplex, and let `μ` and `ν` be finite measures on `K` with the same mass and
the same integral of every continuous linear functional. If `μ` is carried by the extreme points,
then `∫ f dν ≤ ∫ f dμ` for every function `f` that is convex and continuous on `K`. In other words,
`μ` is the largest of these measures in the Choquet order. -/
theorem IsChoquetSimplex.integral_le_integral_of_convexOn (h : IsChoquetSimplex K)
    (hK : IsCompact K) (hKc : Convex ℝ K) {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.InnerRegularCompactLTTop] (huniv : ν univ = μ univ)
    (hνμ : ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂ν = ∫ y, φ y ∂μ)
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0) (hf : ConvexOn ℝ K f)
    (hfc : ContinuousOn f K) : ∫ y, f y ∂ν ≤ ∫ y, f y ∂μ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [Subsingleton.elim ν μ]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hfc
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ hne.some_mem)
  have hfν := integrable_of_continuousOn hK hfc ν
  set D : ℝ := ν.real univ + (μ.real univ + 2 * M)
  have hD : 0 ≤ D := by positivity
  -- The inequality holds up to `ε * D` for every `ε > 0`.
  have key (ε : ℝ) (hε : 0 < ε) : ∫ y, f y ∂ν ≤ ∫ y, f y ∂μ + ε * D := by
    obtain ⟨m, a, p, hp, ha, hap⟩ := exists_minorant_selection hK hne hf hfc hε
    obtain ⟨n, b, q, hq, hb, hbq⟩ :=
      exists_majorant_selection_integral_le hK hKc hfc hM₀ hM μ hμ hε
    have h₁ : ∫ y, (f y - ε) ∂ν ≤ ∫ y, ((a (p y)).1 y + (a (p y)).2) ∂ν :=
      integral_mono (hfν.sub (integrable_const ε))
        (integrable_selection hp (F := fun i y ↦ (a i).1 y + (a i).2)
          fun i ↦ integrable_affine hK ν (a i)) fun y ↦ (hap y).le
    have h₂ := h.integral_selection_le_integral_selection hK hKc hne huniv hνμ hp hq
      fun i j x hx ↦ (ha i x hx).trans (hb j x hx)
    rw [integral_sub hfν (integrable_const ε), integral_const, smul_eq_mul] at h₁
    linarith
  have hD₁ : 0 < D + 1 := add_pos_of_nonneg_of_pos hD one_pos
  refine le_of_forall_pos_le_add fun δ hδ ↦ (key (δ / (D + 1)) (div_pos hδ hD₁)).trans ?_
  have h₁ : δ / (D + 1) * D ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD₁]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le
  linarith

omit [OpensMeasurableSpace K] in
/-- **Uniqueness of representing measures on a simplex** (Choquet–Meyer). Let `K` be a compact
convex metrizable set that is a Choquet simplex. Two finite measures on `K` that are carried by the
extreme points, have the same mass and give the same integral to every continuous linear functional
are equal. In particular a point of `K` is the barycenter of at most one probability measure carried
by the extreme points. -/
theorem IsChoquetSimplex.eq_of_forall_integral_eq
    [TopologicalSpace.MetrizableSpace K] [BorelSpace K] (h : IsChoquetSimplex K) (hK : IsCompact K)
    (hKc : Convex ℝ K) {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (huniv : μ univ = ν univ)
    (hμν : ∀ φ : StrongDual ℝ V, ∫ y, φ y ∂μ = ∫ y, φ y ∂ν)
    (hμ : μ {y : K | y.val ∉ K.extremePoints ℝ} = 0)
    (hν : ν {y : K | y.val ∉ K.extremePoints ℝ} = 0) : μ = ν := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : PolishSpace K := by
    let := TopologicalSpace.metrizableSpaceMetric K
    infer_instance
  -- The functions `exp ∘ φ` are convex, separate points and are closed under multiplication.
  let S : Submonoid (BoundedContinuousFunction K ℝ) :=
    { carrier := {g | ∃ φ : StrongDual ℝ V, ∀ y : K, g y = Real.exp (φ y)}
      one_mem' := ⟨0, fun y ↦ by simp⟩
      mul_mem' := by
        rintro g₁ g₂ ⟨φ₁, h₁⟩ ⟨φ₂, h₂⟩
        exact ⟨φ₁ + φ₂, fun y ↦ by simp [h₁, h₂, Real.exp_add]⟩ }
  refine MeasureTheory.ext_of_forall_mem_submonoid_integral_eq_of_polish (S := S) ?_ ?_
  · intro x y hxy
    obtain ⟨φ, hφ⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) (Subtype.coe_ne_coe.2 hxy)
    let g : BoundedContinuousFunction K ℝ := .mkOfCompact
      ⟨fun y ↦ Real.exp (φ y), Real.continuous_exp.comp (φ.continuous.comp continuous_subtypeVal)⟩
    exact ⟨g, ⟨φ, fun _ ↦ rfl⟩, fun h ↦ hφ (Real.exp_injective h)⟩
  · rintro g ⟨φ, hg⟩
    have hconv : ConvexOn ℝ K fun x ↦ Real.exp (φ x) :=
      (convexOn_exp.comp_linearMap φ.toLinearMap).subset (subset_univ _) hKc
    have hcont : ContinuousOn (fun x ↦ Real.exp (φ x)) K :=
      (Real.continuous_exp.comp φ.continuous).continuousOn
    simp only [hg]
    exact le_antisymm
      (h.integral_le_integral_of_convexOn hK hKc huniv hμν hν hconv hcont)
      (h.integral_le_integral_of_convexOn hK hKc huniv.symm (fun φ ↦ (hμν φ).symm) hμ hconv hcont)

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

/-- **Uniqueness of representing measures characterises simplices** (Choquet–Meyer). Let `K` be a
compact convex set in a space whose continuous linear functionals separate points. If every point of
`K` is the barycenter of exactly one probability measure carried by the extreme points, then `K` is
a Choquet simplex. -/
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
