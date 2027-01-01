/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.LocalDependence
public import TauCeti.Probability.Independence.DependencyGraph
import TauCeti.Algebra.BigOperators.Finset.SumComm
import TauCeti.Algebra.Order.BigOperators.Sum.Neighbourhood
import TauCeti.Algebra.Order.Chebyshev
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# Normal approximation of sums with a dependency graph

Let `X : ι → Ω → ℝ` be a finite family of centred random variables with finite fourth moments
and a dependency graph `N` (`TauCeti.Probability.IsDependencyGraph`) whose neighbourhoods have at
most `D` elements, and let `s² = Var(∑ᵢ Xᵢ) > 0`. Then the law of `s⁻¹ ∑ᵢ Xᵢ` is within

  `D² s⁻³ ∑ᵢ E|Xᵢ|³ + 4 D^(3/2) (√π s²)⁻¹ (∑ᵢ E Xᵢ⁴)^(1/2)`

of the standard normal law in the `1`-Wasserstein distance.

This follows from the bound `wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods` in terms of
`T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`, whose hypothesis is the independence of each `Xᵢ` from the variables
outside `N i`, once its two terms are bounded by the moments:

* `∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] ≤ D² ∑ᵢ E|Xᵢ|³`, which needs only that the neighbourhoods are
  symmetric and have at most `D` elements;
* `Var T ≤ 4 D³ ∑ᵢ E Xᵢ⁴`. Here the full dependency graph property is used: the products
  `Xᵢ Xⱼ` and `Xₖ Xₗ` are independent unless `k` or `l` lies in `N i ∪ N j`, and this leaves at
  most `4 D²` correlated pairs `(k, l)` for each pair `(i, j)`.

The independence of each `Xᵢ` from the variables outside its neighbourhood alone does not give
the bound on `Var T`.

## Main results

* `TauCeti.Probability.sum_integral_abs_mul_sum_sq_le`: the bound on the first term;
* `TauCeti.Probability.IsDependencyGraph.variance_sum_mul_sum_le`: the bound on `Var T`;
* `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph`: the normal approximation;
* `TauCeti.Probability.wassersteinEDist_le_of_measurable_Icc`: its case of `m`-dependent
  sequences, functions of the sliding windows `Y i, …, Y (i + m)` of an independent sequence, with
  `D = 2m + 1`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Theorem 3.5
  and its proof, pp. 12–15.
* S. Chatterjee, *A short survey of Stein's method*, arXiv:1404.1392v1: dependency graphs, p. 5.
-/

public section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → ℝ} {N : ι → Finset ι}

/-- **The first term of the dependency-graph bound.** If the neighbourhoods `N i` are symmetric
and have at most `D` elements, and each `X i` has a finite third moment, then
`∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] ≤ D² ∑ᵢ E|Xᵢ|³`. -/
theorem sum_integral_abs_mul_sum_sq_le [Fintype ι] [IsFiniteMeasure P] (hX : ∀ i, MemLp (X i) 3 P)
    (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) :
    ∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P ≤ (D : ℝ) ^ 2 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P := by
  have hc (i : ι) : Integrable (fun ω ↦ |X i ω| ^ 3) P := by
    simpa using (hX i).integrable_norm_pow' (p := 3)
  have hint (i : ι) : ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P ≤
      (D : ℝ) ^ 2 / 3 * ∫ ω, |X i ω| ^ 3 ∂P + 2 * D / 3 * ∑ j ∈ N i, ∫ ω, |X j ω| ^ 3 ∂P := by
    rw [← integral_const_mul, ← integral_finsetSum _ fun j _ ↦ hc j, ← integral_const_mul,
      ← integral_add ((hc i).const_mul _) ((integrable_finsetSum _ fun j _ ↦ hc j).const_mul _)]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity)
      (((hc i).const_mul _).add ((integrable_finsetSum _ fun j _ ↦ hc j).const_mul _))
      (.of_forall fun ω ↦ ?_)
    have hD' : ((N i).card : ℝ) ≤ D := by exact_mod_cast hD i
    calc |X i ω| * (∑ j ∈ N i, X j ω) ^ 2
        ≤ (N i).card * (((N i).card * |X i ω| ^ 3 + 2 * ∑ j ∈ N i, |X j ω| ^ 3) / 3) :=
          abs_mul_sq_sum_le (X i ω) (N i) (X · ω)
      _ ≤ D * ((D * |X i ω| ^ 3 + 2 * ∑ j ∈ N i, |X j ω| ^ 3) / 3) := by gcongr
      _ = _ := by ring
  calc ∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P
      ≤ ∑ i, ((D : ℝ) ^ 2 / 3 * ∫ ω, |X i ω| ^ 3 ∂P +
          2 * D / 3 * ∑ j ∈ N i, ∫ ω, |X j ω| ^ 3 ∂P) := Finset.sum_le_sum fun i _ ↦ hint i
    _ = (D : ℝ) ^ 2 / 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
          2 * D / 3 * ∑ j, ((N j).card : ℝ) * ∫ ω, |X j ω| ^ 3 ∂P := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_sum_eq_sum_card_nsmul_of_symm hN]
        simp
    _ ≤ (D : ℝ) ^ 2 / 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
          2 * D / 3 * ∑ j, (D : ℝ) * ∫ ω, |X j ω| ^ 3 ∂P := by
        gcongr with j
        exact_mod_cast hD j
    _ = _ := by rw [← Finset.mul_sum]; ring

section Pairs

variable [DecidableEq ι]

/-- The pairs `(k, l)` with `k` or `l` in `N i ∪ N j`, for `p = (i, j)`. Under a dependency graph,
these contain every pair `(k, l)` with `l ∈ N k` whose product `Xₖ Xₗ` may be correlated with
`Xᵢ Xⱼ`. -/
private def pairNeighbourhood (N : ι → Finset ι) (p : ι × ι) : Finset (ι × ι) :=
  ((N p.1 ∪ N p.2).biUnion fun k ↦ (N k).image (k, ·)) ∪
    ((N p.1 ∪ N p.2).biUnion fun l ↦ (N l).image (·, l))

/-- With neighbourhoods of at most `D` elements, `pairNeighbourhood N p` has at most `4 D²`
elements. -/
private theorem card_pairNeighbourhood_le {D : ℕ} (hD : ∀ i, (N i).card ≤ D) (p : ι × ι) :
    (pairNeighbourhood N p).card ≤ 4 * D ^ 2 := by
  have hM : (N p.1 ∪ N p.2).card ≤ 2 * D :=
    (Finset.card_union_le _ _).trans (by linarith [hD p.1, hD p.2])
  have hB (g : ι → ι → ι × ι) : ((N p.1 ∪ N p.2).biUnion fun k ↦ (N k).image (g k)).card ≤
      2 * D * D :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun k _ ↦
      Finset.card_image_le.trans (hD k)).trans (by simpa using Nat.mul_le_mul_right D hM)
  exact (Finset.card_union_le _ _).trans <|
    (Nat.add_le_add (hB fun k ↦ (k, ·)) (hB fun l ↦ (·, l))).trans (by nlinarith)

/-- Under a dependency graph, `Xᵢ Xⱼ` and `Xₖ Xₗ` are uncorrelated when `l ∈ N k` and `(k, l)`
lies outside `pairNeighbourhood N (i, j)`. -/
private theorem IsDependencyGraph.covariance_mul_eq_zero
    (hN : IsDependencyGraph P X N) (hX : ∀ i, MemLp (X i) 4 P) {p q : ι × ι}
    (hq : q.2 ∈ N q.1) (hqt : q ∉ pairNeighbourhood N p) :
    cov[fun ω ↦ X p.1 ω * X p.2 ω, fun ω ↦ X q.1 ω * X q.2 ω; P] = 0 := by
  have h1 : q.1 ∉ N p.1 ∪ N p.2 := fun h ↦ hqt <| Finset.mem_union_left _ <|
    Finset.mem_biUnion.2 ⟨q.1, h, Finset.mem_image.2 ⟨q.2, hq, rfl⟩⟩
  have h2 : q.2 ∉ N p.1 ∪ N p.2 := fun h ↦ hqt <| Finset.mem_union_right _ <|
    Finset.mem_biUnion.2 ⟨q.2, h, Finset.mem_image.2 ⟨q.1, (hN.mem_comm _ _).1 hq, rfl⟩⟩
  have hAB : ∀ a ∈ ({p.1, p.2} : Finset ι), ∀ b ∈ ({q.1, q.2} : Finset ι), b ∉ N a := by
    intro a ha b hb hba
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases hb with rfl | rfl <;> rcases ha with rfl | rfl <;> simp_all
  -- the two products are functions of the independent subfamilies indexed by `{i, j}`, `{k, l}`
  refine IndepFun.covariance_eq_zero ?_ ((hX p.1).mul (hX p.2) (r := 2))
    ((hX q.1).mul (hX q.2) (r := 2))
  exact (hN.indepFun _ _ hAB).comp
    (φ := fun z : ({p.1, p.2} : Finset ι) → ℝ ↦ z ⟨p.1, by simp⟩ * z ⟨p.2, by simp⟩)
    (ψ := fun z : ({q.1, q.2} : Finset ι) → ℝ ↦ z ⟨q.1, by simp⟩ * z ⟨q.2, by simp⟩)
    (by fun_prop) (by fun_prop)

end Pairs

namespace IsDependencyGraph

/-- **The variance term of the dependency-graph bound.** If `N` is a dependency graph of a family
with finite fourth moments whose neighbourhoods have at most `D` elements, then
`T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ` has `Var T ≤ 4 D³ ∑ᵢ E Xᵢ⁴`. -/
theorem variance_sum_mul_sum_le [Fintype ι] [IsProbabilityMeasure P] (hN : IsDependencyGraph P X N)
    (hX : ∀ i, MemLp (X i) 4 P) {D : ℕ} (hD : ∀ i, (N i).card ≤ D) :
    variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ N i, X j ω) P ≤
      4 * (D : ℝ) ^ 3 * ∑ i, ∫ ω, X i ω ^ 4 ∂P := by
  classical
  -- `T` is the sum of `Xᵢ Xⱼ` over the set `E` of pairs `(i, j)` with `j ∈ N i`
  set E : Finset (ι × ι) := Finset.univ.filter fun q ↦ q.2 ∈ N q.1 with hE
  have hT : (fun ω ↦ ∑ i, X i ω * ∑ j ∈ N i, X j ω) =
      fun ω ↦ ∑ q ∈ E, X q.1 ω * X q.2 ω := by
    ext ω
    rw [Finset.sum_finset_product E Finset.univ N (by simp [hE])]
    simp [Finset.mul_sum]
  -- `Var (Xᵢ Xⱼ) ≤ E[Xᵢ² Xⱼ²] ≤ (E Xᵢ⁴ + E Xⱼ⁴) / 2`
  have h4 (i : ι) : Integrable (fun ω ↦ X i ω ^ 4) P :=
    (hX i).integrable_pow_four
  have hY (q : ι × ι) : MemLp (fun ω ↦ X q.1 ω * X q.2 ω) 2 P := (hX q.1).mul (hX q.2) (r := 2)
  have hvar (q : ι × ι) : variance (fun ω ↦ X q.1 ω * X q.2 ω) P ≤
      ((∫ ω, X q.1 ω ^ 4 ∂P) + ∫ ω, X q.2 ω ^ 4 ∂P) / 2 := by
    refine (variance_le_expectation_sq (hY q).aestronglyMeasurable).trans ?_
    rw [← integral_add (h4 q.1) (h4 q.2), ← integral_div]
    refine integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _)
      (((h4 q.1).add (h4 q.2)).div_const _) (.of_forall fun ω ↦ ?_)
    simp only [Pi.pow_apply]
    nlinarith [sq_nonneg (X q.1 ω ^ 2 - X q.2 ω ^ 2)]
  -- the products are uncorrelated outside `pairNeighbourhood N p`, which has `≤ 4 D²` elements
  rw [hT]
  calc variance (fun ω ↦ ∑ q ∈ E, X q.1 ω * X q.2 ω) P
      ≤ ∑ q ∈ E, ((pairNeighbourhood N q).card : ℝ) * variance (fun ω ↦ X q.1 ω * X q.2 ω) P :=
        variance_sum_le_sum_card_mul_variance (fun q _ ↦ hY q) _
          fun p _ q hq hqt ↦ hN.covariance_mul_eq_zero hX (Finset.mem_filter.1 hq).2 hqt
    _ ≤ ∑ q ∈ E, 4 * (D : ℝ) ^ 2 * (((∫ ω, X q.1 ω ^ 4 ∂P) + ∫ ω, X q.2 ω ^ 4 ∂P) / 2) :=
        Finset.sum_le_sum fun q _ ↦ mul_le_mul (by exact_mod_cast card_pairNeighbourhood_le hD q)
          (hvar q) (variance_nonneg _ _) (by positivity)
    _ = 2 * (D : ℝ) ^ 2 * ∑ q ∈ E, ((∫ ω, X q.1 ω ^ 4 ∂P) + ∫ ω, X q.2 ω ^ 4 ∂P) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * (D : ℝ) ^ 2 * (2 * D * ∑ i, ∫ ω, X i ω ^ 4 ∂P) := by
        gcongr
        rw [Finset.sum_finset_product E Finset.univ N (by simp [hE])]
        exact Finset.sum_sum_add_le_of_symm (a := fun i ↦ ∫ ω, X i ω ^ 4 ∂P) hN.mem_comm hD
          fun i ↦ integral_nonneg fun ω ↦ by positivity
    _ = _ := by ring

end IsDependencyGraph

/-- **Normal approximation with a dependency graph.** Let `X : ι → Ω → ℝ` be a finite family of
centred random variables with finite fourth moments and a dependency graph `N` whose
neighbourhoods have at most `D` elements, and let `Var(∑ᵢ Xᵢ) = s²` with `s > 0`. Then the law of
`s⁻¹ ∑ᵢ Xᵢ` is within `D² s⁻³ ∑ᵢ E|Xᵢ|³ + 4 D^(3/2) (√π s²)⁻¹ (∑ᵢ E Xᵢ⁴)^(1/2)` of the standard
normal law in the `1`-Wasserstein distance. This is Ross's Theorem 3.5, with the constant `4` in
place of `√26`, for dependency graphs. -/
theorem wassersteinEDist_le_of_isDependencyGraph [Fintype ι] [IsProbabilityMeasure P]
    (hN : IsDependencyGraph P X N) (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0)
    {s : ℝ} (hs : 0 < s) (hvar : variance (fun ω ↦ ∑ i, X i ω) P = s ^ 2)
    {D : ℕ} (hD : ∀ i, (N i).card ≤ D) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 / s ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
        4 * (D : ℝ) ^ (3 / 2 : ℝ) / (√π * s ^ 2) * √(∑ i, ∫ ω, X i ω ^ 4 ∂P)) := by
  refine (wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods hX hc hN.indepFun_compl hs
    hvar).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := sum_integral_abs_mul_sum_sq_le (fun i ↦ (hX i).mono_exponent (by norm_num))
    hN.mem_comm hD
  have h2 := hN.variance_sum_mul_sum_le hX hD
  set A := ∑ i, ∫ ω, X i ω ^ 4 ∂P
  set V := variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ N i, X j ω) P
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ by positivity
  -- `√(2/π) √V ≤ √(2/π) √(4 D³ A) = √(8 D³ A / π) ≤ 4 D^(3/2) √A / √π`
  have hsq : √(2 / π) * √V ≤ 4 * (D : ℝ) ^ (3 / 2 : ℝ) / √π * √A := by
    have hD32 : ((D : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (D : ℝ) ^ 3 := by
      rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg D)]
      norm_num
    have := pi_pos
    rw [← sqrt_mul (by positivity), sqrt_le_left (by positivity)]
    simp only [mul_pow, div_pow, sq_sqrt pi_pos.le, sq_sqrt hA, hD32]
    calc 2 / π * V ≤ 2 / π * (4 * D ^ 3 * A) := by gcongr
      _ = 8 * ((D : ℝ) ^ 3 * A) / π := by ring
      _ ≤ 16 * ((D : ℝ) ^ 3 * A) / π := by
        have := mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) D) 3) hA
        gcongr
        norm_num
      _ = 4 ^ 2 * (D : ℝ) ^ 3 / π * A := by ring
  calc (∑ i, ∫ ω, |X i ω| * (∑ j ∈ N i, X j ω) ^ 2 ∂P) / s ^ 3 + √(2 / π) * √V / s ^ 2
      ≤ (D : ℝ) ^ 2 * (∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / s ^ 3 +
          4 * (D : ℝ) ^ (3 / 2 : ℝ) / √π * √A / s ^ 2 := by gcongr
    _ = _ := by
      field_simp

/-- **Normal approximation for `m`-dependent sequences.** Let `Y v`, `v : ℕ`, be independent
random variables, almost everywhere measurable, and let each `X i`, `i : Fin n`, be a centred
random variable with a finite fourth moment that is measurable with respect to the window
`Y i, …, Y (i + m)`, for instance `X i = gᵢ(Y i, …, Y (i + m))` with `gᵢ` measurable. If
`Var(∑ᵢ Xᵢ) = s²` with `s > 0`, then the law of `s⁻¹ ∑ᵢ Xᵢ` is within
`(2m + 1)² s⁻³ ∑ᵢ E|Xᵢ|³ + 4 (2m + 1)^(3/2) (√π s²)⁻¹ (∑ᵢ E Xᵢ⁴)^(1/2)`
of the standard normal law in the `1`-Wasserstein distance. The indices at distance at most `m`
form a dependency graph (`TauCeti.Probability.isDependencyGraph_of_measurable_Icc`) whose
neighbourhoods have at most `2m + 1` elements. -/
theorem wassersteinEDist_le_of_measurable_Icc {n m : ℕ}
    {β : ℕ → Type*} [∀ v, MeasurableSpace (β v)] {Y : ∀ v, Ω → β v}
    (hY : ∀ v, AEMeasurable (Y v) P) (hind : iIndepFun Y P) {X : Fin n → Ω → ℝ}
    (hXY : ∀ i : Fin n, Measurable[⨆ v ∈ Finset.Icc (i : ℕ) (i + m),
      MeasurableSpace.comap (Y v) inferInstance] (X i))
    (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0) {s : ℝ} (hs : 0 < s)
    (hvar : variance (fun ω ↦ ∑ i, X i ω) P = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((2 * m + 1 : ℝ) ^ 2 / s ^ 3 * ∑ i, ∫ ω, |X i ω| ^ 3 ∂P +
        4 * (2 * m + 1 : ℝ) ^ (3 / 2 : ℝ) / (√π * s ^ 2) * √(∑ i, ∫ ω, X i ω ^ 4 ∂P)) := by
  have := hind.isProbabilityMeasure
  -- the indices at distance at most `m` from `i` lie in `{i - m, …, i + m}`
  have hD (i : Fin n) : (Finset.univ.filter fun j : Fin n ↦
      (j : ℕ) ≤ (i : ℕ) + m ∧ (i : ℕ) ≤ (j : ℕ) + m).card ≤ 2 * m + 1 := by
    calc _ ≤ (Finset.Icc ((i : ℕ) - m) ((i : ℕ) + m)).card :=
          Finset.card_le_card_of_injOn Fin.val
            (fun j hj ↦ by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Icc] at hj ⊢
              omega)
            Fin.val_injective.injOn
      _ ≤ 2 * m + 1 := by rw [Nat.card_Icc]; omega
  have h := wassersteinEDist_le_of_isDependencyGraph
    (isDependencyGraph_of_measurable_Icc Y hY hind X hXY) hX hc hs hvar hD
  exact_mod_cast h

end TauCeti.Probability
