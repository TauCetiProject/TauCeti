/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BooleanModel
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Combinatorics.SimpleGraph.Ray
import TauCeti.MeasureTheory.MeasurableSpace.SimpleGraph
import TauCeti.Probability.Percolation.UpperBound
import TauCeti.Probability.PointProcess.Poisson.Existence
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Comparison of the Boolean model with bond percolation

In dimension `d ≥ 2` the Poisson Boolean model with balls of radius `r > 0` percolates with
positive probability at every intensity `z > log 3 * (max 2 √d / r) ^ d`. Its percolation threshold
is therefore finite; for `r = 1/2` this is `z_d ≤ log 3 * max 4 (2 √d) ^ d`.

The proof compares the model with bond percolation on a square lattice of spacing `r` in a
coordinate plane of `ℝ^d`. Around the midpoint of every lattice edge place the half-open cube of
side `s = r / max 2 √d`, and call the edge open when the cube contains a point of the process.
* The coordinates of two midpoints differ by multiples of `r / 2 ≥ s`, so the cubes are disjoint
  and the edges are open independently, with probability `1 - exp (-z s ^ d)`. For `z s ^ d > log 3`
  this exceeds `2/3`, and the origin has an infinite open cluster with positive probability.
* The midpoints of two edges with a common endpoint are at distance at most `r`, and the cubes have
  diameter at most `s √d ≤ r`, so points in the cubes of two such edges are at distance at most
  `2r`. The points in the cubes along an infinite open path thus form an infinite chain.

## Main results

* `TauCeti.Probability.IsPoissonPointProcess.measure_percolates_pos`: percolation with positive
  probability at intensities above the bound.
* `TauCeti.criticalIntensityAt_le_ofReal`, `TauCeti.criticalIntensity_le`: the upper bounds for the
  thresholds.
* `TauCeti.criticalIntensityAt_lt_top`, `TauCeti.criticalIntensity_lt_top`: the thresholds are
  finite in dimension at least two.

## References

* D. Dereudre, *Introduction to the theory of Gibbs point processes*, in D. Coupier (ed.),
  *Stochastic Geometry*, Lecture Notes in Mathematics 2237, Springer, 2019, pp. 181–229:
  Proposition 5.13, p. 206, for the finiteness of the threshold.
-/

public section

open MeasureTheory ProbabilityTheory Set
open SimpleGraph (ConnectedComponent exists_ray_of_infinite_reachable fromEdgeSet fromEdgeSet_adj
  measurable_fromEdgeSet mem_edgeSet)
open scoped ENNReal NNReal unitInterval

namespace TauCeti

variable {d : ℕ}

/-! ### Half-open cubes -/

/-- The half-open cube of side `s` with centre `c` in `ℝ^d`. -/
private noncomputable def icoCube (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' Set.pi univ fun k ↦ Ico (c k - s / 2) (c k + s / 2)

/-- Membership in a half-open cube, coordinate by coordinate. -/
private theorem mem_icoCube {c y : EuclideanSpace ℝ (Fin d)} {s : ℝ} :
    y ∈ icoCube c s ↔ ∀ k, c k - s / 2 ≤ y k ∧ y k < c k + s / 2 := by
  simp [icoCube]

/-- Half-open cubes are measurable. -/
private theorem measurableSet_icoCube (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    MeasurableSet (icoCube c s) :=
  (PiLp.volume_preserving_ofLp (Fin d)).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)

/-- A half-open cube of side `s` has volume `s ^ d`. -/
private theorem volume_icoCube (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    volume (icoCube c s) = ENNReal.ofReal s ^ d := by
  rw [icoCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- In positive dimension only half-open cubes of positive side have points. -/
private theorem pos_of_mem_icoCube (hd : 0 < d) {c y : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hy : y ∈ icoCube c s) : 0 < s := by
  have := mem_icoCube.1 hy ⟨0, hd⟩
  linarith

/-- A point of a half-open cube of side `s` is within distance `√d * (s / 2)` of the centre. -/
private theorem dist_le_of_mem_icoCube {c y : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hy : y ∈ icoCube c s) : dist y c ≤ √d * (s / 2) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [Subsingleton.elim y c]
  have hs := pos_of_mem_icoCube hd hy
  have h := PiLp.dist_le_sqrt_card_mul_dist_ofLp y c
  rw [Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (dist_pi_le_iff (by positivity)).2 fun k ↦ ?_
  have := mem_icoCube.1 hy k
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

/-- Half-open cubes of side `s` are disjoint if some coordinates of the centres differ by at least
`s`. -/
private theorem disjoint_icoCube {c c' : EuclideanSpace ℝ (Fin d)} {s : ℝ} {k : Fin d}
    (h : s ≤ |c k - c' k|) : Disjoint (icoCube c s) (icoCube c' s) := by
  refine disjoint_left.2 fun y hy hy' ↦ h.not_gt ?_
  have h1 := mem_icoCube.1 hy k
  have h2 := mem_icoCube.1 hy' k
  rw [abs_lt]
  constructor <;> linarith

/-- The side of the cubes in the comparison, `r / max 2 √d`. -/
private noncomputable def cubeSide (d : ℕ) (r : ℝ) : ℝ := r / max 2 √d

/-- The maximum in `cubeSide` is positive. -/
private theorem max_two_sqrt_pos (d : ℕ) : 0 < max 2 √d := lt_max_of_lt_left two_pos

/-- The side of the cubes has the sign of the radius. -/
private theorem cubeSide_pos_iff {r : ℝ} : 0 < cubeSide d r ↔ 0 < r :=
  div_pos_iff_of_pos_right (max_two_sqrt_pos d)

/-- The side of the cubes is at most half the spacing of the lattice. -/
private theorem cubeSide_le {r : ℝ} (hr : 0 ≤ r) : cubeSide d r ≤ r / 2 :=
  div_le_div_of_nonneg_left hr two_pos (le_max_left _ _)

/-- The diameter of the cubes is at most the spacing of the lattice. -/
private theorem sqrt_mul_cubeSide_le {r : ℝ} (hr : 0 ≤ r) : √d * cubeSide d r ≤ r := by
  rw [cubeSide, ← mul_div_assoc, div_le_iff₀ (max_two_sqrt_pos d), mul_comm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr

/-! ### The square lattice in a coordinate plane -/

/-- The embedding of `ℤ²` into the plane of the first two coordinates of `ℝ^d`. -/
private noncomputable def planePoint (hd : 2 ≤ d) (x : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, (x i : ℝ) • EuclideanSpace.single (Fin.castLE hd i) 1

/-- The first two coordinates of `planePoint hd x` are those of `x`. -/
private theorem planePoint_castLE (hd : 2 ≤ d) (x : Fin 2 → ℤ) (i : Fin 2) :
    planePoint hd x (Fin.castLE hd i) = x i := by
  fin_cases i <;> simp [planePoint]

/-- A step of the square lattice moves `planePoint` by a unit vector. -/
private theorem planePoint_add_single (hd : 2 ≤ d) (x : Fin 2 → ℤ) (i : Fin 2) :
    planePoint hd (x + Pi.single i 1) =
      planePoint hd x + EuclideanSpace.single (Fin.castLE hd i) 1 := by
  simp [planePoint, add_smul, Finset.sum_add_distrib, Pi.single_apply]

/-- Adjacent points of the square lattice are at distance `1`. -/
private theorem dist_planePoint (hd : 2 ≤ d) {x y : Fin 2 → ℤ} (h : (latticeGraph 2).Adj x y) :
    dist (planePoint hd x) (planePoint hd y) = 1 := by
  obtain ⟨z, i, he⟩ := mem_edgeSet_latticeGraph_iff.1 ((mem_edgeSet _).2 h)
  rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [planePoint_add_single]

/-- The midpoint of an edge of the square lattice of spacing `r` in a coordinate plane. -/
private noncomputable def edgeCentre (hd : 2 ≤ d) (r : ℝ) :
    Sym2 (Fin 2 → ℤ) → EuclideanSpace ℝ (Fin d) :=
  Sym2.lift ⟨fun x y ↦ (r / 2) • (planePoint hd x + planePoint hd y), fun x y ↦ by
    simp only [add_comm]⟩

/-- The value of `edgeCentre` on an unordered pair. -/
private theorem edgeCentre_mk (hd : 2 ≤ d) (r : ℝ) (x y : Fin 2 → ℤ) :
    edgeCentre hd r s(x, y) = (r / 2) • (planePoint hd x + planePoint hd y) :=
  Sym2.lift_mk _ _ _

/-- The midpoints of two edges with a common endpoint are at distance at most `r`. -/
private theorem dist_edgeCentre_le (hd : 2 ≤ d) {r : ℝ} (hr : 0 ≤ r) {x y z : Fin 2 → ℤ}
    (hxy : (latticeGraph 2).Adj x y) (hyz : (latticeGraph 2).Adj y z) :
    dist (edgeCentre hd r s(x, y)) (edgeCentre hd r s(y, z)) ≤ r := by
  rw [edgeCentre_mk, edgeCentre_mk, add_comm (planePoint hd x), dist_smul₀, dist_add_left,
    Real.norm_of_nonneg (by positivity)]
  have h := dist_triangle (planePoint hd x) (planePoint hd y) (planePoint hd z)
  rw [dist_planePoint hd hxy, dist_planePoint hd hyz] at h
  nlinarith

/-- The cubes about the midpoints of two distinct edges are disjoint. -/
private theorem disjoint_icoCube_edgeCentre (hd : 2 ≤ d) {r : ℝ} {e e' : Sym2 (Fin 2 → ℤ)}
    (he : e ∈ (latticeGraph 2).edgeSet)
    (he' : e' ∈ (latticeGraph 2).edgeSet) (hne : e ≠ e') :
    Disjoint (icoCube (edgeCentre hd r e) (cubeSide d r))
      (icoCube (edgeCentre hd r e') (cubeSide d r)) := by
  rcases le_or_gt r 0 with hr | hr
  · exact disjoint_left.2 fun y hy ↦
      absurd (cubeSide_pos_iff.1 (pos_of_mem_icoCube (by omega) hy)) hr.not_gt
  induction e using Sym2.ind with | _ x y => ?_
  induction e' using Sym2.ind with | _ x' y' => ?_
  obtain ⟨i, hi⟩ : ∃ i, x i + y i ≠ x' i + y' i := by
    by_contra! h
    exact hne (latticeGraph_edge_eq_of_add_eq_add he he' (funext h))
  refine disjoint_icoCube (k := Fin.castLE hd i) ((cubeSide_le hr.le).trans ?_)
  have h1 : (1 : ℝ) ≤ |((x i + y i : ℤ) : ℝ) - (x' i + y' i : ℤ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hi)
  simp only [edgeCentre_mk, PiLp.smul_apply, PiLp.add_apply, planePoint_castLE, smul_eq_mul]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ r / 2)]
  push_cast at h1
  nlinarith

/-! ### The comparison -/

/-- The edges of the square lattice whose cube is charged by the measure `μ`. -/
private def occupiedEdges (hd : 2 ≤ d) (r : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Set (Sym2 (Fin 2 → ℤ)) :=
  {e | e ∈ (latticeGraph 2).edgeSet ∧ μ (icoCube (edgeCentre hd r e) (cubeSide d r)) ≠ 0}

/-- **The deterministic part of the comparison**: if the origin has an infinite cluster in the graph
of the edges with an occupied cube, then the Boolean model percolates. -/
private theorem percolates_of_infinite_supp (hd : 2 ≤ d) {r : ℝ}
    {γ : PointMeasure (EuclideanSpace ℝ (Fin d))}
    (h : ((fromEdgeSet (occupiedEdges hd r γ)).connectedComponentMk 0).supp.Infinite) :
    Percolates r γ := by
  have hle : fromEdgeSet (occupiedEdges hd r γ) ≤ latticeGraph 2 := fun x y hxy ↦
    ((fromEdgeSet_adj _).1 hxy).1.1
  obtain ⟨p, -, hinj, hadj⟩ := exists_ray_of_infinite_reachable
    (fromEdgeSet (occupiedEdges hd r γ)) (a := 0)
    (fun x ↦ ((latticeGraph 2).neighborSet x).toFinite.subset fun y hy ↦ hle hy)
    (h.mono fun v hv ↦ (ConnectedComponent.exact hv).symm)
  have hocc (n : ℕ) : s(p n, p (n + 1)) ∈ occupiedEdges hd r γ :=
    ((fromEdgeSet_adj _).1 (hadj n)).1
  -- Every occupied cube contains an atom.
  have hatom (n : ℕ) : ∃ a ∈ icoCube (edgeCentre hd r s(p n, p (n + 1))) (cubeSide d r),
      (γ : Measure (EuclideanSpace ℝ (Fin d))) {a} ≠ 0 := by
    by_contra! hno
    refine (hocc n).2 (γ.isIntegerValued.measure_eq_zero_iff_disjoint_positiveSingletons.2 ?_)
    exact disjoint_left.2 fun a ha ha' ↦ (Measure.mem_positiveSingletons_iff _ _).1 ha' (hno a ha)
  choose a ha hγ using hatom
  have hr : 0 < r := cubeSide_pos_iff.1 (pos_of_mem_icoCube (by omega) (ha 0))
  refine percolates_iff.2 ⟨a, fun m n hmn ↦ ?_, hγ, fun n ↦ ?_⟩
  · -- Distinct steps of the path use distinct edges, whose cubes are disjoint.
    by_contra hne
    refine disjoint_left.1 (disjoint_icoCube_edgeCentre hd (hocc m).1 (hocc n).1 fun he ↦ ?_)
      (ha m) (hmn ▸ ha n)
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hne (hinj h1)
    · have := hinj h1
      have := hinj h2
      omega
  · have h1 := dist_le_of_mem_icoCube (ha n)
    have h2 := dist_le_of_mem_icoCube (ha (n + 1))
    have h3 := dist_edgeCentre_le hd hr.le (hle (hadj n)) (hle (hadj (n + 1)))
    rw [dist_comm] at h2
    linarith [sqrt_mul_cubeSide_le (d := d) hr.le,
      dist_triangle4 (a n) (edgeCentre hd r s(p n, p (n + 1)))
        (edgeCentre hd r s(p (n + 1), p (n + 1 + 1))) (a (n + 1))]

namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The probabilistic part of the comparison**: for a Poisson random measure that charges every
cube of the comparison with probability `p`, the random set of edges with an occupied cube is a
Bernoulli random set with parameter `p`. -/
private theorem hasLaw_occupiedEdges (hd : 2 ≤ d) {r : ℝ}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin d))} {Λ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsPoissonRandomMeasure P N Λ) {p : I}
    (hp : ∀ c, (1 : ℝ≥0∞) - ENNReal.expNeg (Λ (icoCube c (cubeSide d r))) =
      unitInterval.toNNReal p) :
    HasLaw (fun ω ↦ occupiedEdges hd r (N ω)) setBer((latticeGraph 2).edgeSet, p) P := by
  classical
  -- Attach the empty set to the pairs that are not edges.
  let C (e : Sym2 (Fin 2 → ℤ)) : Set (EuclideanSpace ℝ (Fin d)) :=
    if e ∈ (latticeGraph 2).edgeSet then icoCube (edgeCentre hd r e) (cubeSide d r) else ∅
  have hC (e) : MeasurableSet (C e) := by
    unfold C
    split_ifs
    exacts [measurableSet_icoCube _ _, .empty]
  have hdisj : Pairwise (Function.onFun Disjoint C) := fun e e' hne ↦ by
    unfold Function.onFun C
    split_ifs with he he'
    exacts [disjoint_icoCube_edgeCentre hd he he' hne, disjoint_empty _, empty_disjoint _,
      disjoint_empty _]
  have hmem (ω) (e) : e ∈ occupiedEdges hd r (N ω) ↔ N ω (C e) ≠ 0 := by
    by_cases he : e ∈ (latticeGraph 2).edgeSet <;> simp [occupiedEdges, C, he]
  have hne : Measurable fun x : ℝ≥0∞ ↦ x ≠ 0 :=
    measurable_id.eq_const 0 |>.not
  refine hasLaw_setBernoulli ?_ ?_ (fun e he ↦ ?_) fun e he ↦ ?_
  · refine (measurable_set_iff.2 fun e ↦ ?_).aemeasurable
    simp only [hmem]
    exact hne.comp ((Measure.measurable_coe (hC e)).comp h.measurable)
  · simp only [hmem]
    exact (h.iIndepFun_eval hC hdisj).comp (fun _ x ↦ x ≠ 0) fun _ ↦ hne
  · simp only [hmem]
    rw [h.measure_apply_ne_zero_eq_one_sub_expNeg (hC e)]
    simpa only [C, ite_eq_left he] using hp _
  · simp [hmem, C, he]

/-- **Percolation at large intensity.** In dimension `d ≥ 2`, the Boolean model with balls of radius
`r > 0` of a Poisson point process with intensity `z > log 3 * (max 2 √d / r) ^ d` percolates with
positive probability. -/
theorem IsPoissonPointProcess.measure_percolates_pos (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) {z : ℝ≥0}
    {N : Ω → PointMeasure (EuclideanSpace ℝ (Fin d))}
    (h : IsPoissonPointProcess P N ((z : ℝ≥0∞) • volume))
    (hz : Real.log 3 * (max 2 √d / r) ^ d < z) : 0 < P {ω | Percolates r (N ω)} := by
  set s := cubeSide d r
  have hs0 : 0 < s := cubeSide_pos_iff.2 hr
  have hzs : Real.log 3 < z * s ^ d := by
    rwa [← inv_div, inv_pow, ← div_eq_mul_inv, ← cubeSide, div_lt_iff₀ (pow_pos hs0 d)] at hz
  have hexp : Real.exp (-(z * s ^ d)) < 1 / 3 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num) ((Real.log_lt_iff_lt_exp (by norm_num)).1 hzs)
  obtain ⟨p, hpdef⟩ : ∃ p : I, (p : ℝ) = 1 - Real.exp (-(z * s ^ d)) :=
    ⟨⟨_, by linarith, by linarith [Real.exp_pos (-(z * s ^ d))]⟩, rfl⟩
  have hp : (2 / 3 : ℝ) < p := by linarith
  have hlaw := hasLaw_occupiedEdges hd (r := r) h (p := p) fun c ↦ by
    have hv : ((z : ℝ≥0∞) • volume) (icoCube c s) = ((z * s.toNNReal ^ d : ℝ≥0) : ℝ≥0∞) := by
      rw [smul_apply, volume_icoCube, smul_eq_mul]
      simp only [ENNReal.ofReal, ENNReal.coe_mul, ENNReal.coe_pow]
    rw [hv, ENNReal.expNeg_coe, ← ENNReal.ofReal_coe_nnreal (p := unitInterval.toNNReal p),
      unitInterval.coe_toNNReal, hpdef, ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    simp [ENNReal.ofReal, hs0.le]
  have hpos := percolationProb_pos_of_two_thirds_lt p hp
  rw [percolationProb_def, measureReal_def, bondPercolation_apply p
    (measurableSet_setOf_supp_infinite 0), ← hlaw.map_eq, Measure.map_apply_of_aemeasurable
    hlaw.aemeasurable (measurable_fromEdgeSet (measurableSet_setOf_supp_infinite 0))] at hpos
  exact (ENNReal.toReal_pos_iff.1 hpos).1.trans_le
    (measure_mono fun ω hω ↦ percolates_of_infinite_supp hd hω)

end Probability

/-! ### The upper bounds for the thresholds -/

/-- In dimension `d ≥ 2`, the percolation threshold of the Poisson Boolean model with balls of
radius `r > 0` is at most `log 3 * (max 2 √d / r) ^ d`. -/
theorem criticalIntensityAt_le_ofReal (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    criticalIntensityAt d r ≤ ENNReal.ofReal (Real.log 3 * (max 2 √d / r) ^ d) := by
  refine le_of_forall_gt fun a ha ↦ ?_
  obtain ⟨z, hz, hza⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ha
  obtain ⟨Q, -, hQ⟩ := Measure.exists_isPoissonPointProcess
    ((z : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
  refine (criticalIntensityAt_le hQ (hQ.measure_percolates_pos hd hr ?_)).trans_lt hza
  rw [← ENNReal.ofReal_coe_nnreal] at hz
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hz).1

/-- **Upper bound for the percolation threshold**: in dimension `d ≥ 2`, the threshold `z_d` of the
Poisson Boolean model with balls of radius `1/2` is at most `log 3 * max 4 (2 √d) ^ d`. -/
theorem criticalIntensity_le (hd : 2 ≤ d) :
    criticalIntensity d ≤ ENNReal.ofReal (Real.log 3 * max 4 (2 * √d) ^ d) := by
  have h : max 2 √d / (1 / 2) = max 4 (2 * √d) := by
    rw [div_div_eq_mul_div, div_one, mul_comm, mul_max_of_nonneg _ _ zero_le_two]
    norm_num
  rw [criticalIntensity_def, ← h]
  exact criticalIntensityAt_le_ofReal hd one_half_pos

/-- In dimension at least two, the percolation threshold of the Poisson Boolean model is finite for
every positive radius. -/
theorem criticalIntensityAt_lt_top (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    criticalIntensityAt d r < ∞ :=
  (criticalIntensityAt_le_ofReal hd hr).trans_lt ENNReal.ofReal_lt_top

/-- In dimension at least two, the percolation threshold `z_d` is finite. -/
theorem criticalIntensity_lt_top (hd : 2 ≤ d) : criticalIntensity d < ∞ :=
  (criticalIntensity_le hd).trans_lt ENNReal.ofReal_lt_top

end TauCeti
