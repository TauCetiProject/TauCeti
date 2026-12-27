/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Laplacian
public import TauCeti.Analysis.SierpinskiGasket.OscillationDecay
import TauCeti.Analysis.SierpinskiGasket.LevelForm
import TauCeti.Analysis.SierpinskiGasket.Neighbors
import TauCeti.Analysis.SierpinskiGasket.Renormalisation
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.UniformSpace.Extension

/-!
# Poisson's equation on the Sierpiński gasket

On an attractor `K` of the Sierpiński system, the Dirichlet problem for Poisson's equation has a
solution: for every `φ` continuous on `K` and all corner values `b` there is `f` with `Δf = φ` on
`K` and `f(pᵢ) = bᵢ` (`exists_isLaplacianOn`; Kigami, Theorem 6.9, for the gasket).

The solution is a limit of the solutions `u_n` of the discrete problems on the level networks, for
which the scaled level Laplacian `(3/2) 5^n ∑_(y ∼_n x) (u_n(y) - u_n(x))` equals `φ(x)` at every
vertex `x` of level `n` outside the corners. Two facts about an arbitrary function `u` make the
passage to the limit possible.

* *Averaging.* At a vertex `x` of level `m` outside the corners, the scaled Laplacian of level `m`
  of `u` is an average of its scaled Laplacian of level `m + 1` over the vertices of the two cells
  of level `m` at `x`: the `(2/5, 2/5, 1/5)` rule preserves the level forms, and the rule extension
  of the indicator of `x` is nonnegative with sum `3`. Iterating, the scaled Laplacian of `u_n` of
  each level `m ≤ n` at `x` is an average of values of `φ` at points within `2^(1-m) diam K` of
  `x`. So it is close to `φ(x)` when `m` is large, uniformly in `n` and `x`.
* *Regularity.* If the scaled Laplacians of `u` are bounded by `B`, then by the maximum principle
  `u` deviates from the `(2/5, 2/5, 1/5)` rule by at most `5^(-m) B` at the new vertices of level
  `m`. These errors are summable, so `u` is bounded on the vertices in terms of `B` and its corner
  values. If the bound holds at every level, then `u` follows the rule up to errors of this order in
  every cell (`approxFollowsRule_of_abs_laplacian_le`), so it is uniformly continuous on the set
  `V_*` of all vertices (`ApproxFollowsRule.uniformContinuousOn_vertexSet`).

By the first fact and the boundedness in the second, the `u_n` converge at every vertex along an
ultrafilter, and the limit has scaled Laplacians close to `φ`. By the second fact the limit extends
continuously from `V_*` to `K`.

Kigami's proof writes the solution with the Green operator, an integral against the self-similar
measure. The argument here uses neither the Green function nor a measure.

## Main results

* `TauCeti.SierpinskiGasket.approxFollowsRule_of_abs_laplacian_le`: a function with bounded scaled
  level Laplacians follows the `(2/5, 2/5, 1/5)` rule up to errors of order `5^(-m)`.
* `TauCeti.SierpinskiGasket.exists_isLaplacianOn`: the Dirichlet problem for Poisson's equation on
  the gasket has a solution.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 4.5, Definition 6.1 and Theorem 6.9.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (9) and the `(2/5, 1/5)` law on p. 1200.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped Matrix

namespace TauCeti.SierpinskiGasket

/-! ### The level Laplacians of one function at different levels -/

/-- A vertex outside the corners is a corner of two cells: over the corners of all cells of level
`m`, the indicator of the vertex sums to `2`. -/
private theorem sum_single_wordMap_corner {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) :
    ∑ w : Fin m → Fin 3, ∑ i,
      (Pi.single x 1 : Plane → ℝ) (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) = 2 := by
  classical
  set e : Plane → ℝ := Pi.single x 1 with he
  -- Compute the level-`m` energy of the indicator at the four neighbours of `x` and cell by cell.
  have h₁ : energy m e = (5 / 3 : ℝ) ^ m * 4 := by
    rw [← energyForm_self, he, energyForm_single_left_of_mem hx,
      levelNetwork_laplacian_mulVec_apply]
    have hone : ∀ y ∈ ({y | s(x, y.val) ∈ edges m} : Finset ↥(vertices m)),
        (Pi.single x 1 : Plane → ℝ) x - (Pi.single x 1 : Plane → ℝ) y = 1 := by
      intro y hy
      have hyx : (y : Plane) ≠ x := fun h ↦ by simp [h] at hy
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hyx, sub_zero]
    have hcard : #({y | s(x, y.val) ∈ edges m} : Finset ↥(vertices m)) = 4 := by
      rw [← degree_levelGraph_of_notMem_vertices_zero ⟨x, hx⟩ hx₀,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext
      simp
    rw [sum_congr rfl hone, sum_const, hcard]
    norm_num
  have h₂ := energy_add_eq_sum_comp_wordMap m 0 e
  rw [add_zero, h₁, mul_right_inj' (by positivity)] at h₂
  have hcell (w : Fin m → Fin 3) : energy 0 (e ∘ sierpinskiIFS.wordMap (List.ofFn w)) =
      2 * ∑ i, e (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) := by
    have hsq (y : Plane) : e y * e y = e y := by
      rw [he, Pi.single_apply]; split_ifs <;> simp
    have hne {i j : Fin 3} (hij : i ≠ j) : e (sierpinskiIFS.wordMap (List.ofFn w) (corner i)) *
        e (sierpinskiIFS.wordMap (List.ofFn w) (corner j)) = 0 := by
      have hc := (wordMap_injective (List.ofFn w)).comp corner_injective |>.ne hij
      by_cases hi : sierpinskiIFS.wordMap (List.ofFn w) (corner i) = x
      · rw [he, Pi.single_eq_of_ne (fun h : sierpinskiIFS.wordMap (List.ofFn w) (corner j) = x ↦
          hc (hi.trans h.symm)), mul_zero]
      · rw [he, Pi.single_eq_of_ne hi, zero_mul]
    have h01 := hne (i := 0) (j := 1) (by decide)
    have h12 := hne (i := 1) (j := 2) (by decide)
    have h20 := hne (i := 2) (j := 0) (by decide)
    simp only [energy_zero, Fin.sum_univ_three, Function.comp_apply,
      show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl]
    linear_combination 2 * hsq (sierpinskiIFS.wordMap (List.ofFn w) (corner 0)) +
      2 * hsq (sierpinskiIFS.wordMap (List.ofFn w) (corner 1)) +
      2 * hsq (sierpinskiIFS.wordMap (List.ofFn w) (corner 2)) - 2 * h01 - 2 * h12 - 2 * h20
  simp only [hcell, ← mul_sum] at h₂
  linarith

/-- The rule extension of the indicator of a non-corner vertex of level `m` has sum `3` over the
vertices of level `m + 1`: `1` at the vertex and `1` in each of the two cells at it. -/
private theorem sum_ruleExtension_single {m : ℕ} {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) :
    ∑ y ∈ vertices (m + 1), ruleExtension m (Pi.single x 1) y = 3 := by
  classical
  set r := ruleExtension m (Pi.single x 1)
  have hnew : ∑ y ∈ vertices (m + 1) \ vertices m, r y = 2 := by
    rw [← sum_single_wordMap_corner hx hx₀, ← Fintype.sum_prod_type']
    have himage : vertices (m + 1) \ vertices m = univ.image fun p : (Fin m → Fin 3) × Fin 3 ↦
        sierpinskiIFS.wordMap (List.ofFn p.1)
          (midpoint ℝ (corner (p.2 + 1)) (corner (p.2 + 2))) := by
      ext y
      simp only [Finset.mem_sdiff, mem_vertices_succ_iff_mem_or_exists_midpoint, mem_image,
        mem_univ, true_and, Prod.exists]
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [absurd h h', h]
      · rintro ⟨w, i, rfl⟩
        exact ⟨.inr ⟨w, i, rfl⟩, wordMap_midpoint_notMem_vertices w i⟩
    rw [himage, sum_image (wordMap_midpoint_injective m).injOn, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun w _ ↦ ?_
    simp only [r, ruleExtension_wordMap_midpoint, Fin.sum_univ_three,
      show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  rw [← sum_sdiff (vertices_subset_vertices_succ m), hnew,
    sum_congr rfl fun y hy ↦ eqOn_ruleExtension m _ hy, sum_pi_single', ite_eq_left hx]
  norm_num

/-- The rule extension of the indicator of a non-corner vertex `x` of level `m` is nonnegative on
the vertices of level `m + 1`, and where it does not vanish the vertex is not a corner and is within
`2^(-m) diam K` of `x`, since it lies in a common cell of level `m` with `x`. -/
private theorem ruleExtension_single_nonneg_and {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {m : ℕ} {x y : Plane} (hx₀ : x ∉ vertices 0) (hy : y ∈ vertices (m + 1)) :
    0 ≤ ruleExtension m (Pi.single x 1) y ∧ (ruleExtension m (Pi.single x 1) y ≠ 0 →
      y ∉ vertices 0 ∧ dist x y ≤ (1 / 2) ^ m * Metric.diam K) := by
  classical
  have hnn (z : Plane) : 0 ≤ (Pi.single x 1 : Plane → ℝ) z := by
    simpa using (Pi.single_nonneg.2 zero_le_one : (0 : Plane → ℝ) ≤ Pi.single x 1) z
  obtain hy | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hy
  · rw [eqOn_ruleExtension m _ hy]
    refine ⟨hnn y, fun h ↦ ?_⟩
    obtain rfl : y = x := by
      by_contra hyx
      exact h (Pi.single_eq_of_ne hyx 1)
    exact ⟨hx₀, by rw [dist_self]; positivity⟩
  · rw [ruleExtension_wordMap_midpoint]
    have hc (j : Fin 3) := hnn (sierpinskiIFS.wordMap (List.ofFn w) (corner j))
    refine ⟨by linarith [hc i, hc (i + 1), hc (i + 2)], fun h ↦
      ⟨fun h₀ ↦ wordMap_midpoint_notMem_vertices w i (monotone_vertices (Nat.zero_le m) h₀), ?_⟩⟩
    obtain ⟨j, hj⟩ : ∃ j, sierpinskiIFS.wordMap (List.ofFn w) (corner j) = x := by
      by_contra! hne
      exact h (by simp [Pi.single_eq_of_ne (hne _)])
    have hq : midpoint ℝ (corner (i + 1)) (corner (i + 2)) ∈ K := by
      simpa using hK.wordMap_image_subset [i + 1]
        (Set.mem_image_of_mem _ (corner_mem_of_isAttractor hK (i + 2)))
    rw [← hj]
    refine ((sierpinskiIFS.lipschitzWith_wordMap _).dist_le_mul _ _).trans ?_
    exact mul_le_mul (le_of_eq (by simp)) (Metric.dist_le_diam_of_mem hK.isCompact.isBounded
      (corner_mem_of_isAttractor hK j) hq) dist_nonneg (by positivity)

/-- The scaled level Laplacian `(3/2) 5^m ∑_(y ∼_m x) (u(y) - u(x))` that defines `Δu`, extended by
`0` off the vertices of level `m`. -/
private def scaledLaplacian (m : ℕ) (u : Plane → ℝ) (x : Plane) : ℝ :=
  -(3 / 2 * 3 ^ m) * energyForm m (Pi.single x 1) u

/-- At a vertex of level `m`, `scaledLaplacian` is the expression in `IsLaplacianOn`. -/
private theorem scaledLaplacian_apply {m : ℕ} (u : Plane → ℝ) (x : ↥(vertices m)) :
    scaledLaplacian m u x =
      -(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ u y) x := by
  rw [scaledLaplacian, energyForm_single_left_of_mem x.property]

/-- **The scaled level Laplacian of level `m` is an average of that of level `m + 1`.** At a
non-corner vertex `x`, the weights are a third of the values of the rule extension of the
indicator of `x`. -/
private theorem scaledLaplacian_eq_sum {m : ℕ} (u : Plane → ℝ) (x : Plane) :
    scaledLaplacian m u x = 3⁻¹ * ∑ y ∈ vertices (m + 1),
      ruleExtension m (Pi.single x 1) y * scaledLaplacian (m + 1) u y := by
  set r := ruleExtension m (Pi.single x 1)
  have hform : energyForm m (Pi.single x 1) u = energyForm (m + 1) r u := by
    rw [energyForm_succ_of_rule_left (ruleExtension_wordMap_midpoint_eq_ruleExtension _)]
    exact (energyForm_congr (eqOn_ruleExtension m _) fun _ _ ↦ rfl).symm
  rw [scaledLaplacian, hform, energyForm_apply, dotProduct, ← sum_coe_sort (vertices (m + 1)),
    mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [scaledLaplacian_apply]
  ring

/-- **Coarse level Laplacians are controlled by fine ones.** Let `x` be a non-corner vertex of
level `m`, and suppose that the scaled Laplacian of `u` at a finer level `n` is within `ε` of a
number `c` at the non-corner vertices within `2^(1-m) diam K` of `x`. Then so is the scaled
Laplacian of level `m` at `x`. -/
private theorem abs_scaledLaplacian_sub_le {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {u : Plane → ℝ} {c ε : ℝ} {m n : ℕ} (hmn : m ≤ n) {x : Plane} (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0)
    (h : ∀ y ∈ vertices n, y ∉ vertices 0 → dist x y ≤ 2 * ((1 / 2) ^ m * Metric.diam K) →
      |scaledLaplacian n u y - c| ≤ ε) :
    |scaledLaplacian m u x - c| ≤ ε := by
  induction hd : n - m generalizing m x with
  | zero =>
    obtain rfl : m = n := by lia
    exact h x hx hx₀ (by rw [dist_self]; positivity)
  | succ d ih =>
    set r := ruleExtension m (Pi.single x 1)
    have hsum : ∑ y ∈ vertices (m + 1), r y = 3 := sum_ruleExtension_single hx hx₀
    have hsplit : scaledLaplacian m u x - c =
        3⁻¹ * ∑ y ∈ vertices (m + 1), r y * (scaledLaplacian (m + 1) u y - c) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum]
      rw [scaledLaplacian_eq_sum, mul_sum]
      ring
    have hterm : ∀ y ∈ vertices (m + 1), |r y * (scaledLaplacian (m + 1) u y - c)| ≤ r y * ε := by
      intro y hy
      obtain ⟨hr, hsupp⟩ : 0 ≤ r y ∧ (r y ≠ 0 → y ∉ vertices 0 ∧ _) :=
        ruleExtension_single_nonneg_and hK hx₀ hy
      rw [abs_mul, abs_of_nonneg hr]
      obtain h₀ | h₀ := eq_or_ne (r y) 0
      · rw [h₀, zero_mul, zero_mul]
      · obtain ⟨hy₀, hxy⟩ := hsupp h₀
        refine mul_le_mul_of_nonneg_left (ih (by lia) hy hy₀ (fun z hz hz₀ hyz ↦ ?_) (by lia)) hr
        refine h z hz hz₀ ((dist_triangle x y z).trans ?_)
        rw [pow_succ] at hyz
        linarith
    rw [hsplit, abs_mul, abs_of_pos (by norm_num)]
    calc _ ≤ 3⁻¹ * ∑ y ∈ vertices (m + 1), r y * ε := by
          gcongr
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
      _ = ε := by rw [← sum_mul, hsum]; ring

/-! ### Deviation from the rule -/

/-- If `e` vanishes on `V_m` and its scaled Laplacian of level `m + 1` is at least `-B` at the new
vertices, then `e ≤ 5^(-(m+1)) B` on `V_(m+1)`. -/
private theorem le_of_neg_le_scaledLaplacian {m : ℕ} {e : Plane → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ y ∈ vertices m, e y = 0)
    (h : ∀ y ∈ vertices (m + 1), y ∉ vertices m → -B ≤ scaledLaplacian (m + 1) e y)
    {x : Plane} (hx : x ∈ vertices (m + 1)) : e x ≤ (1 / 5) ^ (m + 1) * B := by
  -- Compare a vertex `q` where `e` is greatest with a neighbour of `q` in `V_m`.
  obtain ⟨q, hq, hmax⟩ := exists_max_image (vertices (m + 1)) e ⟨x, hx⟩
  refine (hmax x hx).trans ?_
  by_cases hqm : q ∈ vertices m
  · rw [he q hqm]
    positivity
  obtain ⟨z, hz, hqz⟩ := exists_mem_vertices_mk_mem_edges_succ hq hqm
  have hsum : ∑ y : ↥(vertices (m + 1)) with s(q, y.val) ∈ edges (m + 1), (e y - e q) ≤ -e q := by
    have hle : ∀ y ∈ ({y | s(q, y.val) ∈ edges (m + 1)} : Finset ↥(vertices (m + 1))),
        e y - e q ≤ 0 := fun y _ ↦ sub_nonpos.2 (hmax y y.property)
    have hzV := vertices_subset_vertices_succ m hz
    have hsingle := single_le_sum (f := fun y : ↥(vertices (m + 1)) ↦ -(e y - e q))
      (fun y hy ↦ neg_nonneg.2 (hle y hy)) (mem_filter.2 ⟨mem_univ ⟨z, hzV⟩, hqz⟩)
    rw [sum_neg_distrib, he z hz] at hsingle
    linarith
  have h₁ := h q hq hqm
  rw [scaledLaplacian_apply e ⟨q, hq⟩, neg_mul_levelNetwork_laplacian_mulVec_apply] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 3 / 2 * 5 ^ (m + 1))
  have h₃ : 0 ≤ e q := (he z hz).symm.le.trans (hmax z (vertices_subset_vertices_succ m hz))
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg h₃ (by positivity : (0 : ℝ) ≤ 5 ^ (m + 1))]

/-- If the scaled Laplacian of `u` of level `m + 1` is at most `B` in absolute value at the new
vertices, then `u` differs from its rule extension by at most `5^(-(m+1)) B` on `V_(m+1)`. -/
private theorem abs_sub_ruleExtension_le {m : ℕ} {u : Plane → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y ∈ vertices (m + 1), y ∉ vertices m → |scaledLaplacian (m + 1) u y| ≤ B)
    {x : Plane} (hx : x ∈ vertices (m + 1)) :
    |u x - ruleExtension m u x| ≤ (1 / 5) ^ (m + 1) * B := by
  have hzero (y : Plane) (hy : y ∉ vertices m) :
      energyForm (m + 1) (Pi.single y 1) (ruleExtension m u) = 0 := by
    rw [energyForm_succ_of_rule (ruleExtension_wordMap_midpoint_eq_ruleExtension u),
      energyForm_single_left_of_notMem hy]
  rw [abs_le', neg_sub]
  constructor
  · refine le_of_neg_le_scaledLaplacian (e := u - ruleExtension m u) hB
      (fun y hy ↦ sub_eq_zero.2 (eqOn_ruleExtension m u hy).symm) (fun y hy hym ↦ ?_) hx
    rw [scaledLaplacian, map_sub, hzero y hym, sub_zero]
    exact (abs_le.1 (h y hy hym)).1
  · refine le_of_neg_le_scaledLaplacian (e := ruleExtension m u - u) hB
      (fun y hy ↦ sub_eq_zero.2 (eqOn_ruleExtension m u hy)) (fun y hy hym ↦ ?_) hx
    rw [scaledLaplacian, map_sub, hzero y hym, zero_sub, mul_neg]
    exact neg_le_neg (abs_le.1 (h y hy hym)).2

/-- **Bounded level Laplacians give the rule up to errors `5^(-m)`.** If the scaled level Laplacians
`(3/2) 5^m ∑_(y ∼_m x) (g(y) - g(x))` of all levels `m` are at most `B` in absolute value at the
vertices outside the corners, then `g` follows the `(2/5, 2/5, 1/5)` rule up to errors
`(B/5) 5^(-m)`. The hypothesis is written with the Laplacian of `levelNetwork m`, as in
`isLaplacianOn_def`. -/
theorem approxFollowsRule_of_abs_laplacian_le {g : Plane → ℝ} {B : ℝ}
    (h : ∀ m, ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
      |-(3 / 2 * 3 ^ m) * ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x| ≤ B) :
    ApproxFollowsRule (B / 5) g := by
  -- There is a vertex outside the corners, so the bound `B` is nonnegative.
  have hB : 0 ≤ B := (abs_nonneg _).trans <|
    h 1 ⟨_, wordMap_midpoint_mem_vertices_succ Fin.elim0 0⟩ (wordMap_midpoint_notMem_vertices _ 0)
  refine approxFollowsRule_iff.2 fun w i ↦ ?_
  have h₁ := abs_sub_ruleExtension_le (m := w.length) (u := g) hB (fun y hy hym ↦ by
    rw [scaledLaplacian_apply g ⟨y, hy⟩]
    exact h _ ⟨y, hy⟩ fun h₀ ↦ hym (monotone_vertices (Nat.zero_le _) h₀))
    (wordMap_midpoint_mem_vertices_succ w.get i)
  rw [ruleExtension_wordMap_midpoint, List.ofFn_get] at h₁
  exact h₁.trans_eq (by ring)

/-! ### The Dirichlet problem for Poisson's equation -/

/-- If the scaled Laplacians of `u` of all levels `k ≤ n` are at most `B` in absolute value outside
the corners and `|u| ≤ A` at the corners, then `|u| ≤ A + B` on `V_n`, uniformly in `n`. -/
private theorem abs_le_of_abs_scaledLaplacian_le {n : ℕ} {u : Plane → ℝ} {A B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ x ∈ vertices 0, |u x| ≤ A)
    (h : ∀ k ≤ n, ∀ x ∈ vertices k, x ∉ vertices 0 → |scaledLaplacian k u x| ≤ B)
    {x : Plane} (hx : x ∈ vertices n) : |u x| ≤ A + B := by
  suffices ∀ k ≤ n, ∀ x ∈ vertices k, |u x| ≤ A + B * (1 - (1 / 5) ^ k) by
    refine (this n le_rfl x hx).trans ?_
    have : 0 ≤ B * (1 / 5) ^ n := by positivity
    linarith
  intro k
  induction k with
  | zero => simpa using hA
  | succ k ih =>
    intro hk y hy
    have h₁ : |ruleExtension k u y| ≤ A + B * (1 - (1 / 5) ^ k) := by
      have ih' := ih (by lia)
      obtain hy | ⟨w, i, rfl⟩ := mem_vertices_succ_iff_mem_or_exists_midpoint.1 hy
      · rw [eqOn_ruleExtension k u hy]
        exact ih' y hy
      · have hc (j : Fin 3) := abs_le.1 (ih' _ (mem_vertices.2 ⟨w, j, rfl⟩))
        rw [ruleExtension_wordMap_midpoint, abs_le]
        constructor <;>
          linarith [(hc i).1, (hc (i + 1)).1, (hc (i + 2)).1, (hc i).2, (hc (i + 1)).2,
            (hc (i + 2)).2]
    have h₂ := abs_sub_ruleExtension_le hB (fun z hz hzk ↦ h (k + 1) hk z hz fun h₀ ↦
      hzk (monotone_vertices (Nat.zero_le k) h₀)) hy
    have h₃ := abs_sub_abs_le_abs_sub (u y) (ruleExtension k u y)
    have h₄ : 0 ≤ B * (1 / 5) ^ k := by positivity
    rw [pow_succ] at h₂ ⊢
    linarith

/-- The solution of the discrete Dirichlet problem on level `n`: its scaled Laplacian of level `n`
is `φ` outside the corners, where it takes the values `b`. -/
private theorem exists_scaledLaplacian_eq (n : ℕ) (φ : Plane → ℝ) (b : Fin 3 → ℝ) :
    ∃ u : Plane → ℝ, (∀ i, u (corner i) = b i) ∧
      ∀ x ∈ vertices n, x ∉ vertices 0 → scaledLaplacian n u x = φ x := by
  classical
  obtain ⟨b', hb'⟩ := corner_injective.surjective_comp_right b
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ := existsUnique_levelNetwork_laplacian_mulVec_eq n (fun x ↦ b' x)
    fun x ↦ -(3 / 2 * 3 ^ n)⁻¹ * φ x
  obtain ⟨u, rfl⟩ := Subtype.val_injective.surjective_comp_right g
  refine ⟨u, fun i ↦ ?_, fun x hx hx₀ ↦ ?_⟩
  · exact (hg₀ ⟨_, corner_mem_vertices n i⟩ (corner_mem_vertices 0 i)).trans (congrFun hb' i)
  · rw [scaledLaplacian_apply u ⟨x, hx⟩]
    refine (congrArg _ (hg ⟨x, hx⟩ hx₀)).trans ?_
    field_simp

/-- There are solutions `u n` of the discrete Dirichlet problems of all levels `n`, a function `g`
with the corner values `b`, and a nontrivial filter `l ≤ atTop` along which, for every level `m`,
the scaled Laplacians of level `m` of the `u n` converge at the vertices of level `m` to that of
`g`. -/
private theorem exists_tendsto_scaledLaplacian {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K)
    {φ : Plane → ℝ} {B : ℝ} (hB : ∀ x ∈ K, |φ x| ≤ B) (b : Fin 3 → ℝ) :
    ∃ (u : ℕ → Plane → ℝ) (g : Plane → ℝ) (l : Filter ℕ), l.NeBot ∧ l ≤ atTop ∧
      (∀ n, ∀ x ∈ vertices n, x ∉ vertices 0 → scaledLaplacian n (u n) x = φ x) ∧
      (∀ i, g (corner i) = b i) ∧
      ∀ m, ∀ x ∈ vertices m,
        Tendsto (fun n ↦ scaledLaplacian m (u n) x) l (𝓝 (scaledLaplacian m g x)) := by
  choose u hb hu using fun n ↦ exists_scaledLaplacian_eq n φ b
  have hVK (m : ℕ) {x : Plane} (hx : x ∈ vertices m) : x ∈ K :=
    vertexSet_subset_of_isAttractor hK (vertices_subset_vertexSet m hx)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB _ (corner_mem_of_isAttractor hK 0))
  obtain ⟨A, hA⟩ := Finite.exists_le fun i ↦ |b i|
  -- By averaging, the scaled Laplacians of `u n` of all levels up to `n` are bounded by `B`.
  have hbound (n : ℕ) {x : Plane} (hx : x ∈ vertices n) : |u n x| ≤ A + B := by
    refine abs_le_of_abs_scaledLaplacian_le hB₀ (fun y hy ↦ ?_) (fun k hk y hy hy₀ ↦ ?_) hx
    · obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hy
      rw [hb]
      exact hA i
    · simpa using abs_scaledLaplacian_sub_le hK (c := 0) hk hy hy₀ fun z hz hz₀ _ ↦ by
        rw [hu n z hz hz₀, sub_zero]
        exact hB z (hVK n hz)
  let l := Filter.hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hlim : ∀ x ∈ vertexSet, ∃ a, Tendsto (fun n ↦ u n x) l (𝓝 a) := by
    intro x hx
    obtain ⟨m, hm⟩ := mem_vertexSet.1 hx
    have hmem : ∀ᶠ n in (l : Filter ℕ), u n x ∈ Set.Icc (-(A + B)) (A + B) := by
      filter_upwards [hl (eventually_ge_atTop m)] with n hn
      exact abs_le.1 (hbound n (monotone_vertices hn hm))
    obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_tendsto_of_eventually_mem hmem
    exact ⟨a, ha⟩
  choose! g hg using hlim
  refine ⟨u, g, l, inferInstance, hl, hu, fun i ↦ ?_, fun m x hx ↦ ?_⟩
  · refine tendsto_nhds_unique
      (hg _ (vertices_subset_vertexSet 0 (corner_mem_vertices 0 i))) ?_
    simp only [hb, tendsto_const_nhds]
  · simp only [scaledLaplacian_apply _ ⟨x, hx⟩, neg_mul_levelNetwork_laplacian_mulVec_apply]
    exact (tendsto_finsetSum _ fun y _ ↦ (hg _ (vertices_subset_vertexSet m y.property)).sub
      (hg _ (vertices_subset_vertexSet m hx))).const_mul _

/-- **The Dirichlet problem for Poisson's equation.** Let `K` be an attractor of the Sierpiński
system. For every function `φ` continuous on `K` and all corner values `b` there is a function `f`
with `Δf = φ` on `K` and `f(pᵢ) = bᵢ`. -/
theorem exists_isLaplacianOn {K : Set Plane} (hK : sierpinskiIFS.IsAttractor K) {φ : Plane → ℝ}
    (hφ : ContinuousOn φ K) (b : Fin 3 → ℝ) :
    ∃ f : Plane → ℝ, IsLaplacianOn K f φ ∧ ∀ i, f (corner i) = b i := by
  obtain ⟨B, hB⟩ := hK.isCompact.exists_bound_of_continuousOn hφ
  simp only [Real.norm_eq_abs] at hB
  have hVK (m : ℕ) {x : Plane} (hx : x ∈ vertices m) : x ∈ K :=
    vertexSet_subset_of_isAttractor hK (vertices_subset_vertexSet m hx)
  obtain ⟨u, g, l, _, hl, hu, hgb, hg⟩ := exists_tendsto_scaledLaplacian hK hB b
  -- An estimate for `φ` near `x` passes to the scaled Laplacian of `g` at `x`.
  have key {m : ℕ} {x : Plane} (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0) {c ε : ℝ}
      (h : ∀ y ∈ K, dist x y ≤ 2 * ((1 / 2) ^ m * Metric.diam K) → |φ y - c| ≤ ε) :
      |scaledLaplacian m g x - c| ≤ ε := by
    refine le_of_tendsto ((hg m x hx).sub_const c).abs ?_
    filter_upwards [hl (eventually_ge_atTop m)] with n hn
    refine abs_scaledLaplacian_sub_le hK hn hx hx₀ fun y hy hy₀ hxy ↦ ?_
    rw [hu n y hy hy₀]
    exact h y (hVK n hy) hxy
  have happrox : ApproxFollowsRule (B / 5) g :=
    approxFollowsRule_of_abs_laplacian_le fun m x hx₀ ↦ by
      rw [← scaledLaplacian_apply]
      simpa using key x.property hx₀ (c := 0) fun z hz _ ↦ by simpa using hB z hz
  obtain ⟨f, hf, hfg⟩ := happrox.uniformContinuousOn_vertexSet.exists_continuousOn_closure_eqOn
  rw [closure_vertexSet hK] at hf
  refine ⟨f, isLaplacianOn_def.2 ⟨hf, hφ, fun ε hε ↦ ?_⟩, fun i ↦
    (hfg (vertices_subset_vertexSet 0 (corner_mem_vertices 0 i))).trans (hgb i)⟩
  obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuousOn_iff_le.1
    (hK.isCompact.uniformContinuousOn_of_continuous hφ) ε hε
  have hsmall : Tendsto (fun m : ℕ ↦ 2 * ((1 / 2 : ℝ) ^ m * Metric.diam K)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (Metric.diam K)).const_mul 2
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hsmall.eventually_le_const hδ)
  refine ⟨M, fun m hm x hx₀ ↦ ?_⟩
  have hfun : (fun y : ↥(vertices m) ↦ f y) = fun y : ↥(vertices m) ↦ g y :=
    funext fun y ↦ hfg (vertices_subset_vertexSet m y.property)
  rw [hfun, ← scaledLaplacian_apply]
  refine key x.property hx₀ fun y hy hxy ↦ ?_
  rw [← Real.dist_eq]
  exact hφδ y hy x (hVK m x.property) (by rw [dist_comm]; exact hxy.trans (hM m hm))

end TauCeti.SierpinskiGasket
