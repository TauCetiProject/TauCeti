/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Integral
import TauCeti.Analysis.SierpinskiGasket.Neighbors

/-!
# Tent functions on the Sierpiński gasket

The tent function `ψ_x^m` (`tentFunction m x`) of a vertex `x` of level `m` is the piecewise
harmonic extension of the indicator of `x` on `V_m`: it is `1` at `x`, `0` at the other vertices
of level `m`, and follows the `(2/5, 2/5, 1/5)` rule from level `m` on. The tent functions of
level `m` are the basis of the piecewise harmonic functions of that level: a function `g`
continuous on the gasket `K` that follows the rule from level `m` is `∑_(x ∈ V_m) g(x) ψ_x^m` on
`K` (`FollowsRuleFrom.eqOn_sum_tentFunction`). In particular they are a partition of unity
(`tentFunction_mem_Icc`, `sum_tentFunction`), and a tent function of level `m` is a combination of
the tent functions of any later level (`tentFunction_eq_sum`). The function `ψ_x^m` vanishes on
the cells of level `m` that do not have `x` as a corner
(`exists_wordMap_corner_eq_of_tentFunction_ne_zero`), so it is supported within `2^(-m)` of `x`
(`dist_le_of_tentFunction_ne_zero`).

Against the self-similar probability measure with weights `1/3`, the tent function of a vertex
outside the three corners has integral `(2/3) 3^(-m)`
(`integral_tentFunction_of_notMem_vertices_zero`), and that of a corner half as much
(`integral_tentFunction_corner`), because a corner lies in one cell of level `m` and every other
vertex in two. The first is the normalising constant of Kigami's Laplacian on the gasket.

The Laplacian `L_m` of the level network at `x` is the level form against `ψ_x^m`, at every level
`n ≥ m`: `(L_m v)(x) = ∑_(y ∈ V_n) ψ_x^m(y) (L_n v)(y)`
(`levelNetwork_laplacian_mulVec_eq_sum_tentFunction`). This is the source of the consistency of the
level equations of Poisson's equation.

## Main definitions

* `TauCeti.SierpinskiGasket.tentFunction`: the piecewise harmonic tent function at a vertex.

## Main results

* `TauCeti.SierpinskiGasket.FollowsRuleFrom.eqOn_sum_tentFunction`: the expansion in tent
  functions.
* `TauCeti.SierpinskiGasket.integral_tentFunction_of_notMem_vertices_zero`: the integral
  `(2/3) 3^(-m)`.
* `TauCeti.SierpinskiGasket.levelNetwork_laplacian_mulVec_eq_sum_tentFunction`: the Laplacian of
  level `m` in terms of that of a later level.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1 and Example 8.2.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  p. 1201.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {m n : ℕ} {x y : Plane}

/-- **The tent function** `ψ_x^m` of a vertex `x` of level `m`: the piecewise harmonic extension
of the indicator of `x` on `V_m`. -/
def tentFunction (m : ℕ) (x : Plane) : Plane → ℝ :=
  harmonicExtension m (Pi.single x 1)

/-- The defining formula of the tent function. -/
theorem tentFunction_def (m : ℕ) (x : Plane) :
    tentFunction m x = harmonicExtension m (Pi.single x 1) :=
  (rfl)

/-- The tent function of level `m` follows the `(2/5, 2/5, 1/5)` rule from level `m`. -/
theorem followsRuleFrom_tentFunction (m : ℕ) (x : Plane) :
    FollowsRuleFrom m (tentFunction m x) :=
  followsRuleFrom_harmonicExtension m _

/-- Tent functions are continuous on the gasket. -/
theorem continuousOn_tentFunction (hK : sierpinskiIFS.IsAttractor K) (m : ℕ) (x : Plane) :
    ContinuousOn (tentFunction m x) K :=
  continuousOn_harmonicExtension hK m _

/-- On `V_m`, the tent function `ψ_x^m` is the indicator of `x`. -/
theorem eqOn_tentFunction (m : ℕ) (x : Plane) :
    EqOn (tentFunction m x) (Pi.single x 1) (vertices m) :=
  eqOn_harmonicExtension m _

/-- The tent function `ψ_x^m` of a vertex `x` of level `m` is `1` at `x`. -/
@[simp]
theorem tentFunction_self (hx : x ∈ vertices m) : tentFunction m x x = 1 := by
  rw [eqOn_tentFunction m x hx, Pi.single_eq_same]

/-- The tent function `ψ_x^m` vanishes at the vertices of level `m` other than `x`. -/
theorem tentFunction_of_ne (hy : y ∈ vertices m) (hyx : y ≠ x) : tentFunction m x y = 0 := by
  rw [eqOn_tentFunction m x hy, Pi.single_eq_of_ne hyx]

/-- The tent function `ψ_x^m` of a point `x` other than the three corners vanishes at the
corners. -/
@[simp]
theorem tentFunction_apply_corner (hx : x ∉ vertices 0) (m : ℕ) (i : Fin 3) :
    tentFunction m x (corner i) = 0 :=
  tentFunction_of_ne (corner_mem_vertices m i) fun h ↦ hx (h ▸ corner_mem_vertices 0 i)

/-! ### Expansion in tent functions -/

/-- **Expansion in tent functions.** A function `g` continuous on the gasket that follows the rule
from level `m` is `∑_(x ∈ V_m) g(x) ψ_x^m` on the gasket. -/
theorem FollowsRuleFrom.eqOn_sum_tentFunction {g : Plane → ℝ} (hK : sierpinskiIFS.IsAttractor K)
    (hg : FollowsRuleFrom m g) (hc : ContinuousOn g K) :
    EqOn g (fun y ↦ ∑ x ∈ vertices m, g x * tentFunction m x y) K := by
  refine hg.eqOn_of_isAttractor hK (sum_mul _ _ fun x _ ↦ followsRuleFrom_tentFunction m x) hc
    (continuousOn_finsetSum _ fun x _ ↦
      continuousOn_const.mul (continuousOn_tentFunction hK m x)) fun y hy ↦ ?_
  rw [Finset.sum_eq_single_of_mem y hy fun x _ hxy ↦ by
    rw [tentFunction_of_ne hy hxy.symm, mul_zero],
    tentFunction_self hy, mul_one]

/-- **Refinement.** On the gasket, a tent function of level `m` is the combination
`ψ_x^m = ∑_(z ∈ V_n) ψ_x^m(z) ψ_z^n` of the tent functions of a level `n ≥ m`. -/
theorem tentFunction_eq_sum (hK : sierpinskiIFS.IsAttractor K) (hmn : m ≤ n) (x : Plane)
    (hy : y ∈ K) :
    tentFunction m x y = ∑ z ∈ vertices n, tentFunction m x z * tentFunction n z y :=
  ((followsRuleFrom_tentFunction m x).mono hmn).eqOn_sum_tentFunction hK
    (continuousOn_tentFunction hK m x) hy

/-- **Partition of unity.** On the gasket the tent functions of level `m` sum to `1`. -/
theorem sum_tentFunction (hK : sierpinskiIFS.IsAttractor K) (m : ℕ) (hy : y ∈ K) :
    ∑ x ∈ vertices m, tentFunction m x y = 1 := by
  have h := (followsRuleFrom_const m 1).eqOn_sum_tentFunction hK continuousOn_const hy
  simpa using h.symm

/-- On the gasket the values of a tent function lie between `0` and `1`. -/
theorem tentFunction_mem_Icc (hK : sierpinskiIFS.IsAttractor K) (m : ℕ) (x : Plane) (hy : y ∈ K) :
    tentFunction m x y ∈ Icc 0 1 := by
  refine (followsRuleFrom_tentFunction m x).mapsTo_of_isAttractor hK
    (continuousOn_tentFunction hK m x) (fun z hz ↦ ?_) hy
  rcases eq_or_ne z x with rfl | hzx
  · simp [tentFunction_self hz]
  · simp [tentFunction_of_ne hz hzx]

/-! ### Restriction to the cells of level `1` -/

/-- On the cell `Fᵢ`, a tent function of level `m + 1` is determined by its values at the vertices
`Fᵢ z`, `z ∈ V_m`. -/
private theorem tentFunction_succ_cellMap_eq (hK : sierpinskiIFS.IsAttractor K) {i : Fin 3}
    {g : Plane → ℝ} (hg : FollowsRuleFrom m g) (hc : ContinuousOn g K)
    (h : ∀ z ∈ vertices m, tentFunction (m + 1) x (cellMap i z) = g z) (hy : y ∈ K) :
    tentFunction (m + 1) x (cellMap i y) = g y := by
  refine ((followsRuleFrom_tentFunction (m + 1) x).comp_cellMap i).eqOn_of_isAttractor hK hg ?_ hc
    h hy
  simpa using (continuousOn_tentFunction hK (m + 1) x).comp
    (sierpinskiIFS.continuous i).continuousOn (hK.mapsTo i)

/-- **Self-similarity.** The restriction of the tent function `ψ_(Fᵢ x)^(m+1)` to the cell `Fᵢ` is
the tent function `ψ_x^m`. -/
theorem tentFunction_succ_cellMap (hK : sierpinskiIFS.IsAttractor K) (m : ℕ) (i : Fin 3)
    (x : Plane) (hy : y ∈ K) :
    tentFunction (m + 1) (cellMap i x) (cellMap i y) = tentFunction m x y := by
  refine tentFunction_succ_cellMap_eq hK (followsRuleFrom_tentFunction m x)
    (continuousOn_tentFunction hK m x) (fun z hz ↦ ?_) hy
  rw [eqOn_tentFunction _ _ (cellMap_mem_vertices_succ i hz), eqOn_tentFunction _ _ hz]
  simp only [Pi.single_apply, (cellMap_injective i).eq_iff]

/-- The tent function `ψ_x^(m+1)` vanishes on the cell `Fᵢ` when `x` is not the image under `Fᵢ` of
a vertex of level `m`. -/
theorem tentFunction_succ_cellMap_eq_zero (hK : sierpinskiIFS.IsAttractor K) {i : Fin 3}
    (hx : ∀ z ∈ vertices m, cellMap i z ≠ x) (hy : y ∈ K) :
    tentFunction (m + 1) x (cellMap i y) = 0 :=
  tentFunction_succ_cellMap_eq hK (followsRuleFrom_const m 0) continuousOn_const
    (fun z hz ↦ tentFunction_of_ne (cellMap_mem_vertices_succ i hz) (hx z hz)) hy

/-! ### The support of a tent function -/

/-- If the tent function `ψ_x^m` does not vanish at a point `y` of the gasket, then every cell of
level `m` containing `y` has `x` as a corner. -/
theorem exists_wordMap_corner_eq_of_tentFunction_ne_zero (hK : sierpinskiIFS.IsAttractor K)
    {w : List (Fin 3)} (hw : w.length = m) (hy : y ∈ sierpinskiIFS.wordMap w '' K)
    (h : tentFunction m x y ≠ 0) : ∃ i, sierpinskiIFS.wordMap w (corner i) = x := by
  by_contra! hx
  obtain ⟨z, hz, rfl⟩ := hy
  -- On the cell of `w` the tent function is harmonic with corner values `0`.
  have hr := followsRuleFrom_zero_iff.2
    (followsRuleFrom_iff.1 (followsRuleFrom_tentFunction m x) w hw)
  have hc := (continuousOn_tentFunction hK m x).comp
    (sierpinskiIFS.lipschitzWith_wordMap w).continuous.continuousOn
    (sierpinskiIFS.mapsTo_wordMap hK.mapsTo w)
  have h₀ := hr.mapsTo_of_isAttractor hK hc (a := 0) (b := 0) (fun p hp ↦ by
    obtain ⟨i, rfl⟩ := mem_vertices_zero.1 hp
    simp [tentFunction_of_ne (hw ▸ wordMap_corner_mem_vertices w i) (hx i)]) hz
  exact h (by simpa using h₀)

/-- **The support of a tent function.** On the gasket, `ψ_x^m` vanishes at distance more than
`2^(-m)` from `x`. -/
theorem dist_le_of_tentFunction_ne_zero (hK : sierpinskiIFS.IsAttractor K) (hy : y ∈ K)
    (h : tentFunction m x y ≠ 0) : dist y x ≤ (1 / 2) ^ m := by
  obtain ⟨w, hw, hyw⟩ := hK.exists_mem_wordMap_image hy m
  obtain ⟨i, rfl⟩ := exists_wordMap_corner_eq_of_tentFunction_ne_zero hK hw hyw h
  obtain ⟨z, hz, rfl⟩ := hyw
  have hz₁ : dist z (corner i) ≤ 1 :=
    convexHull_min (range_subset_iff.2 fun j ↦ Metric.mem_closedBall.2 (dist_corner_le_one j i))
      (convex_closedBall _ _) (subset_convexHull_of_isAttractor hK hz)
  have hr : (sierpinskiIFS.wordRatio w : ℝ) = (1 / 2) ^ m := by
    subst hw
    conv_lhs => rw [← List.ofFn_get w, IFS.wordRatio_ofFn]
    simp [sierpinskiIFS_ratio]
  calc _ ≤ (sierpinskiIFS.wordRatio w : ℝ) * dist z (corner i) :=
        (sierpinskiIFS.lipschitzWith_wordMap w).dist_le_mul _ _
    _ ≤ (1 / 2) ^ m := hr ▸ mul_le_of_le_one_right (by positivity) hz₁

/-! ### The integral of a tent function -/

section Integral

variable {μ : Measure Plane}

/-- The product of a tent function and a function integrable for a measure carried by the gasket
is integrable. -/
theorem integrable_tentFunction_mul (hK : sierpinskiIFS.IsAttractor K) (hμ : ∀ᵐ y ∂μ, y ∈ K)
    {φ : Plane → ℝ} (hφ : Integrable φ μ) (m : ℕ) (x : Plane) :
    Integrable (fun y ↦ tentFunction m x y * φ y) μ := by
  have hm : AEStronglyMeasurable (tentFunction m x) μ := by
    have h := (continuousOn_tentFunction hK m x).aestronglyMeasurable (μ := μ)
      hK.isCompact.isClosed.measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hμ] at h
  refine hφ.bdd_mul (c := 1) hm (hμ.mono fun y hy ↦ ?_)
  have h := tentFunction_mem_Icc hK m x hy
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h.1, h.2]

variable [IsProbabilityMeasure μ]

/-- The integral of the tent function of `Fᵢ a` of level `m + 1`, for a vertex `a` of level `m`:
the cell `Fᵢ` contributes the tent function of `a`, and a cell `Fⱼ`, `j ≠ i`, contributes only when
`a = pⱼ`, since then `Fᵢ a = Fⱼ pᵢ`. -/
private theorem integral_tentFunction_succ_cellMap (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (i : Fin 3) {a : Plane}
    (ha : a ∈ vertices m) :
    ∫ y, tentFunction (m + 1) (cellMap i a) y ∂μ =
      (∫ y, tentFunction m a y ∂μ + ∑ j ∈ Finset.univ.erase i,
        if a = corner j then ∫ y, tentFunction m (corner i) y ∂μ else 0) / 3 := by
  have hae := hK.ae_mem hμ
  rw [integral_eq_inv_three_smul_sum_cellMap hμ
      (hK.integrable_of_continuousOn hμ (continuousOn_tentFunction hK _ _)),
    smul_eq_mul, inv_mul_eq_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 2
  · exact integral_congr_ae (hae.mono fun y hy ↦ tentFunction_succ_cellMap hK m i a hy)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    split_ifs with haj
    · rw [haj, cellMap_corner_comm]
      exact integral_congr_ae (hae.mono fun y hy ↦ tentFunction_succ_cellMap hK m j _ hy)
    · refine integral_eq_zero_of_ae (hae.mono fun y hy ↦
        tentFunction_succ_cellMap_eq_zero hK (fun b hb h ↦ haj ?_) hy)
      exact ((cellMap_eq_cellMap_iff (Finset.ne_of_mem_erase hj).symm
        (mem_convexHull_of_mem_vertices ha) (mem_convexHull_of_mem_vertices hb)).1 h.symm).1

/-- For the self-similar probability measure with weights `1/3`, the tent function of a corner at
level `m` has integral `(1/3) 3^(-m)`. -/
theorem integral_tentFunction_corner (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (m : ℕ) (i : Fin 3) :
    ∫ y, tentFunction m (corner i) y ∂μ = 1 / 3 * (3 ^ m : ℝ)⁻¹ := by
  induction m with
  | zero =>
    rw [(followsRuleFrom_zero_iff.1 (followsRuleFrom_tentFunction 0 _)).integral_eq hK hμ
      (continuousOn_tentFunction hK 0 _), Finset.sum_eq_single i (fun j _ hji ↦ tentFunction_of_ne
        (corner_mem_vertices 0 j) (corner_injective.ne hji)) (by simp),
      tentFunction_self (corner_mem_vertices 0 i)]
    simp
  | succ m ih =>
    -- The corner `pᵢ = Fᵢ pᵢ` lies in one cell of level `1`.
    have h := integral_tentFunction_succ_cellMap hK hμ i (corner_mem_vertices m i)
    rw [(isFixedPt_cellMap i).eq, Finset.sum_eq_zero fun j hj ↦ ite_eq_right
      (corner_injective.ne (Finset.ne_of_mem_erase hj).symm), ih] at h
    rw [h, pow_succ, mul_inv]
    ring

/-- **The normalising constant of the Laplacian.** For the self-similar probability measure with
weights `1/3`, the tent function of a vertex of level `m` outside the three corners has integral
`(2/3) 3^(-m)`. -/
theorem integral_tentFunction_of_notMem_vertices_zero (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hx : x ∈ vertices m)
    (hx₀ : x ∉ vertices 0) : ∫ y, tentFunction m x y ∂μ = 2 / 3 * (3 ^ m : ℝ)⁻¹ := by
  induction m generalizing x with
  | zero => exact absurd hx hx₀
  | succ m ih =>
    obtain ⟨i, a, ha, rfl⟩ := mem_vertices_succ.1 hx
    rw [integral_tentFunction_succ_cellMap hK hμ i ha, pow_succ, mul_inv]
    by_cases ha₀ : a ∈ vertices 0
    · -- A junction point `Fᵢ pₖ = Fₖ pᵢ` lies in two cells of level `1`.
      obtain ⟨k, rfl⟩ := mem_vertices_zero.1 ha₀
      have hki : k ≠ i := by
        rintro rfl
        exact hx₀ (by simp)
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩)
        fun j _ hjk ↦ ite_eq_right (corner_injective.ne hjk.symm), ite_eq_left rfl,
        integral_tentFunction_corner hK hμ, integral_tentFunction_corner hK hμ]
      ring
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h : a = corner j ↦
        ha₀ (h ▸ corner_mem_vertices 0 j),
        ih ha ha₀]
      ring

end Integral

/-! ### The level Laplacians -/

/-- The level form of level `n ≥ m` against the tent function `ψ_x^m` is the Laplacian of level
`m` at `x`. -/
theorem energyForm_tentFunction_left (hmn : m ≤ n) (hx : x ∈ vertices m) (v : Plane → ℝ) :
    energyForm n (tentFunction m x) v = ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) ⟨x, hx⟩ := by
  rw [energyForm_comm, (followsRuleFrom_tentFunction m x).energyForm_eq hmn, energyForm_comm,
    energyForm_congr (eqOn_tentFunction m x) (fun _ _ ↦ rfl), energyForm_single_left_of_mem hx]

/-- **The Laplacian of level `m` in terms of a later level.** For `n ≥ m` and `x ∈ V_m`,
`(L_m v)(x) = ∑_(y ∈ V_n) ψ_x^m(y) (L_n v)(y)`. -/
theorem levelNetwork_laplacian_mulVec_eq_sum_tentFunction (hmn : m ≤ n) (x : ↥(vertices m))
    (v : Plane → ℝ) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) x =
      ∑ y : ↥(vertices n), tentFunction m x y * ((levelNetwork n).laplacian *ᵥ fun z ↦ v z) y := by
  rw [← energyForm_tentFunction_left hmn x.property, energyForm_apply, dotProduct]

end TauCeti.SierpinskiGasket
