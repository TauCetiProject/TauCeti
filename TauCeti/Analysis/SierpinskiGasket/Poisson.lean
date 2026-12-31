/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Laplacian
public import TauCeti.Analysis.SierpinskiGasket.TentFunction
import TauCeti.Analysis.SierpinskiGasket.GaussGreen
import TauCeti.Data.Set.UnionLift

/-!
# The level systems of Poisson's equation on the Sierpiński gasket

Let `ψ_x^m` be the tent function of a vertex `x` of level `m`. Poisson's equation `Δg = φ` on the
gasket `K` is solved through the systems

`-(L_m g)(x) = ∫ ψ_x^m φ dμ`, for `x ∈ V_m \ V₀`,

one for each level `m`, where `L_m` is the Laplacian of the level network and `μ` the self-similar
probability measure with weights `1/3`. The systems of different levels are consistent: a solution
at level `n` is a solution at every level `m ≤ n`
(`levelNetwork_laplacian_mulVec_eq_neg_integral_of_le`), because `ψ_x^m` is a combination of the
tent functions of level `n`, with the same coefficients as in the expression of `L_m` through
`L_n`. So there is one function `g` on `V_*`, with prescribed corner values, that solves all of
them (`exists_levelNetwork_laplacian_mulVec_eq_neg_integral`), and it is unique
(`eqOn_vertexSet_of_levelNetwork_laplacian_mulVec_eq`). These statements hold for every measure
carried by the gasket and every integrable `φ`.

If `φ` is continuous on `K` and a solution `g` of all the level systems is continuous on `K`, then
`Δg = φ` on `K`
(`isLaplacianOn_of_levelNetwork_laplacian_mulVec_eq_neg_integral`): the scaled level Laplacian
at `x` is the mean of `φ` with respect to the weight `ψ_x^m`, which has total mass `(2/3) 3^(-m)`
and is supported within `2^(-m)` of `x`. Conversely, every solution of `Δg = φ` solves all the level
systems (`IsLaplacianOn.levelNetwork_laplacian_mulVec_eq_neg_integral`), by the Gauss–Green formula
for `ψ_x^m`. The solution constructed here is given on `V_*` only; its continuous extension to `K`
is not treated in this file.

## Main results

* `TauCeti.SierpinskiGasket.exists_levelNetwork_laplacian_mulVec_eq_neg_integral`: the compatible
  solutions of the level systems.
* `TauCeti.SierpinskiGasket.isLaplacianOn_of_levelNetwork_laplacian_mulVec_eq_neg_integral`: a
  continuous solution of the level systems solves Poisson's equation.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.levelNetwork_laplacian_mulVec_eq_neg_integral`: a solution
  of Poisson's equation solves the level systems.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Definition 6.1, Theorem 5.8 (2), Lemma 6.8 and Theorem 6.9.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix

namespace TauCeti.SierpinskiGasket

variable {K : Set Plane} {m n : ℕ} {μ : Measure Plane} {φ : Plane → ℝ}

/-- **Consistency of the level systems.** Let `μ` be a measure carried by the gasket and
`φ` integrable. If the Laplacian of level `n` of `v` is `-∫ ψ_y^n φ dμ` at every vertex `y` of
level `n` outside the corners, then the same holds at every level `m ≤ n`. -/
theorem levelNetwork_laplacian_mulVec_eq_neg_integral_of_le (hK : sierpinskiIFS.IsAttractor K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hφ : Integrable φ μ) (hmn : m ≤ n) {v : Plane → ℝ}
    (hv : ∀ y : ↥(vertices n), (y : Plane) ∉ vertices 0 →
      ((levelNetwork n).laplacian *ᵥ fun z ↦ v z) y = -∫ z, tentFunction n y z * φ z ∂μ)
    (x : ↥(vertices m)) (hx : (x : Plane) ∉ vertices 0) :
    ((levelNetwork m).laplacian *ᵥ fun z ↦ v z) x = -∫ z, tentFunction m x z * φ z ∂μ := by
  have hterm (y : ↥(vertices n)) :
      tentFunction m x y * ((levelNetwork n).laplacian *ᵥ fun z ↦ v z) y =
        -∫ z, tentFunction m x y * (tentFunction n y z * φ z) ∂μ := by
    by_cases hy : (y : Plane) ∈ vertices 0
    · -- `ψ_x^m` vanishes at the corners, which are vertices of level `m` other than `x`.
      have hyx : (y : Plane) ≠ x := fun h ↦ hx (h ▸ hy)
      simp [tentFunction_of_ne (monotone_vertices (Nat.zero_le m) hy) hyx]
    · rw [hv y hy, integral_const_mul, mul_neg]
  rw [levelNetwork_laplacian_mulVec_eq_sum_tentFunction hmn]
  simp only [hterm, Finset.sum_neg_distrib]
  refine congrArg _ ((integral_finsetSum Finset.univ fun (y : ↥(vertices n)) _ ↦
    (integrable_tentFunction_mul hK hμ hφ n y).const_mul (tentFunction m x y)).symm.trans
      (integral_congr_ae (hμ.mono fun z hz ↦ ?_)))
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [Finset.sum_coe_sort (vertices n) fun y ↦ tentFunction m x y * tentFunction n y z,
    ← tentFunction_eq_sum hK hmn _ hz]

/-- **Compatible solutions of the level systems of Poisson's equation.** Let `μ` be a measure
carried by the gasket and `φ` integrable. For all corner values `b` there is a function `g` on the
vertices with `g(pᵢ) = bᵢ` that solves `-(L_m g)(x) = ∫ ψ_x^m φ dμ` at every vertex `x` of every
level `m` outside the corners (Kigami, Theorem 5.8 (2) and Theorem 6.9). -/
theorem exists_levelNetwork_laplacian_mulVec_eq_neg_integral (hK : sierpinskiIFS.IsAttractor K)
    (hμ : ∀ᵐ y ∂μ, y ∈ K) (hφ : Integrable φ μ) (b : Fin 3 → ℝ) :
    ∃ g : Plane → ℝ, (∀ i, g (corner i) = b i) ∧
      ∀ (m : ℕ) (x : ↥(vertices m)), (x : Plane) ∉ vertices 0 →
        ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = -∫ y, tentFunction m x y * φ y ∂μ := by
  classical
  obtain ⟨β, hβ⟩ := corner_injective.surjective_comp_right b
  -- `u m` is the solution of the system of level `m`.
  have hex (m : ℕ) : ∃ u : Plane → ℝ, EqOn u β (vertices 0) ∧
      ∀ x : ↥(vertices m), (x : Plane) ∉ vertices 0 →
        ((levelNetwork m).laplacian *ᵥ fun y ↦ u y) x = -∫ y, tentFunction m x y * φ y ∂μ := by
    obtain ⟨u, hu, hL⟩ := (existsUnique_levelNetwork_laplacian_mulVec_eq m (fun x ↦ β x)
      fun x ↦ -∫ y, tentFunction m x y * φ y ∂μ).exists
    obtain ⟨U, rfl⟩ := Subtype.val_injective.surjective_comp_right u
    exact ⟨U, fun x hx ↦ hu ⟨x, monotone_vertices (Nat.zero_le m) hx⟩ hx, hL⟩
  choose u hu hL using hex
  -- The solution of a later level solves the system of level `m`, so it agrees with `u m`.
  have hcons {m n : ℕ} (hmn : m ≤ n) : EqOn (u n) (u m) (vertices m) :=
    eqOn_vertices_of_levelNetwork_laplacian_mulVec_eq ((hu n).trans (hu m).symm) fun x hx ↦
      (levelNetwork_laplacian_mulVec_eq_neg_integral_of_le hK hμ hφ hmn (hL n) x hx).trans
        (hL m x hx).symm
  obtain ⟨g, hg⟩ := exists_forall_eqOn_of_monotone
    (s := fun n ↦ (vertices n : Set Plane)) (fun _ _ h ↦ monotone_vertices h)
    fun n ↦ hcons n.le_succ
  refine ⟨g, fun i ↦ ?_, fun m x hx ↦ ?_⟩
  · rw [hg 0 (corner_mem_vertices 0 i), hu 0 (corner_mem_vertices 0 i)]
    exact congrFun hβ i
  · rw [← hL m x hx, funext fun y : ↥(vertices m) ↦ hg m y.property]

/-- The mean of `φ` with weight a tent function is close to the value of `φ` at its vertex. Let `μ`
be the self-similar probability measure with weights `1/3`, `φ` integrable, and `x` a vertex of
level `m` outside the corners. If `φ` varies by at most `ε` within `2^(-m)` of `x` on the gasket,
then `∫ ψ_x^m φ dμ` differs from `(2/3) 3^(-m) φ(x)` by at most `(2/3) 3^(-m) ε`. -/
theorem abs_integral_tentFunction_mul_sub_le [IsProbabilityMeasure μ]
    (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hφ : Integrable φ μ) {x : Plane}
    (hx : x ∈ vertices m) (hx₀ : x ∉ vertices 0) {ε : ℝ}
    (hε : ∀ y ∈ K, dist y x ≤ (1 / 2) ^ m → |φ y - φ x| ≤ ε) :
    |∫ y, tentFunction m x y * φ y ∂μ - 2 / 3 * (3 ^ m : ℝ)⁻¹ * φ x| ≤
      2 / 3 * (3 ^ m : ℝ)⁻¹ * ε := by
  have hae := hK.ae_mem hμ
  have hi (c : ℝ) := integrable_tentFunction_mul hK hae (integrable_const (μ := μ) c) m x
  rw [← integral_tentFunction_of_notMem_vertices_zero hK hμ hx hx₀, ← integral_mul_const (φ x),
    ← integral_mul_const ε, ← integral_sub (integrable_tentFunction_mul hK hae hφ m x) (hi _),
    ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hi ε) (hae.mono fun y hy ↦ ?_)
  have h₀ := (tentFunction_mem_Icc hK m x hy).1
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg h₀, Real.norm_eq_abs]
  rcases eq_or_ne (tentFunction m x y) 0 with h | h
  · simp [h]
  · exact mul_le_mul_of_nonneg_left (hε y hy (dist_le_of_tentFunction_ne_zero hK hy h)) h₀

/-- **Continuous solutions of the level systems solve Poisson's equation.** Let `μ` be the
self-similar probability measure with weights `1/3` and let `φ` and `g` be continuous on the gasket
`K`. If `-(L_m g)(x) = ∫ ψ_x^m φ dμ` at every vertex `x` of every level `m` outside the corners,
then `Δg = φ` on `K`. -/
theorem isLaplacianOn_of_levelNetwork_laplacian_mulVec_eq_neg_integral [IsProbabilityMeasure μ]
    (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) {g : Plane → ℝ}
    (hg : ContinuousOn g K) (hφ : ContinuousOn φ K)
    (h : ∀ (m : ℕ) (x : ↥(vertices m)), (x : Plane) ∉ vertices 0 →
      ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = -∫ y, tentFunction m x y * φ y ∂μ) :
    IsLaplacianOn K g φ := by
  refine isLaplacianOn_def.2 ⟨hg, hφ, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hφδ⟩ := Metric.uniformContinuousOn_iff.1
    (hK.isCompact.uniformContinuousOn_of_continuous hφ) ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨M, fun m hm x hx ↦ ?_⟩
  have hφi := hK.integrable_of_continuousOn hμ hφ
  have hxK := vertexSet_subset_of_isAttractor hK (vertices_subset_vertexSet m x.property)
  have key := abs_integral_tentFunction_mul_sub_le hK hμ hφi x.property hx (ε := ε)
    fun y hy hyx ↦ (hφδ y hy x hxK (hyx.trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hM))).le
  have hc : (3 / 2 * 3 ^ m : ℝ) * (2 / 3 * (3 ^ m)⁻¹) = 1 := by field_simp
  rw [h m x hx, neg_mul_neg]
  calc _ = |3 / 2 * 3 ^ m * (∫ y, tentFunction m x y * φ y ∂μ - 2 / 3 * (3 ^ m : ℝ)⁻¹ * φ x)| := by
        rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_assoc (3 / 2 * 3 ^ m : ℝ) (2 / 3), hc, one_mul]
    _ ≤ 3 / 2 * 3 ^ m * (2 / 3 * (3 ^ m : ℝ)⁻¹ * ε) := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left key (by positivity)
    _ = ε := by rw [← mul_assoc, hc, one_mul]

/-- **Solutions of Poisson's equation solve the level systems.** Let `μ` be the self-similar
probability measure with weights `1/3`. If `Δg = φ` on the gasket, then
`-(L_m g)(x) = ∫ ψ_x^m φ dμ` at every vertex `x` of every level `m` outside the corners. -/
theorem IsLaplacianOn.levelNetwork_laplacian_mulVec_eq_neg_integral [IsProbabilityMeasure μ]
    (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) {g : Plane → ℝ}
    (hg : IsLaplacianOn K g φ) (x : ↥(vertices m)) (hx : (x : Plane) ∉ vertices 0) :
    ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x = -∫ y, tentFunction m x y * φ y ∂μ := by
  -- The level forms of `ψ_x^m` and `g` are constant from level `m` on.
  have hlim := (tendsto_const_nhds (x := ((levelNetwork m).laplacian *ᵥ fun y ↦ g y) x)).congr'
    ((eventually_ge_atTop m).mono fun n hn ↦ (energyForm_tentFunction_left hn x.property g).symm)
  have h := tendsto_nhds_unique hlim
    (hg.tendsto_energyForm hK hμ (continuousOn_tentFunction hK m x))
  simpa [tentFunction_apply_corner hx, Measure.restrict_eq_self_of_ae_mem (hK.ae_mem hμ)] using h

end TauCeti.SierpinskiGasket
