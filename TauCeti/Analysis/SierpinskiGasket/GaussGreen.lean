/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SierpinskiGasket.Energy.Form
public import TauCeti.Analysis.SierpinskiGasket.Measure
public import TauCeti.Analysis.SierpinskiGasket.NormalDerivative
import TauCeti.Analysis.SierpinskiGasket.LaplaceEquation

/-!
# The Gauss–Green formula on the Sierpiński gasket

Let `K` be an attractor of the Sierpiński system and `μ` the self-similar probability measure with
weights `1/3`, which gives each cell of level `m` mass `3^(-m)`. If `Δv = φ` on `K`, then for every
`u` continuous on `K` the level forms `E_m(u, v)` converge, and

`lim E_m(u, v) = ∑ᵢ u(pᵢ) ∂ₙv(pᵢ) - ∫_K u φ dμ`

(`IsLaplacianOn.tendsto_energyForm`). Indeed `E_m(u, v) = ∑_x u(x) (L_m v)(x)` over the vertices of
level `m`. The three corners contribute the normal derivatives. At the other vertices the Laplacian
`L_m v` is close to `-(2/3) 3^(-m) φ`, so they contribute a quadrature sum for `-∫ u φ dμ`
(`tendsto_smul_sum_vertices_sdiff`).

If `u` has finite energy as well, the limit is the energy form `E(u, v)`, so that
`E(u, v) = ∑ᵢ u(pᵢ) ∂ₙv(pᵢ) - ∫_K u φ dμ` (`IsLaplacianOn.energyFormLimit_eq`). For `u` vanishing at
the corners this is the weak form `E(u, v) = -∫_K u φ dμ` of Poisson's equation `Δv = φ`.

Since the level forms are symmetric, exchanging `u` and `v` gives the Gauss–Green formula
`∫ (u Δv - v Δu) dμ = ∑ᵢ (u ∂ₙv - v ∂ₙu)(pᵢ)`
(`IsLaplacianOn.integral_mul_sub_mul_eq_sum_normalDerivative`), and `u = 1` gives
`∫ Δv dμ = ∑ᵢ ∂ₙv(pᵢ)` (`IsLaplacianOn.integral_laplacian_eq_sum_normalDerivative`). Taking for `u`
the harmonic function `h` with value `1` at one corner `pᵢ` and `0` at the other two gives the
normal derivative of `v` at `pᵢ` from the corner values of `v` and the integral `∫ h Δv dμ`
(`IsLaplacianOn.normalDerivative_eq_add_integral`).

Taking `u = v` in the limit of the level forms, the energy of `v` is
`∑ᵢ v(pᵢ) ∂ₙv(pᵢ) - ∫ v Δv dμ` (`IsLaplacianOn.energyLimit_eq`), in particular finite. Applied to
the difference of two functions with the same Laplacian and the same corner values, this shows that
the difference has no energy, so that the Dirichlet problem for Poisson's equation has at most one
solution (`IsLaplacianOn.eqOn_of_forall_corner_eq`).

## Main results

* `TauCeti.SierpinskiGasket.IsLaplacianOn.tendsto_energyForm`: the limit of the level forms.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.energyFormLimit_eq`: the energy form against a function
  with a Laplacian.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.integral_mul_sub_mul_eq_sum_normalDerivative`: the
  Gauss–Green formula.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.energyLimit_eq`: the energy of a function with a
  Laplacian.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.eqOn_of_forall_corner_eq`: uniqueness in the Dirichlet
  problem for Poisson's equation.
* `TauCeti.SierpinskiGasket.IsLaplacianOn.normalDerivative_eq_add_integral`: the normal derivatives
  from the corner values and integrals of the Laplacian against harmonic functions.

## References

* J. Kigami, *Harmonic calculus on p.c.f. self-similar sets*, Trans. Amer. Math. Soc. 335
  (1993), 721–755, Lemma 6.4, Theorem 6.5, Lemma 6.8, Theorem 6.9 and Proposition 7.3.
* R. S. Strichartz, *Analysis on fractals*, Notices Amer. Math. Soc. 46 (1999), 1199–1208,
  eq. (10) and Theorem 1.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix

namespace TauCeti.SierpinskiGasket

namespace IsLaplacianOn

variable {K : Set Plane} {u v φ ψ : Plane → ℝ}

/-- If a level Laplacian `l` at a vertex, scaled by `-(3/2) 3^m`, is within `δ` of `b`, then for
`|a| ≤ C` the product `a l` is within `(2/3) 3^(-m) C δ` of `-(2/3) 3^(-m) a b`. -/
private theorem abs_add_mul_le {a b l C δ : ℝ} (m : ℕ) (ha : |a| ≤ C)
    (hl : |-(3 / 2 * 3 ^ m) * l - b| ≤ δ) :
    |2 / 3 * (3 ^ m)⁻¹ * (a * b) + a * l| ≤ 2 / 3 * (3 ^ m)⁻¹ * (C * δ) := by
  have hsplit : 2 / 3 * (3 ^ m)⁻¹ * (a * b) + a * l =
      -(2 / 3 * (3 ^ m)⁻¹ * (a * (-(3 / 2 * 3 ^ m) * l - b))) := by
    field_simp
    ring
  rw [hsplit, abs_neg, abs_mul, abs_of_pos (by positivity), abs_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ha hl (abs_nonneg _) ((abs_nonneg a).trans ha)) (by positivity)

open Classical in
/-- The weights `(2/3) 3^(-m)` of the non-corner vertices of level `m` sum to at most `1`. -/
private theorem mul_card_vertices_sdiff_le_one (m : ℕ) :
    2 / 3 * (3 ^ m : ℝ)⁻¹ * (vertices m \ vertices 0).card ≤ 1 := by
  have h : (2 * (vertices m \ vertices 0).card + 3 : ℝ) = 3 ^ (m + 1) :=
    mod_cast two_mul_card_vertices_sdiff_add m
  rw [pow_succ] at h
  field_simp
  linarith

open Classical in
/-- The part of the level forms `E_m(u, v)` off the corners converges to `-∫ u φ dμ`: at a
non-corner vertex `x` the Laplacian of level `m` is close to `-(2/3) 3^(-m) φ(x)`, so this part is
close to a Riemann sum of `-u φ`. -/
private theorem tendsto_sum_vertices_sdiff {μ : Measure Plane} [IsProbabilityMeasure μ]
    (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ)
    (hu : ContinuousOn u K) :
    Tendsto (fun m ↦ ∑ x ∈ vertices m \ vertices 0, u x * energyForm m (Pi.single x 1) v) atTop
      (𝓝 (-∫ x in K, u x * φ x ∂μ)) := by
  obtain ⟨C, hC⟩ := hK.isCompact.exists_bound_of_continuousOn hu
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ (corner_mem_of_isAttractor hK 0))
  have hmain := (tendsto_smul_sum_vertices_sdiff hK hμ (hu.mul hv.continuousOn_laplacian)).neg
  -- It remains to compare the level Laplacians with the values of `φ`.
  refine hmain.congr_dist (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hCδ⟩ : ∃ δ > 0, C * δ < ε := exists_pos_mul_lt hε C
  obtain ⟨M, hM⟩ := (isLaplacianOn_def.1 hv).2.2 δ hδ
  refine ⟨M, fun m hm ↦ ?_⟩
  have hterm : ∀ x ∈ vertices m \ vertices 0,
      |2 / 3 * (3 ^ m)⁻¹ * (u x * φ x) + u x * energyForm m (Pi.single x 1) v| ≤
        2 / 3 * (3 ^ m)⁻¹ * (C * δ) := by
    intro x hx
    obtain ⟨hx, hx₀⟩ := Finset.mem_sdiff.1 hx
    rw [energyForm_single_left_of_mem hx]
    exact abs_add_mul_le m
      (hC x (vertexSet_subset_of_isAttractor hK (vertices_subset_vertexSet m hx)))
      (hM m hm ⟨x, hx⟩ hx₀)
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_comm, Real.dist_eq, sub_neg_eq_add,
    smul_eq_mul, Finset.mul_sum, add_comm, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ _x ∈ vertices m \ vertices 0, 2 / 3 * (3 ^ m : ℝ)⁻¹ * (C * δ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 2 / 3 * (3 ^ m : ℝ)⁻¹ * (vertices m \ vertices 0).card * (C * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 1 * (C * δ) := by
        gcongr
        exact mul_card_vertices_sdiff_le_one m
    _ < ε := by rwa [one_mul]

variable {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- **The Gauss–Green formula, weak form.** Let `K` be an attractor of the Sierpiński system and `μ`
its self-similar probability measure with weights `1/3`. If `Δv = φ` on `K`, then for every `u`
continuous on `K` the level forms `E_m(u, v)` converge to `∑ᵢ u(pᵢ) ∂ₙv(pᵢ) - ∫ u φ dμ` (Kigami,
Lemma 6.8). -/
theorem tendsto_energyForm (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ)
    (hu : ContinuousOn u K) :
    Tendsto (fun m ↦ energyForm m u v) atTop
      (𝓝 (∑ i, u (corner i) * normalDerivative v i - ∫ x in K, u x * φ x ∂μ)) := by
  classical
  have hcorner : Tendsto (fun m ↦ ∑ i, u (corner i) *
      ((levelNetwork m).laplacian *ᵥ fun y ↦ v y) (cornerVertex m i)) atTop
      (𝓝 (∑ i, u (corner i) * normalDerivative v i)) :=
    tendsto_finsetSum _ fun i _ ↦ (hv.tendsto_normalDerivative hK i).const_mul _
  rw [sub_eq_add_neg]
  refine (hcorner.add (hv.tendsto_sum_vertices_sdiff hK hμ hu)).congr fun m ↦ ?_
  rw [energyForm_eq_sum_mul_single, ← Finset.sum_sdiff (monotone_vertices (Nat.zero_le m)),
    add_comm, sum_vertices_zero]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [energyForm_single_corner_left]

/-- **The Gauss–Green formula.** If `Δu = ψ` and `Δv = φ` on the gasket `K`, then
`∫ (u φ - v ψ) dμ = ∑ᵢ (u(pᵢ) ∂ₙv(pᵢ) - v(pᵢ) ∂ₙu(pᵢ))` (Kigami, Theorem 6.5). -/
theorem integral_mul_sub_mul_eq_sum_normalDerivative (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hu : IsLaplacianOn K u ψ)
    (hv : IsLaplacianOn K v φ) :
    ∫ x in K, (u x * φ x - v x * ψ x) ∂μ =
      ∑ i, (u (corner i) * normalDerivative v i - v (corner i) * normalDerivative u i) := by
  have h := tendsto_nhds_unique (hv.tendsto_energyForm hK hμ hu.continuousOn)
    ((hu.tendsto_energyForm hK hμ hv.continuousOn).congr fun m ↦ energyForm_comm m v u)
  have huφ : IntegrableOn (fun x ↦ u x * φ x) K μ :=
    (hu.continuousOn.mul hv.continuousOn_laplacian).integrableOn_compact hK.isCompact
  have hvψ : IntegrableOn (fun x ↦ v x * ψ x) K μ :=
    (hv.continuousOn.mul hu.continuousOn_laplacian).integrableOn_compact hK.isCompact
  rw [integral_sub huφ hvψ, Finset.sum_sub_distrib]
  linarith

/-- **Normal derivatives as integrals.** Let `h` be harmonic and continuous on the gasket `K`, with
value `1` at the corner `pᵢ` and `0` at the other two. If `Δv = φ` on `K`, then
`∂ₙv(pᵢ) = 2 v(pᵢ) - v(pᵢ₊₁) - v(pᵢ₊₂) + ∫ h φ dμ`. The first three terms are the normal derivative
at `pᵢ` of the harmonic function with the corner values of `v`. -/
theorem normalDerivative_eq_add_integral (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ)
    {h : Plane → ℝ} (hh : IsHarmonic h) (hc : ContinuousOn h K) {i : Fin 3}
    (hi : h ∘ corner = Pi.single i 1) :
    normalDerivative v i =
      2 * v (corner i) - v (corner (i + 1)) - v (corner (i + 2)) + ∫ x in K, h x * φ x ∂μ := by
  have hb (j : Fin 3) : h (corner j) = if j = i then 1 else 0 := by
    simpa [Pi.single_apply] using congrFun hi j
  have hG := (hh.isLaplacianOn_zero hc).integral_mul_sub_mul_eq_sum_normalDerivative hK hμ hv
  simp only [Pi.zero_apply, mul_zero, sub_zero, hh.normalDerivative_eq, hb] at hG
  rw [hG]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- **The divergence theorem.** The integral of the Laplacian of `v` over the gasket is the sum of
the normal derivatives of `v` at the three corners. -/
theorem integral_laplacian_eq_sum_normalDerivative (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ) :
    ∫ x in K, φ x ∂μ = ∑ i, normalDerivative v i := by
  simpa using (isLaplacianOn_const K 1).integral_mul_sub_mul_eq_sum_normalDerivative hK hμ hv

/-- **The energy of a function with a Laplacian.** If `Δv = φ` on the gasket, then
`E(v) = ∑ᵢ v(pᵢ) ∂ₙv(pᵢ) - ∫ v φ dμ`. -/
theorem energyLimit_eq (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ) :
    energyLimit v = ENNReal.ofReal
      (∑ i, v (corner i) * normalDerivative v i - ∫ x in K, v x * φ x ∂μ) := by
  have h := hv.tendsto_energyForm hK hμ hv.continuousOn
  simp only [energyForm_self] at h
  rw [energyLimit_def]
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn ↦
    ENNReal.ofReal_le_ofReal (monotone_energy v hmn)) (ENNReal.tendsto_ofReal h)

omit [IsProbabilityMeasure μ] in
/-- **A function with a Laplacian has finite energy.** -/
theorem energyLimit_ne_top (hK : sierpinskiIFS.IsAttractor K) (hv : IsLaplacianOn K v φ) :
    energyLimit v ≠ ⊤ := by
  obtain ⟨ν, ⟨hν, hνs⟩, -⟩ := hK.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 3⁻¹)
    (by simp [ENNReal.mul_inv_cancel])
  rw [hv.energyLimit_eq hK hνs]
  exact ENNReal.ofReal_ne_top

omit [IsProbabilityMeasure μ] in
/-- A function with a Laplacian on the gasket belongs to the domain of the energy. -/
theorem mem_energyDomain (hK : sierpinskiIFS.IsAttractor K) (hv : IsLaplacianOn K v φ) :
    v ∈ energyDomain :=
  SierpinskiGasket.mem_energyDomain.2 (hv.energyLimit_ne_top hK)

/-- **The Gauss–Green formula for the energy form.** If `Δv = φ` on the gasket `K`, then
`E(u, v) = ∑ᵢ u(pᵢ) ∂ₙv(pᵢ) - ∫ u φ dμ` for every `u` of finite energy continuous on `K` (Kigami,
Proposition 7.3). Every function of finite energy agrees on the vertices with one that is also
continuous on `K` (`exists_continuousOn_eqOn_of_energyLimit_ne_top`). -/
theorem energyFormLimit_eq (hK : sierpinskiIFS.IsAttractor K)
    (hμ : sierpinskiIFS.IsSelfSimilarMeasure (fun _ ↦ 3⁻¹) μ) (hv : IsLaplacianOn K v φ)
    (u : energyDomain) (hu : ContinuousOn (u : Plane → ℝ) K) :
    energyFormLimit u ⟨v, hv.mem_energyDomain hK⟩ =
      ∑ i, (u : Plane → ℝ) (corner i) * normalDerivative v i -
        ∫ x in K, (u : Plane → ℝ) x * φ x ∂μ :=
  tendsto_nhds_unique (SierpinskiGasket.tendsto_energyForm u ⟨v, hv.mem_energyDomain hK⟩)
    (hv.tendsto_energyForm hK hμ hu)

omit [IsProbabilityMeasure μ] in
/-- **Uniqueness in the Dirichlet problem for Poisson's equation.** Two functions with the same
Laplacian on the gasket `K` and the same values at the three corners agree on `K`: the energy of
their difference vanishes. -/
theorem eqOn_of_forall_corner_eq (hK : sierpinskiIFS.IsAttractor K) (hu : IsLaplacianOn K u φ)
    (hv : IsLaplacianOn K v φ) (h : ∀ i, u (corner i) = v (corner i)) : EqOn u v K := by
  obtain ⟨ν, ⟨hν, hνs⟩, -⟩ := hK.existsUnique_isSelfSimilarMeasure (p := fun _ ↦ 3⁻¹)
    (by simp [ENNReal.mul_inv_cancel])
  have hd := hu.sub hv
  have h0 : energyLimit (u - v) = 0 := by
    rw [hd.energyLimit_eq hK hνs]
    simp [h]
  refine EqOn.of_subset_closure (fun x hx ↦ ?_) hu.continuousOn hv.continuousOn
    (vertexSet_subset_of_isAttractor hK) (closure_vertexSet hK).ge
  have := energyLimit_eq_zero_iff.1 h0 x hx (corner 0)
    (vertices_subset_vertexSet 0 (corner_mem_vertices 0 0))
  simpa [h, sub_eq_zero] using this

end IsLaplacianOn

end TauCeti.SierpinskiGasket
