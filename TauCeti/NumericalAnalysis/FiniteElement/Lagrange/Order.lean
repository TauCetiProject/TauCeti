/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Parabolic.RitzError
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Approximation

/-!
# The approximation order of Lagrange finite element spaces

The conforming Lagrange spaces of degree `k ≥ 1` with zero boundary values have approximation
order `k + 1` in `L²`: on shape-regular meshes of `Ω` with connected stars and mesh size at most
`h`, every `w ∈ H¹₀(Ω) ∩ H^s(Ω)`, `1 ≤ s ≤ k + 1`, has a Lagrange function `χ` with zero boundary
values and `‖w - χ‖ + h ‖∇(w - χ)‖ ≤ C h^s |w|_{H^s}`. The degree must be positive: a continuous
piecewise constant function with zero boundary values vanishes.

This is the hypothesis `TauCeti.HasApproximationOrder` under which the error estimates for the Ritz
projection and for Galerkin methods for the heat equation are proved.

## Main results

* `TauCeti.exists_hasApproximationOrder_lagrangeSubmoduleW1p0`: a family of meshes `T h` with mesh
  sizes at most `h` gives trial spaces of approximation order `k + 1`. The constant depends only on
  the dimension, the degree and the shape bound.
* `TauCeti.exists_hasApproximationOrder_and_eq_lagrangeSubmoduleW1p0`: the Lagrange space of any
  single nonempty mesh of `Ω` with connected stars and the given shape bound is a member, at a
  positive parameter at most its mesh size, of a family of approximation order `k + 1` with a
  constant independent of the mesh. So an estimate that is uniform over such families is uniform
  over these meshes.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  (1.11), p. 4.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer, 2008, (4.8.7)–(4.8.16), pp. 122–123.
-/

public section

open MeasureTheory TopologicalSpace Set

namespace TauCeti

variable {d : ℕ} [NeZero d]

/-- The approximation bound on one mesh, at a parameter `h` with `M.meshSize ≤ L h`. -/
private theorem exists_lagrangeSubmoduleW1p0_norm_value_add_mul_norm_gradient_le {k : ℕ}
    (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (M : SimplicialMesh d),
      M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ {L h : ℝ}, 1 ≤ L → M.meshSize ≤ L * h → ∀ s, 1 ≤ s → s ≤ k + 1 →
      ∀ (w : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 s),
        Wkp.value s ws = W1p.value (w : W1p volume Ω 2) →
        ∃ χ ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
          ‖W1p.value ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ +
              h * ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ ≤
            C * L ^ (k + 1) * h ^ s * Wkp.seminorm s s le_rfl ws := by
  obtain ⟨C, hC, happ⟩ := exists_lagrangeSubmoduleW1p0_norm_value_sub_le_and_norm_gradient_sub_le
    (d := d) (p := 2) (by norm_num) hk σ
  refine ⟨2 * C, by positivity, fun {Ω} M hΩ hσ hM {L h} hL hMh s hs1 hsk w ws hws ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs1
  obtain ⟨χ, hχ, hval, hgrad⟩ := happ M hΩ hσ hM s (by omega) ws w
    (W1p.ext_value (by rw [Wkp.value_firstOrder, hws]))
  refine ⟨χ, hχ, ?_⟩
  set N := Wkp.seminorm (s + 1) (s + 1) le_rfl ws
  have : 0 ≤ N := apply_nonneg _ _
  have hm := M.meshSize_nonneg
  have hLh : 0 ≤ L * h := hm.trans hMh
  have hh : 0 ≤ h := nonneg_of_mul_nonneg_right hLh (one_pos.trans_le hL)
  calc
    _ ≤ C * (L * h) ^ (s + 1) * N + L * h * (C * (L * h) ^ s * N) := by
      refine add_le_add (hval.trans (by gcongr)) (mul_le_mul (le_mul_of_one_le_left hh hL)
        (hgrad.trans (by gcongr)) (norm_nonneg _) hLh)
    _ = 2 * C * L ^ (s + 1) * h ^ (s + 1) * N := by ring
    _ ≤ 2 * C * L ^ (k + 1) * h ^ (s + 1) * N := by gcongr

/-- **Lagrange elements have approximation order `k + 1`.** For positive degree `k` and shape bound
`σ` there is a constant `C`, depending only on `d`, `k` and `σ`, such that for every open set `Ω`
and every family of meshes `T h` of `Ω`, `0 < h < 1`, with mesh size at most `h`, connected stars
and `h_K ≤ σ ρ_K` on every cell, the Lagrange functions of degree `k` with zero boundary values on
`T h` have approximation order `k + 1` in `H¹₀(Ω)` with constant `C`. -/
theorem exists_hasApproximationOrder_lagrangeSubmoduleW1p0 {k : ℕ} (hk : 0 < k) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Opens (EuclideanSpace ℝ (Fin d))} (T : ℝ → SimplicialMesh d),
      (∀ h ∈ Ioo (0 : ℝ) 1, (T h).domainOpens = Ω) →
      (∀ h ∈ Ioo (0 : ℝ) 1, ∀ i, ((T h).cell i).cellDiam ≤ σ * ((T h).cell i).cellInball) →
      (∀ h ∈ Ioo (0 : ℝ) 1, (T h).HasConnectedStars) →
      (∀ h ∈ Ioo (0 : ℝ) 1, (T h).meshSize ≤ h) →
      HasApproximationOrder Ω (k + 1) C fun h ↦ (T h).lagrangeSubmoduleW1p0 k Ω 2 := by
  obtain ⟨C, hC, happ⟩ :=
    exists_lagrangeSubmoduleW1p0_norm_value_add_mul_norm_gradient_le (d := d) hk σ
  refine ⟨C, hC, fun T hΩ hσ hM hT ↦ hasApproximationOrder_iff.2 fun h hh s hs1 hsk w ws hws ↦ ?_⟩
  simpa only [one_pow, mul_one] using happ (T h) (hΩ h hh) (hσ h hh) (hM h hh) le_rfl
    (by rw [one_mul]; exact hT h hh) s hs1 hsk w ws hws

/-- **One mesh in a family of approximation order `k + 1`.** For positive degree `k`, shape bound
`σ` and an open set `Ω` there is a constant `C` such that the Lagrange space of degree `k` with zero
boundary values on any nonempty mesh `M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` is the member
`S h` of some family `S` of approximation order `k + 1` with constant `C`, at a parameter
`0 < h < 1` that is at most the mesh size. The mesh size itself may be large. -/
theorem exists_hasApproximationOrder_and_eq_lagrangeSubmoduleW1p0 {k : ℕ} (hk : 0 < k) (σ : ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      0 < M.meshSize →
      ∃ S : ℝ → Submodule ℝ (W1p0 volume Ω 2), HasApproximationOrder Ω (k + 1) C S ∧
        ∃ h ∈ Ioo (0 : ℝ) 1, h ≤ M.meshSize ∧ S h = M.lagrangeSubmoduleW1p0 k Ω 2 := by
  classical
  obtain ⟨C, hC, happ⟩ :=
    exists_lagrangeSubmoduleW1p0_norm_value_add_mul_norm_gradient_le (d := d) hk σ
  -- Every mesh of `Ω` has mesh size less than `L`.
  set L : ℝ := Metric.diam (Ω : Set (EuclideanSpace ℝ (Fin d))) + 1 with hLdef
  have hL : 1 ≤ L := le_add_of_nonneg_left Metric.diam_nonneg
  have hL0 : 0 < L := one_pos.trans_le hL
  refine ⟨C * L ^ (k + 1), by positivity, fun M hΩ hσ hM hpos ↦ ?_⟩
  have hML : M.meshSize < L := by
    rw [hLdef, ← hΩ]
    exact M.meshSize_le_diam_domainOpens.trans_lt (lt_add_one _)
  -- At every other parameter the trial space is all of `H¹₀(Ω)`.
  refine ⟨fun h ↦ if h = M.meshSize / L then M.lagrangeSubmoduleW1p0 k Ω 2 else ⊤,
    hasApproximationOrder_iff.2 fun h hh s hs1 hsk w ws hws ↦ ?_, M.meshSize / L,
    ⟨div_pos hpos hL0, (div_lt_one hL0).2 hML⟩, div_le_self hpos.le hL, ite_eq_left rfl⟩
  split_ifs with h0
  · exact happ M hΩ hσ hM hL (by rw [h0, mul_div_cancel₀ _ hL0.ne']) s hs1 hsk w ws hws
  · refine ⟨w, Submodule.mem_top, ?_⟩
    rw [sub_self, map_zero, map_zero, norm_zero, norm_zero, mul_zero, add_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hh.1.le s)) (apply_nonneg _ _)

end TauCeti
