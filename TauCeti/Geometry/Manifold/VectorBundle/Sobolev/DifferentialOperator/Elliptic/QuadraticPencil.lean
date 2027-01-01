/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic

/-!
# The elliptic estimate for a quadratic pencil, with polynomial dependence on the parameter

Let `D : Γ(V) → Γ(V)` be an elliptic differential operator of order `m` on the sections of a real
vector bundle over a compact manifold, and let `Q₁`, `Q₂` be operators of order `0`, that is,
endomorphisms of `V`. The operators of the pencil

`D_t = D + t Q₁ + t² Q₂`, `t ∈ ℝ`,

have the principal symbol of `D` when `m > 0`, so they are then all elliptic, and each satisfies an
elliptic estimate. (For `m = 0` the perturbation can destroy ellipticity, but the estimate below
still holds.) This file makes the dependence of the constant on `t` explicit: for every `N` there is
one constant `C` with

`‖u‖_{H^{N m}} ≤ C (1 + t²)^N ∑_{i ≤ N} ‖D_tⁱ u‖_{H⁰}`

for all real `t` and all smooth sections `u`
(`TauCeti.IsSectionElliptic.exists_norm_ofContMDiffSection_le_mul_sum_norm_pow`). The proof gains
`m` orders at a time from the elliptic estimate of the fixed operator `D`, writing
`D u = D_t u - t Q₁ u - t² Q₂ u`, where `Q₁` and `Q₂` are bounded on every `H^s`.

The polynomial growth in `t` is harmless against the exponentially small errors of semiclassical
analysis. The Witten Laplacian `Δ_t = Δ + t K_f + t² |df|²` is a pencil of this kind.

## Main results

* `TauCeti.IsSectionElliptic.exists_norm_ofContMDiffSection_le_mul_sum_norm_pow`: the elliptic
  estimate for the powers of `D_t`, with a constant polynomial in `t`.

## References

* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (pointwise bounds for the
  eigenforms of the Witten Laplacian, from `L²` bounds with polynomial losses).
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (the elliptic estimate).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.IsSectionElliptic

variable {ι : Type*} [Fintype ι]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {D Q₁ Q₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {m : ℕ}
  {hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ m}

/-- One step of the estimate: the gain of `m` orders from the elliptic estimate for `D`, with
`D u = D_t u - t Q₁ u - t² Q₂ u`. -/
private theorem exists_norm_ofContMDiffSection_add_le (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h₁ : Q₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
    (h₂ : Q₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
    {r s : ℝ} (h : r + m = s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯),
      ‖A.ofContMDiffSection s u‖ ≤ C * (1 + t ^ 2) *
        (‖A.ofContMDiffSection r ((D + t • Q₁ + t ^ 2 • Q₂) u)‖ + ‖A.ofContMDiffSection r u‖) := by
  have hrs : r ≤ s := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨C, hC⟩ := hDe.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add A A h hrs
  have h0 : r + (0 : ℕ) ≤ r := by simp
  set a := ‖A.sobolevDifferentialOperatorCLM A h₁ h0‖
  set b := ‖A.sobolevDifferentialOperatorCLM A h₂ h0‖
  have ha (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
      ‖A.ofContMDiffSection r (Q₁ u)‖ ≤ a * ‖A.ofContMDiffSection r u‖ := by
    simpa using (A.sobolevDifferentialOperatorCLM A h₁ h0).le_opNorm (A.ofContMDiffSection r u)
  have hb (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
      ‖A.ofContMDiffSection r (Q₂ u)‖ ≤ b * ‖A.ofContMDiffSection r u‖ := by
    simpa using (A.sobolevDifferentialOperatorCLM A h₂ h0).le_opNorm (A.ofContMDiffSection r u)
  refine ⟨|C| * (1 + a + b), by positivity, fun t u ↦ ?_⟩
  set x := ‖A.ofContMDiffSection r ((D + t • Q₁ + t ^ 2 • Q₂) u)‖
  set y := ‖A.ofContMDiffSection r u‖
  have hDu : ‖A.ofContMDiffSection r (D u)‖ ≤ x + (|t| * a + t ^ 2 * b) * y := by
    have he : D u = (D + t • Q₁ + t ^ 2 • Q₂) u - (t • Q₁ u + t ^ 2 • Q₂ u) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply]
      abel
    rw [he, map_sub, map_add, map_smul, map_smul]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t), add_mul,
      mul_assoc, mul_assoc]
    gcongr
    exacts [ha u, hb u]
  have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
  have hmain := hC (A.ofContMDiffSection s u)
  rw [SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection] at hmain
  calc ‖A.ofContMDiffSection s u‖ ≤ C * (‖A.ofContMDiffSection r (D u)‖ + y) := hmain
    _ ≤ |C| * (‖A.ofContMDiffSection r (D u)‖ + y) := by gcongr; exact le_abs_self C
    _ ≤ |C| * ((1 + a + b) * (1 + t ^ 2) * (x + y)) := by
      gcongr
      have h1 : |t| * a * y ≤ (1 + t ^ 2) * a * y := by gcongr
      have h2 : t ^ 2 * b * y ≤ (1 + t ^ 2) * b * y := by gcongr; linarith
      have h3 : 0 ≤ (a + b) * (1 + t ^ 2) * x := by positivity
      have h4 : 0 ≤ t ^ 2 * (x + y) := by positivity
      nlinarith
    _ = _ := by ring

/-- **The elliptic estimate for a quadratic pencil.** Let `D` be elliptic of order at most `m`,
`Q₁` and `Q₂` of order `0`, and `D_t = D + t Q₁ + t² Q₂`. For every `N` there is a constant `C`
such that `‖u‖_{H^{N m}} ≤ C (1 + t²)^N ∑_{i ≤ N} ‖D_tⁱ u‖_{H⁰}` for every real `t` and every smooth
section `u`. -/
theorem exists_norm_ofContMDiffSection_le_mul_sum_norm_pow (hDe : IsSectionElliptic ⟨D, hD⟩)
    (h₁ : Q₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0)
    (h₂ : Q₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 0) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯),
      ‖A.ofContMDiffSection (N * m) u‖ ≤ C * (1 + t ^ 2) ^ N *
        ∑ i ∈ Finset.range (N + 1),
          ‖A.ofContMDiffSection 0 (((D + t • Q₁ + t ^ 2 • Q₂) ^ i) u)‖ := by
  induction N with
  | zero =>
    have h (s : ℝ) (hs : s = 0) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
        ‖A.ofContMDiffSection s u‖ = ‖A.ofContMDiffSection 0 u‖ := by rw [hs]
    exact ⟨1, zero_le_one, fun t u ↦ by simpa using (h _ (by simp) u).le⟩
  | succ N ih =>
    obtain ⟨C, hC, hCu⟩ := ih
    obtain ⟨C', hC', hCu'⟩ := exists_norm_ofContMDiffSection_add_le A hDe h₁ h₂
      (r := N * m) (s := (N + 1 : ℕ) * m) (by push_cast; ring)
    refine ⟨C' * C * 2, by positivity, fun t u ↦ (hCu' t u).trans ?_⟩
    set L := D + t • Q₁ + t ^ 2 • Q₂
    set S := ∑ i ∈ Finset.range (N + 1 + 1), ‖A.ofContMDiffSection 0 ((L ^ i) u)‖
    -- Both sums of the previous step are parts of the new one.
    have hS₁ : ∑ i ∈ Finset.range (N + 1), ‖A.ofContMDiffSection 0 ((L ^ i) (L u))‖ ≤ S := by
      simp only [S, Finset.sum_range_succ' _ (N + 1), ← mul_apply_eq_comp, ← pow_succ]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hS₂ : ∑ i ∈ Finset.range (N + 1), ‖A.ofContMDiffSection 0 ((L ^ i) u)‖ ≤ S := by
      simp only [S, Finset.sum_range_succ _ (N + 1)]
      exact le_add_of_nonneg_right (norm_nonneg _)
    calc _ ≤ C' * (1 + t ^ 2) * (C * (1 + t ^ 2) ^ N * S + C * (1 + t ^ 2) ^ N * S) := by
          gcongr
          exacts [(hCu t (L u)).trans (by gcongr), (hCu t u).trans (by gcongr)]
      _ = _ := by ring

end TauCeti.IsSectionElliptic
