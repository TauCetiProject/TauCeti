/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.PivotData

/-!
# Doubling the time in semidiscrete error bounds

Let `E(t)` and `Eₕ(t)` map an initial value in the pivot space of a compact form pair to the exact
homogeneous evolution and to the semidiscrete evolution from the pivot projection of that value,
and let `F(t) = Eₕ(t) - E(t)` be the error operator. Since `E` and `Eₕ` are semigroups of symmetric
operators,

`F(2τ) = F(τ) E(τ) + E(τ) F(τ) + F(τ)²`, and `‖E(τ) F(τ)‖ = ‖F(τ) E(τ)‖`.

So a bound `ρ` for the error at time `τ` of the evolution restarted from the smooth value `E(τ) v`
and a bound `δ` for the error at time `τ` for arbitrary initial values give the bound `2 ρ + δ²` at
time `2τ` for arbitrary initial values (`TauCeti.norm_semidiscrete_sub_le_two_mul_add_sq`).

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.3, p. 44, a higher-order bound for the error operator `F(t)`.
-/

public section

open Filter Set TauCeti.PDE
open scoped InnerProductSpace Topology

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} [FiniteDimensional ℝ S]

/-- The exact evolution at time `τ` from the error at time `τ` is bounded by the error of the
restarted evolution: this is `‖E(τ) F(τ)‖ ≤ ‖F(τ) E(τ)‖`, by symmetry. -/
private theorem norm_inclusion_le_of_restart {τ ρ : ℝ} (hτ : 0 < τ)
    (hρ : ∀ (v : H) (u yh : ℝ → V), IsStrongSolution P.inclusion P.form 0 (Ioi 0) u →
      Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution P.inclusion P.form S 0 yh →
      PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (P.inclusion (u τ)) (yh 0) →
      ‖P.inclusion (yh τ - u (τ + τ))‖ ≤ ρ * ‖v‖)
    {v : H} {u uh y : ℝ → V} (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u)
    (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v))
    (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S v (uh 0))
    (hy : IsStrongSolution P.inclusion P.form 0 (Ioi 0) y)
    (hye : Tendsto (P.inclusion ∘ y) (𝓝[>] 0) (𝓝 (P.inclusion (uh τ - u τ)))) :
    ‖P.inclusion (y τ)‖ ≤ ρ * ‖v‖ := by
  have hsymm (a b : V) : P.form a b = P.form b a := by
    simpa only [star_trivial] using P.hermitian a b
  have hproj := exists_isSemidiscreteSolution_isPivotProjection (S := S) P.form P.injective.injOn
  set p := P.inclusion (y τ)
  obtain ⟨q, hq, hqp⟩ := exists_isStrongSolution_tendsto P p
  obtain ⟨hr, hrq⟩ := hq.restart hτ
  obtain ⟨rh, hrh, hrhq⟩ := hproj (P.inclusion (q τ))
  have hdisc : ⟪P.inclusion (uh τ), P.inclusion (q τ)⟫_ℝ = ⟪v, P.inclusion (rh τ)⟫_ℝ :=
    PDE.inner_semidiscrete_eq_of_isPivotProjection
      (fun a _ b _ ↦ hsymm a b) huh hrh hπ hrhq hτ.le
  have hexact : ⟪P.inclusion (u τ), P.inclusion (q τ)⟫_ℝ = ⟪v, P.inclusion (q (τ + τ))⟫_ℝ :=
    hu.inner_inclusion_eq hr hsymm hv hrq hτ
  have hkey : ‖p‖ * ‖p‖ ≤ ρ * ‖v‖ * ‖p‖ := calc
    ‖p‖ * ‖p‖ = ⟪p, p⟫_ℝ := (real_inner_self_eq_norm_mul_norm p).symm
    _ = ⟪P.inclusion (uh τ - u τ), P.inclusion (q τ)⟫_ℝ :=
      hy.inner_inclusion_eq hq hsymm hye hqp hτ
    _ = ⟪v, P.inclusion (rh τ - q (τ + τ))⟫_ℝ := by
      rw [map_sub, map_sub, inner_sub_left, inner_sub_right, hdisc, hexact]
    _ ≤ ‖v‖ * (ρ * ‖p‖) := (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hρ p q rh hq hqp hrh hrhq) (norm_nonneg v))
    _ = ρ * ‖v‖ * ‖p‖ := by ring
  rcases (norm_nonneg p).eq_or_lt with h0 | h0
  · obtain ⟨zh, hzh, hzhu⟩ := hproj (P.inclusion (u τ))
    exact h0 ▸ (norm_nonneg _).trans (hρ v u zh hu hv hzh hzhu)
  · exact le_of_mul_le_mul_right hkey h0

/-- **Doubling the time.** For a compact form pair on a Hilbert space and a finite-dimensional trial
space, suppose that at time `τ > 0` the semidiscrete error is at most `δ ‖v‖` for every initial
value `v` in the pivot space, and that restarting the semidiscrete method from the projection of the
exact solution `u(τ)` produces after a further time `τ` an error of at most `ρ ‖v‖`. Then at time
`2τ` the semidiscrete error is at most `(2 ρ + δ²) ‖v‖`. -/
theorem norm_semidiscrete_sub_le_two_mul_add_sq {τ δ ρ : ℝ} (hτ : 0 < τ)
    (hδ : ∀ (v : H) (u uh : ℝ → V), IsStrongSolution P.inclusion P.form 0 (Ioi 0) u →
      Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution P.inclusion P.form S 0 uh →
      PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S v (uh 0) →
      ‖P.inclusion (uh τ - u τ)‖ ≤ δ * ‖v‖)
    (hρ : ∀ (v : H) (u yh : ℝ → V), IsStrongSolution P.inclusion P.form 0 (Ioi 0) u →
      Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution P.inclusion P.form S 0 yh →
      PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (P.inclusion (u τ)) (yh 0) →
      ‖P.inclusion (yh τ - u (τ + τ))‖ ≤ ρ * ‖v‖)
    {v : H} {u uh : ℝ → V} (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u)
    (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v))
    (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S v (uh 0)) :
    ‖P.inclusion (uh (τ + τ) - u (τ + τ))‖ ≤ (2 * ρ + δ ^ 2) * ‖v‖ := by
  have hproj := exists_isSemidiscreteSolution_isPivotProjection (S := S) P.form P.injective.injOn
  set e := P.inclusion (uh τ - u τ) with he
  obtain ⟨y, hy, hye⟩ := exists_isStrongSolution_tendsto P e
  obtain ⟨yh, hyh, hyhe⟩ := hproj e
  obtain ⟨zh, hzh, hzhu⟩ := hproj (P.inclusion (u τ))
  -- By linearity the discrete evolution from `uh τ` splits along `uh τ = u τ + (uh τ - u τ)`.
  have hsplit : uh (τ + τ) = zh τ + yh τ := by
    have hsum := hzh.add hyh
    rw [add_zero] at hsum
    refine (huh.comp_const_add hτ.le).eqOn_of_initial_eq hsum P.injective.injOn ?_ hτ.le
    refine (PDE.existsUnique_isPivotProjection (ι := (P.inclusion : V →ₗ[ℝ] H)) (S := S)
      P.injective.injOn (P.inclusion (uh τ))).unique
        ⟨by simpa using huh.mem_trial τ hτ.le, by simp⟩
        ⟨S.add_mem hzhu.mem hyhe.mem, fun hχ ↦ ?_⟩
    rw [Pi.add_apply, map_add, inner_add_left, hzhu.inner_eq hχ, hyhe.inner_eq hχ,
      ← inner_add_left, he, ← map_add, add_sub_cancel]
  have h1 := hρ v u zh hu hv hzh hzhu
  have hev : ‖e‖ ≤ δ * ‖v‖ := hδ v u uh hu hv huh hπ
  have h2 : ‖P.inclusion (yh τ - y τ)‖ ≤ δ * (δ * ‖v‖) := by
    refine (hδ e y yh hy hye hyh hyhe).trans ?_
    rcases (norm_nonneg v).eq_or_lt with hv0 | hv0
    · rw [← hv0, mul_zero] at hev ⊢
      rw [hev.antisymm (norm_nonneg e), mul_zero]
    · exact mul_le_mul_of_nonneg_left hev
        (nonneg_of_mul_nonneg_left ((norm_nonneg e).trans hev) hv0)
  have h3 := norm_inclusion_le_of_restart hτ hρ hu hv huh hπ hy hye
  calc
    _ = ‖P.inclusion (zh τ - u (τ + τ)) + P.inclusion (yh τ - y τ) + P.inclusion (y τ)‖ := by
      rw [hsplit, ← map_add, ← map_add]
      congr 2
      abel
    _ ≤ ρ * ‖v‖ + δ * (δ * ‖v‖) + ρ * ‖v‖ := norm_add₃_le.trans (by gcongr)
    _ = _ := by ring

end TauCeti
