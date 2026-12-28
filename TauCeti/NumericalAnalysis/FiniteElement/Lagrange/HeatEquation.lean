/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Conformity
public import TauCeti.NumericalAnalysis.Parabolic.CrankNicolson.HeatEquation
public import TauCeti.NumericalAnalysis.Parabolic.HeatEquation
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Order

/-!
# Lagrange finite elements for the heat equation

Let `Ω ⊆ ℝᵈ` be an open set on which the Dirichlet problem for the Laplacian has `H²` regularity,
and let `u` be a strong solution of the heat equation `u' - Δu = f` with zero boundary values. This
file bounds the `L²` error of three methods whose trial space is the space of Lagrange functions of
degree `k ≥ 1` with zero boundary values on a mesh of `Ω` of mesh size `h`:

* the spatially semidiscrete method, with error of order `h^s`;
* the backward Euler method with step `τ`, with error of order `h^s + τ`;
* the Crank–Nicolson method with step `τ`, with error of order `h^s + τ²`.

Here `1 ≤ s ≤ k + 1`, and `u(t)` and `u'(t)` lie in `H^s(Ω)`. The orders are for initial values of
the same accuracy and `u` sufficiently smooth in time; the theorems state the bounds with the
initial error and the norms of `u` written out. The constant is the same for all meshes of `Ω` with
connected stars and a common shape bound, of any mesh size. No quasi-uniformity is assumed.

## Main results

* `TauCeti.exists_lagrange_semidiscrete_error_le`
* `TauCeti.exists_lagrange_backwardEuler_error_le`
* `TauCeti.exists_lagrange_crankNicolson_error_le`

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006:
  (1.11), p. 4, Theorem 1.2, p. 8, Theorem 1.5, p. 15, and Theorem 1.6, p. 16.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped ENNReal InnerProductSpace

namespace TauCeti

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a mesh domain of mesh size zero, which is empty, the value of every Sobolev function is
zero. -/
private theorem eNorm_valueL_eq_zero_of_meshSize_eq_zero {M : SimplicialMesh d}
    (hΩ : M.domainOpens = Ω) (hM : M.meshSize = 0) (v : W1p0 volume Ω 2) :
    ‖W1p0.valueL v‖ₑ = 0 := by
  obtain rfl : Ω = ⊥ := hΩ ▸ M.meshSize_eq_zero_iff.1 hM
  rw [eNorm_eq_zero]
  exact Lp.ext (by simp [Filter.EventuallyEq])

/-- **Lagrange elements for the semidiscrete heat equation.** Under `H²` regularity of the Dirichlet
problem on `Ω`, for positive degree `k` and shape bound `σ`, there is `C` such that on every mesh
`M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell the following holds for
`1 ≤ s ≤ k + 1`, with `h` the mesh size. Every strong solution `u` of the heat equation whose values
`u(t)` and derivatives `u'(t)` lie in `H^s(Ω)` (through `us t` and `ust t`), and every semidiscrete
solution `uh` in the Lagrange space of degree `k` with zero boundary values and the same forcing,
satisfy `‖uh(t) - u(t)‖ ≤ ‖uh(0) - u(0)‖ + C h^s (|u(0)|_s + |u(t)|_s + ∫₀ᵗ |u'|_s)` for
`t ≥ 0`. -/
theorem exists_lagrange_semidiscrete_error_le {k : ℕ} (hk : 0 < k) (σ : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s, 1 ≤ s → s ≤ k + 1 →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2) (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (M.lagrangeSubmoduleW1p0 k Ω 2)
        f uh →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ t ∈ Ici (0 : ℝ), ‖W1p0.valueL (uh t - u t)‖ₑ ≤ ‖W1p0.valueL (uh 0 - u 0)‖ₑ +
        ENNReal.ofReal (C * M.meshSize ^ s) *
          (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
            ENNReal.ofReal (Wkp.seminorm s s le_rfl (us t)) +
            ∫⁻ r in Icc 0 t, ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust r))) := by
  obtain ⟨C, -, hS⟩ := exists_hasApproximationOrder_and_eq_lagrangeSubmoduleW1p0 hk σ Ω
  obtain ⟨C', hC', hrate⟩ := exists_semidiscrete_error_le (by omega : 2 ≤ k + 1) C hreg
  refine ⟨C', hC', fun M hΩ hσ hM s hs1 hsk f u uh us ust hu huh hus hust t ht ↦ ?_⟩
  obtain h0 | hpos := M.meshSize_nonneg.eq_or_lt
  · exact (eNorm_valueL_eq_zero_of_meshSize_eq_zero hΩ h0.symm _).trans_le zero_le
  obtain ⟨S, hSo, h, hh, hhM, hSh⟩ := hS M hΩ hσ hM hpos
  have hh0 := hh.1.le
  rw [← hSh] at huh
  refine (hrate S hSo h hh (hSh ▸ inferInstance) s hs1 hsk f u uh us ust hu huh hus hust
    t ht).trans ?_
  gcongr

/-- **Lagrange elements with backward Euler steps for the heat equation.** Under `H²` regularity of
the Dirichlet problem on `Ω`, for positive degree `k` and shape bound `σ`, there is `C` such that on
every mesh `M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell the following holds for
`1 ≤ s ≤ k + 1` and every step `τ ≥ 0`, with `h` the mesh size. Let `u` be a strong solution of the
heat equation whose values `u(t)` and derivatives `u'(t)` lie in `H^s(Ω)` (through `us t` and
`ust t`) and whose second time derivative in `L²(Ω)` is `u2`. Then every solution `U` of the
backward Euler method in the Lagrange space of degree `k` with zero boundary values and the same
forcing satisfies
`‖U n - u(nτ)‖ ≤ ‖U 0 - u(0)‖ + C h^s (|u(0)|_s + |u(nτ)|_s + ∫₀^{nτ} |u'|_s) + τ ∫₀^{nτ} ‖u2‖`. -/
theorem exists_lagrange_backwardEuler_error_le {k : ℕ} (hk : 0 < k) (σ : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s, 1 ≤ s → s ≤ k + 1 → ∀ τ : ℝ, 0 ≤ τ →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ W1p0.valueL (derivWithin u (Ici 0) r)) (u2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (M.lagrangeSubmoduleW1p0 k Ω 2) 1 τ
        (fun n ↦ f ((n + 1) * τ)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * τ))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C * M.meshSize ^ s) *
          (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
            ENNReal.ofReal (Wkp.seminorm s s le_rfl (us (n * τ))) +
            ∫⁻ r in Icc 0 (n * τ), ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust r))) +
        ENNReal.ofReal τ * ∫⁻ r in Icc 0 (n * τ), ‖u2 r‖ₑ := by
  obtain ⟨C, -, hS⟩ := exists_hasApproximationOrder_and_eq_lagrangeSubmoduleW1p0 hk σ Ω
  obtain ⟨C', hC', hrate⟩ := exists_backwardEuler_error_le (by omega : 2 ≤ k + 1) C hreg
  refine ⟨C', hC', fun M hΩ hσ hM s hs1 hsk τ hτ f u U u2 us ust hu hu2 hU hus hust n ↦ ?_⟩
  obtain h0 | hpos := M.meshSize_nonneg.eq_or_lt
  · exact (eNorm_valueL_eq_zero_of_meshSize_eq_zero hΩ h0.symm _).trans_le zero_le
  obtain ⟨S, hSo, h, hh, hhM, hSh⟩ := hS M hΩ hσ hM hpos
  have hh0 := hh.1.le
  rw [← hSh] at hU
  refine (hrate S hSo h hh (hSh ▸ inferInstance) s hs1 hsk τ hτ f u U u2 us ust hu hu2 hU hus
    hust n).trans ?_
  gcongr

/-- **Lagrange elements with Crank–Nicolson steps for the heat equation.** Under `H²` regularity of
the Dirichlet problem on `Ω`, for positive degree `k` and shape bound `σ`, there is `C` such that on
every mesh `M` of `Ω` with connected stars and `h_K ≤ σ ρ_K` on each cell the following holds for
`1 ≤ s ≤ k + 1` and every step `τ ≥ 0`, with `h` the mesh size. Let `u` be a strong solution of the
heat equation whose values `u(t)` and derivatives `u'(t)` lie in `H^s(Ω)` (through `us t` and
`ust t`) and whose second and third time derivatives in `L²(Ω)` are `u2` and `u3`. Let `w`, with
first and second time derivatives `w1` and `w2`, represent the Dirichlet form on the trial space,
`∫_Ω ∇u(t) · ∇χ = ⟪w t, χ⟫` for every Lagrange function `χ` of degree `k` with zero boundary values;
`w = -Δu` does so when `Δu(t) ∈ L²(Ω)`. Then every solution `U` of the Crank–Nicolson method in that
space with forcing `f((n + 1/2) τ)` satisfies
`‖U n - u(nτ)‖ ≤ ‖U 0 - u(0)‖ + C h^s (|u(0)|_s + |u(nτ)|_s + ∫₀^{nτ} |u'|_s)`
`+ (τ² / 8) ∫₀^{nτ} ‖u3‖ + (τ² / 4) ∫₀^{nτ} ‖w2‖`. -/
theorem exists_lagrange_crankNicolson_error_le {k : ℕ} (hk : 0 < k) (σ : ℝ) {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : SimplicialMesh d, M.domainOpens = Ω →
      (∀ i, (M.cell i).cellDiam ≤ σ * (M.cell i).cellInball) → M.HasConnectedStars →
      ∀ s, 1 ≤ s → s ≤ k + 1 → ∀ τ : ℝ, 0 ≤ τ →
      ∀ (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u : ℝ → W1p0 volume Ω 2) (U : ℕ → W1p0 volume Ω 2)
        (u2 u3 w w1 w2 : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (us ust : ℝ → Wkp volume Ω 2 s),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) f (Ici 0) u →
      (∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ W1p0.valueL (derivWithin u (Ici 0) r)) (u2 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u2 (u3 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), ∀ χ ∈ M.lagrangeSubmoduleW1p0 k Ω 2,
        dirichletFormH1L0 Ω (u t) χ = ⟪w t, W1p0.valueL χ⟫_ℝ) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w (w1 t) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w1 (w2 t) (Ici 0) t) →
      IsThetaSchemeSolution W1p0.valueL (dirichletFormH1L0 Ω) (M.lagrangeSubmoduleW1p0 k Ω 2)
        (1 / 2) τ (fun n ↦ f ((n + 1 / 2) * τ)) U →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (us t) = W1p.value (u t : W1p volume Ω 2)) →
      (∀ t ∈ Ici (0 : ℝ), Wkp.value s (ust t) =
        W1p.value ((derivWithin u (Ici 0) t : W1p0 volume Ω 2) : W1p volume Ω 2)) →
      ∀ n : ℕ, ‖W1p0.valueL (U n - u (n * τ))‖ₑ ≤ ‖W1p0.valueL (U 0 - u 0)‖ₑ +
        ENNReal.ofReal (C * M.meshSize ^ s) *
          (ENNReal.ofReal (Wkp.seminorm s s le_rfl (us 0)) +
            ENNReal.ofReal (Wkp.seminorm s s le_rfl (us (n * τ))) +
            ∫⁻ r in Icc 0 (n * τ), ENNReal.ofReal (Wkp.seminorm s s le_rfl (ust r))) +
        ENNReal.ofReal (τ ^ 2 / 8) * (∫⁻ r in Icc 0 (n * τ), ‖u3 r‖ₑ) +
        ENNReal.ofReal (τ ^ 2 / 4) * ∫⁻ r in Icc 0 (n * τ), ‖w2 r‖ₑ := by
  obtain ⟨C, -, hS⟩ := exists_hasApproximationOrder_and_eq_lagrangeSubmoduleW1p0 hk σ Ω
  obtain ⟨C', hC', hrate⟩ := exists_crankNicolson_error_le (by omega : 2 ≤ k + 1) C hreg
  refine ⟨C', hC', fun M hΩ hσ hM s hs1 hsk τ hτ f u U u2 u3 w w1 w2 us ust hu hu2 hu3 hw hw1 hw2
    hU hus hust n ↦ ?_⟩
  obtain h0 | hpos := M.meshSize_nonneg.eq_or_lt
  · exact (eNorm_valueL_eq_zero_of_meshSize_eq_zero hΩ h0.symm _).trans_le zero_le
  obtain ⟨S, hSo, h, hh, hhM, hSh⟩ := hS M hΩ hσ hM hpos
  have hh0 := hh.1.le
  rw [← hSh] at hw hU
  refine (hrate S hSo h hh (hSh ▸ inferInstance) s hs1 hsk τ hτ f u U u2 u3 w w1 w2 us ust hu hu2
    hu3 hw hw1 hw2 hU hus hust n).trans ?_
  gcongr

end TauCeti
