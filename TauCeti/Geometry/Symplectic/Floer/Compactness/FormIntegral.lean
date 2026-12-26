/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.DensityBound

/-!
# Two-forms along Floer solutions over a compact part of the domain

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `u` be a differentiable
solution of the Floer equation `(du - X_K)^{0,1} = 0` for a perturbation `K = K_s ds + K_t dt` and
tamed almost complex structures on a compact set `D` of the domain `ℝ × ℝ`. This file bounds the
integral of `u^* φ` over the measurable subsets of `D`, for a continuous two-form `φ` on `M`, by a
constant that depends on `φ`, on the data over `D` and on a bound for the energy of `u` over `D`,
and not on `u`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`).

The integrand is at most `A (ρ + 1)` for the energy density `ρ` of `u`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity`),
and `D` has finite area. The form `φ` need not be closed. Over a domain of infinite area this
argument gives nothing, and the ends of the domain need the closed forms and the asymptotic
analysis of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1, on the energy of solutions of the inhomogeneous equation.
-/

public section

open MeasureTheory Set Function
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}

/-- **Two-forms along Floer solutions over a compact part of the domain.** Let `ω` be a
nondegenerate two-form on a closed manifold `M` and `D` a compact subset of `ℝ × ℝ`. Let `K_s` and
`K_t` be the components of a perturbation datum, `C¹` at the points of `D × M`, and `J(z, x)` almost
complex structures tamed by `ω` over `D` and continuous there in the charts of `M`. Then for every
continuous two-form `φ` on `M` and every `E₀` there is a constant `C` such that `‖∫_A u^* φ‖ ≤ C`
for every map `u` that is differentiable at the points of `D` and solves the Floer equation
`(du - X_K)^{0,1} = 0` there with energy at most `E₀` over `D`, and every measurable `A ⊆ D`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) {D : Set (ℝ × ℝ)} (hD : IsCompact D)
    {Ks Kt : ℝ × ℝ → M → ℝ}
    (hKs : ∀ z ∈ D, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks) (z, x))
    (hKt : ∀ z ∈ D, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt) (z, x))
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α J) (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ z ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J z x)) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, (∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) →
      (∀ z ∈ D, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      ∫⁻ z in D, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E₀ →
      ∀ ⦃A⦄, MeasurableSet A → A ⊆ D → ‖∫ z in A,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun u ↦ (hM.false (u 0)).elim⟩
  -- Present `M` as a retract of an open subset of a Euclidean space.
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, r, hr, -, hre⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  -- The structures are uniformly tame and the Hamiltonian vector fields bounded over `D`.
  have hX {K : ℝ × ℝ → M → ℝ}
      (hK : ∀ z ∈ D, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K) (z, x))
      (α : M) (_ : α ∈ univ) :=
    (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0)
      (fun z hz x ↦ (hK z hz x).of_le (by norm_num)) α).continuousOn
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD
    isCompact_univ (fun α _ ↦ hJ α) (hX hKs) (hX hKt) (fun z hz x _ ↦ hJt z hz x) he₁
  obtain ⟨A₀, hA₀, hA⟩ := hω.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity hφ he₁ hV
    (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x)))) (hr.of_le (by simp))
    (fun x ↦ hre x (hKW (mem_univ x))) hc B
  refine ⟨A₀ * (max E₀ 0 + volume.real D), fun u hu hfl hE A hAm hAD ↦ ?_⟩
  refine (norm_setIntegral_le_mul_add_measureReal_of_norm_le_mul_add_one
    (ρ := ω.floerEnergyDensity Ks Kt u) hAm
    ((measure_mono hAD).trans_lt hD.measure_lt_top).ne hAD hA₀ (fun z hz ↦
      hA (hu z (hAD hz)) (hJc z (hAD hz) (u z) (mem_univ _)) (hB z (hAD hz) _ (mem_univ _)).1
        (hB z (hAD hz) _ (mem_univ _)).2 (hfl z (hAD hz))) hE).trans ?_
  gcongr
  exact hD.measure_lt_top.ne

end TauCeti.SmoothTwoForm
