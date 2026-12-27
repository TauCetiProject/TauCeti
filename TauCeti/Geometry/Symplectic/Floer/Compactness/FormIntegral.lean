/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Chart
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Floer.Compactness.BoundedDensity
import TauCeti.Geometry.Symplectic.Floer.Tameness
import TauCeti.MeasureTheory.Integral.Bochner.DensityBound

/-!
# Two-forms along Floer solutions over a compact part of the domain

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `J_p` and
`K_p = K_{s,p} ds + K_{t,p} dt` be a family of Floer data on a domain in `ℝ × ℝ`, depending
continuously on a parameter `p`. Over a compact set of pairs `(p, z)` the integral of `u^* φ` along
a solution `u` of the Floer equation of `K_p` and `J_p`, for a continuous two-form `φ` on `M`, is
bounded in terms of the energy of `u`, uniformly in the parameter.

The integrand is at most `A (ρ + 1)` for the energy density `ρ` of `u`
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity`),
with a constant `A` that depends only on bounds for the data, and a compact part of the domain has
finite area. The form `φ` need not be closed. Over a domain of infinite area this argument gives
nothing. On cylindrical ends it is replaced by
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`, for closed
forms. On a part of the domain where the perturbation vanishes and the almost complex structure is
constant, the integrand is at most `A ρ`, so it is bounded by the energy whatever the area is.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`:
  the integral of a continuous two-form over a part of a Floer solution lying over a compact set of
  parameters and domain points is bounded in terms of the energy.
* `TauCeti.SmoothTwoForm.Tames.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity`:
  a continuous two-form along the unperturbed part of a Floer solution is bounded pointwise by a
  multiple of the energy density.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1, on the energy of solutions of the inhomogeneous equation.
-/

public section

open Function MeasureTheory Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E HM M G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P] {ω : SmoothTwoForm I M}
  {φ : RoughForm I M G 2}

/-- **Two-forms along Floer solutions over a compact part of the domain.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, and `D` a compact set of pairs `(p, z)` of a
parameter and a point of `ℝ × ℝ`. Let `K_{s,p}(z, x)` and `K_{t,p}(z, x)` be the components of
perturbation data whose Hamiltonian vector fields are continuous over `D` in the charts of `M`, and
`J_p(z, x)` almost complex structures tamed by `ω` over `D` and continuous there in the charts of
`M`. Then for every continuous two-form `φ` on `M` and every `E₀` there is a constant `C` such that
`‖∫_A u^* φ‖ ≤ C` for every parameter `p`, every measurable `A` with `{p} × A ⊆ D` and every map `u`
that solves the Floer equation of `K_p` and `J_p` on `A` with energy at most `E₀` over `A`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 0 φ) {D : Set (P × (ℝ × ℝ))} (hD : IsCompact D)
    {Ks Kt : P → ℝ × ℝ → M → ℝ}
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Ks))
      (D ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α (uncurry Kt))
      (D ×ˢ (extChartAt I α).target))
    {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      (D ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ D, ∀ x, (hω.symplecticFormAt x).Tames (J p.1 p.2 x)) (E₀ : ℝ) :
    ∃ C, ∀ ⦃p : P⦄ ⦃A : Set (ℝ × ℝ)⦄, MeasurableSet A → (∀ z ∈ A, (p, z) ∈ D) →
      ∀ ⦃u : ℝ × ℝ → M⦄, (∀ z ∈ A, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) →
      (∀ z ∈ A, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
        (ω.perturbedMFDeriv (Ks p) (Kt p) u z).toLinearMap) →
      ∫⁻ z in A, ENNReal.ofReal (ω.floerEnergyDensity (Ks p) (Kt p) u z) ≤ ENNReal.ofReal E₀ →
      ‖∫ z in A, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, fun _ _ _ _ u ↦ (hM.false (u 0)).elim⟩
  -- Present `M` as a retract of an open subset of a Euclidean space.
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, r, hr, -, hre⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  -- The structures are uniformly tame and the Hamiltonian vector fields bounded over `D`.
  obtain ⟨c, hc, B, hJc, hB⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_and_norm_le hD
    isCompact_univ (fun α _ ↦ hJ α) (fun α _ ↦ hXs α) (fun α _ ↦ hXt α)
    (fun p hp x _ ↦ hJt p hp x) he₁
  obtain ⟨A₀, hA₀, hA⟩ := hω.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity hφ he₁ hV
    (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x)))) (hr.of_le (by simp))
    (fun x ↦ hre x (hKW (mem_univ x))) hc B
  -- Every `A` lies in the projection of `D` to the domain, which has finite area.
  have hD' : IsCompact (Prod.snd '' D) := hD.image continuous_snd
  refine ⟨A₀ * (max E₀ 0 + volume.real (Prod.snd '' D)), fun p A hAm hAD u hu hfl hE ↦ ?_⟩
  have hAD' : A ⊆ Prod.snd '' D := fun z hz ↦ ⟨(p, z), hAD z hz, rfl⟩
  refine (norm_setIntegral_le_mul_add_measureReal_of_norm_le_mul_add_one
    (ρ := ω.floerEnergyDensity (Ks p) (Kt p) u) hAm
    ((measure_mono hAD').trans_lt hD'.measure_lt_top).ne subset_rfl hA₀ (fun z hz ↦
      hA (hu z hz) (hJc _ (hAD z hz) (u z) (mem_univ _)) (hB _ (hAD z hz) _ (mem_univ _)).1
        (hB _ (hAD z hz) _ (mem_univ _)).2 (hfl z hz)) hE).trans ?_
  gcongr
  exact hD'.measure_lt_top.ne

/-- **Two-forms along the unperturbed part of a Floer solution.** Let `ω` be a two-form
on a closed manifold `M`, taming a smooth almost complex structure `J₀`. For every continuous
two-form `φ` on `M` there is a constant `A ≥ 0` such that `‖φ(∂ₛu, ∂ₜu)‖ ≤ A ρ` at every point `z`
where the perturbation `K` vanishes and `u` solves the Floer equation `(du - X_K)^{0,1} = 0` for
`J₀`; here `ρ` is the energy density of `u` at `z`.

In contrast to the bound `A (ρ + 1)` of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_apply_mfderiv_le_floerEnergyDensity` for a
perturbed equation, the right hand side is integrable wherever the energy density is. So for a
solution of finite energy it is integrable even over a domain of infinite area. -/
theorem Tames.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity
    {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀) (hφ : IsSmoothForm I 0 φ) :
    ∃ A, 0 ≤ A ∧ ∀ ⦃u : ℝ × ℝ → M⦄ ⦃z : ℝ × ℝ⦄ ⦃Ks Kt : ℝ × ℝ → M → ℝ⦄, Ks z = 0 → Kt z = 0 →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap →
      ‖φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤
        A * ω.floerEnergyDensity Ks Kt u z := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨0, le_rfl, fun u ↦ (hM.false (u 0)).elim⟩
  have hω := hJ₀.isNondegenerate
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  -- Present `M` as a retract of an open subset of a Euclidean space.
  obtain ⟨W, -, hKW, n, e, he, V, hV, heV, r, hr, -, hre⟩ :=
    isCompact_univ.exists_euclidean_retraction (I := I) (univ_nonempty (α := M))
  have he₁ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  obtain ⟨c, hc, hJc⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le_almostComplexStructureAt J₀
    isCompact_univ (fun x _ ↦ hω.tames_iff.1 hJ₀ x) he₁
  obtain ⟨A, hA₀, hA⟩ := hφ.exists_forall_norm_apply_mfderiv_le_sq he₁ hV
    (fun x ↦ heV (mem_image_of_mem e (hKW (mem_univ x)))) (hr.of_le (by simp))
    (fun x ↦ hre x (hKW (mem_univ x)))
  refine ⟨A * (4 * c⁻¹), by positivity, fun u z Ks Kt hKs hKt hu hfl ↦ (hA u z hu).trans ?_⟩
  have hX {K : ℝ × ℝ → M → ℝ} (hK : K z = 0) :
      ‖mvfderiv I e (u z) (ω.hamiltonianVectorField (K z) (u z))‖ ≤ 0 :=
    hK ▸ norm_mvfderiv_hamiltonianVectorField_zero_le_zero ω e _
  have hρ := hω.floerEnergyDensity_nonneg_of_mul_sq_le hc.le (hJc _ (mem_univ _)) hfl
  have hd := hω.norm_fderiv_comp_le hc (he₁.mdifferentiableAt one_ne_zero) hu
    (hJc _ (mem_univ _)) (hX hKs) (hX hKt) hfl
  rw [mul_assoc]
  gcongr
  calc ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤ (2 * (√(ω.floerEnergyDensity Ks Kt u z / c) + 0)) ^ 2 := by gcongr
    _ = 4 * c⁻¹ * ω.floerEnergyDensity Ks Kt u z := by
      rw [add_zero, mul_pow, Real.sq_sqrt (by positivity)]
      ring

end TauCeti.SmoothTwoForm
