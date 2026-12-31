/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Geometry.Symplectic.Floer.QuadraticEstimate
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# The quadratic estimate for Floer solutions on a compact set

Let `ρ` be a conformal weight on an open set `U` of the plane, and let `u` be a solution of the
Floer equation on a compact set `L ⊆ U`, with values in a symplectic vector space. This file proves
that the error of the linearization at `u` is quadratic on `L`: for every other solution `w` on `L`
and `ξ = w - u`,

`‖D_u ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖` at every `z ∈ L` with `‖ξ(z)‖ ≤ δ`.

If the estimate holds at every point of `U`, as when it is also known off `L`, then
`‖D_u ξ‖_{L²} ≤ A sup ‖ξ‖ ‖ξ‖_{W^{1,2}}` as soon as `sup ‖ξ‖ ≤ δ`. For solutions `w_k` converging to
`u` uniformly on `U` it then bounds `‖D_u (w_k - u)(z)‖` by an arbitrarily small multiple of the
norm of the jet, which for a constant family of data is the hypothesis on the error in the isolation
theorem
`TauCeti.SymplecticForm.eventually_eq_and_eqOn_of_injective_floerConformalSobolevOperator_coprod`.
For data that vary with a parameter, the error on a compact set is bounded instead by
`TauCeti.SymplecticForm.exists_pos_forall_mem_norm_floerLinearization_add_floerParameterDeriv_le`.

## Main results

* `TauCeti.SymplecticForm.exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet`: the
  quadratic estimate for solutions of the Floer equation, on a compact subset of `U`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Proposition 3.5.3, on the quadratic estimate.
-/

public section

open MeasureTheory Set Function Filter Topology TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- **The quadratic estimate on a compact set.** Let `J(z, x)` be `C²` and `K_s`, `K_t` be `C³` on
`U × V`, let `L ⊆ U` be compact, and let the `C¹` map `u` solve the Floer equation on `L`. Then
there are `δ > 0` and `A ≥ 0` such that for every `C¹` solution `w` on `L`, with `ξ = w - u`, and
every `z ∈ L` with `‖ξ(z)‖ ≤ δ`, one has `‖D_u ξ(z)‖ ≤ A ‖ξ(z)‖ ‖(√ρ ξ, ∂s ξ, ∂t ξ)(z)‖`. -/
theorem exists_pos_forall_mem_norm_floerLinearization_le_mul_norm_jet (hρ : IsWeight U ρ)
    {L : Set (ℝ × ℝ)} (hL : IsCompact L) (hLU : L ⊆ U)
    (hJ : ContDiffOn ℝ 2 (uncurry J) (U ×ˢ univ)) (hKs : ContDiffOn ℝ 3 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 3 (uncurry Kt) (U ×ˢ univ)) (hu : ContDiffOn ℝ 1 u U)
    (huF : ∀ z ∈ L, ω.floerOperator J Ks Kt u z = 0) :
    ∃ δ > 0, ∃ A ≥ 0, ∀ w : ℝ × ℝ → V, ContDiffOn ℝ 1 w U →
      (∀ z ∈ L, ω.floerOperator J Ks Kt w z = 0) → ∀ z ∈ L, ‖(w - u) z‖ ≤ δ →
        ‖ω.floerLinearization J Ks Kt u (w - u) z‖ ≤
          A * ‖(w - u) z‖ * ‖jet ρ (w - u) z‖ := by
  have hU := hρ.isOpen
  have hnhds {z : ℝ × ℝ} (hz : z ∈ L) (x : V) : U ×ˢ univ ∈ 𝓝 (z, x) :=
    (hU.prod isOpen_univ).mem_nhds ⟨hLU hz, mem_univ x⟩
  -- The slice defect of `u` is bounded on the compact set `L`.
  have hdef : ContinuousOn (fun z ↦ fderiv ℝ u z stdComplexLineImag -
      ω.hamiltonianVectorField (Kt z) (u z)) L := by
    refine ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).mono hLU |>.clm_apply
      continuousOn_const).sub fun z hz ↦ ?_
    have hX := (ω.contDiffAt_hamiltonianVectorField_uncurry (n := 1)
      ((hKt.of_le (by norm_num)).contDiffAt (hnhds hz (u z)))).continuousAt
    exact hX.comp_continuousWithinAt (f := fun z ↦ (z, u z))
      (continuousWithinAt_id.prodMk ((hu.continuousOn.mono hLU) z hz))
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn hdef
  obtain ⟨a, _, ha, hab⟩ := hρ.exists_pos_forall_le_and_le hL hLU
  obtain ⟨δ, hδ, A, hA, h⟩ :=
    ω.exists_pos_forall_norm_floerLinearization_le_of_floerOperator_eq_zero
    (hL.image_of_continuousOn (continuousOn_id.prodMk (hu.continuousOn.mono hLU)))
    (J := J) (Ks := Ks) (Kt := Kt)
    (by rintro _ ⟨z, hz, rfl⟩; exact hJ.contDiffAt (hnhds hz _))
    (by rintro _ ⟨z, hz, rfl⟩; exact hKs.contDiffAt (hnhds hz _))
    (by rintro _ ⟨z, hz, rfl⟩; exact hKt.contDiffAt (hnhds hz _)) B
  refine ⟨δ, hδ, A * (1 + (√a)⁻¹), by positivity, fun w hw hwF z hz hξ ↦ ?_⟩
  have hd {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds (hLU hz))).differentiableAt one_ne_zero
  refine (h id u (w - u) z (hd hu) ((hd hw).sub (hd hu)) ⟨z, hz, rfl⟩ (hB z hz) hξ (huF z hz)
    (by rw [add_sub_cancel]; exact hwF z hz)).trans ?_
  calc _ ≤ A * ‖(w - u) z‖ * ((1 + (√a)⁻¹) * ‖jet ρ (w - u) z‖) := by
        gcongr
        rw [stdComplexLineImag_eq]
        exact norm_fderiv_zero_one_add_norm_le_mul_norm_jet _ ha (hab z hz).1
    _ = _ := by ring

end TauCeti.SymplecticForm
