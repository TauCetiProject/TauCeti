/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Pointwise
import TauCeti.Geometry.Symplectic.Floer.Plane.End.Lift

/-!
# The curvature of a family of perturbations on the plane

Let `K_p` be Hamiltonian perturbations on the plane `ℂ`, with values in the functions on a
symplectic vector space `V`, which depend on a parameter `p` in an open set `O` of a normed space
and are `C¹` jointly in `p ∈ O`, `z ∈ ℂ` and `x ∈ V`. Suppose that every `K_p` is `H_p(t) dt` beyond
one height on the end, for Hamiltonians `H_p` of period one. Then the curvature of `K_p` vanishes
off a disc which does not depend on `p`, and it is continuous in `(p, z, x)`. So its integral over
the plane along a map into a compact set is bounded uniformly in the map and in `p`, for `p` in a
compact subset of `O`. With the energy identity this bounds the energies of the solutions of the
Floer equation with a given end, uniformly over the family.

The bound for a single perturbation, on a manifold, is in
`TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Cylindrical`, and the bound for families on the
pair of pants is in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family`.

## Main results

* `TauCeti.SymplecticForm.`
  `exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm_family`:
  the uniform bound on the integrated curvature.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  for the curvature of Hamiltonian perturbations and its role in energy estimates.
-/

public section

open Function MeasureTheory Set
open TauCeti.Floer TauCeti.Floer.PSSPlane

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The integrated curvature is uniformly bounded over a compact family.** Let the perturbations
`K_p`, with values in the functions on a symplectic vector space `V`, be `C¹` jointly in `p`, in the
point of the plane and in the point of `V`, for `p` in an open set `O`. Let `C ⊆ O` be compact, and
suppose that every `K_p` with `p ∈ C` is `H_p(t) dt` beyond the height `T₀` of the end of a PSS
plane, for Hamiltonians `H_p` of period one. For a compact set `Q ⊆ V`, the integral over the plane
of the curvature of `K_p` along a map `u : ℂ → V` with values in `Q` is bounded by a constant which
depends neither on `p ∈ C` nor on `u`. -/
theorem exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm_family
    (ω : SymplecticForm V) {e : PSSPlane} {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : P → ℝ → V → ℝ} {T₀ : ℝ}
    {O C : Set P} (hO : IsOpen O)
    (hKs : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ univ) ×ˢ univ))
    (hKt : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ univ) ×ˢ univ))
    (hKH : ∀ p ∈ C, ∀ w x, w ≠ 0 → T₀ ≤ e.endSign * (e.endCoord w).re →
      K p w x = H p (e.endCoord w).im x • e.endAngularForm w)
    (hH : ∀ p ∈ C, Periodic (H p) 1) (hC : IsCompact C) (hCO : C ⊆ O) {Q : Set V}
    (hQ : IsCompact Q) :
    ∃ A : ℝ, ∀ p ∈ C, ∀ u : ℝ × ℝ → V, (∀ z, u z ∈ Q) →
      |∫ z, ω.hamiltonianCurvature (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ A := by
  set D : Set (ℝ × ℝ) := Complex.equivRealProdCLM.symm ⁻¹'
    Metric.closedBall 0 (Real.exp (2 * Real.pi * max T₀ 2))
  have hD : IsCompact D :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  -- The curvature is bounded over the disc `D`, and it vanishes off `D`.
  obtain ⟨M, hM⟩ := ((hC.prod hD).prod hQ).exists_bound_of_continuousOn
    ((ω.continuousOn_hamiltonianCurvature_family (hO.prod isOpen_univ) hKs hKt).mono
      (prod_mono (prod_mono hCO (subset_univ D)) (subset_univ Q)))
  refine ⟨M * volume.real D, fun p hp u hu ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦
    ω.hamiltonianCurvature_eq_zero_of_exp_lt_norm (hKH p hp) (hH p hp)
      (contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p hp) (hH p hp)
        (hKs.contDiff_slice (hCO hp)) (hKt.contDiff_slice (hCO hp))) (by simpa [D] using hz) (u z)]
  exact norm_setIntegral_le_of_norm_le_const hD.measure_lt_top fun z hz ↦
    hM ((p, z), u z) ⟨⟨hp, hz⟩, hu z⟩

end TauCeti.SymplecticForm
