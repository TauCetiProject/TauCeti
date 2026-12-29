/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature.Pointwise

/-!
# The curvature of a perturbation of the plane with a cylindrical end

Let `K` be a perturbation on the plane of a PSS plane `p`, with values in the functions on a
manifold `M`, which is `C¹` on `ℂ × M` and equals `H(t) dt` beyond some height `T₀` of the end, for
a period-one `C¹` Hamiltonian `H`. This covers the perturbation of `H`
(`TauCeti.Floer.PSSPlane.perturbation`) and its perturbations over a compact part of the plane, such
as those used to achieve transversality. Off the disc `‖w‖ ≤ exp (2π max T₀ 2)`, `K` is the
perturbation of `H` (`TauCeti.Floer.PSSPlane.eq_perturbation_of_exp_le_norm`), whose curvature
vanishes there. So the curvature `R_K` is supported in that disc
(`TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_exp_lt_norm`). Along a continuous map it is
therefore integrable, and its integral is bounded, uniformly over all maps with values in a given
compact set. Without a sign condition on `K` this is what bounds the energy of the solutions of the
Floer equation in terms of their asymptotic orbits.

## Main results

In the namespace `TauCeti.SmoothTwoForm`:

* `IsNondegenerate.integrable_hamiltonianCurvature_of_eq_smul_pssPlaneEndAngularForm`: the curvature
  is integrable over the plane along a continuous map.
* `IsNondegenerate.exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm`:
  the uniform bound on the integrated curvature, over the maps with values in a compact set.

The corresponding results on the pair of pants are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Set Function MeasureTheory Manifold Real

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {p : PSSPlane} {K : ℂ → M → ℂ →L[ℝ] ℝ} {H : ℝ → M → ℝ} {T₀ : ℝ}

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}

/-- **The curvature is integrable over the plane**, along a continuous map, for a `C¹` perturbation
which is `H(t) dt` beyond some height of the end. -/
theorem integrable_hamiltonianCurvature_of_eq_smul_pssPlaneEndAngularForm (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H))
    {u : ℝ × ℝ → M} (hu : Continuous u) :
    Integrable fun z ↦ ω.hamiltonianCurvature
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) := by
  -- Off the disc `‖w‖ ≤ exp (2π max T₀ 2)` the perturbation is that of `H`.
  have hP {z : ℝ × ℝ}
      (hz : z ∈ (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (exp (2 * π * max T₀ 2)))ᶜ)
      (v : ℂ) : (fun x ↦ K (Complex.equivRealProdCLM.symm z) x v) =
        fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x v := by
    rw [p.eq_perturbation_of_exp_le_norm hKH le_rfl (le_of_lt (by simpa using hz))]
  exact hω.integrable_hamiltonianCurvature_of_eqOn isOpen_univ hKs.contMDiffOn hKt.contMDiffOn
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    (subset_univ _) (fun _ hz ↦ hP hz 1) (fun _ hz ↦ hP hz Complex.I) hu.continuousOn
    (ω.integrable_hamiltonianCurvature_pssPlanePerturbation hH hHs hu)

/-- **The integrated curvature is uniformly bounded.** Let `K` be a `C¹` perturbation, with values
in the functions on a manifold `M`, which is `H(t) dt` beyond some height of the end of a PSS plane,
and let `Q` be a compact subset of `M`. The integral over the plane of its curvature along a map
`u : ℂ → M` with values in `Q` is bounded by a constant which does not depend on `u`. If `M` is
compact, `Q` can be all of `M`. -/
theorem exists_abs_integral_hamiltonianCurvature_le_of_eq_smul_pssPlaneEndAngularForm
    (hω : ω.IsNondegenerate)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I))
    (hKH : ∀ w x, w ≠ 0 → T₀ ≤ p.endSign * (p.endCoord w).re →
      K w x = H (p.endCoord w).im x • p.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry H)) {Q : Set M}
    (hQ : IsCompact Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ × ℝ → M, (∀ z, u z ∈ Q) →
      |∫ z, ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  set D : Set (ℝ × ℝ) :=
    Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (exp (2 * π * max T₀ 2))
  have hD : IsCompact D :=
    Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  -- The curvature is jointly continuous: regard `K` as a family constant in a real parameter.
  have hK' (v : ℂ) (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1
      (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v)) :
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) (0 + 1)
        (fun q : (ℝ × (ℝ × ℝ)) × M ↦ K (Complex.equivRealProdCLM.symm q.1.2) q.2 v) := by
    rw [zero_add]
    exact hK.comp (contMDiff_fst.snd.prodMk contMDiff_snd)
  obtain ⟨B, hB⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod hD |>.prod hQ)
    |>.exists_bound_of_continuousOn (hω.contMDiff_hamiltonianCurvature_family (n := 0) (by simp)
      (Ks := fun _ : ℝ ↦ fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun _ : ℝ ↦ fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (hK' 1 hKs) (hK' Complex.I hKt)).continuous.continuousOn
  refine ⟨max B 0 * volume.real D, by positivity, fun u hu ↦ ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D) fun z hz ↦
    ω.hamiltonianCurvature_eq_zero_of_exp_lt_norm hKH hH hHs (by simpa [D] using hz) (u z)]
  exact norm_setIntegral_le_of_norm_le_const hD.measure_lt_top fun z hz ↦
    (hB ((0, z), u z) ⟨⟨rfl, hz⟩, hu z⟩).trans (le_max_left _ _)

end IsNondegenerate

end TauCeti.SmoothTwoForm
