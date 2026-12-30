/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# The curvature of a family of perturbations on the pair of pants

Let `K_p` be Hamiltonian perturbations on the pair of pants `S = ℂ ∖ {0, 1}`, with values in the
functions on a symplectic vector space `V`, which depend on a parameter `p` in an open set `O` of a
normed space and are `C¹` jointly in `(p, z, x) ∈ O × S × V`. Suppose that every `K_p` is
`H_q(t) dt` beyond one height on every end `q`, for Hamiltonians `H_q` that do not depend on `p`.
Then the integral over `S` of the curvature of `K_p` along a map into a compact set is bounded
uniformly in the map and in `p`, for `p` in a compact subset of `O`. This is the bound
`exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact` of
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical` for end Hamiltonians which do
not depend on `p`, whose smoothness follows from that of `K_p`. With the energy identity this bounds
the energies of the solutions of the Floer equation with given ends, uniformly over the family.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family`: the uniform
  bound on the integrated curvature.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  for the curvature of Hamiltonian perturbations and its role in energy estimates.
-/

public section

open Function MeasureTheory Set TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The integrated curvature is uniformly bounded over a compact family.** Let the perturbations
`K_p`, with values in the functions on a symplectic vector space `V`, be `C¹` jointly in `p`, in the
point of `S = ℂ ∖ {0, 1}` and in the point of `V`, for `p` in an open set `O`. Let `C ⊆ O` be
compact, and suppose that every `K_p` with `p ∈ C` is `H_q(t) dt` beyond the height `T₀` on every
end `q`, for Hamiltonians `H_q` of period one independent of `p`. For a compact set `Q ⊆ V`, the
integral over `S` of the curvature of `K_p` along a map `u : S → V` with values in `Q` is bounded by
a constant which depends neither on `p ∈ C` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
    (ω : SymplecticForm V) {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    {O C : Set P} (hO : IsOpen O)
    (hKs : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hC : IsCompact C) (hCO : C ⊆ O) {Q : Set V} (hQ : IsCompact Q) :
    ∃ A : ℝ, ∀ p ∈ C, ∀ u : ℝ × ℝ → V, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ A := by
  obtain rfl | ⟨p₀, hp₀⟩ := C.eq_empty_or_nonempty
  · simp
  have hs : MapsTo (Prod.mk p₀) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp₀)
  have hK (v : ℂ) : ContDiffOn ℝ 1
      (fun q : (P × (ℝ × ℝ)) × V ↦ K q.1.1 (Complex.equivRealProdCLM.symm q.1.2) q.2 v)
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ) :=
    ((hKs.const_smul v.re).add (hKt.const_smul v.im)).congr fun q _ ↦
      (K q.1.1 (Complex.equivRealProdCLM.symm q.1.2) q.2).apply_eq_re_smul_one_add_im_smul_I v
  obtain ⟨A, -, hA⟩ :=
    ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact hO
      (H := fun _ ↦ H) hK hC hCO hKH (fun _ _ ↦ hH) (fun _ _ q ↦
        contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p₀ hp₀ q) (hH q)
          (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)) hQ
  exact ⟨A, hA⟩

end TauCeti.SymplecticForm
