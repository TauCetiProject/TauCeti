/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive

/-!
# The curvature of a family of perturbations on the pair of pants

Let `K_p` be Hamiltonian perturbations on the pair of pants `S = ℂ ∖ {0, 1}`, with values in the
functions on a symplectic vector space `V`, which depend on a parameter `p` in an open set `O` of a
normed space and are `C¹` jointly in `(p, z, x) ∈ O × S × V`. Suppose that every `K_p` is
`H_q(t) dt` beyond one height on every end `q`, for Hamiltonians `H_q` that do not depend on `p`.
Then the curvature of `K_p` vanishes far out on the ends, and it is continuous in `(p, z, x)`, so
its integral over `S` along a map into a compact set is bounded uniformly in the map and in `p`, for
`p` in a compact subset of `O`. With the energy identity this bounds the energies of the solutions
of the Floer equation with given ends, uniformly over the family.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `continuousOn_hamiltonianCurvature_family`: the curvature of a family which is `C¹` over an open
  set of pairs `(p, z)` is continuous in `(p, z, x)`.
* `exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family`: the uniform
  bound on the integrated curvature.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1,
  for the curvature of Hamiltonian perturbations and its role in energy estimates.
-/

public section

open Function MeasureTheory Set TauCeti.ThricePuncturedSphere
open scoped Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- On an open set `W` of pairs `(p, z)` of a parameter and a domain point, the curvature of a
family of perturbations `K_p`, jointly `C¹` on `W × V`, is continuous on `W × V`. -/
theorem continuousOn_hamiltonianCurvature_family (ω : SymplecticForm V) {Ks Kt : P → ℝ × ℝ → V → ℝ}
    {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hKs : ContDiffOn ℝ 1 (uncurry (uncurry Ks)) (W ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry (uncurry Kt)) (W ×ˢ univ)) :
    ContinuousOn (fun q : (P × (ℝ × ℝ)) × V ↦
      ω.hamiltonianCurvature (Ks q.1.1) (Kt q.1.1) q.1.2 q.2) (W ×ˢ univ) := by
  have hWV := hW.prod (isOpen_univ (X := V))
  -- The domain derivatives of `K_p` are restrictions of its joint derivative.
  have hslice (K : P → ℝ × ℝ → V → ℝ) (hK : ContDiffOn ℝ 1 (uncurry (uncurry K)) (W ×ˢ univ))
      {q : (P × (ℝ × ℝ)) × V} (hq : q ∈ W ×ˢ (univ : Set V)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K q.1.1 w q.2) q.1.2 v =
        fderiv ℝ (uncurry (uncurry K)) q ((0, v), 0) := by
    have hd := ((hK.differentiableOn one_ne_zero q hq).differentiableAt
      (hWV.mem_nhds hq)).hasFDerivAt
    have hg : HasFDerivAt (fun w : ℝ × ℝ ↦ (((q.1.1, w), q.2) : (P × (ℝ × ℝ)) × V))
        (((0 : ℝ × ℝ →L[ℝ] P).prod (.id ℝ _)).prod 0) q.1.2 :=
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk (hasFDerivAt_const _ _)
    exact congrArg (· v) (hd.comp q.1.2 hg).fderiv
  have hD (K : P → ℝ × ℝ → V → ℝ) (hK : ContDiffOn ℝ 1 (uncurry (uncurry K)) (W ×ˢ univ)) :=
    hK.continuousOn_fderiv_of_isOpen hWV le_rfl
  have hX := (ω.contDiffOn_hamiltonianOneForm_family (n := 0) hW (by simpa using hKs)
    (by simpa using hKt)).continuousOn
  refine (((hD Kt hKt).clm_apply (continuousOn_const (c := ((0, stdComplexLineReal), 0)))).sub
    ((hD Ks hKs).clm_apply (continuousOn_const (c := ((0, stdComplexLineImag), 0))))).sub
      (ω.continuousOn_apply_comp (hX.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ)))))
        (hX.clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ)))))) |>.congr fun q hq ↦ ?_
  simp only [hamiltonianCurvature_def, poissonBracket_def, hslice Ks hKs hq, hslice Kt hKt hq,
    hamiltonianOneForm_apply, one_smul, zero_smul, add_zero, zero_add, Pi.sub_apply]

/-- **The integrated curvature is uniformly bounded over a compact family.** Let the perturbations
`K_p`, with values in the functions on a symplectic vector space `V`, be `C¹` jointly in `p`, in the
point of `S = ℂ ∖ {0, 1}` and in the point of `V`, for `p` in an open set `O`. Suppose that every
`K_p` is `H_q(t) dt` beyond the height `T₀` on every end `q`, for Hamiltonians `H_q` of period one
independent of `p`. For compact sets `C ⊆ O` and `Q ⊆ V`, the integral over `S` of the curvature of
`K_p` along a map `u : S → V` with values in `Q` is bounded by a constant which depends neither on
`p ∈ C` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
    (ω : SymplecticForm V) {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    {O C : Set P} (hO : IsOpen O)
    (hKs : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKH : ∀ p ∈ O, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hC : IsCompact C) (hCO : C ⊆ O) {Q : Set V} (hQ : IsCompact Q) :
    ∃ A : ℝ, ∀ p ∈ C, ∀ u : ℝ × ℝ → V, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ A := by
  have hT := isCompact_preimage_truncation (max T₀ 2)
  have hTS := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  -- The curvature is bounded over the compact core.
  obtain ⟨M, hM⟩ := ((hC.prod hT).prod hQ).exists_bound_of_continuousOn
    ((ω.continuousOn_hamiltonianCurvature_family (hO.prod isOpen_thricePuncturedSphereReal) hKs
      hKt).mono (prod_mono (prod_mono hCO hTS) (subset_univ Q)))
  refine ⟨M * volume.real (Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)),
    fun p hp u hu ↦ ?_⟩
  have hs : MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p (hCO hp) q) (hH q)
      (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
  -- Beyond the core the curvature vanishes.
  rw [setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation (R := max T₀ 2)
    fun z hz q hq ↦ by
      simpa only [hamiltonianCurvature_constSmooth] using
        ω.constSmooth.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm (hKH p (hCO hp)) hH
          (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hz
          (fun h ↦ hq.not_ge ((mem_preimage_truncation_iff.1 h).2 q)) (u z), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hT.measure_lt_top fun z hz ↦
    hM ((p, z), u z) ⟨⟨hp, hz⟩, hu (hTS hz)⟩

end TauCeti.SymplecticForm
