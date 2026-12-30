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
functions on a symplectic vector space `V`, or on a manifold with a nondegenerate two-form, which
depend on a parameter `p` in an open set `O` of a normed space and are `C¹` jointly in
`(p, z, x) ∈ O × S × V`. Suppose that every `K_p` is `H_{p,q}(t) dt` beyond one height on every end
`q`, for Hamiltonians `H_{p,q}` of period one.
Then the curvature of `K_p` vanishes far out on the ends, and it is continuous in `(p, z, x)`
(`TauCeti.SymplecticForm.continuousOn_hamiltonianCurvature_family`), so its integral over `S` along
a map into a compact set is bounded uniformly in the map and in `p`, for `p` in a compact subset of
`O`. With the energy identity this bounds the energies of the solutions of the Floer equation with
given ends, uniformly over the family.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family`: the uniform
  bound on the integrated curvature.

In the namespace `TauCeti.SmoothTwoForm`:

* `contMDiffAt_perturbation_opens`: a family over an open set of parameters is a family over the
  manifold of these parameters.
* `IsNondegenerate.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family`:
  the uniform bound on a manifold.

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

/-- **The integrated curvature is uniformly bounded over a compact family.** Let the perturbations
`K_p`, with values in the functions on a symplectic vector space `V`, be `C¹` jointly in `p`, in the
point of `S = ℂ ∖ {0, 1}` and in the point of `V`, for `p` in an open set `O`. Let `C ⊆ O` be
compact, and suppose that every `K_p` with `p ∈ C` is `H_{p,q}(t) dt` beyond the height `T₀` on
every end `q`, for Hamiltonians `H_{p,q}` of period one. For a compact set `Q ⊆ V`, the integral
over `S` of the curvature of `K_p` along a map `u : S → V` with values in `Q` is bounded by a
constant which depends neither on `p ∈ C` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
    (ω : SymplecticForm V) {K : P → ℂ → V → ℂ →L[ℝ] ℝ} {H : P → Puncture → ℝ → V → ℝ} {T₀ : ℝ}
    {O C : Set P} (hO : IsOpen O)
    (hKs : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H p q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ p ∈ C, ∀ q, Periodic (H p q) 1) (hC : IsCompact C) (hCO : C ⊆ O) {Q : Set V}
    (hQ : IsCompact Q) :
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
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H p q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p hp q) (hH p hp q)
      (hKs.comp_prodMap_prodMk_right hs) (hKt.comp_prodMap_prodMk_right hs)
  -- Beyond the core the curvature vanishes.
  rw [setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation (R := max T₀ 2)
    fun z hz q hq ↦ by
      simpa only [hamiltonianCurvature_constSmooth] using
        ω.constSmooth.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm (hKH p hp) (hH p hp)
          (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hz
          (fun h ↦ hq.not_ge ((mem_preimage_truncation_iff.1 h).2 q)) (u z), ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const hT.measure_lt_top fun z hz ↦
    hM ((p, z), u z) ⟨⟨hp, hz⟩, hu (hTS hz)⟩

end TauCeti.SymplecticForm

namespace TauCeti.SmoothTwoForm

open Floer TopologicalSpace

variable {P E G M : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M]
  [ChartedSpace G M] {K : P → ℂ → M → ℂ →L[ℝ] ℝ}

/-- A family of perturbations which is `Cⁿ` jointly in the parameter and a point of the plane times
`M`, at a parameter in an open set `O`, is `Cⁿ` as a family over the manifold `O`. -/
theorem contMDiffAt_perturbation_opens {n : WithTop ℕ∞} {O : Opens P} {p : O} {z : ℝ × ℝ} {x : M}
    {v : ℂ} (hK : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
      ((↑p, z), x)) :
    ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) n
      (fun r : (O × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
      ((p, z), x) :=
  hK.comp ((p, z), x) (((contMDiff_subtypeVal.comp (contMDiff_fst.comp contMDiff_fst)).prodMk
    (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd).contMDiffAt

namespace IsNondegenerate

/-- **The integrated curvature is uniformly bounded over a compact family, on a manifold.** Let the
perturbations `K_p`, with values in the functions on a manifold `M` with a nondegenerate two-form,
be `C¹` jointly in `p`, in the point of `S = ℂ ∖ {0, 1}` and in the point of `M`, for `p` in an open
set `O`. Let `C ⊆ O` be compact, and suppose that every `K_p` with `p ∈ C` is `H_{p,q}(t) dt` beyond
the height `T₀` on every end `q`, for `C¹` Hamiltonians `H_{p,q}` of period one. For a compact set
`Q ⊆ M`, the integral over `S` of the curvature of `K_p` along a map `u : S → M` with values in `Q`
is bounded by a constant which depends neither on `p ∈ C` nor on `u`. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M}
    (hω : ω.IsNondegenerate) {H : P → Puncture → ℝ → M → ℝ} {T₀ : ℝ} {O C : Set P}
    (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hK : ∀ p ∈ O, ∀ z ∈ thricePuncturedSphereReal, ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
        ((p, z), x))
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H p q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ p ∈ C, ∀ q, Periodic (H p q) 1)
    (hHs : ∀ p ∈ C, ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H p q))) {Q : Set M}
    (hQ : IsCompact Q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ C, ∀ u : ℝ × ℝ → M, MapsTo u thricePuncturedSphereReal Q →
      |∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ A := by
  obtain ⟨A, hA, h⟩ :=
    hω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_of_isCompact
      (N := (⟨O, hO⟩ : Opens P)) (H := fun p ↦ H p)
      (fun p z hz x v ↦ contMDiffAt_perturbation_opens (hK p p.property z hz x v))
      (A := Subtype.val ⁻¹' C)
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCO))
      (fun p hp ↦ hKH p hp) (fun p hp ↦ hH p hp) (fun p hp ↦ hHs p hp) hQ
  exact ⟨A, hA, fun p hp ↦ h ⟨p, hCO hp⟩ hp⟩

end IsNondegenerate

end TauCeti.SmoothTwoForm
