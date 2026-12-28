/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity
import TauCeti.Geometry.Manifold.ContMDiff.Prod

/-!
# The actions at the ends bound the energy of a Floer pair of pants

Let `K` be a perturbation on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, which is `H_q(t) dt` far out on every end `q`, and let `B` be a compact subset of the
symplectic vector space `(V, ω)`. By the energy identity, the energy of a solution `u` of the Floer
equation `(du - X_K)^{0,1} = 0` whose actions converge along the ends is the signed sum of the
limits minus the integral of the curvature `R_K(u)`. The curvature vanishes over the cylindrical
parts of the ends, and it is bounded over the compact rest of `S` for `u` with values in `B`. So one
constant bounds the energies of all solutions in `B` with the same limits of the actions. In
particular the solutions with prescribed asymptotic orbits all lie in one of the sets
`TauCeti.SymplecticForm.floerPairsOfPants`, to which compactness applies, without an energy bound
being imposed.

## Main results

* `TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction`: the
  uniform energy bound for given limits of the actions.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy estimate for the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 8.1.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.Floer

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {B : Set V}

/-- The curvature of a perturbation which is `C¹` on `U × V` is bounded on the product of a compact
subset of the open set `U` and a compact subset of `V`. -/
private theorem exists_forall_abs_hamiltonianCurvature_le (ω : SymplecticForm V)
    {Ks Kt : ℝ × ℝ → V → ℝ} {U D : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKs : ContDiffOn ℝ 1 (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry Kt) (U ×ˢ univ)) (hD : IsCompact D) (hDU : D ⊆ U)
    (hB : IsCompact B) :
    ∃ C, ∀ z ∈ D, ∀ x ∈ B, ‖ω.hamiltonianCurvature Ks Kt z x‖ ≤ C := by
  have hO : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  -- The derivative in the domain variable is a restriction of the joint derivative.
  have hslice {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ))
      {p : (ℝ × ℝ) × V} (hp : p ∈ U ×ˢ (univ : Set V)) (v : ℝ × ℝ) :
      fderiv ℝ (fun w ↦ K w p.2) p.1 v = fderiv ℝ (uncurry K) p (v, 0) :=
    congrArg (· v) (fderiv_slice_left (f := uncurry K)
      ((hK.differentiableOn one_ne_zero p hp).differentiableAt (hO.mem_nhds hp)))
  have hd {K : ℝ × ℝ → V → ℝ} (hK : ContDiffOn ℝ 1 (uncurry K) (U ×ˢ univ)) (v : ℝ × ℝ) :
      ContinuousOn (fun p : (ℝ × ℝ) × V ↦ fderiv ℝ (fun w ↦ K w p.2) p.1 v) (U ×ˢ univ) :=
    ((hK.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).congr
      fun p hp ↦ hslice hK hp v
  have hcont : ContinuousOn (fun p : (ℝ × ℝ) × V ↦ ω.hamiltonianCurvature Ks Kt p.1 p.2)
      (U ×ˢ univ) := by
    simp only [hamiltonianCurvature_def, poissonBracket_def]
    exact ((hd hKt _).sub (hd hKs _)).sub (ω.continuousOn_apply_comp
      (ω.continuousOn_uncurry_hamiltonianVectorField hKs)
      (ω.continuousOn_uncurry_hamiltonianVectorField hKt))
  obtain ⟨C, hC⟩ := (hD.prod hB).exists_bound_of_continuousOn
    (hcont.mono (prod_mono hDU (subset_univ _)))
  exact ⟨C, fun z hz x hx ↦ hC (z, x) ⟨hz, hx⟩⟩

/-- **The integrated curvature over a compact target window.** Let `K` be `C¹` on `S × V` and equal
to `H_q(t) dt` beyond the height `T₀` on every end `q`. The integral over `S` of its curvature along
a map with values in the compact set `B` is bounded by a constant which does not depend on the
map. -/
private theorem exists_forall_neg_setIntegral_hamiltonianCurvature_le
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hKs : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ)) :
    ∃ C, ∀ u : ℝ × ℝ → V, MapsTo u thricePuncturedSphereReal B →
      -∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z) ≤ C := by
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt
  have hD := isCompact_preimage_truncation (max T₀ 2)
  have hDS := preimage_truncation_subset_thricePuncturedSphereReal (max T₀ 2)
  obtain ⟨C, hC⟩ := exists_forall_abs_hamiltonianCurvature_le ω isOpen_thricePuncturedSphereReal
    hKs hKt hD hDS hB
  refine ⟨C * volume.real (Complex.equivRealProdCLM.symm ⁻¹' truncation (max T₀ 2)),
    fun u hu ↦ ?_⟩
  rw [setIntegral_thricePuncturedSphereReal_eq_setIntegral_truncation (R := max T₀ 2)
    fun z hz q hq ↦ ?_]
  · exact (neg_le_abs _).trans (norm_setIntegral_le_of_norm_le_const hD.measure_lt_top
      fun z hz ↦ hC z hz _ (hu (hDS hz)))
  · rw [← hamiltonianCurvature_constSmooth]
    exact ω.constSmooth.hamiltonianCurvature_eq_zero_of_eq_smul_endAngularForm hKH hH
      (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hz
      (fun h ↦ hq.not_ge ((mem_preimage_truncation_iff.1 h).2 q)) (u z)

/-- **The actions at the ends bound the energy of a Floer pair of pants.** Let `K` be `C¹` on
`S × V`, for `S = ℂ ∖ {0, 1}`, and equal to `H_q(t) dt` beyond the height `T₀` on every end `q`, for
`1`-periodic `H_q`, let `B` be compact and let the structures `J(z, x)` be tamed by `ω` for
`z ∈ S` and `x ∈ B`. For given real numbers `a_r` there is a constant `E` such that every `C²`
solution `u` of the Floer equation on `S` with values in `B`, whose loops along the end `r` have
actions tending to `a_r`, has energy at most `E`: it is one of the Floer pairs of pants of
`TauCeti.SymplecticForm.floerPairsOfPants` for `E` and `a`. -/
theorem exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x))
    (hKs : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ)) (a : Puncture → ℝ) :
    ∃ E, 0 ≤ E ∧ ∀ u : ℝ × ℝ → V, ContDiffOn ℝ 2 u thricePuncturedSphereReal →
      MapsTo u thricePuncturedSphereReal B →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r))) →
      u ∈ ω.floerPairsOfPants K J H B E a := by
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt
  obtain ⟨C, hC⟩ := exists_forall_neg_setIntegral_hamiltonianCurvature_le (ω := ω) hKH hH hB
    hKs hKt
  have hS : (volume : Measure (ℝ × ℝ)).restrict thricePuncturedSphereReal = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  refine ⟨max (∑ r, a r + C) 0, le_max_right _ _, fun u hu hub hfl ha ↦ mem_floerPairsOfPants.2
    ⟨hu.of_le (by norm_num), hub, hfl, ?_, ha⟩⟩
  -- In the end charts with their own orientation the actions tend to `±a_q`.
  have hA (q : Puncture) : Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (q.endSign * a q)) := by
    refine ((ha q).const_mul q.endSign).congr fun s ↦ ?_
    have hper : Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun t ↦ by
      simp only [comp_apply, positiveEndChart_add_one]
    rw [hamiltonianAction_positiveEndHamiltonian (hH q) hper, ← mul_assoc,
      Puncture.endSign_mul_self, one_mul, comp_endChart_eq_comp_positiveEndChart u q s]
    rfl
  have hKd (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) (x : V) (v : ℂ) :
      ContDiffAt ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x v) (z, x) := by
    have hmem := (isOpen_thricePuncturedSphereReal.prod (isOpen_univ (X := V))).mem_nhds
      (x := (z, x)) ⟨hz, mem_univ _⟩
    refine (((hKs.contDiffAt hmem).const_smul v.re).add
      ((hKt.contDiffAt hmem).const_smul v.im)).congr_of_eventuallyEq (.of_forall fun p ↦ ?_)
    simp only [uncurry, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hω := isNondegenerate_constSmooth ω
  have hR := hω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm
    (fun z hz x v ↦ contMDiffAt_prod_modelWithCornersSelf_iff.2 (hKd z hz x v).contMDiffAt) hKH hH
    (fun q ↦ contMDiff_prod_modelWithCornersSelf_iff.2 (hHs q).contMDiff) hu.continuousOn
  simp only [hamiltonianCurvature_constSmooth, IntegrableOn, hS] at hR
  rw [hS, ω.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm hKd hKH hH
    (fun q ↦ (hHs q).continuous) hu
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJt z hz _ (hub hz)) (hfl z hz)) hR hA]
  refine ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_)
  have h := hC u hub
  rw [hS] at h
  simp only [← mul_assoc, Puncture.endSign_mul_self, one_mul]
  linarith

end TauCeti.SymplecticForm
