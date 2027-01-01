/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.PrescribedAction
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Identity

/-!
# The actions at the ends bound the energy of a Floer pair of pants

Let `K` be a perturbation on the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates
`ℝ × ℝ ≃ ℂ`, which is `H_q(t) dt` far out on every end `q`, and let `B` be a compact subset of the
symplectic vector space `(V, ω)`. By the energy identity, the energy of a solution `u` of the Floer
equation `(du - X_K)^{0,1} = 0` whose actions converge along the ends is the signed sum of the
limits minus the integral of the curvature `R_K(u)`. The curvature vanishes over the cylindrical
parts of the ends, and its integral over `S` is bounded uniformly in the maps `u` with values in
`B`. So one constant bounds the energies of all solutions in `B` with the same limits of the
actions. In particular the solutions with prescribed limits of the actions at the ends all lie in
one of the sets `TauCeti.SymplecticForm.floerPairsOfPants`, to which compactness applies, without
an energy bound being imposed.

For data `(K_p, J_p)` which depend on a parameter `p`, with ends independent of `p`, the bound on
the integrated curvature is uniform over compact sets of parameters, and so is the energy bound. The
bound for one choice of data is the case of a constant family over a point.

## Main results

* `TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction_family`:
  the energy bound for given limits of the actions, uniform over a compact set of parameters.
* `TauCeti.SymplecticForm.exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction`: the
  uniform energy bound for given limits of the actions and one choice of data.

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
  {ω : SymplecticForm V} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ} {B : Set V}

/-- **The actions at the ends bound the energy of a Floer pair of pants, uniformly in a family.**
Let the perturbations `K_p` be `C¹` in `(p, z, x)` on `O × S × V`, for an open set `O` of parameters
and `S = ℂ ∖ {0, 1}`, and let `C ⊆ O` and `B ⊆ V` be compact. For every `p ∈ C` let `K_p` be equal
to `H_q(t) dt` beyond the height `T₀` on every end `q`, for `1`-periodic `H_q` that do not depend on
`p`, and let the structures `J_p(z, x)` be tamed by `ω` for `z ∈ S` and `x ∈ B`. For given real
numbers `a_r` there is a constant `E` such that, for every `p ∈ C`, every `C²` solution `u` on `S`
of the Floer equation for `(K_p, J_p)` with values in `B`, whose loops along the end `r` have
actions tending to `a_r`, has energy at most `E`: it is one of the Floer pairs of pants of
`TauCeti.SymplecticForm.floerPairsOfPants` for `E` and `a`. -/
theorem exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction_family {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → ℂ → V → ℂ →L[ℝ] ℝ}
    {J : P → ℝ × ℝ → V → AlmostComplexStructure V} {O C : Set P} (hO : IsOpen O)
    (hKH : ∀ p ∈ C, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hB : IsCompact B)
    (hJt : ∀ p ∈ C, ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J p z x))
    (hKs : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hKt : ContDiffOn ℝ 1
      (uncurry (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((O ×ˢ thricePuncturedSphereReal) ×ˢ univ))
    (hC : IsCompact C) (hCO : C ⊆ O) (a : Puncture → ℝ) :
    ∃ E, 0 ≤ E ∧ ∀ p ∈ C, ∀ u : ℝ × ℝ → V, ContDiffOn ℝ 2 u thricePuncturedSphereReal →
      MapsTo u thricePuncturedSphereReal B →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedFDeriv (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V)) →
      (∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
        (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r))) →
      u ∈ ω.floerPairsOfPants (K p) (J p) H B E a := by
  -- The integrated curvature is bounded uniformly in the parameter and in the maps into `B`.
  obtain ⟨A, hA⟩ :=
    ω.exists_abs_setIntegral_hamiltonianCurvature_le_of_eq_smul_endAngularForm_family
      (H := fun _ ↦ H) hO hKs hKt hKH (fun _ _ ↦ hH) hC hCO hB
  have hS : (volume : Measure (ℝ × ℝ)).restrict thricePuncturedSphereReal = volume :=
    Measure.restrict_eq_self_of_ae_mem ae_mem_thricePuncturedSphereReal
  refine ⟨max (∑ r, a r + A) 0, le_max_right _ _, fun p hp u hu hub hfl ha ↦
    mem_floerPairsOfPants.2 ⟨hu.of_le (by norm_num), hub, hfl, ?_, ha⟩⟩
  have hs : MapsTo (Prod.mk p) thricePuncturedSphereReal (O ×ˢ thricePuncturedSphereReal) :=
    fun _ ↦ mk_mem_prod (hCO hp)
  have hKs' := hKs.comp_prodMap_prodMk_right hs
  have hKt' := hKt.comp_prodMap_prodMk_right hs
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH p hp q) (hH q) hKs' hKt'
  have hKd := contDiffAt_uncurry_perturbation (K := K p) hKs' hKt'
  -- In the end charts with their own orientation the actions tend to `±a_q`.
  have hact (q : Puncture) : Tendsto (fun σ ↦ ω.hamiltonianAction (H q)
      (fun t ↦ u (endChart q (q.endSign * σ, t)))) atTop (𝓝 (q.endSign * a q)) := by
    refine ((ha q).const_mul q.endSign).congr fun s ↦ ?_
    have hper : Periodic (fun t ↦ (u ∘ positiveEndChart q) (s, t)) 1 := fun t ↦ by
      simp only [comp_apply, positiveEndChart_add_one]
    rw [hamiltonianAction_positiveEndHamiltonian (hH q) hper, ← mul_assoc,
      Puncture.endSign_mul_self, one_mul, comp_endChart_eq_comp_positiveEndChart u q s]
    rfl
  have hR := ω.integrableOn_hamiltonianCurvature_of_eq_smul_endAngularForm hKd (hKH p hp) hH hHs
    hu.continuousOn
  rw [IntegrableOn, hS] at hR
  rw [hS, ω.lintegral_floerEnergyDensity_eq_of_eq_smul_endAngularForm hKd (hKH p hp) hH
    (fun q ↦ (hHs q).continuous) hu
    (fun z hz ↦ ω.floerEnergyDensity_nonneg (hJt p hp z hz _ (hub hz)) (hfl z hz)) hR hact]
  refine ENNReal.ofReal_le_ofReal (le_max_of_le_left ?_)
  have h := neg_le_of_abs_le (hA p hp u hub)
  rw [hS] at h
  simp only [← mul_assoc, Puncture.endSign_mul_self, one_mul]
  linarith

/-- **The actions at the ends bound the energy of a Floer pair of pants.** Let `K` be `C¹` on
`S × V`, for `S = ℂ ∖ {0, 1}`, and equal to `H_q(t) dt` beyond the height `T₀` on every end `q`, for
`1`-periodic `H_q`, let `B` be compact and let the structures `J(z, x)` be tamed by `ω` for
`z ∈ S` and `x ∈ B`. For given real numbers `a_r` there is a constant `E` such that every `C²`
solution `u` of the Floer equation on `S` with values in `B`, whose loops along the end `r` have
actions tending to `a_r`, has energy at most `E`: it is one of the Floer pairs of pants of
`TauCeti.SymplecticForm.floerPairsOfPants` for `E` and `a`. -/
theorem exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V}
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
  -- This is the constant family of data over a point.
  obtain ⟨E, hE, h⟩ := exists_forall_mem_floerPairsOfPants_of_tendsto_hamiltonianAction_family
    (P := Unit) (K := fun _ ↦ K) (J := fun _ ↦ J) isOpen_univ (fun _ _ ↦ hKH) hH hB (fun _ _ ↦ hJt)
    (hKs.comp_prodMap_snd univ) (hKt.comp_prodMap_snd univ) isCompact_univ subset_rfl a
  exact ⟨E, hE, h () (mem_univ _)⟩

end TauCeti.SymplecticForm
