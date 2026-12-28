/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Orbit
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev

/-!
# Pairs of pants with convergent end actions have finite energy

On the pair of pants `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, let `K` be any
perturbation which is `H_q(t) dt` far out on every end `q`, and let `J(z, x)` be almost complex
structures on a symplectic vector space `(V, ω)`, tamed by `ω` and cylindrical far out on the ends.
This file shows that a solution of the Floer equation `(du - X_K)^{0,1} = 0` on `S` whose actions
converge along the ends has finite energy
(`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_ne_top_of_tendsto_hamiltonianAction`): its
energy over an end is a difference of actions, and its energy over the compact rest of `S` is
finite. For the pair-of-pants perturbation `TauCeti.Floer.pairOfPantsPerturbation` this is one
direction of
`TauCeti.SymplecticForm.lintegral_floerEnergyDensity_pairOfPantsPerturbation_ne_top_iff`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on the equivalence of finite energy and convergence at the ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → V → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : Puncture → ℝ → V → AlmostComplexStructure V}
  {B : Set V}

/-- **Solutions with convergent actions at the ends have finite energy.** Let `K` be `C¹` on
`S × V`, for `S = ℂ ∖ {0, 1}`, and equal to `H_q(t) dt` beyond `T₀` on each end `q`, for
`1`-periodic Hamiltonians `H_q`, and let `u` be a `C²` solution on `S` of the Floer equation
`(du - X_K)^{0,1} = 0`, with values in `B`, for almost complex structures `J(z, u)` tamed by `ω`
over `B` that are cylindrical beyond `T₀`. If the actions of the loops of `u` converge along every
end, then the energy of `u` is finite. -/
theorem lintegral_floerEnergyDensity_ne_top_of_tendsto_hamiltonianAction
    (hKH : ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1)
    (hJeq : ∀ r, ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart r ζ) = Je r ζ.2)
    (hKs : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (thricePuncturedSphereReal ×ˢ univ))
    (hKt : ContDiffOn ℝ 1 (uncurry fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I)
      (thricePuncturedSphereReal ×ˢ univ))
    (hJt : ∀ z ∈ thricePuncturedSphereReal, ∀ x ∈ B, ω.Tames (J z x)) {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u thricePuncturedSphereReal) (huB : MapsTo u thricePuncturedSphereReal B)
    (hfloer : ∀ z ∈ thricePuncturedSphereReal,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    {a : Puncture → ℝ} (ha : ∀ r, Tendsto (fun s ↦ ω.hamiltonianAction (positiveEndHamiltonian H r)
      (fun t ↦ (u ∘ positiveEndChart r) (s, t))) atTop (𝓝 (a r))) :
    ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≠ ⊤ := by
  have hHs (q : Puncture) : ContDiff ℝ 1 (uncurry (H q)) :=
    contDiff_uncurry_of_forall_eq_smul_endAngularForm (hKH q) (hH q) hKs hKt
  have hHd (q : Puncture) (t : ℝ) : Differentiable ℝ (H q t) :=
    ((hHs q).differentiable one_ne_zero).comp (differentiable_const t |>.prodMk differentiable_id)
  set T := max T₀ 0 + 1
  -- Cut `S` into a compact core and the three ends.
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
    ((lintegral_mono_set (subset_preimage_truncation_union_iUnion_image_positiveEndChart T)).trans
      (lintegral_union_le _ _ _))
  · -- The energy density is continuous on `S`, so its integral over the core is finite.
    exact (((ω.continuousOn_floerEnergyDensity isOpen_thricePuncturedSphereReal
      (hu.of_le one_le_two) hKs hKt).mono
        (preimage_truncation_subset_thricePuncturedSphereReal T)).integrableOn_compact
          (isCompact_preimage_truncation T)).lintegral_lt_top.ne
  refine ne_top_of_le_ne_top ?_ (lintegral_iUnion_le _ _)
  rw [tsum_fintype]
  refine ENNReal.sum_ne_top.2 fun q _ ↦ ?_
  -- The energy over an end is that of the half-cylinder `u ∘ φ'_q`, a difference of actions.
  have hT : T₀ < T ∧ 0 < T :=
    ⟨(le_max_left T₀ 0).trans_lt (lt_add_one _), (le_max_right T₀ 0).trans_lt (lt_add_one _)⟩
  have hJq := forall_apply_of_forall_positiveEndChart_eq ω.Tames hJt (hJeq q)
  obtain ⟨hv, hvper, hvB, hvfl, -⟩ := floer_comp_positiveEndChart_of_forall_positiveEndChart_eq
    (hKH q) (hH q) (hHd q) hu two_ne_zero (fun _ hz ↦ huB hz) hfloer (hJeq q)
  have hend := setLIntegral_floerEnergyDensity_Ici_eq_of_tendsto_hamiltonianAction
    (contDiff_uncurry_positiveEndHamiltonian (hHs q)) hv hvper
    (fun z hz ↦ hJq z.2 _ (hvB z.1 hz.1 z.2)) hvfl (lt_add_one (max T₀ 0)) (ha q)
  rw [lintegral_image_positiveEndChart q measurableSet_Ioi]
  refine ne_top_of_le_ne_top (hend.trans_ne ENNReal.ofReal_ne_top) (le_trans (le_of_eq ?_)
    (lintegral_mono_set (prod_mono Ioi_subset_Ici_self Ico_subset_Icc_self)))
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ico) fun ζ hζ ↦ ?_
  have hζS := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (hT.2.trans hζ.1)
  have h := SmoothTwoForm.floerEnergyDensity_comp_positiveEndChart (ω := ω.constSmooth) (hKH q)
    (hH q) (fun t ↦ (hHd q t).mdifferentiable) (hT.1.trans hζ.1).le
    ((hu.differentiableOn two_ne_zero).differentiableAt
      (isOpen_thricePuncturedSphereReal.mem_nhds hζS)).mdifferentiableAt
  simp only [floerEnergyDensity_constSmooth] at h
  rw [h, ENNReal.ofReal_mul (det_fderiv_positiveEndChart_pos q ζ).le,
    abs_of_pos (det_fderiv_positiveEndChart_pos q ζ)]

end TauCeti.SymplecticForm
