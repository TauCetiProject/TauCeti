/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Manifold
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Closed two-forms over Floer pairs of pants of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`, and let `K_p` and `J_p` be Floer data
on the pair of pants `S = ℂ ∖ {0, 1}`, for parameters `p` in a compact set `A`, which are
cylindrical far out on the ends, with ends independent of `p`: on the end `q` the perturbation
`K_p` is `H_q(t) dt` and `J_p` is a time-dependent structure `J_q(t)`, for Hamiltonians `H_q` of
period one with isolated one-periodic orbits. This file shows that the energy of a solution
`u : S → M` of the Floer equation `(du - X_{K_p})^{0,1} = 0` controls the integral of every closed
two-form `φ` along `u`, uniformly in the parameter: for every `E` there is a constant `C` with
`‖∫_{S_R} u^* φ‖ ≤ C` for all `p ∈ A`, all `C³` solutions of energy at most `E` and all truncations
`S_R` of `S` (`IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`, in the
namespace `TauCeti.SmoothTwoForm`).

The solutions are not assumed to converge along the ends, and the pullback `u^* φ` is not assumed
to be integrable over `S`. A fixed truncation is compact, and over a compact set of parameters and
points of the domain the integral is bounded in terms of the energy
(`IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`). The annuli of the ends
beyond it are arbitrarily long; in the positive end charts they are Floer cylinders of the end data,
of energy at most `E`, over which the integral is bounded independently of the length
(`IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`). The bound over the annuli only
uses the equation that the map solves on the end
(`IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer`), so it also applies to maps
that solve the Floer equation of the end data on the ends and no such equation on the rest of `S`.

A single choice of Floer data is the case of a one-point set `A`. Compact families of data with
fixed ends are the paths, and the families with more parameters, that compare two choices of the
perturbation and of the almost complex structures on the core.

In the pair-of-pants product solutions are counted by the classes they span with caps of the
asymptotic orbits. Applied to the closed forms whose periods determine these classes, the bound
shows that solutions of bounded energy represent only finitely many of them.

## Main results

* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer`:
  the integral of a closed two-form over the truncations of a Floer pair of pants is bounded in
  terms of the energy, uniformly over a compact family of Floer data with fixed ends.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer`: the
  same over the annuli of one end, for maps that are Floer cylinders of the end data there.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt`:
  the same over the annuli between two heights of one end, for maps that are Floer cylinders of the
  end data between these heights only.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Sections 8.1 (the energy of solutions of the inhomogeneous equation) and 12.4 (the pair-of-pants
  product).
* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in The Floer Memorial Volume,
  Progr. Math. 133 (1995), 483–524.
-/

public section

open Filter Function MeasureTheory Set Topology TauCeti.ThricePuncturedSphere
open scoped ENNReal Manifold

namespace TauCeti.SmoothTwoForm

open Floer TauCeti.ThricePuncturedSphere.Puncture

variable {E HM M G P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ω : SmoothTwoForm I M} {φ : RoughForm I M G 2}
  [TopologicalSpace P] {K : P → ℂ → M → ℂ →L[ℝ] ℝ} {H : Puncture → ℝ → M → ℝ}
  {T₀ : ℝ} {J : P → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jq : Puncture → ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over the annuli of a part of an end.** Let `H_q` be a `C³` Hamiltonian of period one
with isolated one-periodic orbits, and `J_q(t)` a `C²` family of structures of period one tamed by
`ω`. Then the integrals of a closed two-form `φ` over the annuli between two heights `a ≥ 0` and
`a'` of the end `q` of `C³` maps `u` of the pair of pants whose reading in the positive end chart
solves the Floer equation of `H_q(t) dt` and `J_q(t)`, with energy at most `E₀`, between these
heights, are bounded independently of the length of the annuli. The constant depends only on `φ`,
`E₀` and the end data, and not on `a` and `a'` or on the equation that `u` solves elsewhere. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      ∀ ⦃a a' : ℝ⦄, 0 ≤ a →
      (∀ z : ℝ × ℝ, a < z.1 → z.1 < a' → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) →
      ∫⁻ z in Ioo a a' ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
          ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, a < b → b ≤ R → R < a' →
        ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | b < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (contMDiff_uncurry_positiveEndHamiltonian hHs) (periodic_positiveEndHamiltonian hH) hJ hJp hJt
    (fun x hx ↦ (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
      (fun y hy _ ↦ (hiso y hy).mono fun _ h y' hy' _ ↦ h y' hy') x hx fun _ ↦ mem_univ _).mono
        fun _ h x' hx' ↦ h x' hx' fun _ ↦ mem_univ _) E₀
  refine ⟨C, fun u hu a a' ha hfl hE b R hab hbR hR ↦ ?_⟩
  rw [← rectangleIntegral_comp_positiveEndChart (hφ.of_le (by norm_num)) (hu.of_le (by norm_num)) q
    (ha.trans hab.le) hbR]
  -- The part of the end is a Floer cylinder of the end data on the band `(a, a') × ℝ`.
  exact hC (hu.comp (contDiff_positiveEndChart q _).contMDiff.contMDiffOn
      fun z hz ↦ positiveEndChart_mem_thricePuncturedSphereReal (ha.trans_lt hz.1.1))
    (fun s _ t ↦ by simp only [comp_apply, positiveEndChart_add_one])
    (fun z hz ↦ hfl z hz.1.1 hz.1.2) hE b ⟨hab, hbR.trans_lt hR⟩ R ⟨hab.trans_le hbR, hR⟩ hbR

/-- **The bound over the annuli of an end.** The bound of
`IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt` for maps `u` whose
reading in the positive end chart solves the Floer equation of `H_q(t) dt` and `J_q(t)` on the whole
end beyond a height `a ≥ 0`, with energy at most `E₀` there. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_annulus_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hH : Periodic (H q) 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJp : Periodic Jq 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x))
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      ∀ ⦃a : ℝ⦄, 0 ≤ a →
      (∀ z : ℝ × ℝ, a < z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u ∘ positiveEndChart q) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ positiveEndHamiltonian H q w.2)
          (u ∘ positiveEndChart q) z).toLinearMap) →
      ∫⁻ z in Ioi a ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ positiveEndHamiltonian H q w.2) (u ∘ positiveEndChart q) z) ≤
          ENNReal.ofReal E₀ →
      ∀ ⦃b R : ℝ⦄, a < b → b ≤ R → ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R ∩
          {z | b < (positiveEndCoord q z).1},
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C :=
  (hω.exists_forall_norm_setIntegral_annulus_le_of_floer_of_lt hφ hdφ q hH hHs hJ hJp hJt hiso
    E₀).imp fun _ hC _ hu _ ha hfl hE _ R hab hbR ↦ hC hu ha (fun z hz _ ↦ hfl z hz)
      ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans hE) hab hbR
      (lt_add_one R)

/-- **Closed two-forms over families of Floer pairs of pants of bounded energy.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`. Let `K_p` be perturbation data on the pair of
pants `S`, for parameters `p` in a compact subset `A` of a topological space, whose Hamiltonian
vector fields are continuous in the parameter, the point of `S` and the point of `M`, and let
`J_p(z, x)`, for `p ∈ A`, be almost complex structures tamed by `ω` and continuous in `(p, z, x)`,
all in the charts of `M`. Suppose that beyond the height `T₀` of every end `q` the perturbation is
`H_q(t) dt` in the end chart and the structure is `J_q(t)` in the positive end chart, whatever the
parameter, for `C³` Hamiltonians `H_q` of period one whose one-periodic orbits are isolated and
structures `J_q(t, x)` which are `C²` in `(t, x)` in the charts of `M`. Then for every closed `C¹`
two-form `φ` on `M` and every `E₀` there is a constant `C` such that `‖∫_{S_R} u^* φ‖ ≤ C` for every
`p ∈ A`, every `C³` solution `u` of the Floer equation `(du - X_{K_p})^{0,1} = 0` for `J_p` on `S`
of energy at most `E₀` and every truncation `S_R`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_truncation_le_of_floer
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {A : Set P}
    (hA : IsCompact A)
    (hXs : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hXt : ∀ α, ContinuousOn (ω.hamiltonianVectorFieldInChartAt α
      (uncurry fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJc : ∀ α, ContinuousOn (almostComplexInChartAt I α (uncurry J))
      ((A ×ˢ thricePuncturedSphereReal) ×ˢ (extChartAt I α).target))
    (hJq : ∀ q α, ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jq q z.2)
      (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ p ∈ A, ∀ z ∈ thricePuncturedSphereReal, ∀ x, (hω.symplecticFormAt x).Tames (J p z x))
    (hKH : ∀ p ∈ A, ∀ q w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K p w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hH : ∀ q, Periodic (H q) 1) (hHs : ∀ q, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry (H q)))
    (hJe : ∀ p ∈ A, ∀ q s t x, T₀ ≤ s → J p (positiveEndChart q (s, t)) x = Jq q t x)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (E₀ : ℝ) :
    ∃ C, ∀ p ∈ A, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u thricePuncturedSphereReal →
      (∀ z ∈ thricePuncturedSphereReal,
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J p z (u z))
          (ω.perturbedMFDeriv (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z).toLinearMap) →
      ∫⁻ z in thricePuncturedSphereReal, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R,
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, fun p hp ↦ hp.elim⟩
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  set a := max T₀ 2
  have ha : 0 ≤ a := le_max_of_le_right zero_le_two
  -- `A × S_{a + 1}` is compact, so the integrals over the parts of `S_{a + 1}` are bounded.
  have hsub : A ×ˢ (Complex.equivRealProdCLM.symm ⁻¹' truncation (a + 1)) ⊆
      A ×ˢ thricePuncturedSphereReal :=
    prod_mono subset_rfl (preimage_truncation_subset_thricePuncturedSphereReal _)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ₀
    (hA.prod (isCompact_preimage_truncation (a + 1)))
    (fun α ↦ (hXs α).mono (prod_mono hsub subset_rfl))
    (fun α ↦ (hXt α).mono (prod_mono hsub subset_rfl))
    (fun α ↦ (hJc α).mono (prod_mono hsub subset_rfl))
    (fun r hr ↦ hJt _ hr.1 _ (hsub hr).2) E₀
  -- The end structures are those of `J_{p₀}` along the circles at the height `a`.
  have hmem (q : Puncture) (t : ℝ) : positiveEndChart q (a, t) ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (lt_max_of_lt_right two_pos)
  have hJa (q : Puncture) (t : ℝ) (x : M) : J p₀ (positiveEndChart q (a, t)) x = Jq q t x :=
    hJe p₀ hp₀ q a t x (le_max_left _ _)
  choose C' hC' using fun q ↦ hω.exists_forall_norm_setIntegral_annulus_le_of_floer hφ hdφ q (hH q)
    (hHs q) (hJq q)
    (fun t ↦ funext fun x ↦ by rw [← hJa, ← hJa, positiveEndChart_add_one])
    (fun t x ↦ hJa q t x ▸ hJt p₀ hp₀ _ (hmem q t) x) (hiso q) E₀
  refine ⟨max C (C + ∑ q, C' q), fun p hp u hu hfl hE ↦ ?_⟩
  have hu₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u thricePuncturedSphereReal := hu.of_le (by norm_num)
  have hud := hu₁.mdifferentiableOn one_ne_zero
  refine norm_setIntegral_preimage_truncation_le (T := a + 1) (by linarith)
    (integrableOn_preimage_truncation_apply_mfderiv hφ₀ hu₁) (fun R hR ↦ ?_)
    fun q R hR ↦ hC' q hu ha
      (fun z hz ↦ isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart_of_max_le (hKH p hp q)
        (hH q) (hHs₁ q) (hJe p hp q) hu₁ hfl z hz.le)
      ((setLIntegral_floerEnergyDensity_comp_positiveEndChart_le q (hKH p hp q) (hH q)
        (fun t ↦ ((hHs₁ q).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero)
        hud ha (le_max_left _ _)).trans hE) (lt_add_one a) hR
  have hRS := preimage_truncation_subset_thricePuncturedSphereReal R
  exact hC (p := p) (isCompact_preimage_truncation R).measurableSet
    (fun z hz ↦ ⟨hp, truncation_mono hR hz⟩)
    (fun z hz ↦ hud.mdifferentiableAt (isOpen_thricePuncturedSphereReal.mem_nhds (hRS hz)))
    (fun z hz ↦ hfl z (hRS hz)) ((lintegral_mono_set hRS).trans hE)

end TauCeti.SmoothTwoForm
