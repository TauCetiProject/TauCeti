/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plane.Basic
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.AlmostComplex.Manifold.Capping
public import TauCeti.Geometry.Symplectic.Floer.Plane.CappedAction
public import TauCeti.Geometry.Symplectic.Floer.Plane.Orbit.Manifold
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral

/-!
# Closed two-forms over Floer PSS planes of bounded energy

Let `ω` be a nondegenerate two-form on a closed manifold `M`. The planes of the
Piunikhin–Salamon–Schwarz (PSS) maps are solutions `u : ℂ → M` of the Floer equation
`(du - X_K)^{0,1} = 0` for data which are cylindrical far out on the end at `∞`: beyond some height
the perturbation `K` is that of a Hamiltonian `H` of period one on a PSS plane `p`
(`TauCeti.Floer.PSSPlane.perturbation`), and the almost complex structures depend only on the
angular coordinate of the end. This file shows that, if the one-periodic orbits of `H` are isolated,
the energy of a solution controls the integral of every closed two-form `φ` along it: for every `E₀`
there is a constant `C` with `‖∫_{D_R} u^* φ‖ ≤ C` for all `C³` solutions of energy at most `E₀` and
all discs `D_R = {‖w‖ ≤ exp (2πR)}`
(`IsNondegenerate.exists_forall_norm_setIntegral_closedBall_le_of_floer`, in the namespace
`TauCeti.SmoothTwoForm`).

The solutions are not assumed to converge along the end, and `u^* φ` is not assumed to be integrable
over the plane. Over a fixed disc `D_T` the bound is
`IsNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact`. The annulus between `D_T`
and `D_R` is arbitrarily long; in the coordinates of the end it is the Floer cylinder of the end
loops of `u`, and the integral of `φ` over it is, up to the sign of the end, the integral over the
rectangle `[T, R] × [0, 1]` (`TauCeti.Floer.PSSPlane.rectangleIntegral_endLoopMap`). This is bounded
independently of the length
(`IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`).

Over a compact set of end coordinates of the negative plane, for the almost complex structures that
interpolate between a fixed structure and the end structures, the energy bounds the integral of
every continuous two-form
(`Compatible.exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact`). There neither
closed forms nor isolated orbits are needed.

In the bound over discs only the end of the perturbation is prescribed, so the result covers the
perturbations of the pole disc by which the moduli spaces of planes are made regular.

## Main results

* `TauCeti.Floer.PSSPlane.rectangleIntegral_endLoopMap`: the integral of a two-form over the
  cylinder of the end loops between two heights, as a difference of integrals over discs.
* `TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_setIntegral_closedBall_le_of_floer`:
  the integral of a closed two-form over the discs of a Floer PSS plane is bounded in terms of the
  energy.
* `exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact` in the namespace
  `TauCeti.SmoothTwoForm.Compatible`: over a compact set of end coordinates of the negative plane
  the integral of a continuous two-form is bounded in terms of the energy.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps and their energy.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1 (the energy of solutions of the inhomogeneous equation) and Chapter 12.
-/

public section

open Function MeasureTheory Real Set
open TauCeti.Complex (realChart contDiff_realChart)
open scoped Manifold Topology

namespace TauCeti

variable {E HM M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M]
  [ChartedSpace HM M] [NormedAddCommGroup G] [NormedSpace ℝ G] {φ : RoughForm I M G 2}

namespace Floer.PSSPlane

/-- **Two-forms over the end cylinder of a plane.** For a continuous two-form `φ` and a `C¹` map `u`
of the plane, the integral of `φ` over the end loops of `u` between the heights `S` and `R`, that is
over the rectangle `[S, R] × [0, 1]`, is `ε` times the difference of the integrals of `u^* φ` over
the discs `‖w‖ ≤ exp (2πR)` and `‖w‖ ≤ exp (2πS)`, where `ε` is the sign of the end of `p`. The sign
is that of `TauCeti.rectangleIntegral_comp_endDisc`. -/
theorem rectangleIntegral_endLoopMap [IsManifold I 1 M] (p : PSSPlane) (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (S R : ℝ) :
    rectangleIntegral φ (p.endLoopMap u) (S, 0) (R, 1) =
      p.endSign • ((∫ z in Complex.equivRealProdCLM.symm ⁻¹'
            Metric.closedBall 0 (Real.exp (2 * π * R)),
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * S)),
          φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) := by
  have hdisc (T : ℝ) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ p.endDisc T) :=
    hu.comp (p.contDiff_endDisc T).contMDiff
  -- The end loops and the end disc at the height `S`, read in the end disc at the height `R`.
  have hloop : p.endLoopMap u =
      (u ∘ p.endDisc R) ∘ Prod.map (fun s ↦ Real.exp (2 * π * (s - R))) id := funext fun z ↦ by
    rw [endLoopMap_apply, ← endDisc_mk_one, p.endDisc_eq_endDisc_exp_mul z.1 R, mul_one]
    rfl
  have hS : u ∘ p.endDisc S =
      (u ∘ p.endDisc R) ∘ Prod.map (fun r ↦ Real.exp (2 * π * (S - R)) * r) id := funext fun z ↦
    congrArg u (p.endDisc_eq_endDisc_exp_mul S R z.1 z.2)
  rw [smul_sub, ← rectangleIntegral_comp_endDisc hφ isOpen_univ hu.contMDiffOn R (subset_univ _),
    ← rectangleIntegral_comp_endDisc hφ isOpen_univ hu.contMDiffOn S (subset_univ _), hS, hloop,
    rectangleIntegral_comp_prodMap_of_contDiff hφ (hdisc R) (by fun_prop),
    rectangleIntegral_comp_prodMap_of_contDiff hφ (hdisc R) (by fun_prop), eq_sub_iff_add_eq']
  simpa using rectangleIntegral_add_adjacent_fst hφ (hdisc R) (0, 0) (1, 1)
    (Real.exp (2 * π * (S - R)))

end Floer.PSSPlane

namespace SmoothTwoForm

open Floer Floer.PSSPlane

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [T2Space M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ} {Ks Kt : ℝ × ℝ → M → ℝ} {T₀ : ℝ}
  {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
  {Jend : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

/-- **The bound over the annuli of the end.** Beyond the height `max T₀ 2 + 1`, the integrals of a
closed two-form over the cylinders of the end loops of the `C³` solutions of energy at most `E₀` are
bounded independently of their length. The datum is that of the positive plane beyond `T₀`; the
negative plane is reduced to it. -/
private theorem IsNondegenerate.exists_forall_norm_rectangleIntegral_endLoopMap_le
    (hω : ω.IsNondegenerate) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hKs : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (hKt : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, max T₀ 2 + 1 ≤ R →
        ‖rectangleIntegral φ (positive.endLoopMap u) (max T₀ 2 + 1, 0) (R, 1)‖ ≤ C := by
  set a := max T₀ 2
  have ha₀ : T₀ ≤ a := le_max_left _ _
  have ha₂ : 2 ≤ a := le_max_right _ _
  have hHs₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hHs.of_le (by norm_num)
  -- The end structures are those of `J` along the circle at the height `a`.
  have hJa (t : ℝ) : J (realChart positive.cylindricalEndLift (a, t)) = Jend t :=
    funext fun x ↦ hJe a t x ha₀
  have hJend (α : M) : ContDiffOn ℝ 2 (almostComplexInChartAt I α fun z : ℝ × ℝ ↦ Jend z.2)
      (univ ×ˢ (extChartAt I α).target) :=
    contDiffOn_almostComplexInChartAt_uncurry_const
      (contDiffOn_almostComplexInChartAt_end (hJ α) hJe) fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ hHs hH hJend
    (fun t ↦ by rw [← hJa, ← hJa]; exact periodic_comp_realChart_cylindricalEndLift _ J a t)
    (fun t x ↦ by rw [← hJa]; exact hJt _ x) hiso E₀
  refine ⟨C, fun u hu hfl hE R hR ↦ ?_⟩
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by norm_num)
  have hud := hu₁.mdifferentiable one_ne_zero
  have hloop : positive.endLoopMap u = u ∘ realChart positive.cylindricalEndLift :=
    funext fun ⟨s, t⟩ ↦ by simp [TauCeti.Complex.realChart_mk]
  rw [hloop]
  -- Beyond the height `a` the data are those of the positive plane.
  have hT₀ {z : ℝ × ℝ} (hz : Real.exp (2 * π * a) < ‖Complex.equivRealProdCLM.symm z‖) :
      Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ :=
    (Real.exp_le_exp.2 (by gcongr)).trans_lt hz
  -- The end is a Floer cylinder of the end data on the band `(a, R + 1) × ℝ`.
  refine hC (a := a) (b := R + 1)
    (hu.comp (contDiff_realChart positive.contDiff_cylindricalEndLift).contMDiff).contMDiffOn
    (fun s _ ↦ periodic_comp_realChart_cylindricalEndLift _ u s) (fun z hz ↦ ?_) ?_
    (a + 1) ⟨by linarith, by linarith⟩ R ⟨by linarith, by linarith⟩ hR
  · have hz₀ := hT₀ (exp_lt_norm_realChart_positive hz.1.1)
    refine ω.isComplexLinearMap_perturbedMFDeriv_comp_realChart_positive hH hHs₁
      (ha₂.trans hz.1.1.le) (hud _) ?_
    rw [← ω.perturbedMFDeriv_congr_perturbation u (hKs _ hz₀) (hKt _ hz₀),
      show Jend z.2 = J (realChart positive.cylindricalEndLift z) from
        funext fun x ↦ (hJe z.1 z.2 x (ha₀.trans hz.1.1.le)).symm]
    exact hfl _
  · refine ((lintegral_mono_set (prod_mono Ioo_subset_Ioi_self subset_rfl)).trans
      ((ω.setLIntegral_floerEnergyDensity_comp_realChart_positive_le hH hHs₁ ha₂
        hud.mdifferentiableOn).trans ?_)).trans hE
    refine (setLIntegral_congr_fun (measurableSet_lt measurable_const (by fun_prop))
      fun z hz ↦ congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation u
        (hKs z (hT₀ hz)).symm (hKt z (hT₀ hz)).symm)).trans_le (setLIntegral_le_lintegral _ _)

/-- **Closed two-forms over Floer PSS planes of bounded energy.** Let `ω` be a nondegenerate
two-form on a closed manifold `M`. Let `K_s` and `K_t` be the components of a `C¹` perturbation
datum on the plane, and `J(z, x)` almost complex structures tamed by `ω`, `C²` in the charts of `M`.
Suppose that beyond the height `T₀` of the end the datum is the perturbation of the PSS plane `p`
given by a `C³` Hamiltonian `H` of period one whose one-periodic orbits are isolated, and the
structure is `J_∞(t)`: for either sign of `p`, `J(ℓ(s, t), x) = J_∞(t, x)` for `s ≥ T₀`, where `ℓ`
is the end lift of the positive plane in real coordinates. Then for every closed `C¹` two-form `φ`
on `M` and every `E₀` there is a constant `C` such that `‖∫_{D_R} u^* φ‖ ≤ C` for every `C³`
solution `u` of the Floer equation `(du - X_K)^{0,1} = 0` on the plane of energy at most `E₀` and
every disc `D_R = {‖w‖ ≤ exp (2πR)}`. -/
theorem IsNondegenerate.exists_forall_norm_setIntegral_closedBall_le_of_floer
    (hω : ω.IsNondegenerate) (p : PSSPlane) (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hKs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Ks))
    (hKt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry Kt))
    (hKsH : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Ks z = fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (hKtH : ∀ z, Real.exp (2 * π * T₀) < ‖Complex.equivRealProdCLM.symm z‖ →
      Kt z = fun x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (hJ : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α J) (univ ×ˢ (extChartAt I α).target))
    (hJt : ∀ z x, (hω.symplecticFormAt x).Tames (J z x))
    (hH : Periodic H 1) (hHs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 3 (uncurry H))
    (hJe : ∀ s t x, T₀ ≤ s → J (realChart positive.cylindricalEndLift (s, t)) x = Jend t x)
    (hiso : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
      ∀ᶠ y in 𝓝 (x 0), ∀ x' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H t)) 1,
        x' 0 = y → x' = x) (E₀ : ℝ) :
    ∃ C, ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv Ks Kt u z).toLinearMap) →
      ∫⁻ z, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt u z) ≤ ENNReal.ofReal E₀ →
      ∀ R, ‖∫ z in Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 (Real.exp (2 * π * R)),
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  -- For the Hamiltonian `ε H(ε t)` the datum is that of the positive plane.
  rw [p.perturbation_eq_positive H] at hKsH hKtH
  set T := max T₀ 2 + 1
  have hD (R : ℝ) : IsCompact
      (Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall (0 : ℂ) (Real.exp (2 * π * R))) := by
    simpa [Metric.closedBall] using isCompact_setOf_norm_equivRealProdCLM_symm_le _
  have hX {K : ℝ × ℝ → M → ℝ} (hK : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) 1 (uncurry K)) (α : M) :=
    continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
      (T := (univ ×ˢ (Complex.equivRealProdCLM.symm ⁻¹'
        Metric.closedBall (0 : ℂ) (Real.exp (2 * π * T)))) ×ˢ (extChartAt I α).target)
      (hω.contDiffOn_hamiltonianVectorFieldInChartAt (n := 0) (U := univ)
        (fun z _ x ↦ (hK (z, x)).of_le (by norm_num)) α).continuousOn
      fun _ hq ↦ ⟨mem_univ _, hq.2⟩
  obtain ⟨C₁, hC₁⟩ := hω.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ₀
    (isCompact_univ.prod (hD T)) (hX hKs) (hX hKt) (J := fun (_ : Unit) ↦ J)
    (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const (hJ α).continuousOn
      fun _ hq ↦ ⟨mem_univ _, hq.2⟩) (fun q _ ↦ hJt q.2) E₀
  obtain ⟨C₂, hC₂⟩ := hω.exists_forall_norm_rectangleIntegral_endLoopMap_le hφ hdφ hKsH hKtH hJ hJt
    (p.periodic_endSign_mul hH) (contMDiff_uncurry_const_mul_comp_const_mul p.endSign hHs) hJe
    (p.forall_mem_periodicSolutions_endSign_mul_eventually_eq hiso) E₀
  refine ⟨max C₁ (C₁ + C₂), fun u hu hfl hE R ↦ ?_⟩
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by norm_num)
  have hin {S : ℝ} (hS : S ≤ T) := hC₁ (p := ()) (hD S).measurableSet
    (fun z hz ↦ ⟨mem_univ _,
      Metric.closedBall_subset_closedBall (Real.exp_le_exp.2 (by gcongr)) hz⟩)
    (fun z _ ↦ hu₁.mdifferentiable one_ne_zero z) (fun z _ ↦ hfl z)
    ((setLIntegral_le_lintegral _ _).trans hE)
  rcases le_total R T with hR | hR
  · exact (hin hR).trans (le_max_left _ _)
  have h := hC₂ hu hfl hE R hR
  rw [positive.rectangleIntegral_endLoopMap hφ₀ hu₁, endSign_positive, one_smul] at h
  exact ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hin le_rfl) h)).trans
    (le_max_right _ _)

/-! ### The negative plane over a compact set -/

open _root_.Bundle ThricePuncturedSphere

/-- **Two-forms along the negative PSS plane over a compact set.** Let `D` be a compact set of end
coordinates of the end at `∞` of the negative PSS plane. For every continuous two-form `φ` on the
closed manifold `M` and every `E₀` there is a constant `C` such that `‖∫_S g^* φ‖ ≤ C` for every
measurable `S ⊆ D` and every map `g` that solves on `S` the Floer equation of the negative PSS plane
datum of `Hq` and the negative plane structure of `Jq` in the end coordinates, with energy at most
`E₀` over `S`. -/
theorem Compatible.exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact
    {J₀ : SmoothAlmostComplexStructure I M} (h₀ : ω.Compatible J₀)
    {Jq : ℝ → SmoothAlmostComplexStructure I M}
    (hJq : ∀ t, ω.Tames (Jq t)) (hJqp : Periodic Jq 1)
    (hJqs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((Jq p.1).toEndomorphism p.2)))
    {Hq : ℝ → M → ℝ} (hHq : Periodic Hq 1)
    (hHqs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry Hq))
    (hφ : IsSmoothForm I 0 φ) {D : Set (ℝ × ℝ)} (hD : IsCompact D) (E₀ : ℝ) :
    ∃ C, ∀ ⦃S : Set (ℝ × ℝ)⦄, MeasurableSet S → S ⊆ D →
      ∀ ⦃g : ℝ × ℝ → M⦄, (∀ z ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I g z) →
      (∀ z ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.negativePlaneAlmostComplex Jq hJq
          (Puncture.inf.cylindricalEndLift
            (Complex.equivRealProdCLM.symm z))).almostComplexStructureAt (g z))
        (ω.perturbedMFDeriv (PSSPlane.negative.endComponent Hq 1)
          (PSSPlane.negative.endComponent Hq Complex.I) g z).toLinearMap) →
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity (PSSPlane.negative.endComponent Hq 1)
        (PSSPlane.negative.endComponent Hq Complex.I) g z) ≤ ENNReal.ofReal E₀ →
      ‖∫ z in S, φ (g z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (0, 1)]‖ ≤ C := by
  have hX (v : ℂ) (α : M) := continuousOn_hamiltonianVectorFieldInChartAt_uncurry_const (R := Unit)
    (T := (univ ×ˢ D) ×ˢ (extChartAt I α).target)
    (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt (n := 2) (U := univ)
      (fun _ _ _ ↦ (PSSPlane.negative.contMDiff_uncurry_endComponent (n := 3) hHq hHqs
        v).contMDiffAt) α).continuousOn fun _ hp ↦ ⟨mem_univ _, hp.2⟩
  -- The plane structure is smooth on the whole plane of end coordinates.
  have hf : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ, ℂ) 2
      (fun p : (ℝ × ℝ) × M ↦ Puncture.inf.cylindricalEndLift (Complex.equivRealProdCLM.symm p.1)) :=
    ((((Puncture.inf.contDiff_cylindricalEndLift 2).restrict_scalars ℝ).comp
      Complex.equivRealProdCLM.symm.contDiff).contMDiff).comp contMDiff_fst
  obtain ⟨C, hC⟩ := h₀.isNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (isCompact_univ.prod hD) (hX 1) (hX Complex.I)
    (J := fun (_ : Unit) z ↦ (h₀.negativePlaneAlmostComplex Jq hJq
      (Puncture.inf.cylindricalEndLift (Complex.equivRealProdCLM.symm z))).almostComplexStructureAt)
    (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const
      (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (U := univ)
        (fun z _ x ↦ h₀.contMDiff_negativePlaneAlmostComplex Jq hJq hJqp hJqs hf contMDiff_snd
          (z, x)) α).continuousOn fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun _ _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex Jq hJq _) x) E₀
  exact ⟨C, fun S hS hSD g hg hfl hE ↦ hC (p := ()) hS (fun z hz ↦ ⟨mem_univ _, hSD hz⟩) hg hfl hE⟩

end SmoothTwoForm

end TauCeti
