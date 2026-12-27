/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.Capped
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LongNeck.Neck
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Compactness.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.LowEnergyNeck.FormIntegral
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Capped
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.OffFinset
import TauCeti.Geometry.Symplectic.Floer.Rotation
import TauCeti.Topology.Instances.Real.Periodic

/-!
# Integrals of closed two-forms along the comparison family

The comparison between the pair-of-pants product and the quantum product deforms the Floer data on
the three-pole sphere along the family `K_R = TauCeti.Floer.cappedComparisonPerturbation H R`,
`R ≥ 0`, with the almost complex structures
`J_R = TauCeti.SmoothTwoForm.Compatible.cappedComparisonAlmostComplex h₀ J hJ R`. For `R ≥ 2` there
are necks of length `R - 1` along the three ends. This file bounds the integrals `∫ u^* φ` of a
closed two-form `φ` on a closed manifold `M` along the solutions `u` of the family, in terms of the
symplectic area of `u` and uniformly in `R ≥ 0`
(`TauCeti.SmoothTwoForm.Compatible.exists_forall_integrable_and_norm_integral_le_cappedComparison`).

The area of `u` bounds its energy, uniformly in `R`
(`setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le` in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`).
The domain is cut into parts on which the energy bounds the integral of `φ` for different reasons.

* **The unperturbed part.** Outside the truncation `S_(L + 3)`, where `L` is the neck length, the
  perturbation vanishes and the structure is `J₀`. There `‖φ(∂ₛu, ∂ₜu)‖` is at most a multiple of
  the energy density
  (`exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity` in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`).
  So the density of `φ` is integrable near the pole `∞`, and no chart at `∞` is needed.
* **The core.** For `R ≤ 3` the truncation `S_(L + 3)` lies in `S_5`, and the pairs `(R, z)` with
  `R ∈ [0, 3]` and `z ∈ S_5` form a compact set, over which the energy bounds the integral of every
  continuous two-form
  (`exists_forall_norm_setIntegral_le_cappedComparison_of_isCompact` in the namespace
  `TauCeti.SmoothTwoForm.Compatible`).
  For `R ≥ 3` the same bound applies to the truncation `S_3`, on which the member `R` of the family
  agrees with the member `3`.
* **The necks.** For `R ≥ 3` the end `q` is a Floer cylinder of the end Hamiltonian between the
  heights `2` and `R + 1`. The integral of a closed two-form over it is bounded independently of its
  length, when the one-periodic orbits are isolated
  (`TauCeti.SmoothTwoForm.IsNondegenerate.exists_forall_norm_rectangleIntegral_le_of_floer`).
* **The caps.** Between the heights `R + 1/2` and `R + 2` the end `q`, translated by `R + 3`, is a
  fixed compact part of the negative Piunikhin–Salamon–Schwarz plane
  (`exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact` in the namespace
  `TauCeti.SmoothTwoForm.Compatible`).

## Main results

* `TauCeti.SmoothTwoForm.Compatible.exists_forall_integrable_and_norm_integral_le_cappedComparison`:
  the integrals of a closed two-form over the solutions of the comparison family of bounded area are
  bounded, uniformly in the neck length.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200,
  Section 5, on the comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  Section 8.1, on the energy of solutions of the inhomogeneous equation.
-/

public section

open Bundle Complex Filter Function MeasureTheory Set Topology
open TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm

open Floer

variable {E G M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {ω : SmoothTwoForm I M} {φ : RoughForm I M W 2}
  {H : Puncture → ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {J : Puncture → ℝ → SmoothAlmostComplexStructure I M}

/-! ### Integrals over compact parts of the domain -/

/-- **Two-forms along the comparison family over a compact set of pairs.** Let `D` be a compact set
of pairs `(R, z)` of a parameter and a point of the plane chart `ℝ × ℝ ≅ ℂ` of the three-pole
sphere. For every continuous two-form `φ` on the closed manifold `M` and every `E₀` there is a
constant `C` such that `‖∫_S u^* φ‖ ≤ C` for every `R`, every measurable `S` with `{R} × S ⊆ D`, and
every map `u` that solves on `S` the Floer equation of the member `R` of the comparison family, with
energy at most `E₀` over `S`. -/
theorem Compatible.exists_forall_norm_setIntegral_le_cappedComparison_of_isCompact
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hφ : IsSmoothForm I 0 φ) {D : Set (ℝ × (ℝ × ℝ))} (hD : IsCompact D) (E₀ : ℝ) :
    ∃ C, ∀ ⦃R : ℝ⦄ ⦃S : Set (ℝ × ℝ)⦄, MeasurableSet S → (∀ z ∈ S, (R, z) ∈ D) →
      ∀ ⦃u : ℝ × ℝ → M⦄, (∀ z ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) →
      (∀ z ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ R
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) →
      ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ≤
          ENNReal.ofReal E₀ →
      ‖∫ z in S, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have hX (w : ℂ) (α : M) :=
    (h₀.isNondegenerate.contDiffOn_hamiltonianVectorFieldInChartAt_cappedComparisonPerturbation
      hH hHs w α).continuousOn.mono (prod_mono_left (subset_univ D))
  exact h₀.isNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ hD
    (Ks := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun R z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
    (hX 1) (hX Complex.I)
    (J := fun R z ↦ (h₀.cappedComparisonAlmostComplex J hJ R
      (equivRealProdCLM.symm z)).almostComplexStructureAt)
    (fun α ↦ (contDiffOn_almostComplexInChartAt_cappedComparisonAlmostComplex h₀ J hJ hJp hJs
      α).continuousOn.mono (prod_mono_left (subset_univ D)))
    (fun _ _ x ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ _ _ x) E₀

/-- **Two-forms along the negative PSS plane over a compact set.** Let `D` be a compact set of end
coordinates of the end at `∞` of the negative PSS plane. For every continuous two-form `φ` on the
closed manifold `M` and every `E₀` there is a constant `C` such that `‖∫_S g^* φ‖ ≤ C` for every
measurable `S ⊆ D` and every map `g` that solves on `S` the Floer equation of the negative PSS plane
datum of `Hq` and the negative plane structure of `Jq` in the end coordinates, with energy at most
`E₀` over `S`. -/
theorem Compatible.exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact
    (h₀ : ω.Compatible J₀) {Jq : ℝ → SmoothAlmostComplexStructure I M}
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
          (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt (g z))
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
      (fun p : (ℝ × ℝ) × M ↦ inf.cylindricalEndLift (equivRealProdCLM.symm p.1)) :=
    ((((inf.contDiff_cylindricalEndLift 2).restrict_scalars ℝ).comp
      equivRealProdCLM.symm.contDiff).contMDiff).comp contMDiff_fst
  obtain ⟨C, hC⟩ := h₀.isNondegenerate.exists_forall_norm_setIntegral_le_of_floer_of_isCompact hφ
    (isCompact_univ.prod hD) (hX 1) (hX Complex.I)
    (J := fun (_ : Unit) z ↦ (h₀.negativePlaneAlmostComplex Jq hJq
      (inf.cylindricalEndLift (equivRealProdCLM.symm z))).almostComplexStructureAt)
    (fun α ↦ continuousOn_almostComplexInChartAt_uncurry_const
      (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (U := univ)
        (fun z _ x ↦ h₀.contMDiff_negativePlaneAlmostComplex Jq hJq hJqp hJqs hf contMDiff_snd
          (z, x)) α).continuousOn fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
    (fun _ _ x ↦ h₀.isNondegenerate.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex Jq hJq _) x) E₀
  exact ⟨C, fun S hS hSD g hg hfl hE ↦ hC (p := ()) hS (fun z hz ↦ ⟨mem_univ _, hSD hz⟩) hg hfl hE⟩

/-! ### Necks and caps -/

/-- The energy over a closed band `S × [0, 1]` is bounded by the integral over `T × [0, 1)`, for
`S ⊆ T` and a density which is integrable and nonnegative on `T × [0, 1)`. -/
private theorem setLIntegral_prod_Icc_ofReal_le {f : ℝ × ℝ → ℝ} {S T : Set ℝ} (hST : S ⊆ T)
    (hT : MeasurableSet T) (hf : IntegrableOn f (T ×ˢ Ico 0 1)) (hf₀ : ∀ z ∈ T ×ˢ Ico 0 1, 0 ≤ f z)
    {E₀ : ℝ} (hE : ∫ z in T ×ˢ Ico 0 1, f z ≤ E₀) :
    ∫⁻ z in S ×ˢ Icc 0 1, ENNReal.ofReal (f z) ≤ ENNReal.ofReal E₀ := by
  have hae : (S ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] S ×ˢ Ico 0 1 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEqSet.rfl Ico_ae_eq_Icc.symm
  rw [setLIntegral_congr hae]
  refine (lintegral_mono_set (prod_mono_left hST)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf
    (ae_restrict_of_forall_mem (hT.prod measurableSet_Ico) hf₀)]
  exact ENNReal.ofReal_le_ofReal hE

/-- The solutions over which the integrals are bounded: `u` is a `C³` solution of the Floer equation
of the member `R` of the comparison family, with integrable symplectic area density and area at most
`A`. -/
private structure IsSolutionOfAreaLE (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t))
    (H : Puncture → ℝ → M → ℝ) (A R : ℝ) (u : ℝ × ℝ → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u
  floer : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
    ((h₀.cappedComparisonAlmostComplex J hJ R
      (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
    (ω.perturbedMFDeriv
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
      u z).toLinearMap
  integrable : Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)
  area_le : ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A

section Pieces

variable {h₀ : ω.Compatible J₀} {hJ : ∀ q t, ω.Tames (J q t)} {A R : ℝ} {u : ℝ × ℝ → M}

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
private theorem IsSolutionOfAreaLE.contMDiff_one (hu : IsSolutionOfAreaLE h₀ hJ H A R u) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u :=
  hu.contMDiff.of_le (by norm_num)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The energy of a solution of the comparison family of area at most `A` over any set, as a lower
integral. -/
private theorem IsSolutionOfAreaLE.setLIntegral_le (hu : IsSolutionOfAreaLE h₀ hJ H A R u)
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q) (hR : 0 ≤ R) (S : Set (ℝ × ℝ)) :
    ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal (A + 2 * ∑ q, B q) := by
  have hω := h₀.isNondegenerate
  have hJt (z : ℝ × ℝ) := h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R
    (equivRealProdCLM.symm z) (u z)
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs R
      hu.contMDiff_one).2 hu.integrable).integrableOn
    (.of_forall fun z ↦ floerEnergyDensity_nonneg hω (hJt z) (hu.floer z))]
  exact ENNReal.ofReal_le_ofReal (hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le
    hH hHs hB hR hu.contMDiff_one hJt hu.floer hu.integrable hu.area_le S)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- Reading `C²` end structures `J_q(t)` with the time `±t` of the end keeps them `C²`. -/
private theorem contMDiff_toEndomorphism_endSign_mul {q : Puncture}
    (hJs : ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2))) :
    ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q (q.endSign * p.1)).toEndomorphism p.2)) :=
  hJs.comp
    (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

omit [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- On the truncation `S_3` all members `R ≥ 2` of the comparison family are the member `3`. -/
private theorem cappedComparison_eq_three_of_mem_truncation (h₀ : ω.Compatible J₀)
    (hJ : ∀ q t, ω.Tames (J q t)) (H : Puncture → ℝ → M → ℝ) (hR : 2 ≤ R) {w : ℂ}
    (hw : w ∈ truncation 3) :
    cappedComparisonPerturbation H 3 w = cappedComparisonPerturbation H R w ∧
      h₀.cappedComparisonAlmostComplex J hJ 3 w = h₀.cappedComparisonAlmostComplex J hJ R w := by
  constructor
  · rw [cappedComparisonPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation H (T := 3)
        (by norm_num) (by norm_num) hw,
      cappedComparisonPerturbation_eq_pairOfPantsPerturbation_of_mem_truncation H (T := 3)
        hR (by linarith) hw]
  · rw [h₀.cappedComparisonAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ (T := 3)
        (by norm_num) (by norm_num) hw,
      h₀.cappedComparisonAlmostComplex_eq_cappedAlmostComplex_of_mem_truncation J hJ (T := 3)
        hR (by linarith) hw]

end Pieces

section LongNeck

variable (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
  (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
    (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
      p.2 ((J q p.1).toEndomorphism p.2)))
  (hH : ∀ q, Periodic (H q) 1)
  (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
  {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)

include hJp hJs hH hHs hB

/-- **The bound over the necks of the comparison family.** For `R ≥ 3` the integrals of a closed
two-form over the part of the end `q` between the heights `3` and `R + 1/2` are bounded
independently of `R`. -/
private theorem exists_forall_norm_rectangleIntegral_neck_le (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) (q : Puncture)
    (hiso : ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (A : ℝ) :
    ∃ C, ∀ ⦃R : ℝ⦄ ⦃u : ℝ × ℝ → M⦄, 3 ≤ R → IsSolutionOfAreaLE h₀ hJ H A R u →
      ‖rectangleIntegral φ (u ∘ positiveEndChart q) (3, 0) (R + 1 / 2, 1)‖ ≤ C := by
  have hω := h₀.isNondegenerate
  have hJqs := contMDiff_toEndomorphism_endSign_mul (hJs q)
  have hJqp := periodic_comp_endSign_mul (q := q) (hJp q)
  obtain ⟨C, hC⟩ := hω.exists_forall_norm_rectangleIntegral_le_of_floer hφ hdφ
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) (periodic_positiveEndHamiltonian (hH q))
    (J := fun t ↦ (J q (q.endSign * t)).almostComplexStructureAt)
    (contDiffOn_almostComplexInChartAt_almostComplexStructureAt (n := 2) (U := univ)
      (J := fun z : ℝ × ℝ ↦ J q (q.endSign * z.2)) fun _ _ _ ↦ (hJqs.comp
        ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffAt)
    (fun t ↦ congrArg SmoothAlmostComplexStructure.almostComplexStructureAt (hJqp t))
    (fun t x ↦ hω.tames_iff.1 (hJ q _) x)
    (fun x hx ↦ (forall_mem_periodicSolutions_positiveEndHamiltonian_eventually_eq (B := univ)
      (fun y hy _ ↦ (hiso y hy).mono fun _ h y' hy' _ ↦ h y' hy') x hx fun _ ↦ mem_univ _).mono
        fun _ h x' hx' ↦ h x' hx' fun _ ↦ mem_univ _) (A + 2 * ∑ q, B q)
  refine ⟨C, fun R u hR hu ↦ ?_⟩
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 (u ∘ positiveEndChart q) :=
    hu.contMDiff.comp (contDiff_positiveEndChart q _).contMDiff
  -- Translated by `3`, the neck is a Floer cylinder of the end data on the band `(-1, R - 2) × ℝ`.
  have hv' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 fun z ↦ (u ∘ positiveEndChart q) (z + (3, 0)) :=
    hv.comp (contDiff_id.add contDiff_const).contMDiff
  obtain ⟨hfl, hint, hE⟩ :=
    hω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_cappedComparison_neck h₀ hJ q (hJp q)
      hH (fun q ↦ (hHs q).of_le (by norm_num)) hB (ρ := 3) (by linarith) hu.contMDiff_one hu.floer
      hu.integrable hu.area_le
  have h := rectangleIntegral_comp_add_right φ (hv.mdifferentiable three_ne_zero) (3, 0)
    (0, 0) (R - 5 / 2, 1)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at h
  rw [show R + 1 / 2 = R - 5 / 2 + 3 by ring, ← h]
  exact hC (a := 2 - 3) (b := R + 1 - 3) hv'.contMDiffOn
    (fun s _ t ↦ by simp only [comp_apply, Prod.mk_add_mk, add_zero, positiveEndChart_add_one])
    (fun z hz ↦ hfl z (Ioo_subset_Icc_self hz.1))
    (setLIntegral_prod_Icc_ofReal_le Ioo_subset_Icc_self measurableSet_Icc hint
      (fun z hz ↦ floerEnergyDensity_nonneg hω (hω.tames_iff.1 (hJ q _) _) (hfl z hz.1)) hE)
    0 ⟨by norm_num, by linarith⟩ (R - 5 / 2) ⟨by linarith, by linarith⟩ (by linarith)

/-- **The bound over the caps of the comparison family.** For `R ≥ 3` the integrals of a continuous
two-form over the part of the end `q` between the heights `R + 1/2` and `R + 2`, where the
perturbation is switched off, are bounded independently of `R`. -/
private theorem exists_forall_norm_rectangleIntegral_cap_le (hφ : IsSmoothForm I 0 φ) (q : Puncture)
    (A : ℝ) :
    ∃ C, ∀ ⦃R : ℝ⦄ ⦃u : ℝ × ℝ → M⦄, 3 ≤ R → IsSolutionOfAreaLE h₀ hJ H A R u →
      ‖rectangleIntegral φ (u ∘ positiveEndChart q) (R + 1 / 2, 0) (R + 2, 1)‖ ≤ C := by
  have hω := h₀.isNondegenerate
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  obtain ⟨C, hC⟩ := h₀.exists_forall_norm_setIntegral_le_negative_endComponent_of_isCompact
    (fun _ ↦ hJ q _) (periodic_comp_endSign_mul (hJp q))
    (contMDiff_toEndomorphism_endSign_mul (hJs q)) (periodic_positiveEndHamiltonian (hH q))
    (contMDiff_uncurry_positiveEndHamiltonian (hHs q)) hφ (D := Icc (-(5 / 2)) (-1) ×ˢ Icc 0 1)
    (isCompact_Icc.prod isCompact_Icc) (A + 2 * ∑ q, B q)
  refine ⟨C, fun R u hR hu ↦ ?_⟩
  have hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 (u ∘ positiveEndChart q) :=
    hu.contMDiff_one.comp (contDiff_positiveEndChart q _).contMDiff
  -- Translated by `R + 3`, the cap is a compact part of the negative PSS plane.
  have hv' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z ↦ (u ∘ positiveEndChart q) (z + (R + 3, 0)) :=
    hv.comp (contDiff_id.add contDiff_const).contMDiff
  obtain ⟨hfl, hint, hE⟩ :=
    hω.isComplexLinearMap_and_integrableOn_and_setIntegral_le_comp_positiveEndChart_cappedComparison
      h₀ hJ q (hJp q) hH (fun q ↦ (hHs q).of_le (by norm_num)) hB (by linarith) hu.contMDiff_one
      hu.floer hu.integrable hu.area_le
  have h := rectangleIntegral_comp_add_right φ (hv.mdifferentiable one_ne_zero) (R + 3, 0)
    (-(5 / 2), 0) (-1, 1)
  simp only [Prod.mk_add_mk, add_zero] at h
  rw [show R + 1 / 2 = -(5 / 2) + (R + 3) by ring, show R + 2 = -1 + (R + 3) by ring, ← h,
    ← hφ.setIntegral_eq_rectangleIntegral hv' (Prod.mk_le_mk.2 ⟨by norm_num, zero_le_one⟩),
    ← Icc_prod_Icc]
  have hsub : Icc (-(5 / 2)) (-1) ⊆ Ici (-1 - R) := fun s hs ↦ by
    rw [mem_Ici]; linarith [hs.1]
  exact hC (measurableSet_Icc.prod measurableSet_Icc) subset_rfl
    (fun z _ ↦ hv'.mdifferentiable one_ne_zero z) (fun z hz ↦ hfl z (hsub hz.1))
    (setLIntegral_prod_Icc_ofReal_le hsub measurableSet_Ici hint
      (fun z hz ↦ floerEnergyDensity_nonneg hω
        (hω.tames_iff.1 (h₀.tames_negativePlaneAlmostComplex _ _ _) _) (hfl z hz.1)) hE)

/-- **The bound over the support of the perturbation.** The perturbation `K_R` of the comparison
family vanishes outside the truncation `S_(L + 3)`, where `L` is the length of the necks. The
integrals of a closed two-form over this truncation are bounded independently of `R ≥ 0`. -/
private theorem exists_forall_norm_setIntegral_truncation_le (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (A : ℝ) :
    ∃ C, ∀ ⦃R : ℝ⦄ ⦃u : ℝ × ℝ → M⦄, 0 ≤ R → IsSolutionOfAreaLE h₀ hJ H A R u →
      ‖∫ z in equivRealProdCLM.symm ⁻¹' truncation (comparisonNeckLength R + 3),
        φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  obtain ⟨C, hC⟩ := h₀.exists_forall_norm_setIntegral_le_cappedComparison_of_isCompact hJ hJp hJs hH
    hHs hφ₀ (D := Icc 0 3 ×ˢ (equivRealProdCLM.symm ⁻¹' truncation 5))
    (isCompact_Icc.prod (isCompact_preimage_truncation 5)) (A + 2 * ∑ q, B q)
  choose C₁ hC₁ using fun q ↦ exists_forall_norm_rectangleIntegral_neck_le h₀ hJ hJp hJs hH hHs hB
    hφ hdφ q (hiso q) A
  choose C₂ hC₂ using fun q ↦ exists_forall_norm_rectangleIntegral_cap_le h₀ hJ hJp hJs hH hHs hB
    hφ₀ q A
  refine ⟨max C (C + ∑ q, (C₁ q + C₂ q)), fun R u hR hu ↦ ?_⟩
  have hud := hu.contMDiff_one.mdifferentiable one_ne_zero
  have hE := hu.setLIntegral_le hH (fun q ↦ (hHs q).of_le (by norm_num)) hB hR
  rcases le_total R 3 with hR₃ | hR₃
  · -- For `R ≤ 3` the necks have length at most `2`.
    have hL : comparisonNeckLength R + 3 ≤ 5 := by
      linarith [(comparisonNeckLength_le_max R).trans (max_le (by linarith : R - 1 ≤ 2) (by simp))]
    exact (hC (isCompact_preimage_truncation _).measurableSet
      (fun z hz ↦ ⟨⟨hR, hR₃⟩, truncation_mono hL hz⟩) (fun z _ ↦ hud z) (fun z _ ↦ hu.floer z)
      (hE _)).trans (le_max_left _ _)
  -- For `R ≥ 3` cut the truncation into the core `S_3` and three annuli, each a neck and a cap.
  rw [comparisonNeckLength_of_ge (by linarith), show R - 1 + 3 = R + 2 by ring,
    setIntegral_preimage_truncation_eq_add_sum (by norm_num : (0 : ℝ) ≤ 3) (by linarith)
      (integrableOn_preimage_truncation_apply_mfderiv hφ₀ hu.contMDiff_one.contMDiffOn _)]
  refine ((norm_add_le _ _).trans (add_le_add ?_ (norm_sum_le_of_le _ fun q _ ↦ ?_))).trans
    (le_max_right _ _)
  · -- On the core the members `R` and `3` of the family agree.
    have hm := (isCompact_preimage_truncation 3).measurableSet
    have h₃ {z} (hz : z ∈ equivRealProdCLM.symm ⁻¹' truncation 3) :=
      cappedComparison_eq_three_of_mem_truncation h₀ hJ H (by linarith : 2 ≤ R) hz
    refine hC (R := 3) hm (fun z hz ↦ ⟨⟨by norm_num, le_rfl⟩, truncation_mono (by norm_num) hz⟩)
      (fun z _ ↦ hud z) (fun z hz ↦ ?_) (le_of_eq_of_le (setLIntegral_congr_fun hm fun z hz ↦ ?_)
        (hE (equivRealProdCLM.symm ⁻¹' truncation 3)))
    · rw [(h₃ hz).2, ω.perturbedMFDeriv_congr_perturbation u
        (Ks' := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
        (Kt' := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
        (by rw [(h₃ hz).1]) (by rw [(h₃ hz).1])]
      exact hu.floer z
    · exact congrArg ENNReal.ofReal (ω.floerEnergyDensity_congr_perturbation u
        (by rw [(h₃ hz).1]) (by rw [(h₃ hz).1]))
  · rw [← rectangleIntegral_comp_positiveEndChart hφ₀ hu.contMDiff_one.contMDiffOn q (by norm_num)
      (by linarith), ← rectangleIntegral_add_adjacent_fst hφ₀ (hu.contMDiff_one.comp
        (contDiff_positiveEndChart q _).contMDiff) (3, 0) (R + 2, 1) (R + 1 / 2)]
    exact (norm_add_le _ _).trans (add_le_add (hC₁ q hR₃ hu) (hC₂ q hR₃ hu))

end LongNeck

/-- **Closed two-forms along the comparison family, uniformly in the neck length.** Let `ω` be a
nondegenerate two-form on a closed manifold `M`, compatible with `J₀` and taming the period-one `C²`
end structures `J_q(t)`, and let `H_q` be period-one `C³` Hamiltonians whose one-periodic orbits are
isolated. For every closed `C¹` two-form `φ` on `M` and every `A` there is a constant `C` such that
for all `R ≥ 0` and every `C³` solution `u` of the Floer equation `(du - X_{K_R})^{0,1} = 0` of the
comparison family on the plane chart of the three-pole sphere, with integrable symplectic area
density and area `∫ u^* ω ≤ A`, the density `φ(∂ₛu, ∂ₜu)` is integrable and `‖∫ u^* φ‖ ≤ C`.

The constant does not depend on `R`, although the necks of the family have length `R - 1`. -/
theorem Compatible.exists_forall_integrable_and_norm_integral_le_cappedComparison
    (h₀ : ω.Compatible J₀) (hJ : ∀ q t, ω.Tames (J q t)) (hJp : ∀ q, Periodic (J q) 1)
    (hJs : ∀ q, ContMDiff (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) 2
      (fun p : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2 ((J q p.1).toEndomorphism p.2)))
    (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H q)))
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    (hiso : ∀ q, ∀ y ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
      ∀ᶠ p in 𝓝 (y 0), ∀ y' ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H q t)) 1,
        y' 0 = p → y' = y) (A : ℝ) :
    ∃ C, ∀ ⦃R : ℝ⦄, 0 ≤ R → ∀ ⦃u : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I 3 u →
      (∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((h₀.cappedComparisonAlmostComplex J hJ R
          (equivRealProdCLM.symm z)).almostComplexStructureAt (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap) →
      (Integrable fun z ↦ (SmoothBundleForm.eval₂ ω (u z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ)) →
      ∫ z, (SmoothBundleForm.eval₂ ω (u z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I u z stdComplexLineImag) : ℝ) ≤ A →
      (Integrable fun z ↦ φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]) ∧
      ‖∫ z, φ (u z)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)]‖ ≤ C := by
  have hω := h₀.isNondegenerate
  have : IsManifold I 1 M := IsManifold.of_le (n := (⊤ : ℕ∞)) (by simp)
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by norm_num)
  have hHs₁ (q : Puncture) := (hHs q).of_le (show (1 : WithTop ℕ∞) ≤ 3 by norm_num)
  -- The periodic Hamiltonians are bounded, as `M` is compact.
  choose B hB using fun q ↦ (hH q).exists_bound_of_continuous_uncurry one_ne_zero (hHs q).continuous
  obtain ⟨C, hC⟩ := exists_forall_norm_setIntegral_truncation_le h₀ hJ hJp hJs hH hHs hB hφ hdφ
    hiso A
  obtain ⟨a, ha₀, ha⟩ := hω.exists_forall_norm_apply_mfderiv_le_mul_floerEnergyDensity hφ₀ h₀.tames
  refine ⟨C + a * (A + 2 * ∑ q, B q), fun R hR u hu hfl hA harea ↦ ?_⟩
  have hu₁ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u := hu.of_le (by norm_num)
  set S := equivRealProdCLM.symm ⁻¹' truncation (comparisonNeckLength R + 3)
  have hS : IsCompact S := isCompact_preimage_truncation _
  have hc := hφ₀.continuous_apply_mfderiv hu₁ (1, 0) (0, 1)
  have hρ := (hω.integrable_floerEnergyDensity_cappedComparisonPerturbation_iff hH hHs₁ R hu₁).2 hA
  -- Outside `S` the perturbation vanishes and the structure is `J₀`.
  have hK (z) (hz : z ∈ Sᶜ) (x : M) :
      cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x = 0 := by
    rw [cappedComparisonPerturbation_def]
    exact cappedPerturbation_eq_zero_of_notMem_truncation hz x
  have htail (z) (hz : z ∈ Sᶜ) := ha
    (Ks := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ cappedComparisonPerturbation H R (equivRealProdCLM.symm z) x Complex.I)
    (funext fun x ↦ congrArg (· 1) (hK z hz x)) (funext fun x ↦ congrArg (· Complex.I) (hK z hz x))
    (hu₁.mdifferentiable one_ne_zero z)
    (by simpa only [h₀.cappedComparisonAlmostComplex_def J hJ R,
      h₀.cappedAlmostComplex_eq_base_of_notMem_truncation J hJ _ hz] using hfl z)
  have hint := hc.continuousOn.integrableOn_compact (μ := volume) hS
  have hint' : IntegrableOn _ Sᶜ := (hρ.integrableOn.const_mul a).mono' hc.aestronglyMeasurable
    (ae_restrict_of_forall_mem hS.measurableSet.compl htail)
  have hφi := integrableOn_univ.1 (union_compl_self S ▸ hint.union hint')
  refine ⟨hφi, ?_⟩
  rw [← integral_add_compl hS.measurableSet hφi]
  refine (norm_add_le _ _).trans (add_le_add (hC hR ⟨hu, hfl, hA, harea⟩) ?_)
  refine (norm_integral_le_of_norm_le (hρ.integrableOn.const_mul a)
    (ae_restrict_of_forall_mem hS.measurableSet.compl htail)).trans ?_
  rw [integral_const_mul]
  gcongr
  exact hω.setIntegral_floerEnergyDensity_cappedComparisonPerturbation_le hH hHs₁ hB hR hu₁
    (fun z ↦ h₀.tames_almostComplexStructureAt_cappedComparisonAlmostComplex J hJ R _ (u z)) hfl hA
    harea Sᶜ

end TauCeti.SmoothTwoForm
