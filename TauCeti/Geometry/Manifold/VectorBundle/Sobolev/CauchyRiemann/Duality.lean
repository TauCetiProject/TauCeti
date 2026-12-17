/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Green
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Adjoint.Difference
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.PartitionOfUnity
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Gram
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.Haar
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SemiFredholm
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SMul
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.ExtendByZero
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Cokernel

/-!
# Duality for smooth real Cauchy–Riemann operators on closed surfaces

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, with a finite bundle atlas `A`
(so `M` is compact), smooth metrics on `TM` and `V`, and the Riemannian volume `dV`. Let `D` be a
smooth real Cauchy–Riemann operator on `V`, realized as
`D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` (`TauCeti.IsRealCauchyRiemannOperator.sobolevL`),
`1 ≤ p < ∞`, and `D*` its formal adjoint on smooth `(0,1)`-forms, for compatible metrics and a
smooth metric connection.

* *Annihilators of the range.* Every continuous functional `Λ` on the `Lᵖ` `(0,1)`-forms that
  vanishes on the range of `D` is the `L²` pairing `w ↦ ∫ ⟪η, w⟫ dV`
  (`TauCeti.zeroOneHilbertSchmidtL`) with a smooth `(0,1)`-form `η` satisfying `D* η = 0`
  (`TauCeti.IsRealCauchyRiemannOperator.exists_zeroOneHilbertSchmidtL_eq_of_annihilator`).
  Conversely, by Green's formula, such pairings vanish on the range of `D`
  (`TauCeti.IsRealCauchyRiemannOperator.annihilator_iff_exists_zeroOneHilbertSchmidtL_eq`).
* *The duality (C.1.3).* For `1 < p`, a `(0,1)`-form is in the range of `D` exactly when it is
  `L²`-orthogonal to every smooth `(0,1)`-form `η` with `D* η = 0`
  (`TauCeti.IsRealCauchyRiemannOperator.mem_range_sobolevL_iff`): the range is closed, so it is
  cut out by the functionals vanishing on it.
* *Adding forms to the range.* For `1 < p`, the range of `D` and a set `T` of `(0,1)`-forms span
  all `(0,1)`-forms as soon as no nonzero smooth `η` with `D* η = 0` is `L²`-orthogonal to `T`
  (`TauCeti.IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top`), the closing step of the
  surjectivity of universal operators in transversality arguments.
* *The cokernel.* The pairing identifies the smooth `(0,1)`-forms `η` with `D* η = 0`
  (`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`) with the annihilator of the range, the
  kernel of the transpose of `D`
  (`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivKerPrecomp`): it is onto by the first
  item, and one-to-one because `∫ ⟪η, η⟫ dV = 0` forces `η = 0`. For `1 < p`,
  `dim coker D = dim ker D*` and `index D = dim ker D - dim ker D*`. Since no nonzero `η` with
  `D* η = 0` is in the range of `D`, sending `η` to its class is a linear equivalence
  `ker D* ≃ coker D`
  (`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivQuotientRange`).

## The argument

The annihilator calculation covers `p = 1` because local regularity allows conjugate exponent
`q = ∞`. Only the passage to the closed range and the finite-dimensional cokernel needs `1 < p`.

Take a smooth partition of unity `χᵢ` subordinate to the charts. In each chart, choose an open
set `Q` containing the chart reading of the support of `χᵢ`, with closure in the chart image
(`TauCeti.FiniteBundleAtlas.exists_nested_chart_sets`). Over `Q`, `Λ` is integration
`w ↦ ∫ g (wᵢ(1)) dz` against a smooth covector field `g`
(`TauCeti.IsRealCauchyRiemannOperator.exists_contDiffOn_forall_eq_setIntegral_of_annihilator`). In
chart `i` the Riemannian volume is `ρ dz` for the smooth positive chart density `ρ`
(`TauCeti.chartHaarDensity`), and inverting the chart Gram form of the metrics
(`TauCeti.FiniteBundleAtlas.exists_contDiffOn_hilbertSchmidtInner_eq`) gives a smooth
`(0,1)`-form `ηᵢ` over `Q` with `ρ ⟪ηᵢ, w⟫ = g (wᵢ(1))`. Then `η = ∑ χᵢ ηᵢ` is smooth and
represents `Λ = ∑ Λ (χᵢ ·)`. Finally `∫ ⟪D* η, ξ⟫ dV = ∫ ⟪η, D ξ⟫ dV = Λ (D ξ) = 0` for every
smooth section `ξ`, so `D* η = 0`
(`TauCeti.IsRealCauchyRiemannOperator.eq_formalAdjoint_of_forall_integral_inner_eq`).

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointToZeroOne`: a smooth solution of `D* η = 0`
  as an `Lᵖ` `(0,1)`-form (`TauCeti.IsRealCauchyRiemannOperator.coe_kerFormalAdjointToZeroOne`).

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.exists_zeroOneHilbertSchmidtL_eq_of_annihilator`: an
  annihilator of the range is the `L²` pairing with a smooth solution of `D* η = 0`.
* `TauCeti.IsRealCauchyRiemannOperator.annihilator_iff_exists_zeroOneHilbertSchmidtL_eq`: the
  annihilators of the range are exactly these pairings.
* `TauCeti.IsRealCauchyRiemannOperator.mem_range_sobolevL_iff`: McDuff–Salamon's duality (C.1.3).
* `TauCeti.IsRealCauchyRiemannOperator.range_sobolevL_sup_span_eq_top`: the range and a set of
  forms span everything if no nonzero smooth solution of `D* η = 0` is orthogonal to the set.
* `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivKerPrecomp`: the kernel of `D*` is the
  kernel of the transpose of `D`.
* `TauCeti.IsRealCauchyRiemannOperator.finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint`,
  `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_finrank_sub`:
  `dim coker D = dim ker D*` and `index D = dim ker D - dim ker D*`.
* `TauCeti.IsRealCauchyRiemannOperator.finiteDimensional_kerFormalAdjoint`: `ker D*` is
  finite-dimensional.
* `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivQuotientRange`: `ker D* ≃ coker D`,
  sending `η` to its class.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, the duality (C.1.3), and Theorem C.2.3; Section 3.2, the proof of
  Proposition 3.2.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (antilinearOfOneL)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold RealInnerProductSpace

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannDuality : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [RiemannianBundle V] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  (A : FiniteBundleAtlas ℂ M F V) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Representing an annihilator in one chart -/

/-- Convert the pointwise Gram identity at `z` to the density-weighted pairing with a section
whose chart reading at `z` is antilinear. -/
private theorem chartHaarDensity_mul_hilbertSchmidtInner_chartSection {i : Fin A.n}
    {z : ℂ} (hz : z ∈ A.image i) {g : F →L[ℝ] ℝ} {R : ℂ → F}
    (hRg : ∀ a : ℂ →L[ℝ] F, (∀ w, a (Complex.I • w) = -(Complex.I • a w)) →
      ((A.tangentHom.triv i).symmL ℝ ((A.chart i).symm z)
        (antilinearOfOneL F (R z))).hilbertSchmidtInner
          ((A.tangentHom.triv i).symmL ℝ ((A.chart i).symm z) a) =
            ((chartHaarDensity volume (A.center i) z)⁻¹ • g) (a 1))
    (t : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
    (ht : ∀ w, A.tangentHom.coord i t z (Complex.I • w) =
      -(Complex.I • A.tangentHom.coord i t z w)) :
    chartHaarDensity volume (A.center i) z *
        (A.tangentHom.chartSection i (fun z ↦ antilinearOfOneL F (R z))
          ((A.chart i).symm z)).hilbertSchmidtInner (t ((A.chart i).symm z)) =
      g (A.tangentHom.coord i t z 1) := by
  have himage := A.image_subset_target_inter_preimage_baseSet_tangentHom i
  have hb := (himage hz).2
  have hco (u : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) :
      (A.tangentHom.triv i).symmL ℝ ((A.chart i).symm z) (A.tangentHom.coord i u z) =
        u ((A.chart i).symm z) := by
    have h := A.tangentHom.symmL_coord (i := i) (y := z) (by rw [chart_tangentHom]; exact hb) u
    rwa [chart_tangentHom] at h
  have hη : A.tangentHom.coord i (A.tangentHom.chartSection i
      (fun z ↦ antilinearOfOneL F (R z))) z = antilinearOfOneL F (R z) :=
    coord_chartSection _ (by rw [image_tangentHom]; exact hz)
  rw [← hco (A.tangentHom.chartSection i _), ← hco t, hη, hRg _ ht, smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (chartHaarDensity_pos volume (himage hz).1).ne']

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]

local instance instIsContinuousRiemannianBundleTangentDuality :
    IsContinuousRiemannianBundle ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, ℂ)) (n := ∞)

namespace IsRealCauchyRiemannOperator

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

section Representation

variable [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- If `Λ` is represented on the chart subset `Q` by a smooth field `g`,
a cutoff `χ` supported there gives a smooth `(0,1)`-form `ζ` representing `w ↦ Λ (χ w)` globally. -/
private theorem exists_zeroOneForm_chart {i : Fin A.n} {Q : Opens ℂ}
    (hQ : (Q : Set ℂ) ⊆ A.image i)
    {χ : M → ℝ} (hχs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ χ) (hχ : tsupport χ ⊆ (A.chart i).symm '' Q)
    {Λ : zeroOneSobolevSections A volume p 0 →L[ℝ] ℝ} {g : ℂ → F →L[ℝ] ℝ}
    (hg : ContDiffOn ℝ ∞ g Q)
    (hrep : ∀ w : zeroOneSobolevSections A volume p 0,
      (w : SobolevSection A.tangentHom volume p 0) ∈
          SobolevSection.aeZeroOff A.tangentHom volume p 0 ((A.chart i).symm '' Q) →
        Λ w = ∫ z in Q, g z (A.tangentHom.sectionChartData.chartValueL volume p 0 i
          ((w : SobolevSection A.tangentHom volume p 0) :
            A.tangentHom.sectionChartData.SobolevData volume p 0) z 1)) :
    ∃ ζ : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x,
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ (fun x ↦
        TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (ζ x)) ∧
      (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (ζ x)) ∧
      ∀ (w : zeroOneSobolevSections A volume p 0)
        (s : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x),
        (A.tangentHom.sectionChartData.chartValueL volume p 0 i
          ((w : SobolevSection A.tangentHom volume p 0) :
            A.tangentHom.sectionChartData.SobolevData volume p 0)
              =ᵐ[volume.restrict (A.image i)] A.tangentHom.coord i s) →
        Λ (zeroOnePartSobolevL A volume p 0
            (SobolevSection.contMDiffSMulL A.tangentHom volume p 0 hχs w)) =
          ∫ x, (ζ x).hilbertSchmidtInner (s x) ∂riemannianVolume 𝓘(ℝ, ℂ) M := by
  have himage := A.image_subset_target_inter_preimage_baseSet_tangentHom i
  -- The values at `1` of the representing form, in chart `i`: `g / ρ` through the Gram form.
  have hρ (z : ℂ) (hz : z ∈ Q) : chartHaarDensity volume (A.center i) z ≠ 0 :=
    (chartHaarDensity_pos volume (himage (hQ hz)).1).ne'
  obtain ⟨R, hR, hRg⟩ := A.exists_contDiffOn_hilbertSchmidtInner_eq i (hQ.trans himage)
    (g := fun z ↦ (chartHaarDensity volume (A.center i) z)⁻¹ • g z)
    ((((contDiffOn_chartHaarDensity volume (A.center i)).mono
      fun z hz ↦ (himage (hQ hz)).1).inv hρ).smul hg)
  set η := A.tangentHom.chartSection i (fun z ↦ antilinearOfOneL F (R z))
  refine ⟨fun x ↦ χ x • η x, ?_, fun x ↦ ?_, fun w s hs ↦ ?_⟩
  · refine contMDiff_smul_chartSection hχs Q.isOpen (hχ.trans ?_)
      ((antilinearOfOneL F).contDiff.comp_contDiffOn hR)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨A.symm_mem_dom (hQ hz), by
      simpa [(A.chart i).right_inv (himage (hQ hz)).1] using hz⟩
  · exact A.isZeroOneForm_smul_chartSection
      (fun _ _ ↦ ContinuousLinearMap.antilinearOfOneL_apply_I_smul _) (χ x) x
  · -- The projected cutoff section vanishes off the chart subset where `g` represents `Λ`.
    have hmem := SobolevSection.aeZeroOff_mono hχ
      (zeroOnePartSobolevL_mem_aeZeroOff (SobolevSection.contMDiffSMulL_mem_aeZeroOff hχs
        (w : SobolevSection A.tangentHom volume p 0)))
    have hQs : (Q : Set ℂ) ⊆ A.tangentHom.sectionChartData.image i := by
      rwa [sectionChartData_image_tangentHom]
    rw [hrep _ hmem, integral_riemannianVolume_eq_setIntegral_chartHaarDensity volume
      (α := A.center i) Q.isOpen (fun z hz ↦ (himage (hQ hz)).1) fun x hx ↦ by
      beta_reduce
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ h), zero_smul,
        ContinuousLinearMap.hilbertSchmidtInner_zero_left]]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQs
        (chartValueL_zeroOnePartSobolevL_contMDiffSMulL_ae hχs
          (w : SobolevSection A.tangentHom volume p 0) i),
      ae_restrict_of_ae_restrict_of_subset hQ hs,
      ae_restrict_of_ae_restrict_of_subset hQs (mem_zeroOneSobolevSections_iff.1 w.prop i),
      ae_restrict_mem Q.isOpen.measurableSet] with z h₁ h₂ hw hz
    rw [h₂] at hw
    rw [h₁, h₂, map_smul, ContinuousLinearMap.complexAntilinearPartL_eq_self_iff.2 hw,
      smul_apply, map_smul,
      ← chartHaarDensity_mul_hilbertSchmidtInner_chartSection A (hQ hz) (hRg z hz) s hw]
    simp only [smul_eq_mul, ContinuousLinearMap.hilbertSchmidtInner_smul_left]
    ring

variable [T2Space M]

/-- An annihilator of the range of `D` is the `L²` pairing with a smooth `(0,1)`-form. -/
private theorem exists_eq_zeroOneHilbertSchmidtL (hp_top : p ≠ ⊤)
    (Λ : zeroOneSobolevSections A volume p 0 →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.sobolevL A hDs volume p w) = 0) :
    ∃ (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
      (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
        TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)),
      (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) ∧
        zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
          hη.continuous = Λ := by
  obtain ⟨χ, Q, _, _, _, hχ, -, -, -, hQ₃, hQ₀₃⟩ := A.exists_nested_chart_sets
  have hQi (i : Fin A.n) : closure (Q i : Set ℂ) ⊆ A.image i :=
    (closure_mono (SetLike.coe_subset_coe.2 (hQ₀₃ i))).trans (hQ₃ i)
  choose g hg hrep using fun i ↦
    exists_contDiffOn_forall_eq_setIntegral_of_annihilator A hD hDs hp_top Λ hΛ (hQi i)
  choose ζ hζs hζ01 hζΛ using fun i ↦ exists_zeroOneForm_chart A
    (subset_closure.trans (hQi i)) (χ i).contMDiff (hχ i) (hg i) (hrep i)
  have hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
      TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x
        (∑ i, ζ i x) :=
    ContMDiff.sum_section fun i _ ↦ hζs i
  refine ⟨fun x ↦ ∑ i, ζ i x, hη, fun x ↦ isZeroOneForm_iff.2 fun v ↦ ?_, ?_⟩
  · simp only [FunLike.coe_sum, Finset.sum_apply, isZeroOneForm_iff.1 (hζ01 _ x),
      Finset.sum_neg_distrib, Finset.smul_sum]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  obtain ⟨s, hs⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom volume p 0)
  have hs' (i : Fin A.n) := (ae_image_tangentHom_iff A volume i).1 (hs i)
  -- `w` is the sum of the `(0,1)`-projections of the `χᵢ w`, and `Λ (χᵢ w) = ∫ ⟪ζᵢ, w⟫ dV`.
  have h1 (x : M) : ∑ i, χ i x = 1 := by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  have hint (i : Fin A.n) : Integrable (fun x ↦ (ζ i x).hilbertSchmidtInner (s x))
      (riemannianVolume 𝓘(ℝ, ℂ) M) :=
    integrable_hilbertSchmidtInner_of_ae_eq_coord isPositiveDensityMeasure_riemannianVolume
      (hζs i).continuous hs'
  rw [zeroOneHilbertSchmidtL_apply _ _ hs',
    ← sum_zeroOnePartSobolevL_contMDiffSMulL_eq_self (fun i ↦ (χ i).contMDiff) h1 w, map_sum,
    Finset.sum_congr rfl fun i _ ↦ hζΛ i w s (hs' i), ← integral_finsetSum _ fun i _ ↦ hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.hilbertSchmidtInner_comm _ (s x),
    ← ContinuousLinearMap.hilbertSchmidtInnerL_apply, map_sum]

end Representation

/-! ### Smooth solutions of the adjoint equation in the Sobolev space and its dual -/

variable (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V) [∀ x, ContinuousSMul ℂ (V x)]

variable (p) in
/-- **Smooth solutions of `D* η = 0` as `Lᵖ` `(0,1)`-forms.** The linear map sending a smooth
`(0,1)`-form `η` with `D* η = 0` (`TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjoint`) to the
element of `Lᵖ(M, Λ^{0,1} ⊗ V)` it defines. -/
def kerFormalAdjointToZeroOne :
    hD.kerFormalAdjoint cov →ₗ[ℝ] zeroOneSobolevSections A volume p 0 :=
  ((SobolevSection.ofContMDiffSection A.tangentHom volume p 0).comp
    ({ toFun η := ⟨η, ((hD.mem_kerFormalAdjoint cov).1 η.property).1.of_le (by simp)⟩
       map_add' _ _ := ContMDiffSection.ext fun _ ↦ by simp
       map_smul' _ _ := ContMDiffSection.ext fun _ ↦ by simp } :
      hD.kerFormalAdjoint cov →ₗ[ℝ]
        Cₛ^(0 : ℕ)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯)).codRestrict
    _ fun η ↦
    ofContMDiffSection_mem_zeroOneSobolevSections ((hD.mem_kerFormalAdjoint cov).1 η.property).2.1

/-- `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointToZeroOne` sends `η` to the Sobolev form of
the continuous section `η`. -/
@[simp]
theorem coe_kerFormalAdjointToZeroOne (η : hD.kerFormalAdjoint cov) :
    (hD.kerFormalAdjointToZeroOne A p cov η : SobolevSection A.tangentHom volume p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom volume p 0
        ⟨η, ((hD.mem_kerFormalAdjoint cov).1 η.property).1.of_le (by simp)⟩ := by
  simp only [kerFormalAdjointToZeroOne, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk]

section Pairing

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 0 F V]

/-- The `L²` pairing of a continuous one-form `η` with the `Lᵖ` form of `η'` in the kernel of
`D*` is `∫ ⟪η, η'⟫ dV`. -/
theorem zeroOneHilbertSchmidtL_kerFormalAdjointToZeroOne
    {η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hη : Continuous fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F)
      (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x))
    (η' : hD.kerFormalAdjoint cov) :
    zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η hη
        (hD.kerFormalAdjointToZeroOne A p cov η') =
      ∫ x, (η x).hilbertSchmidtInner ((η' : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) x)
        ∂riemannianVolume 𝓘(ℝ, ℂ) M := by
  have hσ := ofContMDiffSection_mem_zeroOneSobolevSections (A := A) (μ := volume) (p := p) (k := 0)
    (σ := ⟨η', ((hD.mem_kerFormalAdjoint cov).1 η'.property).1.of_le (by simp)⟩)
    ((hD.mem_kerFormalAdjoint cov).1 η'.property).2.1
  rw [show hD.kerFormalAdjointToZeroOne A p cov η' = ⟨_, hσ⟩ from
    Subtype.ext (coe_kerFormalAdjointToZeroOne A hD cov η'),
    zeroOneHilbertSchmidtL_ofContMDiffSection _ hη hσ, ContMDiffSection.coeFn_mk]

/-- Pairing a smooth adjoint solution with its own Sobolev class detects whether it is zero. -/
private theorem eq_zero_of_zeroOneHilbertSchmidtL_kerFormalAdjointToZeroOne
    (η : hD.kerFormalAdjoint cov)
    (h : zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
      ((hD.mem_kerFormalAdjoint cov).1 η.property).1.continuous
        (hD.kerFormalAdjointToZeroOne A p cov η) = 0) :
    η = 0 := by
  have := A.compactSpace
  have hη := ((hD.mem_kerFormalAdjoint cov).1 η.property).1.of_le (m := 0) (by simp)
  rw [zeroOneHilbertSchmidtL_kerFormalAdjointToZeroOne] at h
  set f : M → ℝ := fun x ↦ ((η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) x).hilbertSchmidtInner
    ((η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x) x)
  -- At order zero, `hilbertSchmidtInner_bundle` needs the base manifold at order `0 + 1`.
  have : IsManifold 𝓘(ℝ, ℂ) (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have hf : Continuous f := (hη.hilbertSchmidtInner_bundle hη).continuous
  have hf0 : 0 ≤ f := fun x ↦ ContinuousLinearMap.hilbertSchmidtInner_self_nonneg _
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [ZeroMemClass.coe_zero, Pi.zero_apply]
  by_contra hx
  have hfx : f x ≠ 0 := (ContinuousLinearMap.hilbertSchmidtInner_self_eq_zero_iff _).not.2 hx
  exact (hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace f) hf0 hfx).ne' h

variable (p) in
/-- The pairing of a smooth solution of `D* η = 0` with `Lᵖ` `(0,1)`-forms, as a linear map into the
continuous functionals. -/
private def kerFormalAdjointToDual :
    hD.kerFormalAdjoint cov →ₗ[ℝ] StrongDual ℝ (zeroOneSobolevSections A volume p 0) where
  toFun η := zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
    ((hD.mem_kerFormalAdjoint cov).1 η.property).1.continuous
  map_add' _ _ := by
    simp only [Submodule.coe_add]
    exact zeroOneHilbertSchmidtL_add _ _ _ _
  map_smul' c _ := by
    simp only [Submodule.coe_smul, RingHom.id_apply]
    exact zeroOneHilbertSchmidtL_smul _ c _ _

private theorem kerFormalAdjointToDual_apply (η : hD.kerFormalAdjoint cov) :
    kerFormalAdjointToDual A p hD cov η =
      zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
        ((hD.mem_kerFormalAdjoint cov).1 η.property).1.continuous := by
  rw [kerFormalAdjointToDual, LinearMap.coe_mk, AddHom.coe_mk]

end Pairing

variable [T2Space M] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V]
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-! ### Annihilators of the range for all finite exponents -/

section FiniteExponent

variable (hp_top : p ≠ ⊤) (hcov : cov.IsMetricCompatible)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)

include hp_top hcov hJ hV

section Annihilator

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

/-- **Annihilators of the range are pairings with solutions of the adjoint equation**
(McDuff–Salamon, (C.1.3) and the proof of Theorem C.2.3, on a closed surface). For compatible
metrics, a smooth metric connection, the Riemannian volume and `1 ≤ p < ∞`, every continuous
functional `Λ` on the `Lᵖ` `(0,1)`-forms vanishing on the range of
`D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` is the `L²` pairing `w ↦ ∫ ⟪η, w⟫ dV`
(`TauCeti.zeroOneHilbertSchmidtL`) with a smooth `(0,1)`-form `η` satisfying `D* η = 0`. -/
theorem exists_zeroOneHilbertSchmidtL_eq_of_annihilator
    (Λ : zeroOneSobolevSections A volume p 0 →L[ℝ] ℝ)
    (hΛ : ∀ w, Λ (hD.sobolevL A hDs volume p w) = 0) :
    ∃ (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
      (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
        TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)),
      (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) ∧ (∀ x, hD.formalAdjoint cov η x = 0) ∧
        zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
          hη.continuous = Λ := by
  have := A.compactSpace
  obtain ⟨η, hη, hη01, rfl⟩ := exists_eq_zeroOneHilbertSchmidtL A hD hDs hp_top Λ hΛ
  refine ⟨η, hη, hη01, fun x ↦ ?_, rfl⟩
  -- `∫ ⟪0, ξ⟫ dV = 0 = Λ (D ξ) = ∫ ⟪η, D ξ⟫ dV` for smooth `ξ`, so `0 = D* η`.
  have h0 := hD.eq_formalAdjoint_of_forall_integral_inner_eq cov hcov hDs hJ hV hη hη01
    (Bundle.contMDiff_zeroSection (IB := 𝓘(ℝ, ℂ)) (n := ∞) ℝ (E := V)) fun ξ hξ _ ↦ by
      let ξ₁ : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯ := ⟨ξ, hξ.of_le (by simp)⟩
      have h := hΛ (SobolevSection.ofContMDiffSection A volume p 1 ξ₁)
      rw [zeroOneHilbertSchmidtL_apply _ _
        (chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs volume p ξ₁)] at h
      simpa [ξ₁] using h.symm
  exact (congrFun h0 x).symm

/-- **The annihilator of the range of `D`.** For compatible metrics, a smooth metric connection,
the Riemannian volume and `1 ≤ p < ∞`, a continuous functional on the `Lᵖ` `(0,1)`-forms vanishes on
the range of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` exactly when it is the `L²` pairing
(`TauCeti.zeroOneHilbertSchmidtL`) with a smooth `(0,1)`-form `η` satisfying `D* η = 0`. -/
theorem annihilator_iff_exists_zeroOneHilbertSchmidtL_eq
    (Λ : zeroOneSobolevSections A volume p 0 →L[ℝ] ℝ) :
    (∀ w, Λ (hD.sobolevL A hDs volume p w) = 0) ↔
      ∃ (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
        (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
          TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)),
        (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) ∧
          (∀ x, hD.formalAdjoint cov η x = 0) ∧
            zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
              hη.continuous = Λ := by
  refine ⟨exists_zeroOneHilbertSchmidtL_eq_of_annihilator A hD hDs cov hp_top hcov hJ hV Λ,
    ?_⟩
  rintro ⟨η, hη, hη01, hDη, rfl⟩ w
  exact LinearMap.mem_ker.1 (range_sobolevL_le_ker_zeroOneHilbertSchmidtL hD hDs cov hp_top
    hcov hJ hV hη hη01 hDη (LinearMap.mem_range_self _ w))

/-! ### The kernel of the transpose -/

/-- The `L²` pairing with a smooth solution of `D* η = 0` vanishes on the range of `D`. -/
private theorem kerFormalAdjointToDual_mem_ker_precomp
    (η : hD.kerFormalAdjoint cov) :
    kerFormalAdjointToDual A p hD cov η ∈
      (ContinuousLinearMap.precomp ℝ (hD.sobolevL A hDs volume p) :
        StrongDual ℝ (zeroOneSobolevSections A volume p 0) →L[ℝ]
          StrongDual ℝ (SobolevSection A volume p 1)).ker := by
  obtain ⟨hη, hη01, hDη⟩ := (hD.mem_kerFormalAdjoint cov).1 η.property
  rw [ContinuousLinearMap.mem_ker_precomp_iff, kerFormalAdjointToDual_apply]
  exact (annihilator_iff_exists_zeroOneHilbertSchmidtL_eq A hD hDs cov hp_top hcov hJ hV _).2
    ⟨η, hη, hη01, hDη, rfl⟩

/-- The `L²` pairing is a bijection from smooth solutions of `D* η = 0` onto the annihilator of the
range of `D`: one-to-one by `∫ ⟪η, η⟫ dV`, onto by
`TauCeti.IsRealCauchyRiemannOperator.exists_zeroOneHilbertSchmidtL_eq_of_annihilator`. -/
private theorem bijective_codRestrict_kerFormalAdjointToDual :
    Function.Bijective ((kerFormalAdjointToDual A p hD cov).codRestrict _
      (kerFormalAdjointToDual_mem_ker_precomp A hD hDs cov hp_top hcov hJ hV)) :=
  ⟨(injective_iff_map_eq_zero _).2 fun η h ↦ by
    have h' := congrArg Subtype.val h
    rw [LinearMap.codRestrict_apply, kerFormalAdjointToDual_apply, ZeroMemClass.coe_zero] at h'
    refine eq_zero_of_zeroOneHilbertSchmidtL_kerFormalAdjointToZeroOne A hD cov (p := p) η ?_
    rw [h', _root_.zero_apply],
    fun Λ ↦ by
      have hΛ := ContinuousLinearMap.mem_ker_precomp_iff.1 Λ.property
      obtain ⟨η, hη, hη01, hDη, hηΛ⟩ := exists_zeroOneHilbertSchmidtL_eq_of_annihilator A hD hDs
        cov hp_top hcov hJ hV _ hΛ
      refine ⟨⟨η, (hD.mem_kerFormalAdjoint cov).2 ⟨hη, hη01, hDη⟩⟩, Subtype.ext ?_⟩
      rw [LinearMap.codRestrict_apply, kerFormalAdjointToDual_apply]
      exact hηΛ⟩

end Annihilator

/-- **The kernel of `D*` is the kernel of the transpose of `D`** (McDuff–Salamon, (C.1.3) and the
proof of Theorem C.2.3, on a closed surface). For compatible metrics, a smooth metric connection,
the Riemannian volume and `1 ≤ p < ∞`, the `L²` pairing `η ↦ (w ↦ ∫ ⟪η, w⟫ dV)` identifies the
smooth `(0,1)`-forms `η` with `D* η = 0` with the continuous functionals on the `Lᵖ` `(0,1)`-forms
vanishing on the range of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`. -/
def kerFormalAdjointEquivKerPrecomp :
    hD.kerFormalAdjoint cov ≃ₗ[ℝ]
      (ContinuousLinearMap.precomp ℝ (hD.sobolevL A hDs volume p) :
        StrongDual ℝ (zeroOneSobolevSections A volume p 0) →L[ℝ]
          StrongDual ℝ (SobolevSection A volume p 1)).ker := by
  -- Use the canonical Borel structure for the pairing. The atlas supplies Lindelöfness.
  borelize M
  have := A.compactSpace
  exact LinearEquiv.ofBijective
    ((kerFormalAdjointToDual A p hD cov).codRestrict _
      (kerFormalAdjointToDual_mem_ker_precomp A hD hDs cov hp_top hcov hJ hV))
    (bijective_codRestrict_kerFormalAdjointToDual A hD hDs cov hp_top hcov hJ hV)

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivKerPrecomp` sends `η` to the `L²`
pairing `w ↦ ∫ ⟪η, w⟫ dV`. -/
@[simp]
theorem coe_kerFormalAdjointEquivKerPrecomp_apply
    (η : hD.kerFormalAdjoint cov) :
    (kerFormalAdjointEquivKerPrecomp A hD hDs cov hp_top hcov hJ hV η :
        StrongDual ℝ (zeroOneSobolevSections A volume p 0)) =
      zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
        ((hD.mem_kerFormalAdjoint cov).1 η.property).1.continuous := by
  -- Identify the caller's Borel structure with the canonical one used in the equivalence.
  borelize M
  -- Project the restricted map back to the dual without unfolding the Sobolev spaces.
  exact (congrArg Subtype.val (LinearEquiv.ofBijective_apply
    (hf := bijective_codRestrict_kerFormalAdjointToDual A hD hDs cov hp_top hcov hJ hV) _
      η)).trans (kerFormalAdjointToDual_apply A hD cov η)

/-- No nonzero smooth solution of `D* η = 0` is in the range of `D`: its `L²` pairing with itself
would vanish by Green's formula. -/
private theorem injective_mkQ_comp_kerFormalAdjointToZeroOne :
    Function.Injective
      ((hD.sobolevL A hDs volume p).range.mkQ ∘ₗ hD.kerFormalAdjointToZeroOne A p cov) := by
  borelize M
  have := A.compactSpace
  refine (injective_iff_map_eq_zero _).2 fun η h ↦ ?_
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨hη, hη01, hDη⟩ := (hD.mem_kerFormalAdjoint cov).1 η.property
  refine eq_zero_of_zeroOneHilbertSchmidtL_kerFormalAdjointToZeroOne A hD cov (p := p) η ?_
  exact LinearMap.mem_ker.1
    (range_sobolevL_le_ker_zeroOneHilbertSchmidtL hD hDs cov hp_top hcov hJ hV hη hη01 hDη h)

end FiniteExponent

include hDs in
/-- **The kernel of `D*` is finite-dimensional.** On a closed surface, for compatible metrics and a
smooth metric connection, the smooth `(0,1)`-forms `η` with `D* η = 0` form a finite-dimensional
space. -/
theorem finiteDimensional_kerFormalAdjoint [CompactSpace M] (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
      ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
    (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫) :
    FiniteDimensional ℝ (hD.kerFormalAdjoint cov) := by
  obtain ⟨A⟩ := FiniteBundleAtlas.nonempty (E := ℂ) (M := M) (F := F) (V := V)
  have hp_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have := finiteDimensional_quotient_range_sobolevL A hD hDs ENNReal.one_lt_two hp_top
  exact FiniteDimensional.of_injective _
    (injective_mkQ_comp_kerFormalAdjointToZeroOne A hD hDs cov hp_top hcov hJ hV)

/-! ### Closed range, cokernel and index for interior exponents -/

section ClosedRange

variable (hp : 1 < p) (hp_top : p ≠ ⊤) (hcov : cov.IsMetricCompatible)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  (hV : ∀ x (u v : V x), ⟪Complex.I • u, Complex.I • v⟫ = ⟪u, v⟫)

include hp hp_top hcov hJ hV

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- **McDuff–Salamon's duality (C.1.3)** on a closed surface. For compatible metrics, a smooth
metric connection, the Riemannian volume and `1 < p < ∞`, an `Lᵖ` `(0,1)`-form `y` is in the range
of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` exactly when it is `L²`-orthogonal,
`∫ ⟪η, y⟫ dV = 0`, to every smooth `(0,1)`-form `η` with `D* η = 0`. -/
theorem mem_range_sobolevL_iff
    (y : zeroOneSobolevSections A volume p 0) :
    y ∈ (hD.sobolevL A hDs volume p).range ↔
      ∀ (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
        (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
          TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)),
        (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) →
          (∀ x, hD.formalAdjoint cov η x = 0) →
            zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
              hη.continuous y = 0 := by
  refine ⟨fun hy η hη hη01 hDη ↦
    LinearMap.mem_ker.1 (range_sobolevL_le_ker_zeroOneHilbertSchmidtL hD hDs cov hp_top
      hcov hJ hV hη hη01 hDη hy), fun h ↦ ?_⟩
  -- The range is closed, so it is cut out by the functionals vanishing on it.
  rw [← (isClosed_range_sobolevL A hD hDs hp hp_top).submodule_topologicalClosure_eq,
    Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro Λ hΛ
  obtain ⟨η, hη, hη01, hDη, rfl⟩ := exists_zeroOneHilbertSchmidtL_eq_of_annihilator A hD hDs cov
    hp_top hcov hJ hV Λ fun w ↦ hΛ _ (LinearMap.mem_range_self _ w)
  exact h η hη hη01 hDη

variable [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] in
/-- **Adding forms to the range of `D`.** For compatible metrics, a smooth metric connection, the
Riemannian volume and `1 < p < ∞`, the range of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` and a set
`T` of `Lᵖ` `(0,1)`-forms span all `Lᵖ` `(0,1)`-forms as soon as the only smooth `(0,1)`-form `η`
with `D* η = 0` that is `L²`-orthogonal to every element of `T` is `η = 0`. This is the closing step
of McDuff–Salamon's proof of Proposition 3.2.1: the sum contains the closed range of finite
codimension, so it is closed, and a continuous functional annihilating it is the pairing with such
an `η` (`TauCeti.IsRealCauchyRiemannOperator.exists_zeroOneHilbertSchmidtL_eq_of_annihilator`). -/
theorem range_sobolevL_sup_span_eq_top {T : Set (zeroOneSobolevSections A volume p 0)}
    (h : ∀ (η : Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
      (hη : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞ fun x ↦
        TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y) x (η x)),
      (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) →
        (∀ x, hD.formalAdjoint cov η x = 0) →
          (∀ w ∈ T, zeroOneHilbertSchmidtL A volume p 0 isPositiveDensityMeasure_riemannianVolume η
            hη.continuous w = 0) → η = 0) :
    (hD.sobolevL A hDs volume p).range ⊔ Submodule.span ℝ T = ⊤ := by
  -- The sum contains the closed range, of finite codimension, so it is closed, and it is
  -- everything once every continuous functional annihilating it vanishes.
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  have hc : IsClosed (((hD.sobolevL A hDs volume p).range ⊔ Submodule.span ℝ T :
      Submodule ℝ (zeroOneSobolevSections A volume p 0)) :
        Set (zeroOneSobolevSections A volume p 0)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient
      (isClosed_range_sobolevL A hD hDs hp hp_top) le_sup_left
  rw [← hc.submodule_topologicalClosure_eq, Submodule.eq_top_iff']
  refine fun y ↦ (Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero _ y).2 fun Λ hΛ ↦ ?_
  -- `Λ` is the pairing with a smooth solution `η` of `D* η = 0`, orthogonal to `T`, so `η = 0`.
  obtain ⟨η, hη, hη01, hDη, rfl⟩ := exists_zeroOneHilbertSchmidtL_eq_of_annihilator A hD hDs cov
    hp_top hcov hJ hV Λ fun w ↦ hΛ _ (Submodule.mem_sup_left (LinearMap.mem_range_self _ w))
  obtain rfl := h η hη hη01 hDη fun w hw ↦
    hΛ w (Submodule.mem_sup_right (Submodule.subset_span hw))
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (y : SobolevSection A.tangentHom volume p 0)
  rw [zeroOneHilbertSchmidtL_apply _ _ fun i ↦ (ae_image_tangentHom_iff A volume i).1 (hθ i)]
  simp

/-- **`dim coker D = dim ker D*`** (McDuff–Salamon, (C.1.3), on a closed surface). For compatible
metrics, a smooth metric connection, the Riemannian volume and `1 < p < ∞`, the cokernel of
`D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` has the dimension of the space of smooth `(0,1)`-forms `η`
with `D* η = 0`. -/
theorem finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint :
    finrank ℝ (zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range) =
      finrank ℝ (hD.kerFormalAdjoint cov) := by
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  rw [(kerFormalAdjointEquivKerPrecomp A hD hDs cov hp_top hcov hJ hV).finrank_eq,
    ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range
      (hD.sobolevL A hDs volume p) (isClosed_range_sobolevL A hD hDs hp hp_top)]

/-- **The cokernel of `D` is the kernel of `D*`** (McDuff–Salamon, (C.1.3), on a closed surface).
For compatible metrics, a smooth metric connection, the Riemannian volume and `1 < p < ∞`, every
class in the cokernel of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` contains exactly one smooth
`(0,1)`-form `η` with `D* η = 0`: the map sending `η` to its class is a linear equivalence. -/
def kerFormalAdjointEquivQuotientRange :
    hD.kerFormalAdjoint cov ≃ₗ[ℝ]
      zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range :=
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  have hinj := injective_mkQ_comp_kerFormalAdjointToZeroOne A hD hDs cov hp_top hcov hJ hV
  have hdim := finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint A hD hDs cov hp hp_top
    hcov hJ hV
  LinearEquiv.ofInjectiveOfFinrankEq _ hinj hdim.symm

/-- `TauCeti.IsRealCauchyRiemannOperator.kerFormalAdjointEquivQuotientRange` sends `η` to the
class of its `Lᵖ` form. -/
@[simp]
theorem kerFormalAdjointEquivQuotientRange_apply
    (η : hD.kerFormalAdjoint cov) :
    kerFormalAdjointEquivQuotientRange A hD hDs cov hp hp_top hcov hJ hV η =
      Submodule.Quotient.mk (hD.kerFormalAdjointToZeroOne A p cov η) := by
  have := finiteDimensional_quotient_range_sobolevL A hD hDs hp hp_top
  rw [kerFormalAdjointEquivQuotientRange, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_ofInjectiveOfFinrankEq, LinearMap.comp_apply, Submodule.mkQ_apply]

/-- **The index is `dim ker D - dim ker D*`** (McDuff–Salamon, Theorem C.1.10 (i), on a closed
surface). For compatible metrics, a smooth metric connection, the Riemannian volume and
`1 < p < ∞`, the index of `D : W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)` is the dimension of its kernel
minus the dimension of the space of smooth `(0,1)`-forms `η` with `D* η = 0`. -/
theorem index_sobolevL_eq_finrank_sub :
    (hD.sobolevL A hDs volume p).index =
      finrank ℝ (hD.sobolevL A hDs volume p).ker - finrank ℝ (hD.kerFormalAdjoint cov) := by
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    ← finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint A hD hDs cov hp hp_top hcov hJ hV]

/-- If the zeroth-order term of `D` vanishes, a submodule described by the connection's
formal adjoint equation computes the Sobolev cokernel dimension. -/
theorem finrank_quotient_range_sobolevL_eq_finrank_of_difference_eq_zero
    (hzero : ∀ x, hD.difference (IsCovariantDerivativeOn.isRealCauchyRiemannOperator_zeroOnePart
      (ofComplexManifold ℂ M) cov.isCovariantDerivativeOnUniv) x = 0)
    (S : Submodule ℝ (Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x))
    (hS : ∀ η, η ∈ S ↔
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ →L[ℝ] F)) ∞
        (fun x ↦ TotalSpace.mk' (ℂ →L[ℝ] F) (E := fun y ↦ TangentSpace 𝓘(ℝ, ℂ) y →L[ℝ] V y)
          x (η x)) ∧
      (∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) ∧
      ∀ x, cov.formalAdjoint (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℂ) M) η x = 0) :
    finrank ℝ (zeroOneSobolevSections A volume p 0 ⧸ (hD.sobolevL A hDs volume p).range) =
      finrank ℝ S := by
  have hker : hD.kerFormalAdjoint cov = S := by
    ext η
    rw [hS, hD.mem_kerFormalAdjoint cov]
    exact and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x ↦ by
      rw [hD.formalAdjoint_eq_covariantDerivative_formalAdjoint_of_difference_eq_zero cov η x
        (hzero x)]))
  rw [finrank_quotient_range_sobolevL_eq_finrank_kerFormalAdjoint A hD hDs cov hp hp_top
    hcov hJ hV, hker]

end ClosedRange

end IsRealCauchyRiemannOperator

end TauCeti
