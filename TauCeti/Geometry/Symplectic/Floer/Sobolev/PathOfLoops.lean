/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.TrajectoryOperator.CommonDomain.WeightCrossing
public import TauCeti.Analysis.Sobolev.Cylinder.Slice.TrajectoryOperator
public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Slice
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Index of cylinder operators on `W^{1,2}` through paths of loops

Let `F` be a finite-dimensional complex inner product space and `S : ℝ → C(S¹, F →L[ℝ] F)` a
path of loops of real-linear maps. The linear Cauchy–Riemann operator

`D ξ = ∂s ξ + i (∂t ξ - S(s, t) ξ)`

on the cylinder has two realizations. On sections, it is the first-order operator
`TauCeti.jetOperator` of its coefficient field on jets, from the Sobolev space
`W^{1,2}(ℝ × S¹, F)` (`TauCeti.CylinderSobolev.H1`) to `L²(ℝ × S¹, F)`; this is how the linearized
Floer operator along a cylinder reads in a unitary trivialization. On paths of loops, it is the
trajectory operator `u ↦ (ι ∘ u)' + A(s) u` of the asymptotic operators
`A(s) = i (d/dt - S(s))` (`TauCeti.CircleSobolev.loopOperator`), from
`L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`
(`TauCeti.WeakDerivStep.familyDomainTrajectoryOperator`, with `ι` the inclusion of `H¹(S¹, F)` in
`H⁰(S¹, F)`); this is the form in which its index is a spectral flow.

Slicing a section into the path of its slices intertwines the two realizations
(`TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq`), and it is an
isomorphism of Banach spaces on the domains (`TauCeti.CylinderSobolev.sliceH1Equiv`) and on the
targets (`TauCeti.CylinderSobolev.sliceLpEquiv`). So the two realizations are Fredholm together
(`CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`)
and have the same index
(`CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`).

**The weighted trivial cylinder.** For a loop `S` independent of `s`, the operator
`∂s + i (∂t - S_t) - λ(s)` is the linearized Floer operator along the stationary cylinder over an
orbit, read in a unitary trivialization, after conjugation by an exponential weight of slope `λ`
(the operator `TauCeti.SymplecticForm.floerWeightedSobolevOperator`). Its trajectory realization is
the path of weight shifts `A - λ(s) ι`, whose index is a Conley–Zehnder difference
(`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`). So on
`W^{1,2}(ℝ × S¹, F)` the operator is Fredholm when the limits `c₋`, `c₊` of `λ` are not
eigenvalues of `A`
(`Floer.isFredholm_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL`), with
index `CZ(Ψ_c₊) - CZ(Ψ_c₋)` for the propagators `Ψ_c` of `ζ' = (S_t - c i) ζ`
(`Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub`).

## Main results

* `CylinderSobolev.sliceLpEquiv_comp_jetOperator_comp_subtypeL`: slicing conjugates the
  realization on `W^{1,2}(ℝ × S¹, F)` to the trajectory operator.
* `CylinderSobolev.isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator`,
  `CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`:
  the two realizations are Fredholm together, with the same index.
* `Floer.index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub`:
  the index of the weighted trivial cylinder on `W^{1,2}(ℝ × S¹, F)` is the Conley–Zehnder
  difference of its ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2, on the operator `∂s + J ∂t + S` on the cylinder as the
  operator `d/ds + A(s)` on paths of loops, and its index as a Conley–Zehnder difference.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpacePathOfLoops : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

variable {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {M : ℝ × ℝ → F × F × F →L[ℝ] F}

/-- **Slicing conjugates the cylinder operator to the trajectory operator.** For a path `S` of loops
with essentially bounded coefficient field `M` of `∂s + i (∂t - S(s, t))`, its realization `D` on
`W^{1,2}(ℝ × S¹, F)` and the trajectory operator `T : u ↦ (ι ∘ u)' + A(s) u` of the asymptotic
operators `A(s) = i (d/dt - S(s))` satisfy `sliceLpEquiv ∘ D = T ∘ sliceH1Equiv`: the pointwise
intertwining `TauCeti.CylinderSobolev.familyDomainTrajectoryOperator_sliceH1L_ae_eq` as an identity
of bounded operators. -/
theorem sliceLpEquiv_comp_jetOperator_comp_subtypeL (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((sliceLpEquiv F) : Lp F 2 stripMeasure →L[ℝ] Lp (CircleSobolev 0 F) 2 μ₀).comp
        ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL) =
      (WeakDerivStep.familyDomainTrajectoryOperator
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).comp
        (sliceH1Equiv F : H1 F →L[ℝ] _) := by
  rw [coe_sliceH1Equiv]
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
  filter_upwards [familyDomainTrajectoryOperator_sliceH1L_ae_eq hMb hM hAL x] with s hs
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, coeFn_sliceLpEquiv,
    Submodule.subtypeL_apply, hs]

/-- **The cylinder operator and the trajectory operator are Fredholm together.** For a path `S` of
loops whose coefficient field on jets is essentially bounded, the realization of
`∂s + i (∂t - S(s, t))` on `W^{1,2}(ℝ × S¹, F)` is Fredholm exactly when the trajectory operator
`u ↦ (ι ∘ u)' + A(s) u` of the asymptotic operators `A(s) = i (d/dt - S(s))` is. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (sliceH1Equiv F) (sliceLpEquiv F)
    (sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL)

/-- **The cylinder operator and the trajectory operator have the same index.** For a path `S` of
loops whose coefficient field on jets is essentially bounded, the realization of
`∂s + i (∂t - S(s, t))` on `W^{1,2}(ℝ × S¹, F)` and the trajectory operator
`u ↦ (ι ∘ u)' + A(s) u` of the asymptotic operators `A(s) = i (d/dt - S(s))` have the same
index. -/
theorem index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (hMb : MemLp M ∞ stripMeasure)
    (hM : ∀ᵐ z ∂stripMeasure, ∀ v, M z v = v.2.1 + Complex.I • (v.2.2 - S z.1 z.2 v.1))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ Complex.I • CircleSobolev.loopOperator 1 (S s)) :
    ((jetOperator 2 stripMeasure M).comp (H1 F).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index := by
  rw [← ContinuousLinearMap.index_equiv_comp _ (sliceLpEquiv F),
    sliceLpEquiv_comp_jetOperator_comp_subtypeL hMb hM hAL,
    ContinuousLinearMap.index_comp_equiv]

end TauCeti.CylinderSobolev

namespace TauCeti.Floer

open Complex CylinderSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- A finite-dimensional complex space is complete, as slicing needs. -/
local instance instCompleteSpacePathOfLoopsFloer : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

variable {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {lam : ℝ → ℝ} {cbot ctop : ℝ}

/-- The coefficient field of the weighted trivial cylinder `∂s + i (∂t - S_t) - λ(s)` is that of
`∂s + i (∂t - S'(s, t))` for the path of loops `S'(s) = S - λ(s) i`. -/
private theorem stationaryJetCoeff_sub_smul_fst_apply (z : ℝ × ℝ) (v : F × F × F) :
    (stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)) v =
      v.2.1 + I • (v.2.2 - (S - lam z.1 • ContinuousMap.const (AddCircle (1 : ℝ))
        (I • ContinuousLinearMap.id ℝ F)) (z.2 : AddCircle (1 : ℝ)) v.1) := by
  simp only [sub_apply, stationaryJetCoeff_apply,
    AlmostComplexStructure.ofComplexModule_apply, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, ContinuousMap.const_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_fst', smul_sub]
  rw [smul_comm I (lam z.1) (I • v.1), smul_smul, I_mul_I, neg_one_smul, smul_neg]
  abel

omit [FiniteDimensional ℂ F] in
/-- The path of loops `S - λ(s) i` of the weighted trivial cylinder is continuous. -/
private theorem continuous_sub_smul_const_I (hlam : Continuous lam) :
    Continuous fun s ↦ S - lam s • ContinuousMap.const (AddCircle (1 : ℝ))
      (I • ContinuousLinearMap.id ℝ F) :=
  continuous_const.sub (hlam.smul continuous_const)

omit [FiniteDimensional ℂ F] in
/-- The path of loops `S - λ(s) i` of the weighted trivial cylinder is bounded. -/
private theorem exists_norm_sub_smul_const_I_apply_le (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) :
    ∃ K, ∀ s t, ‖(S - lam s • ContinuousMap.const (AddCircle (1 : ℝ))
      (I • ContinuousLinearMap.id ℝ F)) t‖ ≤ K := by
  obtain ⟨L, hL⟩ := exists_forall_norm_le_of_tendsto hlam hbot htop
  refine ⟨‖S‖ + L * ‖I • ContinuousLinearMap.id ℝ F‖, fun s t ↦ ?_⟩
  rw [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply]
  refine (norm_sub_le _ _).trans (add_le_add (S.norm_coe_le_norm t) ?_)
  rw [norm_smul]
  gcongr
  exact hL s

/-- The weight shifts `A - λ(s) ι` of the asymptotic operator `A = i (d/dt - S)` have an `L∞`
class. -/
private theorem exists_ae_eq_I_smul_loopOperator_sub_smul (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) :
    ∃ AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀,
      AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
        lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ := by
  have hc : Continuous fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ :=
    continuous_const.sub (hlam.smul continuous_const)
  obtain ⟨K, hK⟩ := exists_forall_norm_le_of_tendsto hc
    (tendsto_const_nhds.sub (hbot.smul_const _)) (tendsto_const_nhds.sub (htop.smul_const _))
  have hm := memLp_top_of_bound (μ := μ₀) hc.aestronglyMeasurable K (ae_of_all _ hK)
  exact ⟨hm.toLp _, hm.coeFn_toLp⟩

/-- The weighted trivial cylinder on `W^{1,2}(ℝ × S¹, F)` is Fredholm exactly when the trajectory
operator of the weight shifts `A - λ(s) ι` of its asymptotic operator is, with the same index. -/
private theorem isFredholm_iff_and_index_eq (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :
    (((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).IsFredholm ↔
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).IsFredholm) ∧
    ((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2)
        ((CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) AL).index := by
  have hAL' : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1
      (S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) := by
    filter_upwards [hAL] with s hs
    rw [hs, CircleSobolev.I_smul_loopOperator_sub_smul_const_I]
  have hM := ae_of_all stripMeasure fun z ↦
    stationaryJetCoeff_sub_smul_fst_apply (S := S) (lam := lam) z
  have hMb : MemLp (fun z ↦
      stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)) ∞ stripMeasure :=
    memLp_of_ae_apply_eq (continuous_sub_smul_const_I hlam)
      (exists_norm_sub_smul_const_I_apply_le (S := S) hlam hbot htop) hM
  exact ⟨isFredholm_jetOperator_comp_subtypeL_iff_familyDomainTrajectoryOperator
      (S := fun s ↦ S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) hMb hM hAL',
    index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
      (S := fun s ↦ S - lam s • ContinuousMap.const _ (I • ContinuousLinearMap.id ℝ F)) hMb hM hAL'⟩

/-- **The weighted trivial cylinder is Fredholm on `W^{1,2}`.** Let `S` be a loop of
infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator
`A = i (d/dt - S)`, and let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊` at `∞`
that are not eigenvalues of `A`. Then the operator `∂s + i (∂t - S_t) - λ(s)` is Fredholm from
`W^{1,2}(ℝ × S¹, F)` to `L²(ℝ × S¹, F)`. -/
theorem isFredholm_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible) :
    ((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).IsFredholm := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator_sub_smul (S := S) hlam hbot htop
  exact (isFredholm_iff_and_index_eq hlam hbot htop hAL).1.2
    (WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul
      (CircleSobolev.isCompactOperator_inclusion zero_lt_one)
      (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hbot' htop' hAL)

/-- **The index of the weighted trivial cylinder on `W^{1,2}` is a Conley–Zehnder difference.**
Let `S` be a loop of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic
operator `A = i (d/dt - S)`, and let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊`
at `∞` that are not eigenvalues of `A`. Let `Ψ₋` and `Ψ₊` be the propagators on `[0, 1]` of
`ζ' = (S_t - c₋ i) ζ` and `ζ' = (S_t - c₊ i) ζ`. Then the operator `∂s + i (∂t - S_t) - λ(s)`
from `W^{1,2}(ℝ × S¹, F)` to `L²(ℝ × S¹, F)`, the linearized Floer operator along the stationary
cylinder over an orbit in a unitary trivialization after conjugation by a weight of slope `λ`, has
index `CZ(Ψ₊) - CZ(Ψ₋)`. -/
theorem index_jetOperator_stationaryJetCoeff_sub_smul_fst_comp_subtypeL_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    {Bbot Btop : F →L[ℝ] F} (Ψbot : Path 1 Bbot) (Ψtop : Path 1 Btop)
    (hΨbot : ∀ t u v, imInnerSymplecticForm F (Ψbot t u) (Ψbot t v) = imInnerSymplecticForm F u v)
    (hΨtop : ∀ t u v, imInnerSymplecticForm F (Ψtop t u) (Ψtop t v) = imInnerSymplecticForm F u v)
    (hΨbotf : ∀ t : unitInterval, Ψbot t = dysonSeriesLeft (fun r ↦ S r - cbot •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t)
    (hΨtopf : ∀ t : unitInterval, Ψtop t = dysonSeriesLeft (fun r ↦ S r - ctop •
      LinearMap.toContinuousLinearMap (AlmostComplexStructure.ofComplexModule F).toLinearMap) t) :
    (((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t : ℝ ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp (H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψtop hΨtop -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψbot hΨbot := by
  obtain ⟨AL, hAL⟩ := exists_ae_eq_I_smul_loopOperator_sub_smul (S := S) hlam hbot htop
  rw [(isFredholm_iff_and_index_eq hlam hbot htop hAL).2]
  exact index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub hS hlam hbot htop
    hbot' htop' AL hAL Ψbot Ψtop hΨbot hΨtop hΨbotf hΨtopf

end TauCeti.Floer
