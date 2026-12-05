/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.SpectralFlow
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Slice
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# The index of the weighted trivial cylinder on `W^{1,2}` of the cylinder

Let `F` be a finite-dimensional complex inner product space, such as `ℂⁿ`, with its symplectic
form `ω₀ = Im ⟪·, ·⟫` and complex structure `J₀ = i`, and let `S` be a loop of period one of
infinitesimally symplectic real-linear maps of `F`, the linearized Hamiltonian vector field along a
periodic orbit read in a unitary trivialization. The linearized Floer operator along the stationary
cylinder over the orbit is the stationary cylinder operator `D ξ = ∂s ξ + i (∂t ξ - S_t ξ)`
(`TauCeti.Floer.stationaryJetCoeff`). Conjugating it by an exponential weight `e^{κ(s)}` of slope
`λ = κ'` gives the operator

`D - λ(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)`,

the first-order operator `TauCeti.jetOperator` of the coefficient field
`stationaryJetCoeff - λ(s) • fst` on jets. Let `λ` be continuous with limits `c₋` at `-∞` and `c₊`
at `∞` at which the shifts `A - c± ι` of the asymptotic operator `A = i (d/dt - S_t)` are
invertible, and let `Ψ_δ` be the propagator of `ζ' = (S_t - δ J₀) ζ` on `[0, 1]`.

This file proves that `D - λ(s)` is Fredholm
(`TauCeti.Floer.isFredholm_jetOperator_stationaryJetCoeff_sub_smul`) of index
`CZ(Ψ_c₊) - CZ(Ψ_c₋)`
(`TauCeti.Floer.index_jetOperator_stationaryJetCoeff_sub_smul_eq_conleyZehnderIndex_sub`). Through
slicing, `D - λ(s)` is the trajectory operator `u ↦ (ι ∘ u)' + (A - λ(s) ι) u` of the path of
shifts of `A` (`TauCeti.CylinderSobolev.index_jetOperator_firstOrderJetCoeff`), since
`D - λ(s) = ∂s + i ∂t - i (S_t - λ(s) i)` and the asymptotic operator of the loop `S - λ(s) i` is
`A - λ(s) ι` (`TauCeti.CircleSobolev.I_smul_loopOperator_sub_smul_const_I`). The Fredholm property
and the index of that trajectory operator are
`TauCeti.WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul` and
`TauCeti.Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub`.

## Main results

* `TauCeti.Floer.isFredholm_jetOperator_stationaryJetCoeff_sub_smul`: the weighted stationary
  cylinder operator is Fredholm on `W^{1,2}`.
* `TauCeti.Floer.index_jetOperator_stationaryJetCoeff_sub_smul_eq_conleyZehnderIndex_sub`: its
  index is the Conley–Zehnder difference of its weighted ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the index of `∂s + J ∂t + S` as a Conley–Zehnder difference.
* J. Robbin and D. Salamon, *The spectral flow and the Maslov index*, Bull. London Math. Soc.
  **27** (1995), 1–33.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open TauCeti.StripSobolev (stripMeasure)
open ContinuousLinearMap
open scoped ENNReal InnerProductSpace Topology

namespace TauCeti.Floer

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {S : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {lam : ℝ → ℝ}

/-- A finite-dimensional complex space is complete, as the Sobolev spaces need. -/
local instance instCompleteSpaceTrivialCylinder : CompleteSpace F :=
  FiniteDimensional.completeSpace ℂ F

/-- The coefficient field of the weighted stationary cylinder operator `D - λ(s)` is that of
`∂s + i ∂t - i (S_t - λ(s) i)`. -/
private theorem stationaryJetCoeff_sub_smul_fst (z : ℝ × ℝ) :
    stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ S t) z -
        lam z.1 • ContinuousLinearMap.fst ℝ F (F × F) =
      firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) (-(I •
        (S - lam z.1 • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F) :
          C(AddCircle (1 : ℝ), F →L[ℝ] F)) z.2)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [sub_apply, smul_apply, coe_fst', stationaryJetCoeff_apply, firstOrderJetCoeff_apply,
    AlmostComplexStructure.ofComplexModule_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    ContinuousMap.const_apply, neg_apply, ContinuousLinearMap.id_apply, smul_sub]
  rw [smul_comm I (lam z.1), smul_smul I I, I_mul_I, neg_one_smul, smul_neg]
  abel

/-- The data of the trajectory operator of a weighted stationary cylinder: its coefficient field
on jets is essentially bounded, and the path of shifts `s ↦ A - λ(s) ι` of the asymptotic operator
has a class in `L^∞`. -/
private theorem memLp_and_exists_ae_eq (hlam : Continuous lam) {cbot ctop : ℝ}
    (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop)) :
    MemLp (fun z : ℝ × ℝ ↦ firstOrderJetCoeff (I • ContinuousLinearMap.id ℝ F) (-(I •
        (S - lam z.1 • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F) :
          C(AddCircle (1 : ℝ), F →L[ℝ] F)) z.2)))
        ∞ stripMeasure ∧
      ∃ AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀,
        AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
          lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ := by
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_tendsto hlam hbot htop
  refine ⟨?_, ?_⟩
  · -- The coefficient field is continuous, with `‖i (S - λ i)‖ ≤ ‖S‖ + C ‖i‖`.
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.const_apply]
    refine memLp_top_firstOrderJetCoeff (memLp_top_const _) (memLp_top_of_bound
      (((((AddCircle.continuous_comp_coe S).comp continuous_snd).sub
        ((hlam.comp continuous_fst).smul continuous_const)).const_smul I).neg).aestronglyMeasurable
      (‖S‖ + C * ‖I • ContinuousLinearMap.id ℝ F‖) (.of_forall fun z ↦ ?_))
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (S.norm_coe_le_norm _) ?_)
    rw [norm_smul]
    gcongr
    exact hC z.1
  · set ι := (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ
    have hc : Continuous fun s ↦ I • CircleSobolev.loopOperator 1 S - lam s • ι :=
      continuous_const.sub (hlam.smul continuous_const)
    have hA : MemLp (fun s ↦ I • CircleSobolev.loopOperator 1 S - lam s • ι) ∞ μ₀ := by
      refine memLp_top_of_bound hc.aestronglyMeasurable
        (‖I • CircleSobolev.loopOperator 1 S‖ + C * ‖ι‖) (.of_forall fun s ↦ ?_)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul (lam s) ι]
      gcongr
      exact hC s
    exact ⟨hA.toLp _, hA.coeFn_toLp⟩

/-- The path of shifts `s ↦ A - λ(s) ι` is the path of asymptotic operators of the loops
`S - λ(s) i`. -/
private theorem ae_eq_I_smul_loopOperator_sub_smul_const_I
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 S -
      lam s • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ) :
    AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1
      (S - lam s • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F)) :=
  hAL.trans (.of_forall fun s ↦
    (CircleSobolev.I_smul_loopOperator_sub_smul_const_I 1 S (lam s)).symm)

/-- **The weighted stationary cylinder operator is Fredholm.** Let `S` be a loop of period one of
infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with asymptotic operator
`A = i (d/dt - S_t)`, and let `λ` be a continuous slope with limits `c₋` at `-∞` and `c₊` at `∞`,
at which the shifts `A - c± ι` are invertible. Then the weighted stationary cylinder operator
`ξ ↦ ∂s ξ + i (∂t ξ - S_t ξ) - λ(s) ξ` from `W^{1,2}(ℝ × S¹, F)` to `L²(ℝ × S¹, F)` is Fredholm. -/
theorem isFredholm_jetOperator_stationaryJetCoeff_sub_smul
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
    (hbot' : (I • CircleSobolev.loopOperator 1 S -
        cbot • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible)
    (htop' : (I • CircleSobolev.loopOperator 1 S -
        ctop • (CircleSobolev.inclusion (E := F) zero_le_one).restrictScalars ℝ).IsInvertible) :
    ((jetOperator 2 stripMeasure fun z ↦
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp
        (CylinderSobolev.H1 F).subtypeL).IsFredholm := by
  obtain ⟨hM, AL, hAL⟩ := memLp_and_exists_ae_eq (S := S) hlam hbot htop
  rw [funext (stationaryJetCoeff_sub_smul_fst (S := S) (lam := lam)),
    CylinderSobolev.isFredholm_jetOperator_firstOrderJetCoeff_iff (S := fun s ↦
      S - lam s • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F))
      hM (ae_eq_I_smul_loopOperator_sub_smul_const_I hAL)]
  exact WeakDerivStep.isFredholm_familyDomainTrajectoryOperator_sub_smul
    (CircleSobolev.isCompactOperator_inclusion (E := F) zero_lt_one)
    (CircleSobolev.real_inner_I_smul_loopOperator_comm 1 S hS) hlam hbot htop hbot' htop' hAL

/-- **The index of the weighted stationary cylinder operator is a Conley–Zehnder difference.** Let
`S` be a loop of period one of infinitesimally symplectic maps for `ω₀ = Im ⟪·, ·⟫`, with
asymptotic operator `A = i (d/dt - S_t)`, and let `λ` be a continuous slope with limits `c₋` at
`-∞` and `c₊` at `∞`, at which the shifts `A - c± ι` are invertible. Then the weighted stationary
cylinder operator `ξ ↦ ∂s ξ + i (∂t ξ - S_t ξ) - λ(s) ξ` from `W^{1,2}(ℝ × S¹, F)` to
`L²(ℝ × S¹, F)` has index `CZ(Ψ_c₊) - CZ(Ψ_c₋)`, where `Ψ_δ` is the propagator of
`ζ' = (S_t - δ J₀) ζ` on `[0, 1]`. -/
theorem index_jetOperator_stationaryJetCoeff_sub_smul_eq_conleyZehnderIndex_sub
    (hS : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0) (hlam : Continuous lam)
    {cbot ctop : ℝ} (hbot : Tendsto lam atBot (𝓝 cbot)) (htop : Tendsto lam atTop (𝓝 ctop))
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
        stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) (fun t ↦ S t) z -
          lam z.1 • ContinuousLinearMap.fst ℝ F (F × F)).comp
        (CylinderSobolev.H1 F).subtypeL).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψtop hΨtop -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψbot hΨbot := by
  obtain ⟨hM, AL, hAL⟩ := memLp_and_exists_ae_eq (S := S) hlam hbot htop
  rw [funext (stationaryJetCoeff_sub_smul_fst (S := S) (lam := lam)),
    CylinderSobolev.index_jetOperator_firstOrderJetCoeff (S := fun s ↦
      S - lam s • ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F))
      hM (ae_eq_I_smul_loopOperator_sub_smul_const_I hAL)]
  exact index_familyDomainTrajectoryOperator_sub_smul_eq_conleyZehnderIndex_sub hS hlam hbot htop
    hbot' htop' AL hAL Ψbot Ψtop hΨbot hΨtop hΨbotf hΨtopf

end TauCeti.Floer
