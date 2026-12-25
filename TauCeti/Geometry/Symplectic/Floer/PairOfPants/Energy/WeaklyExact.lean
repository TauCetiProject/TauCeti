/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Asymptotic
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.CappedAction
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Reversal

/-!
# The energy of a pair of pants in a weakly exact manifold

Let `ω` be a nondegenerate two-form on a finite-dimensional manifold `M`, weakly exact in the sense
that its integral over every sphere vanishes (`TauCeti.IsWeaklyExact`), as for the symplectic form
of a symplectically aspherical manifold. Every contractible loop then has a well-defined action
`TauCeti.contractibleLoopAction`. Let `K` be the pair-of-pants perturbation
`TauCeti.Floer.pairOfPantsPerturbation` built from period-one `C¹` Hamiltonians `H_q` on the three
ends of `S = ℂ ∖ {0, 1}`, and let `u` be a smooth map of `S` into `M` whose loops along the two
input ends are contractible.

All three ends are read in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), in
which the end `q` carries the Hamiltonian `H'_q` (`TauCeti.Floer.positiveEndHamiltonian`): this is
`H_q` on the inputs and `(t, x) ↦ -H_∞(-t, x)` on the output.

**Contractibility passes to the output.** The loop of `u` along every circle of every end,
including the output, has a cap: discs bounding the two input loops, which touch at the point
`1/2`, are glued along `u` to a disc bounding the output loop.

**The energy identity.** Weak exactness makes the choice of the discs irrelevant, so the energy of
`u` over the truncation `S_R`, `R ≥ 2`, is
`∫_{S_R} E = -∑_q A_{H'_q}(u(φ'_q(R, ·))) - ∫_{S_R} R_K(u)`
where `R_K` is the curvature of `K`. If the actions of the end loops converge to `a_q` and the
energy density is integrable, then `∫_S E = -∑_q a_q - ∫_S R_K(u)`, and if `|H_q| ≤ B_q` then the
energy is at most `-∑_q a_q + ∑_q B_q`. For a Floer solution with asymptotic orbits `x_q` this is
a bound on the energy by the actions of the `x_q`, uniform over all solutions with these
asymptotics.

## Main results

* `TauCeti.Floer.exists_isCap_comp_positiveEndChart_of_tendsto`: an input end converging to a
  contractible loop has contractible loops.
* `TauCeti.Floer.exists_isCap_comp_positiveEndChart`: every end loop of a smooth pair of pants with
  contractible input loops has a cap.
* `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`: the energy
  identity on a truncated pair of pants.
* `integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`: the energy
  identity on the whole pair of pants.
* `integral_floerEnergyDensity_le_neg_sum_add_sum_of_tendsto_contractibleLoopAction`: the uniform
  energy bound.

The last three are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the energy of the solutions of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Set Real Function MeasureTheory Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {u : ℝ × ℝ → M}

namespace Floer

open CategoryTheory

/-- A capped loop is null-homotopic as a based loop. -/
private theorem homotopic_refl_of_isCap {w : ℝ × ℝ → M} {g : ℝ → M} (hw : IsCap I w g) {x : M}
    {γ : Path x x} (hγ : ∀ t : unitInterval, g t = γ t) : γ.Homotopic (Path.refl x) := by
  obtain ⟨y, hw⟩ := isCap_iff.1 hw
  -- Run backwards, the cap is a free homotopy of loops from the constant loop to `γ`.
  let F : ContinuousMap.HomotopyWith (Path.refl y).toContinuousMap γ.toContinuousMap
      fun g ↦ g 0 = g 1 :=
    { toFun := fun p ↦ w (1 - (p.1 : ℝ), (p.2 : ℝ))
      continuous_toFun := hw.contMDiff.continuous.comp (by fun_prop)
      map_zero_left := fun t ↦ by simp [hw.apply_one]
      map_one_left := fun t ↦ by simp [hw.apply_zero, hγ]
      prop' := fun s ↦ by simpa using (hw.apply_add_one (1 - (s : ℝ), 0)).symm }
  exact RawCap.nonempty_iff.1 ⟨RawCap.transportAlong F (𝟙 _)⟩

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

/-- The loop at height `0` of an input end of a smooth pair of pants has a smooth based cap as soon
as the loop at some height `s ≥ 0` of this end has a cap. -/
private theorem exists_isSmoothBasedCap_pairOfPantsInputLoop_of_isCap
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf)
    (hcap : ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t))) :
    ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu.continuousOn hq) v := by
  have hq₁ : q.endSign = 1 := by cases q <;> simp_all
  rw [positiveEndChart_of_endSign_eq_one hq₁] at hcap
  -- The end is smooth beyond a negative height, so the loop at height `0` has a cap.
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u ∘ endChart q)
      (Ioi (-Real.log 2 / (2 * π)) ×ˢ univ) := by
    refine hu.comp (contDiff_endChart q _).contMDiff.contMDiffOn fun z hz ↦ ?_
    refine endChart_mem_thricePuncturedSphereReal_of_neg_log_two_lt ?_
    rw [hq₁, one_mul, mul_comm, ← div_lt_iff₀ (by positivity)]
    exact hz.1
  have hneg : -Real.log 2 / (2 * π) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (Real.log_pos one_lt_two)) (by positivity)
  obtain ⟨s, hs, w, hw⟩ := hcap
  obtain ⟨w₀, hw₀⟩ := exists_isCap_of_contMDiffOn (hsmooth.of_le (by simp))
    (fun s t ↦ by simp only [comp_apply, endChart_add_one]) ⟨s, hneg.trans_le hs, w, hw⟩ hneg
  refine exists_isSmoothBasedCap_iff.2 ⟨homotopic_refl_of_isCap hw₀ fun t ↦
    (pairOfPantsInputLoop_apply _ _ t).symm, fun t ↦ u (endChart q (0, t)), ?_,
    fun t ↦ by simp only [endChart_add_one], fun t ↦ (pairOfPantsInputLoop_apply _ _ t).symm⟩
  exact hsmooth.comp_contMDiff (contDiff_const.prodMk contDiff_id).contMDiff
    fun t ↦ ⟨hneg, mem_univ _⟩

omit [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M] in
/-- A smooth based cap of the loop at height `0` of an input end gives a disc of this loop, as a
cylinder from the constant loop at `u (1 / 2, 0)`, whose seam stays at this point: run the cap
backwards at a speed keeping its height in `[0, 1]`. -/
private theorem exists_isLoopCylinder_of_isSmoothBasedCap
    (hu : ContinuousOn u thricePuncturedSphereReal) {q : Puncture} (hq : q ≠ .inf)
    (hcap : ∃ v, IsSmoothBasedCap I (pairOfPantsInputLoop hu hq) v) : ∃ D : ℝ × ℝ → M,
      IsLoopCylinder I D (fun _ ↦ u (1 / 2, 0)) (fun t ↦ u (endChart q (0, t))) ∧
        (∀ s, D (s, 0) = u (1 / 2, 0)) ∧ ∀ s, D (s, 1) = u (1 / 2, 0) := by
  obtain ⟨v, hv⟩ := hcap
  have hv₀ (t : ℝ) : v (0, t) = u (endChart q (0, t)) :=
    congrFun (Periodic.eq_of_eqOn_Ico (f := fun t ↦ v (0, t)) (g := fun t ↦ u (endChart q (0, t)))
      (fun t ↦ hv.apply_add_one (0, t)) (fun t ↦ by simp only [endChart_add_one]) one_pos 0
      fun t ht ↦ (hv.apply_zero ⟨t, ht.1, by linarith [ht.2]⟩).trans
        (pairOfPantsInputLoop_apply _ _ _)) t
  have hv₁ (t : ℝ) : v (1, t) = u (1 / 2, 0) :=
    congrFun (Periodic.eq_of_eqOn_Ico (f := fun t ↦ v (1, t)) (g := fun _ ↦ u (1 / 2, 0))
      (fun t ↦ hv.apply_add_one (1, t)) (fun _ ↦ rfl) one_pos 0 fun t ht ↦
        hv.apply_one ⟨t, ht.1, by linarith [ht.2]⟩) t
  have hseam (s : ℝ) : v (smoothTransition (1 - s), 0) = u (1 / 2, 0) :=
    hv.apply_seam ⟨_, smoothTransition.nonneg _, smoothTransition.le_one _⟩
  refine ⟨fun z ↦ v (smoothTransition (1 - z.1), z.2), ⟨?_, fun z ↦ hv.apply_add_one (_, z.2),
    fun t ↦ by simp [hv₁], fun t ↦ by simp [hv₀]⟩, hseam, fun s ↦ ?_⟩
  · exact (hv.contMDiff.of_le (by simp)).comp ((smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_fst)).prodMk contDiff_snd).contMDiff
  · simpa using (hv.apply_add_one (smoothTransition (1 - s), 0)).trans (hseam s)

/-- Discs bounding the two input loops at height `0` of a smooth pair of pants with contractible
input loops, with a common centre and a common seam. -/
private theorem exists_isLoopCylinder_input
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧
      ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t))) :
    ∃ (D₀ D₁ : ℝ × ℝ → M) (x : M),
      IsLoopCylinder I D₀ (fun _ ↦ x) (fun t ↦ u (endChart Puncture.zero (0, t))) ∧
      IsLoopCylinder I D₁ (fun _ ↦ x) (fun t ↦ u (endChart Puncture.one (0, t))) ∧
      ∀ s, D₀ (s, 1) = D₁ (s, 0) := by
  have key (q : Puncture) (hq : q ≠ .inf) :=
    exists_isLoopCylinder_of_isSmoothBasedCap hu.continuousOn hq
      (exists_isSmoothBasedCap_pairOfPantsInputLoop_of_isCap hu hq (hcap q hq))
  obtain ⟨D₀, hD₀, -, h₀⟩ := key .zero (by decide)
  obtain ⟨D₁, hD₁, h₁, -⟩ := key .one (by decide)
  exact ⟨D₀, D₁, _, hD₀, hD₁, fun s ↦ (h₀ s).trans (h₁ s).symm⟩

/-- **An input end converging to a contractible loop is contractible.** Let `u` be a map of the
pair of pants into a boundaryless manifold, smooth on `S`, whose loops along the input end `q`
converge to a loop `y` with a cap, uniformly in the sense of the product filter. Then the loop of
`u` at height `0` of this end has a cap. No convergence of derivatives is assumed. -/
theorem exists_isCap_comp_positiveEndChart_of_tendsto
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal) {q : Puncture}
    (hq : q ≠ .inf) {y : ℝ → M} (hy : ∃ w, IsCap I w y)
    (hlim : ∀ t, Tendsto (u ∘ positiveEndChart q) (atTop ×ˢ 𝓝 t) (𝓝 (y t))) :
    ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (0, t)) := by
  have hq₁ : q.endSign = 1 := by cases q <;> simp_all
  rw [positiveEndChart_of_endSign_eq_one hq₁] at hlim ⊢
  obtain ⟨w, hw⟩ := hy
  obtain ⟨c, hc⟩ := isCap_iff.1 hw
  let γ : Path (y 0) (y 0) :=
    { toFun := fun t ↦ y t
      continuous_toFun := hc.contMDiff_left.continuous.comp continuous_subtypeVal
      source' := by simp
      target' := by simpa using hc.periodic_left 0 }
  obtain ⟨D, hD, -⟩ := exists_isLoopCylinder_of_isSmoothBasedCap hu.continuousOn hq
    (exists_isSmoothBasedCap_pairOfPantsInputLoop hu hq (γ := γ) (fun t ↦ hlim t)
      (homotopic_refl_of_isCap hw fun _ ↦ rfl))
  exact ⟨_, hD.symm.isCap⟩

/-- **Contractible inputs have a contractible output.** Let `u` be a map of the pair of pants into
a boundaryless manifold, smooth on `S`, such that on each input end the loop of `u` at some height
has a cap. Then on every end, the output included, the loop of `u` at every height `s ≥ 0` has a
cap. -/
theorem exists_isCap_comp_positiveEndChart
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (q : Puncture) {s : ℝ} (hs : 0 ≤ s) :
    ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)) := by
  have hu₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal := hu.of_le (by simp)
  obtain ⟨D₀, D₁, x, hD₀, hD₁, h₀₁⟩ := exists_isLoopCylinder_input hu hcap
  -- Extend a disc of the loop at height `0` along the end annulus.
  have key {D : ℝ × ℝ → M} (hD : IsLoopCylinder I D (fun _ ↦ x) fun t ↦ u (endChart q (0, t))) :
      ∃ w, IsCap I w fun t ↦ u (endChart q (q.endSign * s, t)) := by
    have h := isLoopCylinder_comp_endAnnulusChart hu₂ q le_rfl hs
    rw [mul_zero] at h
    exact ⟨_, (hD.trans h).symm.isCap⟩
  cases q
  · simpa [positiveEndChart_mk] using key hD₀
  · simpa [positiveEndChart_mk] using key hD₁
  · obtain ⟨w, hw⟩ := key (isLoopCylinder_pairOfPantsGluedDisc hu₂ hD₀ hD₁ h₀₁)
    exact ⟨_, by simpa [positiveEndChart_mk] using hw.comp_neg⟩

end Floer

namespace SmoothTwoForm.IsNondegenerate

open Floer

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ}

/-- **The energy identity on a truncated pair of pants in a weakly exact manifold.** Let `K` be the
pair-of-pants perturbation built from period-one `C¹` Hamiltonians `H_q`, and let `u` be a map of
the pair of pants, smooth on `S`, whose input ends carry a loop with a cap. For `R ≥ 2` the Floer
energy of `u` over the truncation `S_R` is minus the sum of the actions of the three end loops of
`u` at height `R`, read in the positive end charts, minus the integrated curvature. -/
theorem integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    {R : ℝ} (hR : 2 ≤ R) :
    ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      -(∑ q, contractibleLoopAction ω.val (positiveEndHamiltonian H q)
          fun t ↦ u (positiveEndChart q (R, t))) -
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation R, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  have hu₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 2 u thricePuncturedSphereReal := hu.of_le (by simp)
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  have hR₀ : 0 ≤ R := by linarith
  obtain ⟨D₀, D₁, x, hD₀, hD₁, h₀₁⟩ := exists_isLoopCylinder_input hu hcap
  have hann (q : Puncture) := isLoopCylinder_comp_endAnnulusChart hu₂ q le_rfl hR₀
  simp only [mul_zero] at hann
  rw [hω.integral_floerEnergyDensity_pairOfPantsPerturbation_truncation_eq_cappedLoopAction hH hHs
      (hu.of_le (by simp)) (hD₀.contMDiff.of_le one_le_two) (hD₁.contMDiff.of_le one_le_two) h₀₁
      (apply_seam_symm_of_periodic_snd hD₀.apply_add_one hD₁.apply_add_one h₀₁)
      hD₀.apply_one hD₁.apply_one hR,
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using hD₀.trans (hann .zero)),
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using hD₁.trans (hann .one)),
    hωe.cappedLoopAction_eq_neg_contractibleLoopAction hω₀ _
      (by simpa using (isLoopCylinder_pairOfPantsGluedDisc hu₂ hD₀ hD₁ h₀₁).trans (hann .inf))]
  -- On the output end the positive end chart reverses the loop and the Hamiltonian.
  have hinf : contractibleLoopAction ω.val (positiveEndHamiltonian H .inf)
      (fun t ↦ u (positiveEndChart .inf (R, t))) =
      -contractibleLoopAction ω.val (H .inf) fun t ↦ u (endChart .inf (-R, t)) := by
    rw [positiveEndHamiltonian_of_endSign_eq_neg_one H Puncture.endSign_inf,
      ← hωe.contractibleLoopAction_comp_neg hω₀ (hH .inf)
        fun t ↦ by simp only [endChart_add_one]]
    simp only [positiveEndChart_inf]
  rw [Puncture.sum_univ, hinf,
    positiveEndHamiltonian_of_endSign_eq_one H Puncture.endSign_zero,
    positiveEndHamiltonian_of_endSign_eq_one H Puncture.endSign_one,
    positiveEndChart_of_endSign_eq_one Puncture.endSign_zero,
    positiveEndChart_of_endSign_eq_one Puncture.endSign_one]
  ring

/-- **The energy identity on the pair of pants in a weakly exact manifold.** Under the hypotheses
of `integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub`, suppose that the
energy density of `u` is integrable over `S` and that the actions of the loops of `u` along the
circles of each end `q`, read in the positive end charts, converge to `a q`. Then the Floer energy
of `u` is `-∑_q a q` minus the integrated curvature. -/
theorem integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (hint : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    {a : Puncture → ℝ} (ha : ∀ q, Tendsto (fun R : ℝ ↦ contractibleLoopAction ω.val
      (positiveEndHamiltonian H q) fun t ↦ u (positiveEndChart q (R, t))) atTop (𝓝 (a q))) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z =
      -(∑ q, a q) - ∫ z in thricePuncturedSphereReal, ω.hamiltonianCurvature
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          z (u z) := by
  refine tendsto_nhds_unique (tendsto_setIntegral_truncation hint) <|
    ((tendsto_finsetSum _ fun q _ ↦ ha q).neg.sub (tendsto_setIntegral_truncation
      (ω.integrableOn_hamiltonianCurvature_pairOfPantsPerturbation hH hHs
        hu.continuousOn))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with R hR
  exact (hω.integral_floerEnergyDensity_truncation_eq_neg_sum_contractibleLoopAction_sub hωe hH hHs
    hu hcap hR).symm

/-- **The energy bound on the pair of pants in a weakly exact manifold.** Under the hypotheses of
`integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction`, if `|H_q| ≤ B q`
then the Floer energy of `u` is at most `-∑_q a q + ∑_q B q`: it is bounded by the asymptotic
actions and the Hamiltonians, uniformly in `u`. -/
theorem integral_floerEnergyDensity_le_neg_sum_add_sum_of_tendsto_contractibleLoopAction
    (hω : ω.IsNondegenerate) (hωe : IsWeaklyExact ω.val) (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H q)))
    {B : Puncture → ℝ} (hB : ∀ q t x, |H q t x| ≤ B q)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) u thricePuncturedSphereReal)
    (hcap : ∀ q, q ≠ .inf → ∃ s, 0 ≤ s ∧ ∃ w, IsCap I w fun t ↦ u (positiveEndChart q (s, t)))
    (hint : IntegrableOn (ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
      thricePuncturedSphereReal)
    {a : Puncture → ℝ} (ha : ∀ q, Tendsto (fun R : ℝ ↦ contractibleLoopAction ω.val
      (positiveEndHamiltonian H q) fun t ↦ u (positiveEndChart q (R, t))) atTop (𝓝 (a q))) :
    ∫ z in thricePuncturedSphereReal, ω.floerEnergyDensity
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u z ≤ -(∑ q, a q) + ∑ q, B q := by
  rw [hω.integral_floerEnergyDensity_eq_neg_sum_sub_of_tendsto_contractibleLoopAction hωe hH hHs hu
    hcap hint ha]
  linarith [neg_le_of_abs_le (ω.abs_setIntegral_hamiltonianCurvature_pairOfPantsPerturbation_le hH
    hHs hB u thricePuncturedSphereReal)]

end SmoothTwoForm.IsNondegenerate

end TauCeti
