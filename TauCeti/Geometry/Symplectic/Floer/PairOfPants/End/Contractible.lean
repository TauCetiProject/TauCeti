/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
public import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Basic
import TauCeti.Algebra.Order.ToIntervalMod
import TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.PairOfPants
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.CoreChart.GluedDisc
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Annulus
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Reversal
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.Smooth

/-!
# Contractible ends of a pair of pants

Let `u` be a smooth map of the pair of pants `S = ℂ ∖ {0, 1}` into a manifold `M`. All three ends
are read in the positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`). If the loops
`u(φ'_q(s, ·))` along the two input ends are contractible, that is, have a cap
(`TauCeti.IsCap`), then so are the loops along the output end: discs bounding the two input loops,
which touch at the point `1/2`, are glued along `u` to a disc bounding the output loop. The loops
along an input end are contractible as soon as they converge to a contractible loop.

## Main results

* `TauCeti.Floer.exists_isLoopCylinder_input`: discs bounding the two input loops at height `0`,
  with a common centre and a common seam.
* `TauCeti.Floer.exists_isCap_comp_positiveEndChart_of_tendsto`: an input end converging to a
  contractible loop has contractible loops.
* `TauCeti.Floer.exists_isCap_comp_positiveEndChart`: every end loop of a smooth pair of pants with
  contractible input loops has a cap.
-/

public section

open Set Real Function Manifold Filter TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.Floer

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] {u : ℝ × ℝ → M}
  [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]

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
  refine exists_isSmoothBasedCap_iff.2 ⟨hw₀.homotopic_refl (pairOfPantsInputLoop_apply _ _),
    fun t ↦ u (endChart q (0, t)), ?_,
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
theorem exists_isLoopCylinder_input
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
      (hw.homotopic_refl fun _ ↦ rfl))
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

end TauCeti.Floer
