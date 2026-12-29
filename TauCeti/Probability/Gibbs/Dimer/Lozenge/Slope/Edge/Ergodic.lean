/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Slope.Edge.Basic
public import TauCeti.Probability.Gibbs.Dimer.Lozenge.Symmetry
import TauCeti.Probability.Ergodic.Bernoulli.Block
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Ergodic.Bernoulli.TwoSided

/-!
# Two ergodic Gibbs measures at each non-corner slope of the boundary

At every point of the boundary of the slope triangle other than its three corners there are two
distinct ergodic invariant lozenge Gibbs measures of that slope
(`TauCeti.two_ergodicGibbs_of_slopeEdge`).

On the edge `t = 0`, for `0 < s < 1`, the Bernoulli measure `Bern(s)^{⊗ℤ}` and the
phase-randomised block measure `β_s` (`TauCeti.phaseBlockBernoulli`) are distinct ergodic
`σ`-invariant measures on `ℤ → Bool` of density `s`, and the row code bijection
`TauCeti.slopeEdge_ergodicGibbs_equiv` carries them back to two distinct ergodic invariant lozenge
Gibbs measures of slope `(s, 0)` (`TauCeti.twoErgodicGibbsOfSlope_mk_zero`). The rotation `ρ`
preserves `𝒢_inv`, ergodicity and distinctness, and turns the slope `(s, t)` into
`(1 − s − t, s)` (`TauCeti.TwoErgodicGibbsOfSlope.rot`), so it carries the edge
`t = 0` to the edge `s + t = 1`, and that one to the edge `s = 0`.

## References

* V. Gorin, *Lectures on random lozenge tilings*, Cambridge Stud. Adv. Math. 193 (2021): the
  boundary points of the slope triangle other than its corners are extreme slopes.
* S. Sheffield, *Random surfaces*, Astérisque 304 (2005), Theorem 9.5.1.
* R. Kenyon, *Lectures on dimers*, IAS/Park City Math. Ser. 16 (2009), Exercise 13.
-/

public section

noncomputable section

open MeasureTheory Set SymbolicDynamics.FullShift ProbabilityTheory unitInterval

namespace TauCeti

/-- There are two distinct ergodic invariant lozenge Gibbs measures of slope `p`. -/
def TwoErgodicGibbsOfSlope (p : ℝ × ℝ) : Prop :=
  ∃ μ₁ ∈ lozengeGibbsInvariant, ∃ μ₂ ∈ lozengeGibbsInvariant, μ₁ ≠ μ₂ ∧
    ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₁ ∧ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₂ ∧
    lozengeSlope μ₁ = p ∧ lozengeSlope μ₂ = p

theorem twoErgodicGibbsOfSlope_def (p : ℝ × ℝ) :
    TwoErgodicGibbsOfSlope p ↔
      ∃ μ₁ ∈ lozengeGibbsInvariant, ∃ μ₂ ∈ lozengeGibbsInvariant, μ₁ ≠ μ₂ ∧
        ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₁ ∧ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₂ ∧
        lozengeSlope μ₁ = p ∧ lozengeSlope μ₂ = p :=
  Iff.rfl

/-- For `0 < s < 1` there are two distinct ergodic invariant lozenge Gibbs measures of slope
`(s, 0)`: the preimages under the row code of `Bern(s)^{⊗ℤ}` and of `β_s`. -/
theorem twoErgodicGibbsOfSlope_mk_zero {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    TwoErgodicGibbsOfSlope (s, 0) := by
  obtain ⟨p, rfl⟩ : ∃ p : I, (p : ℝ) = s := ⟨⟨s, h0.le, h1.le⟩, Subtype.coe_mk _ _⟩
  obtain ⟨hbij, herg⟩ := slopeEdge_ergodicGibbs_equiv p
  have hB := Measure.ergodic_shift_neg_one_infinitePi_const (A := Bool) Ber(true, false, p)
  have hβ := ergodic_shift_neg_one_phaseBlockBernoulli p
  -- `hbij.surjOn` takes the target measure as a strict-implicit argument; each `show` names it.
  obtain ⟨μ₁, hμ₁, hν₁⟩ := hbij.surjOn
    (show (Measure.infinitePi fun _ : ℤ => Ber(true, false, p)) ∈ _ by
      rw [mem_ofPred_eq]
      exact ⟨inferInstance, hB.toMeasurePreserving,
        Probability.measureReal_infinitePi_bernoulliMeasure_eval_eq_true (fun _ ↦ p) 0⟩)
  obtain ⟨μ₂, hμ₂, hν₂⟩ := hbij.surjOn
    (show phaseBlockBernoulli p ∈ _ by
      rw [mem_ofPred_eq]
      exact ⟨inferInstance, hβ.toMeasurePreserving, phaseBlockBernoulli_real_apply_eq_true p 0⟩)
  beta_reduce at hν₁ hν₂
  refine ⟨μ₁, hμ₁.1, μ₂, hμ₂.1, fun h => ?_, (herg μ₁ hμ₁.1 hμ₁.2).2 ?_,
    (herg μ₂ hμ₂.1 hμ₂.2).2 ?_, hμ₁.2, hμ₂.2⟩
  · exact phaseBlockBernoulli_ne_infinitePi_bernoulli p h0.ne' h1.ne (hν₂.symm.trans (h ▸ hν₁))
  · rwa [hν₁]
  · rwa [hν₂]

/-- **The rotation carries the slope `(s, t)` to `(1 − s − t, s)`.** If there are two distinct
ergodic invariant lozenge Gibbs measures of slope `(s, t)`, their images under `ρ` are two of
slope `(1 − s − t, s)`. -/
theorem TwoErgodicGibbsOfSlope.rot {p : ℝ × ℝ} (h : TwoErgodicGibbsOfSlope p) :
    TwoErgodicGibbsOfSlope (1 - p.1 - p.2, p.1) := by
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, hne, he₁, he₂, hs₁, hs₂⟩ := h
  have hslope : ∀ μ ∈ lozengeGibbsInvariant, lozengeSlope μ = p →
      lozengeSlope (μ.map (edgePermConfig TriEdge.rot)) = (1 - p.1 - p.2, p.1) := by
    intro μ hμ hs
    obtain ⟨hG, hinv⟩ := mem_lozengeGibbsInvariant_iff.1 hμ
    have := hG.isProbabilityMeasure
    rw [lozengeSlope_map_edgePermConfig_rot hG.ae_isTiling, hs]
  refine ⟨_, map_edgePermConfig_rot_mem_lozengeGibbsInvariant hμ₁, _,
    map_edgePermConfig_rot_mem_lozengeGibbsInvariant hμ₂, fun h => hne ?_,
    ergodicVAdd_map_edgePermConfig_rot he₁, ergodicVAdd_map_edgePermConfig_rot he₂,
    hslope μ₁ hμ₁ hs₁, hslope μ₂ hμ₂ hs₂⟩
  rw [← (edgePermConfig TriEdge.rot).map_symm_map (μ := μ₁),
    ← (edgePermConfig TriEdge.rot).map_symm_map (μ := μ₂), h]

/-- **Non-uniqueness on the boundary of the slope triangle.** At every point of the three open
edges of the slope triangle there are two distinct ergodic invariant lozenge Gibbs measures of that
slope. -/
theorem two_ergodicGibbs_of_slopeEdge (s t : ℝ)
    (h : (0 < s ∧ s < 1 ∧ t = 0) ∨ (s = 0 ∧ 0 < t ∧ t < 1) ∨ (0 < s ∧ 0 < t ∧ s + t = 1)) :
    ∃ μ₁ ∈ lozengeGibbsInvariant, ∃ μ₂ ∈ lozengeGibbsInvariant, μ₁ ≠ μ₂ ∧
      ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₁ ∧ ErgodicVAdd (ℤ × ℤ) (TriEdge → Bool) μ₂ ∧
      lozengeSlope μ₁ = (s, t) ∧ lozengeSlope μ₂ = (s, t) := by
  rw [← twoErgodicGibbsOfSlope_def]
  rcases h with ⟨h0, h1, rfl⟩ | ⟨rfl, h0, h1⟩ | ⟨h0, h1, hst⟩
  · exact twoErgodicGibbsOfSlope_mk_zero h0 h1
  · -- `(1 − t, 0) ↦ (t, 1 − t) ↦ (0, t)`.
    have := (twoErgodicGibbsOfSlope_mk_zero (s := 1 - t) (by linarith) (by linarith)).rot.rot
    convert this using 2 <;> simp
  · -- `(t, 0) ↦ (1 − t, t) = (s, t)`.
    have := (twoErgodicGibbsOfSlope_mk_zero (s := t) h1 (by linarith)).rot
    convert this using 2
    linarith

end TauCeti
