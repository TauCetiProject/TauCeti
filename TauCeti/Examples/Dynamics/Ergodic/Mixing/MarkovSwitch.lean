/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Factor
public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Stationary
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Worked example: the Markov chain that always switches state

The Markov kernel `TauCeti.Probability.cycleKernel 2` on two states always switches state, and
the uniform law `π` on `Fin 2` is invariant for it. Its stationary path law
`markovChainLaw π (cycleKernel 2)` is carried by the two alternating paths
`k ↦ x + k`, each with mass `1/2`: the chain is the two-point periodic chain.

The one-sided shift on this law is ergodic (`TauCeti.Examples.MarkovSwitch.ergodic_shift`), as a
factor of the ergodic rotation `x ↦ x + 1` of `Fin 2` through the trajectory map. It is not mixing
(`TauCeti.Examples.MarkovSwitch.not_isMixingOfOrder_one_shift`): for `A = {x | x 0 = 0}` the
correlation `μ.real (A ∩ shift^[n] ⁻¹' A)` is `1/2` for even `n` and `0` for odd `n`
(`TauCeti.Examples.MarkovSwitch.measureReal_inter_preimage_shift_iterate`), with no limit, while
mixing would force the limit `μ.real A * μ.real A = 1/4`.

This is the stationary Markov shift Check of ClassicalErgodicTheory §0.3 in the Tau Ceti roadmap.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set TauCeti TauCeti.Probability
open scoped Fin.NatCast

namespace TauCeti.Examples.MarkovSwitch

/-- The uniform law on the two states. -/
noncomputable abbrev unif : Measure (Fin 2) :=
  uniformOn univ

/-- The stationary path law of the switching chain. -/
noncomputable abbrev pathLaw : Measure (ℕ → Fin 2) :=
  markovChainLaw unif (cycleKernel 2)

/-- The periodic trajectory `k ↦ x + k` of the switching chain started at `x`. -/
def traj (x : Fin 2) (k : ℕ) : Fin 2 :=
  x + (k : Fin 2)

theorem measurable_traj : Measurable traj :=
  measurable_pi_iff.2 fun _ ↦ measurable_of_countable _

/-- Each state has mass `1/2` under the uniform law. -/
theorem unif_singleton (x : Fin 2) : unif {x} = 1 / 2 := by
  simp [unif, uniformOn_univ]

/-- The path law of the switching chain is the image of the uniform law under the trajectory
map. -/
theorem pathLaw_eq_map : pathLaw = unif.map traj :=
  markovChainLaw_cycleKernel 2 unif

/-- The trajectory map turns the rotation `x ↦ x + 1` into the shift. -/
theorem shift_traj (x : Fin 2) : shift (Fin 2) (traj x) = traj (x + 1) := by
  funext k
  simp only [shift_apply, traj, Nat.cast_add, Nat.cast_one]
  abel

/-- The rotation `x ↦ x + 1` of two equiprobable states is ergodic. -/
theorem ergodic_add_one : Ergodic (fun x : Fin 2 ↦ x + 1) unif := by
  have hmp : MeasurePreserving (fun x : Fin 2 ↦ x + 1) unif unif := by
    refine ⟨measurable_of_countable _, Measure.ext_iff_singleton.mpr fun b ↦ ?_⟩
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton b),
      show (fun x : Fin 2 ↦ x + 1) ⁻¹' {b} = {b - 1} by
        ext c
        simp only [mem_preimage, mem_singleton_iff]
        exact eq_sub_iff_add_eq.symm,
      unif_singleton, unif_singleton]
  refine ⟨hmp, ⟨fun s _ hs ↦ ?_⟩⟩
  -- every state has positive mass, so `hs` holds at every state
  have hstep : ∀ x : Fin 2, x + 1 ∈ s ↔ x ∈ s := fun x ↦
    ae_iff_of_countable.1 hs x (by rw [unif_singleton]; norm_num)
  have hconst : ∀ x : Fin 2, x ∈ s ↔ (0 : Fin 2) ∈ s := fun x ↦ by
    fin_cases x
    · exact Iff.rfl
    · simpa using hstep 0
  have hs₀ : s = univ ∨ s = ∅ := by
    by_cases h0 : (0 : Fin 2) ∈ s
    · exact .inl (eq_univ_of_forall fun x ↦ (hconst x).2 h0)
    · exact .inr (eq_empty_of_forall_notMem fun x hx ↦ h0 ((hconst x).1 hx))
  rcases hs₀ with rfl | rfl <;> exact Filter.EventuallyConst.const _

/-- The trajectory map is a factor map from the rotation of `Fin 2` onto the shift on the path
law. -/
theorem isFactorMap_traj : IsFactorMap traj (fun x : Fin 2 ↦ x + 1) (shift (Fin 2)) unif pathLaw :=
  IsFactorMap.of_semiconj ⟨measurable_traj, pathLaw_eq_map.symm⟩ fun x ↦ (shift_traj x).symm

/-- **Check.** The shift on the stationary path law of the switching chain is ergodic. -/
theorem ergodic_shift : Ergodic (shift (Fin 2)) pathLaw :=
  isFactorMap_traj.ergodic ergodic_add_one measurable_shift

/-- The correlation of `A = {x | x 0 = 0}` with its preimage under `shift^[n]` is `1/2` for even
`n` and `0` for odd `n`. -/
theorem measureReal_inter_preimage_shift_iterate (n : ℕ) :
    pathLaw.real ({x | x 0 = 0} ∩ (shift (Fin 2))^[n] ⁻¹' {x | x 0 = 0}) =
      if Even n then 1 / 2 else 0 := by
  have hA : MeasurableSet ({x | x 0 = 0} ∩ (shift (Fin 2))^[n] ⁻¹' {x | x 0 = 0} :
      Set (ℕ → Fin 2)) :=
    (measurable_pi_apply 0 (measurableSet_singleton 0)).inter
      (measurable_shift.iterate n (measurable_pi_apply 0 (measurableSet_singleton 0)))
  rw [pathLaw_eq_map, map_measureReal_apply measurable_traj hA]
  have hpre : traj ⁻¹' ({x | x 0 = 0} ∩ (shift (Fin 2))^[n] ⁻¹' {x | x 0 = 0}) =
      {x | x = 0 ∧ (n : Fin 2) = 0} := by
    ext x
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, shift_iterate_apply, traj,
      Nat.cast_zero, add_zero, zero_add]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simpa using h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, by simpa using h⟩
  rw [hpre]
  by_cases hn : Even n
  · have h2 : (n : Fin 2) = 0 := Fin.natCast_eq_zero.2 (even_iff_two_dvd.1 hn)
    simp only [h2, and_true, ofPred_eq_eq_singleton, hn, ite_true, Measure.real, unif_singleton]
    norm_num
  · have h2 : (n : Fin 2) ≠ 0 := by
      rw [Ne, Fin.natCast_eq_zero]
      exact fun h ↦ hn (even_iff_two_dvd.2 h)
    simp [h2, hn]

/-- **Check.** The shift on the stationary path law of the switching chain is not mixing: the
correlation of `{x | x 0 = 0}` with itself does not converge to `1/4`. -/
theorem not_isMixingOfOrder_one_shift : ¬ IsMixingOfOrder (shift (Fin 2)) pathLaw 1 := by
  intro h
  have hA : MeasurableSet {x : ℕ → Fin 2 | x 0 = 0} :=
    measurable_pi_apply 0 (measurableSet_singleton 0)
  have hmix := mixingAlong_iterateMulAct_iff.1 (isMixingOfOrder_one_iff.1 h).2 hA hA
  have heven := hmix.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hconst : (fun n : ℕ ↦ pathLaw.real ({x | x 0 = 0} ∩
      (shift (Fin 2))^[2 * n] ⁻¹' {x | x 0 = 0})) = fun _ ↦ 1 / 2 := by
    funext n
    have h := measureReal_inter_preimage_shift_iterate (2 * n)
    simpa only [even_two_mul n, ite_true] using h
  have hA2 : pathLaw.real {x : ℕ → Fin 2 | x 0 = 0} = 1 / 2 := by
    simpa using measureReal_inter_preimage_shift_iterate 0
  have := tendsto_nhds_unique (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    (show Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 (pathLaw.real {x : ℕ → Fin 2 | x 0 = 0} *
      pathLaw.real {x : ℕ → Fin 2 | x 0 = 0})) from hconst ▸ heven)
  rw [hA2] at this
  norm_num at this

end TauCeti.Examples.MarkovSwitch
