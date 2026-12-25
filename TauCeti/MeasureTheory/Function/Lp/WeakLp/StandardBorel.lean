/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp.Pullback
public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Locality
import TauCeti.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Reduction of the weak Lebesgue Grothendieck property to a standard Borel model

A countable family of weak Lebesgue functions factors through one measure-preserving map.
The range of its pullback contains that family, so sequential locality applies.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 6.7 and Corollary 6.9.
* Adapted from the author's Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {p : ℝ}

/-- The Grothendieck property on the fixed standard Borel model suffices for arbitrary
sigma-finite measures. This is the last transfer step of thesis Theorem 6.8, adapted from
`GM.MSp.isGrothendieck_of_standard` in van den Bosch's formalization. -/
theorem isGrothendieck_of_pi_real (hp : 1 < p)
    (h : ∀ (ν : Measure (ℕ × (ℕ → ℝ))) [SigmaFinite ν], ν univ = μ univ →
      IsGrothendieck ℝ (WeakLp ℝ p ν)) : IsGrothendieck ℝ (WeakLp ℝ p μ) := by
  refine isGrothendieck_of_forall_seq_exists_submodule fun u ↦ ?_
  obtain ⟨T, hT, hν, hcoord⟩ := μ.exists_sigmaFinite_map_coordinate_factorization
    (fun n ↦ ⇑(toAEEqFun (u n))) (fun n ↦ (toAEEqFun (u n)).aestronglyMeasurable.aemeasurable)
  let ν := μ.map T
  let : SigmaFinite ν := hν
  have hmp : MeasurePreserving T μ ν := ⟨hT, rfl⟩
  have hmass : ν univ = μ univ := by rw [Measure.map_apply hT MeasurableSet.univ, preimage_univ]
  let I := hmp.weakLpCompMeasurePreservingₗᵢ (E := ℝ) (p := p)
  let S := LinearMap.range I.toLinearMap
  refine ⟨S, ?_, ?_⟩
  · exact I.equivRange.toContinuousLinearEquiv.isGrothendieck_iff.mp (h ν hmass)
  · intro n
    let g (y : ℕ × (ℕ → ℝ)) : ℝ := y.2 n
    have hgm : Measurable g := (measurable_pi_apply n).comp measurable_snd
    have hg : MemLorentz g (ENNReal.ofReal p) ∞ ν := by
      rw [memLorentz_iff, ← hmp.eLorentzNorm_comp hgm.aestronglyMeasurable]
      have hcoord' : (g ∘ T) =ᵐ[μ] ⇑(toAEEqFun (u n)) := hcoord n
      rw [eLorentzNorm_congr_ae hcoord']
      exact ((exists_ae_eq_iff_memLorentz hp).1 ⟨u n, Filter.EventuallyEq.rfl⟩).eLorentzNorm_lt_top
    obtain ⟨v, hv⟩ := (exists_ae_eq_iff_memLorentz hp).2 hg
    refine ⟨v, toAEEqFun_injective (AEEqFun.ext ?_)⟩
    exact (hmp.coeFn_weakLpCompMeasurePreservingₗᵢ v).trans
      ((hmp.quasiMeasurePreserving.ae_eq_comp hv).trans (hcoord n))

end TauCeti.WeakLp
