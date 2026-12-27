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

For a σ-finite measure μ and 1 < p, weak Lᵖ over μ has the Grothendieck property if
weak Lᵖ has it for every σ-finite measure of the same mass on ℕ × (ℕ → ℝ).

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Theorem 6.8.
* Adapted from the author's Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.WeakLp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ] {p : ℝ}

/-- Let μ be σ-finite and 1 < p. If real weak Lᵖ is Grothendieck for every σ-finite
measure ν on ℕ × (ℕ → ℝ) with ν univ = μ univ, then it is Grothendieck for μ.
Adapted from `GM.MSp.isGrothendieck_of_standard` in the thesis formalization. -/
theorem isGrothendieck_of_nat_prod_pi_real (hp : 1 < p)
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
