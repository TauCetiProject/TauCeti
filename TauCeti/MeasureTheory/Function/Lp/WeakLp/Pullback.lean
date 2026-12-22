/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.WeakLp.Basic
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

/-!
# Pullback on weak Lebesgue spaces

For `1 < p`, composition with a measure-preserving map is a linear isometry on weak
`Lᵖ` with its interpolation norm. An isomorphism modulo null sets thus induces a linear
isometric equivalence. The measure spaces need not be finite or atomless.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 6.7 and Corollary 6.9.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* Adapted from the author's Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/tree/d21e468561467f1c8944006c718fea52ce016e4b>
-/

public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace TauCeti.WeakLp

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
  {T : α → β} (hT : MeasurePreserving T μ ν)

include hT

private theorem memLorentz_pullback (hp : 1 < p) (u : WeakLp E p ν) :
    MemLorentz (⇑(toAEEqFun u) ∘ T) (ENNReal.ofReal p) ∞ μ := by
  rw [memLorentz_iff, eLorentzNorm_comp_measurePreserving hT
    (toAEEqFun u).aestronglyMeasurable]
  exact ((exists_ae_eq_iff_memLorentz hp).1 ⟨u, Filter.EventuallyEq.rfl⟩).eLorentzNorm_lt_top

/-- Pullback along a measure-preserving map is a linear isometry on weak `Lᵖ`. -/
def compMeasurePreserving (hp : 1 < p) : WeakLp E p ν →ₗᵢ[ℝ] WeakLp E p μ := by
  let P (u : WeakLp E p ν) := (memLorentz_pullback hT hp u).toWeakLp hp
  have hP (u : WeakLp E p ν) : ⇑(toAEEqFun (P u)) =ᵐ[μ] (toAEEqFun u) ∘ T :=
    (memLorentz_pullback hT hp u).coeFn_toWeakLp hp
  refine { toLinearMap := { toFun := P, map_add' := ?_, map_smul' := ?_ }, norm_map' := ?_ }
  · intro u v
    apply toAEEqFun_injective
    rw [map_add]
    apply AEEqFun.ext
    filter_upwards [hP (u + v), hP u, hP v, AEEqFun.coeFn_add (toAEEqFun (P u)) (toAEEqFun (P v)),
      hT.quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_add (toAEEqFun u) (toAEEqFun v))]
      with x huv hu hv hxy hTxy
    simp only [Function.comp_apply] at huv hu hv hTxy
    rw [hxy, huv, map_add, hTxy]
    exact congrArg₂ (· + ·) hu.symm hv.symm
  · intro c u
    apply toAEEqFun_injective
    rw [map_smul, RingHom.id_apply]
    apply AEEqFun.ext
    filter_upwards [hP (c • u), hP u, AEEqFun.coeFn_smul c (toAEEqFun (P u)),
      hT.quasiMeasurePreserving.ae_eq_comp (AEEqFun.coeFn_smul c (toAEEqFun u))]
      with x hcu hu hxy hTxy
    simp only [Function.comp_apply] at hcu hu hTxy
    rw [hxy, hcu, map_smul, hTxy]
    exact congrArg (c • ·) hu.symm
  · intro u
    have he : ‖P u‖ₑ = ‖u‖ₑ := by
      simp only [eNorm_eq_iSup_integratedDecreasingRearrangement,
        Measure.integratedDecreasingRearrangement_apply]
      have hae : (fun x ↦ ‖toAEEqFun (P u) x‖ₑ) =ᵐ[μ]
          (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) :=
        (hP u).mono fun _ hx ↦ congrArg (fun y ↦ ‖y‖ₑ) hx
      rw [μ.decreasingRearrangement_congr_ae hae]
      have hcomp : μ.decreasingRearrangement (fun x ↦ ‖toAEEqFun u (T x)‖ₑ) =
          ν.decreasingRearrangement (fun y ↦ ‖toAEEqFun u y‖ₑ) :=
        μ.decreasingRearrangement_comp_measurePreserving hT
          (toAEEqFun u).aestronglyMeasurable.eNorm
      rw [hcomp]
    simpa using congrArg ENNReal.toReal he

/-- The pullback isometry is given by composition almost everywhere. -/
theorem coeFn_compMeasurePreserving (hp : 1 < p) (u : WeakLp E p ν) :
    ⇑(toAEEqFun (compMeasurePreserving hT hp u)) =ᵐ[μ] (toAEEqFun u) ∘ T :=
  (memLorentz_pullback hT hp u).coeFn_toWeakLp hp

omit hT

/-- Pulling back twice along almost everywhere inverse maps recovers the original element. -/
theorem compMeasurePreserving_comp_inverse (hp : 1 < p) {U : β → α}
    (hT : MeasurePreserving T μ ν) (hU : MeasurePreserving U ν μ)
    (hinv : U ∘ T =ᵐ[μ] id) (u : WeakLp E p μ) :
    compMeasurePreserving hT hp (compMeasurePreserving hU hp u) = u := by
  apply toAEEqFun_injective
  apply AEEqFun.ext
  exact (coeFn_compMeasurePreserving hT hp _).trans
    ((hT.quasiMeasurePreserving.ae_eq_comp (coeFn_compMeasurePreserving hU hp u)).trans
      (hinv.mono fun _ hx ↦ congrArg (⇑(toAEEqFun u)) hx))

/-- A mod-zero isomorphism of measure spaces induces an isometric equivalence of weak `Lᵖ`. -/
def linearIsometryEquivOfMod0MeasureIso (hp : 1 < p)
    (e : Mod0MeasureIso α β μ ν) : WeakLp E p μ ≃ₗᵢ[ℝ] WeakLp E p ν := by
  let L : WeakLp E p μ →ₗᵢ[ℝ] WeakLp E p ν := compMeasurePreserving e.measurePreserving_invFun hp
  have hL : Function.Surjective L := by
    intro v
    let u : WeakLp E p μ := compMeasurePreserving e.measurePreserving hp v
    refine ⟨u, ?_⟩
    exact compMeasurePreserving_comp_inverse (E := E) (p := p) hp e.measurePreserving_invFun
      e.measurePreserving e.right_inv_ae v
  exact LinearIsometryEquiv.ofSurjective L hL

end TauCeti.WeakLp
