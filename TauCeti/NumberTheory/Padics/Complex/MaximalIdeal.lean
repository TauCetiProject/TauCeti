/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# The maximal ideal of the integers of `ℂ_p`

The maximal ideal of `𝓞_ℂ_[p]` is not finitely generated. This is the case `K = ℂ_[p]` of
`TauCeti.not_fg_maximalIdeal_integer`, since `ℂ_[p]` is densely normed. That theorem concerns
the closed unit ball of the norm, while `𝓞_ℂ_[p]` is cut out by the valuation of `ℂ_[p]`; the
two are the same subring. Thus the valuation ring of `ℂ_p` satisfies the non-finite-generation
condition used in almost mathematics.

We also characterize membership in the maximal ideal by `‖a‖ < 1` in `ℂ_[p]`
(`TauCeti.PadicComplexInt.mem_maximalIdeal_iff_norm_lt_one`), and record that `p` is a non-unit
as a `Fact` instance so that `PreTilt.residue 𝓞_ℂ_[p] p` is available, and likewise for the
valuation ring `𝒪[ℂ_[p]]` of the norm valuation
(`TauCeti.PadicComplexInt.fact_not_isUnit_natCast_integer`).

## References

* P. Scholze, *Perfectoid spaces*, §4, Lemma 4.2 and its proof.
-/

public section

namespace TauCeti.PadicComplexInt

open IsLocalRing
open scoped NNReal

variable (p : ℕ) [Fact p.Prime]

/-- The prime `p` lies in the maximal ideal of the ring of integers of `ℂ_p`. -/
theorem natCast_mem_maximalIdeal : (p : 𝓞_ℂ_[p]) ∈ maximalIdeal 𝓞_ℂ_[p] := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpv : Valued.v ((p : 𝓞_ℂ_[p]) : ℂ_[p]) < 1 := by
    rw [SubringClass.coe_natCast, PadicComplex.valuation_p]
    exact (div_lt_one (zero_lt_one.trans hp)).mpr hp
  exact (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v)).mpr hpv

/-- The maximal ideal of the ring of integers of `ℂ_p` is not finitely generated. -/
theorem not_fg_maximalIdeal : ¬ (maximalIdeal 𝓞_ℂ_[p]).FG := by
  intro hfg
  refine TauCeti.not_fg_maximalIdeal_integer (K := ℂ_[p]) ?_
  -- `𝓞_ℂ_[p]` is the closed unit ball of the norm, so it is the subring `Valued.integer ℂ_[p]`.
  have h : 𝓞_ℂ_[p].toSubring = _ := Subring.ext fun x ↦
    PadicComplexInt.mem_iff_norm_le_one.trans Valued.integer.mem_iff.symm
  let e : 𝓞_ℂ_[p] ≃+* _ := RingEquiv.subringCongr h
  exact map_ringEquiv_maximalIdeal e ▸ hfg.map e.toRingHom


/-- An element of `𝓞_ℂ_[p]` lies in the maximal ideal iff its norm in `ℂ_[p]` is strictly less
than `1`. -/
theorem mem_maximalIdeal_iff_norm_lt_one {p : ℕ} [Fact p.Prime] {a : 𝓞_ℂ_[p]} :
    a ∈ maximalIdeal 𝓞_ℂ_[p] ↔ ‖(a : ℂ_[p])‖ < 1 :=
  (Valuation.mem_maximalIdeal_iff (v := (PadicComplex.valued p).v)).trans <| by
    rw [← NNReal.coe_lt_coe, PadicComplex.valuation_coe, NNReal.coe_one]

/-- The prime `p` is not a unit in the ring of integers `𝓞_ℂ_[p]`. -/
instance : Fact ¬IsUnit (p : 𝓞_ℂ_[p]) :=
  ⟨(IsLocalRing.mem_maximalIdeal _).mp (natCast_mem_maximalIdeal p)⟩

section NormValuation

open scoped NormedField in
attribute [local instance high] NormedField.toValued

open scoped Valued

/-- The prime `p` is not a unit in the valuation ring `𝒪[ℂ_[p]]` of the norm valuation, the image
of `𝓞_ℂ_[p]` under `PadicComplexInt.integerEquiv`. -/
instance fact_not_isUnit_natCast_integer : Fact ¬IsUnit (p : 𝒪[ℂ_[p]]) :=
  ⟨fun h ↦ (Fact.out : ¬IsUnit (p : 𝓞_ℂ_[p]))
    (by simpa only [map_natCast] using h.map (PadicComplexInt.integerEquiv p).symm.toRingHom)⟩

end NormValuation

end TauCeti.PadicComplexInt
