/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.Complex.BranchLogRoot

/-!
# Holomorphic roots of quotients with a common simple zero

A holomorphic function without zeros on a simply connected open set has holomorphic `n`-th roots, by
`TauCeti.exists_differentiableOn_pow_eq`. This file extracts roots of a quotient `q / f` of two
holomorphic functions which both have a simple zero at one point and no other zero: the quotient
extends holomorphically and without zeros over the common zero.

## Main results

* `TauCeti.exists_differentiableOn_pow_mul_eq`: under these hypotheses `q = gⁿ f` for a holomorphic
  function `g` without zeros.
-/

public section

open Set

namespace TauCeti

/-- If `f` and `q` are holomorphic on a simply connected open set and have a simple zero at `ζ` and
no other zero, then `q = gⁿ f` for a holomorphic function `g` without zeros. -/
theorem exists_differentiableOn_pow_mul_eq {U : Set ℂ} (hUc : IsSimplyConnected U) (hUo : IsOpen U)
    {f q : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hq : DifferentiableOn ℂ q U) {ζ : ℂ} (hζ : ζ ∈ U)
    (hf₀ : ∀ z ∈ U, f z = 0 ↔ z = ζ) (hq₀ : ∀ z ∈ U, q z = 0 ↔ z = ζ) (hf' : deriv f ζ ≠ 0)
    (hq' : deriv q ζ ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ z ∈ U, g z ≠ 0 ∧ g z ^ n * f z = q z := by
  have hne {F : ℂ → ℂ} (hF₀ : ∀ z ∈ U, F z = 0 ↔ z = ζ) (hF' : deriv F ζ ≠ 0) :
      ∀ z ∈ U, dslope F ζ z ≠ 0 := fun z hz h ↦ by
    rcases dslope_eq_zero_iff.1 h with ⟨hzζ, h⟩ | ⟨-, h⟩
    · exact hzζ ((hF₀ z hz).1 (h ▸ (hF₀ ζ hζ).2 rfl)).symm
    · exact hF' h
  have hd {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F U) : DifferentiableOn ℂ (dslope F ζ) U :=
    (Complex.differentiableOn_dslope (hUo.mem_nhds hζ)).2 hF
  have hmul {F : ℂ → ℂ} (hF₀ : ∀ z ∈ U, F z = 0 ↔ z = ζ) (z : ℂ) :
      (z - ζ) * dslope F ζ z = F z := by
    rw [← smul_eq_mul, sub_smul_dslope, (hF₀ ζ hζ).2 rfl, sub_zero]
  have hquot (z : ℂ) (hz : z ∈ U) : dslope q ζ z / dslope f ζ z ≠ 0 :=
    div_ne_zero (hne hq₀ hq' z hz) (hne hf₀ hf' z hz)
  obtain ⟨g, hg, hgeq⟩ := exists_differentiableOn_pow_eq hUc hUo
    ((hd hq).div (hd hf) (hne hf₀ hf')) (fun ⟨z, hz, h⟩ ↦ hquot z hz h) hn
  refine ⟨g, hg, fun z hz ↦ ?_⟩
  have h : g z ^ n = dslope q ζ z / dslope f ζ z := hgeq hz
  refine ⟨fun h₀ ↦ hquot z hz (by rw [← h, h₀, zero_pow hn]), ?_⟩
  rw [h, ← hmul hf₀ z, ← hmul hq₀ z]
  field_simp [hne hf₀ hf' z hz]

end TauCeti
