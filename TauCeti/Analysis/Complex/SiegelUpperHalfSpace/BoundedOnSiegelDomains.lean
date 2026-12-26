/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Functions bounded on Siegel domains

A function `f` on the Siegel upper half space `H_g` is **bounded on Siegel domains** if, for every
`c > 0`, it is bounded on `{Ω ∈ H_g : Im Ω ≥ c · 1}`. This is the growth condition at the cusps
imposed on Siegel modular forms, as boundedness at `i∞` is for modular forms on the upper half
plane. The functions bounded on Siegel domains are closed under sums, scalar multiples and
products through continuous bilinear maps.

## Main definitions

* `TauCeti.SiegelUpperHalfSpace.IsBoundedOnSiegelDomains f`: `f` is bounded on every
  `{Ω : Im Ω ≥ c · 1}`, `c > 0`.

## Main results

* `TauCeti.SiegelUpperHalfSpace.isBoundedOnSiegelDomains_iff`: the characterisation by explicit
  norm bounds.
* `TauCeti.SiegelUpperHalfSpace.IsBoundedOnSiegelDomains.clm_apply₂`: products through a
  continuous bilinear map.

## References

* G. van der Geer, *Siegel modular forms and their applications*, in *The 1-2-3 of modular
  forms*, Springer (2008), §§3–4.
-/

public section

namespace TauCeti

variable {g : ℕ}

namespace SiegelUpperHalfSpace

variable {V : Type*} [SeminormedAddCommGroup V]

/-- A function on the Siegel upper half space is **bounded on Siegel domains** if, for every
`c > 0`, it is bounded on `{Ω ∈ H_g : Im Ω ≥ c · 1}`, the points whose imaginary part dominates
`c · 1` in the Loewner order (`TauCeti.SiegelUpperHalfSpace.isBoundedOnSiegelDomains_iff`). -/
def IsBoundedOnSiegelDomains (f : SiegelUpperHalfSpace g → V) : Prop :=
  ∀ c : ℝ, 0 < c → Filter.BoundedAtFilter (Filter.principal {Ω : SiegelUpperHalfSpace g |
    ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im - c • 1).PosSemidef}) f

/-- A function is bounded on Siegel domains if and only if, for every `c > 0`, its norm is
bounded on `{Ω ∈ H_g : Im Ω ≥ c · 1}`. -/
theorem isBoundedOnSiegelDomains_iff {f : SiegelUpperHalfSpace g → V} :
    IsBoundedOnSiegelDomains f ↔ ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ Ω : SiegelUpperHalfSpace g,
      ((Ω : Matrix (Fin g) (Fin g) ℂ).map Complex.im - c • 1).PosSemidef → ‖f Ω‖ ≤ C := by
  simp [IsBoundedOnSiegelDomains, Filter.BoundedAtFilter, Asymptotics.isBigO_principal]

/-- Constant functions are bounded on Siegel domains. -/
theorem isBoundedOnSiegelDomains_const (v : V) :
    IsBoundedOnSiegelDomains fun _ : SiegelUpperHalfSpace g ↦ v :=
  fun _ _ ↦ Filter.const_boundedAtFilter _ v

/-- The zero function is bounded on Siegel domains. -/
theorem isBoundedOnSiegelDomains_zero :
    IsBoundedOnSiegelDomains (0 : SiegelUpperHalfSpace g → V) :=
  isBoundedOnSiegelDomains_const 0

variable {f h : SiegelUpperHalfSpace g → V}

/-- A sum of functions bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.add (hf : IsBoundedOnSiegelDomains f)
    (hh : IsBoundedOnSiegelDomains h) : IsBoundedOnSiegelDomains (f + h) :=
  fun c hc ↦ (hf c hc).add (hh c hc)

/-- The negative of a function bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.neg (hf : IsBoundedOnSiegelDomains f) :
    IsBoundedOnSiegelDomains (-f) :=
  fun c hc ↦ (hf c hc).neg

/-- A difference of functions bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.sub (hf : IsBoundedOnSiegelDomains f)
    (hh : IsBoundedOnSiegelDomains h) : IsBoundedOnSiegelDomains (f - h) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

/-- A scalar multiple of a function bounded on Siegel domains is bounded on Siegel domains. -/
theorem IsBoundedOnSiegelDomains.const_smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 V]
    [IsBoundedSMul 𝕜 V] (hf : IsBoundedOnSiegelDomains f) (a : 𝕜) :
    IsBoundedOnSiegelDomains (a • f) :=
  fun c hc ↦ (hf c hc).smul a

/-- The image of functions bounded on Siegel domains under a continuous bilinear map is bounded on
Siegel domains. -/
theorem IsBoundedOnSiegelDomains.clm_apply₂ {𝕜 W U : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 V] [SeminormedAddCommGroup W] [NormedSpace 𝕜 W] [SeminormedAddCommGroup U]
    [NormedSpace 𝕜 U] {h : SiegelUpperHalfSpace g → W} (hf : IsBoundedOnSiegelDomains f)
    (B : V →L[𝕜] W →L[𝕜] U) (hh : IsBoundedOnSiegelDomains h) :
    IsBoundedOnSiegelDomains fun Ω ↦ B (f Ω) (h Ω) := fun c hc ↦
  B.isBoundedBilinearMap.isBigO_comp.trans
    (((hf c hc).norm_left.mul (hh c hc).norm_left).congr_right fun _ ↦ mul_one 1)

end SiegelUpperHalfSpace

end TauCeti
