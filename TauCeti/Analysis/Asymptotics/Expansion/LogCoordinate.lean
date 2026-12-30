/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import TauCeti.Analysis.Asymptotics.Expansion.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic

/-!
# Expansions at infinity in the logarithmic coordinate

An expansion of a multivalued function in inverse powers of `z`, in a sector wider than the
principal sheet, is stated in the logarithmic coordinate `w` of `z = e^w`, as `Re w → +∞`: the
scale is `e^{−kw}`. This file pulls such an expansion back along the principal logarithm to an
expansion in the powers `z^{−k}` as `z → ∞`.

## Main results

* `Asymptotics.HasAsymptoticExpansion.comp_log`: an expansion of `F` in the scale `e^{−kw}`, as
  `Re w → +∞` in a set `S`, gives the expansion of `F (log z)` in the scale `z^{−k}`, as `z → ∞` in
  a set that `log` maps into `S`.
-/

public section

open Filter

namespace Asymptotics

/-- An expansion `F(w) ∼ ∑ e^{−kw} c_k` as `Re w → +∞` in `S` gives `F(log z) ∼ ∑ z^{−k} c_k` as
`z → ∞` in `T`, for the principal logarithm, when `log` maps `T` into `S`. -/
theorem HasAsymptoticExpansion.comp_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : Set ℂ} {c : ℕ → E} {F : ℂ → E}
    (hF : HasAsymptoticExpansion (comap Complex.re atTop ⊓ 𝓟 S)
      (fun k w => Complex.exp (-(k * w))) c F) (hST : Set.MapsTo Complex.log T S) :
    HasAsymptoticExpansion (Bornology.cobounded ℂ ⊓ 𝓟 T) (fun k z => (z ^ k)⁻¹) c
      fun z => F (Complex.log z) := by
  refine (hF.comp_tendsto (Complex.tendsto_log_cobounded.inf
    (tendsto_principal_principal.2 hST))).congr_scale fun k => ?_
  filter_upwards [mem_inf_of_left (Bornology.eventually_ne_cobounded 0)] with z hz
  rw [Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log hz]

end Asymptotics
