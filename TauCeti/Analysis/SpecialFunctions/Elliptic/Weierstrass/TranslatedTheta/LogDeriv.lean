/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv

/-!
# Logarithmic derivatives of translated theta

For any period pair `L : PeriodPair`, non-period translate `t ∉ L.lattice`, and point `z` with
`z + t ∉ L.lattice`:
* `PeriodPair.logDeriv_translatedTheta`:
  `θ' / θ (z) = σ_red' / σ_red (z + t) - π conj(t) / area(ℂ/Λ)`.
* `PeriodPair.hasDerivAt_logDeriv_translatedTheta`: `(θ' / θ)'(z) = -℘(z + t) - L.sigmaCorrection`.
* `PeriodPair.deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta`: for a second
  point `w` with `w + t ∉ L.lattice`, `(θ' / θ)'(w) - (θ' / θ)'(z) = ℘(z + t) - ℘(w + t)`;
  subtracting the two second logarithmic derivatives cancels `L.sigmaCorrection`.

## Provenance

Adapted and generalized from `New.CMLattice.derivative_derivative_negLogTheta` in
`grh/src/Lib/CM/Integrality/LogTheta.lean` in `grh-lean` (https://github.com/lsernau/grh-lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
any `PeriodPair`, any `t ∉ L.lattice`, and any pair of evaluation points.
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the logarithmic derivative of `L.translatedTheta t` at `z` is
that of `L.reducedSigma` at `z + t`, shifted by the constant `-π conj(t) / area(ℂ/Λ)` coming
from the exponential factor. -/
theorem logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) z =
      logDeriv L.reducedSigma (z + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t := by
  set c : ℂ := -(↑π / ↑(ZLattice.covolume L.lattice) * conj t)
  have hfun : L.translatedTheta t =
      fun x ↦ exp (c * x) * ((L.reducedSigma t)⁻¹ * L.reducedSigma (x + t)) := by
    ext x
    simp only [L.translatedTheta_def, ZLattice.form_sigmaSignData_apply, c, div_eq_inv_mul]
    ring_nf
  have hσt : (L.reducedSigma t)⁻¹ ≠ 0 := inv_ne_zero (mt L.reducedSigma_eq_zero_iff.mp ht)
  rw [hfun, TauCeti.logDeriv_cexp_mul (L := fun x ↦ c * x)
      (g := fun x ↦ (L.reducedSigma t)⁻¹ * L.reducedSigma (x + t))
      (mul_ne_zero hσt (mt L.reducedSigma_eq_zero_iff.mp hzt)) (by fun_prop) (by fun_prop),
    deriv_const_mul_id, logDeriv_const_mul _ _ hσt, logDeriv_apply, deriv_comp_add_const,
    ← logDeriv_apply]
  ring

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the second logarithmic derivative of `L.translatedTheta t` is
`-℘[L] (z + t) - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv (L.translatedTheta t)) (-℘[L] (z + t) - L.sigmaCorrection) z := by
  have hd : HasDerivAt
      (fun w ↦ logDeriv L.reducedSigma (w + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t)
      (-℘[L] (z + t) - L.sigmaCorrection) z := by
    simpa only [zero_add] using
      ((L.hasDerivAt_logDeriv_reducedSigma hzt).comp_add_const z t).sub_const _
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  filter_upwards [hopen.mem_nhds hzt] with w hw using L.logDeriv_translatedTheta ht hw

/-- For `t ∉ Λ`, `w + t ∉ Λ` and `z + t ∉ Λ`,
`(θ' / θ)'(w) - (θ' / θ)'(z) = ℘(z + t) - ℘(w + t)`: the constant `L.sigmaCorrection` cancels. -/
theorem deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta {t w z : ℂ}
    (ht : t ∉ L.lattice) (hwt : w + t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) w - deriv (logDeriv (L.translatedTheta t)) z =
      ℘[L] (z + t) - ℘[L] (w + t) := by
  rw [(L.hasDerivAt_logDeriv_translatedTheta ht hwt).deriv,
    (L.hasDerivAt_logDeriv_translatedTheta ht hzt).deriv]
  ring

end PeriodPair
