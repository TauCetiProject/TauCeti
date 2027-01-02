/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic

/-!
# Restricting the parameters of a weakly parametric symbol

A weakly parameter-dependent symbol `a(x, ξ, r)` on an open set `R` of reciprocal spectral
parameters (`TauCeti.WeakParameterSymbol`) restricts to every smaller open set `R' ⊆ R`: the
estimates are uniform in `r ∈ R`, hence in `r ∈ R'`. The orders do not change. Symbols given on
different parameter sets, such as the local resolvent parametrices in the charts of an atlas, are
compared and added on the intersection of these sets.

## Main definitions

* `TauCeti.WeakParameterSymbol.restrict`: the restriction to a smaller open set of parameters, as a
  linear map. Restrictions compose (`TauCeti.WeakParameterSymbol.restrict_restrict`), and
  restricting to the same set does nothing (`TauCeti.WeakParameterSymbol.restrict_self`).

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1.
-/

public section

noncomputable section

open TopologicalSpace
open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R R' : Opens ℂ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {d m : ℝ}

/-- **Restricting the parameters.** The restriction of a weakly parameter-dependent symbol on `R` to
a smaller open set `R'` of parameters, extended by `0` off `R'`. -/
def restrict (h : R' ≤ R) :
    WeakParameterSymbol n R V W d m →ₗ[ℂ] WeakParameterSymbol n R' V W d m where
  toFun a := ofIteratedDerivSymbolOn a.coefficient
    (fun p ↦ (a.contDiffOn_coefficient p).mono h) (fun j _ hr ↦ a.iteratedDerivSymbol j (h hr))
    (fun j _ hr p ↦ a.coefficient_iteratedDerivSymbol j (h hr) p)
    (fun j K α β ↦ (a.bddAbove_seminorm_iteratedDerivSymbol j K α β).imp
      fun _ hC r hr ↦ hC ⟨⟨r, h hr⟩, rfl⟩)
  map_add' a b := ext_of_mem fun p r hr ↦ by simp [hr]
  map_smul' c a := ext_of_mem fun p r hr ↦ by simp [hr]

@[simp]
theorem coefficient_restrict (h : R' ≤ R) (a : WeakParameterSymbol n R V W d m)
    (p : CoordinateSpace n × CoordinateSpace n) {r : ℂ} (hr : r ∈ R') :
    (restrict h a).coefficient p r = a.coefficient p r :=
  coefficient_ofIteratedDerivSymbolOn _ _ _ _ _ p hr

@[simp]
theorem toSymbol_restrict (h : R' ≤ R) (a : WeakParameterSymbol n R V W d m) {r : ℂ}
    (hr : r ∈ R') : (restrict h a).toSymbol hr = a.toSymbol (h hr) :=
  Symbol.ext (funext fun p ↦ by simp [hr])

@[simp]
theorem eval_restrict (h : R' ≤ R) (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R') :
    (restrict h a).eval r = a.eval r :=
  Symbol.ext (funext fun p ↦ by simp [hr])

@[simp]
theorem iteratedDerivSymbol_restrict (h : R' ≤ R) (a : WeakParameterSymbol n R V W d m) (j : ℕ)
    {r : ℂ} (hr : r ∈ R') :
    (restrict h a).iteratedDerivSymbol j hr = a.iteratedDerivSymbol j (h hr) :=
  iteratedDerivSymbol_ofIteratedDerivSymbolOn ..

/-- Restricting to the same open set of parameters does not change a symbol. -/
@[simp]
theorem restrict_self (a : WeakParameterSymbol n R V W d m) : restrict le_rfl a = a :=
  ext_of_mem fun p _ hr ↦ coefficient_restrict le_rfl a p hr

/-- Restricting twice is restricting once, to the smaller open set of parameters. -/
@[simp]
theorem restrict_restrict {R'' : Opens ℂ} (h : R' ≤ R) (h' : R'' ≤ R')
    (a : WeakParameterSymbol n R V W d m) : restrict h' (restrict h a) = restrict (h'.trans h) a :=
  ext_of_mem fun p _ hr ↦ by simp [hr, h' hr]

end WeakParameterSymbol

end TauCeti
