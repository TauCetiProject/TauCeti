/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Images of weakly parameter-dependent symbols under linear maps of the coefficients

The image `(x, ξ, r) ↦ Φ (a(x, ξ, r))` of a weakly parameter-dependent symbol `a` of frequency
order `m` and anisotropy `d` under a complex-linear map `Φ` of the coefficient spaces is a weakly
parameter-dependent symbol of the same orders (`TauCeti.WeakParameterSymbol.map`): it is still
holomorphic in the reciprocal parameter `r`, and its parameter derivatives are the images under
`Φ` of those of `a` (`TauCeti.WeakParameterSymbol.iteratedDerivSymbol_map`). This is the
counterpart of `TauCeti.Symbol.map` and `TauCeti.ParameterSymbol.map`; unlike those, `Φ` has to
be complex-linear, so as to preserve holomorphy in `r`.

The main example is the scalar entry `a.map (Symbol.entryMapL ℓ e)`, whose coefficient is
`ℓ ∘ a(x, ξ, r) ∘ e` for a vector `e` and a functional `ℓ`. Chart quantizations between vector
bundles act entry by entry (`TauCeti.sectionChartSobolevQuantization`), so a weakly
parameter-dependent symbol with values in `V →L[ℂ] W`, such as a resolvent parametrix of an
elliptic operator on a vector bundle, enters them through its entries. Conversely, the images
`a.map (Symbol.singleEntryMapL K w)` of scalar symbols, placed into `V →L[ℂ] W` along a functional
`K` on `V` and a vector `w` of `W`, assemble a matrix-valued symbol from its entries.

## Main results

* `TauCeti.WeakParameterSymbol.map`: the image, with `coefficient_map`.
* `TauCeti.WeakParameterSymbol.iteratedDerivSymbol_map`, `TauCeti.WeakParameterSymbol.toSymbol_map`,
  `TauCeti.WeakParameterSymbol.eval_map`: parameter derivatives and values of the image are the
  images of those of the symbol.
* `TauCeti.WeakParameterSymbol.coefficient_map_eq_zero_of_coefficient_eq_zero`: the image
  vanishes wherever the symbol does. In particular it has compact spatial support when the symbol
  does (`TauCeti.WeakParameterSymbol.HasCompactSpatialSupport.map`).
-/

public section

noncomputable section

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W V' W' : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {d m : ℝ}

/-- The image `(x, ξ, r) ↦ Φ (a(x, ξ, r))` of a weakly parameter-dependent symbol under a
complex-linear map `Φ` of the coefficient spaces is a weakly parameter-dependent symbol of the
same frequency order and anisotropy: its parameter derivatives are the images under `Φ` of those
of `a`. For instance `a.map (Symbol.entryMapL ℓ e)` is the scalar entry `ℓ ∘ a(x, ξ, r) ∘ e`. -/
def map (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) (a : WeakParameterSymbol n R V W d m) :
    WeakParameterSymbol n R V' W' d m :=
  ofIteratedDerivSymbol (fun p r ↦ Φ (a.coefficient p r))
    (fun p ↦ Φ.contDiff.comp_contDiffOn (a.contDiffOn_coefficient p))
    (fun p r hr ↦ by rw [a.coefficient_of_notMem p r hr, map_zero])
    (fun j _ hr ↦ (a.iteratedDerivSymbol j hr).map (Φ.restrictScalars ℝ))
    (fun j _ hr p ↦ by
      rw [Symbol.coefficient_map, coefficient_iteratedDerivSymbol,
        ContinuousLinearMap.coe_restrictScalars',
        ← Φ.iteratedDeriv_comp_left (a.contDiffAt_coefficient p hr) le_rfl, Function.comp_def])
    (fun j K α β ↦ by
      obtain ⟨C, hC⟩ := a.bddAbove_seminorm_iteratedDerivSymbol j K α β
      refine ⟨‖Φ‖ * C, fun r hr ↦ ?_⟩
      have hr' : Symbol.seminorm K α β (a.iteratedDerivSymbol j hr) ≤ C :=
        hC (Set.mem_range_self (⟨r, hr⟩ : R))
      have hΦ (T : V →L[ℂ] W) : ‖Φ.restrictScalars ℝ T‖ ≤ ‖Φ‖ * ‖T‖ := by
        rw [ContinuousLinearMap.coe_restrictScalars']
        exact Φ.le_opNorm T
      exact (Symbol.seminorm_map_le (norm_nonneg Φ) hΦ K α β _).trans
        (mul_le_mul_of_nonneg_left hr' (norm_nonneg Φ)))

@[simp]
theorem coefficient_map (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W'))
    (a : WeakParameterSymbol n R V W d m) (p : CoordinateSpace n × CoordinateSpace n) (r : ℂ) :
    (a.map Φ).coefficient p r = Φ (a.coefficient p r) := by
  rw [map, coefficient_ofIteratedDerivSymbol]

/-- The parameter derivatives of the image are the images of the parameter derivatives. -/
@[simp]
theorem iteratedDerivSymbol_map (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W'))
    (a : WeakParameterSymbol n R V W d m) (j : ℕ) {r : ℂ} (hr : r ∈ R) :
    (a.map Φ).iteratedDerivSymbol j hr = (a.iteratedDerivSymbol j hr).map (Φ.restrictScalars ℝ) :=
  iteratedDerivSymbol_ofIteratedDerivSymbol ..

/-- The value of the image at `r ∈ R` is the image of the value at `r`. -/
@[simp]
theorem toSymbol_map (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W'))
    (a : WeakParameterSymbol n R V W d m) {r : ℂ} (hr : r ∈ R) :
    (a.map Φ).toSymbol hr = (a.toSymbol hr).map (Φ.restrictScalars ℝ) :=
  Symbol.ext (funext fun _ ↦ by simp)

/-- The value of the image at an arbitrary parameter `r` is the image of the value at `r`. -/
@[simp]
theorem eval_map (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) (a : WeakParameterSymbol n R V W d m)
    (r : ℂ) : (a.map Φ).eval r = (a.eval r).map (Φ.restrictScalars ℝ) :=
  Symbol.ext (funext fun _ ↦ by simp)

/-- Taking the image under a complex-linear map commutes with raising the orders. -/
@[simp]
theorem map_inclusion (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) {d' m' : ℝ} (hm : m ≤ m')
    (hd : d ≤ d') (a : WeakParameterSymbol n R V W d m) :
    (inclusion hm hd a).map Φ = inclusion hm hd (a.map Φ) :=
  WeakParameterSymbol.ext (funext fun _ ↦ funext fun _ ↦ by simp)

/-- The image under a complex-linear map of a weakly parameter-dependent symbol vanishes wherever
the symbol does. -/
theorem coefficient_map_eq_zero_of_coefficient_eq_zero (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W'))
    {a : WeakParameterSymbol n R V W d m} {p : CoordinateSpace n × CoordinateSpace n} {r : ℂ}
    (ha : a.coefficient p r = 0) : (a.map Φ).coefficient p r = 0 := by
  rw [coefficient_map, ha, map_zero]

/-- The image under a complex-linear map of a symbol with compact spatial support has compact
spatial support. -/
protected theorem HasCompactSpatialSupport.map {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasCompactSpatialSupport) (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) :
    (a.map Φ).HasCompactSpatialSupport :=
  let ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.1 ha
  hasCompactSpatialSupport_iff.2 ⟨K, hK, fun x hx ξ r ↦
    coefficient_map_eq_zero_of_coefficient_eq_zero Φ (hKa x hx ξ r)⟩

end WeakParameterSymbol

end TauCeti
