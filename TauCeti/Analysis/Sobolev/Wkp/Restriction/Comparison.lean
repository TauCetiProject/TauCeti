/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Comparing Sobolev functions on different domains and exponents

Let `u ∈ W^{k+1,p}(Ω)` and `v ∈ W^{k+1,q}(V)` have values agreeing almost everywhere on an open
set `U` contained in `Ω` and in `V`. Then their highest weak derivatives agree almost everywhere on
`U` (`TauCeti.Wkp.iteratedGradient_ae_eq_of_value_ae_eq_of_le`), and for `U = Ω` the highest weak
derivative of `u` lies in `L^q(U)` (`TauCeti.Wkp.memLp_iteratedGradient_of_value_ae_eq`). Both
follow from restricting `v` to `U`
(`TauCeti.Wkp.iteratedGradient_restrictL_ae_eq_of_value_ae_eq`).

These facts are kept apart from `Wkp/Restriction.lean`, which has many downstream modules.
-/

public section

namespace TauCeti.Wkp

open MeasureTheory TopologicalSpace
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega U V : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- If the values of `u ∈ W^{k+1,p}(Ω)` and `v ∈ W^{k+1,q}(V)` agree almost everywhere on an open
set `U` contained in `Ω` and in `V`, then so do their highest weak derivatives. -/
theorem iteratedGradient_ae_eq_of_value_ae_eq_of_le (hUV : U ≤ V) (hU : U ≤ Omega) (k : ℕ)
    {u : Wkp mu Omega p (k + 1)} {v : Wkp mu V q (k + 1)}
    (h : value (k + 1) v =ᵐ[mu.restrict U] value (k + 1) u) :
    iteratedGradient k v =ᵐ[mu.restrict U] iteratedGradient k u :=
  (iteratedGradient_restrictL_ae hUV k v).symm.trans
    (iteratedGradient_restrictL_ae_eq_of_value_ae_eq hUV hU k h)

/-- If the value of `u ∈ W^{k+1,p}(U)` agrees almost everywhere on `U ⊆ V` with the value of an
element of `W^{k+1,q}(V)`, then the highest weak derivative of `u` lies in `L^q(U)`. -/
theorem memLp_iteratedGradient_of_value_ae_eq (hUV : U ≤ V) (k : ℕ) {u : Wkp mu U p (k + 1)}
    {v : Wkp mu V q (k + 1)} (h : value (k + 1) v =ᵐ[mu.restrict U] value (k + 1) u) :
    MemLp (iteratedGradient k u) q (mu.restrict U) :=
  ((Lp.memLp (iteratedGradient k v)).mono_measure (Measure.restrict_mono hUV le_rfl)).ae_eq
    (iteratedGradient_ae_eq_of_value_ae_eq_of_le hUV le_rfl k h)

end TauCeti.Wkp
