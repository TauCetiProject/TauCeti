/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.NotAdic
import Mathlib.Order.Interval.Set.Infinite

/-!
# The full Habiro ring is not an adic completion: reference cases

Over `ℤ`, and equally over `𝔽₂`, the full cyclotomic completion `R[q]^{ℕ_{>0}}` receives no ring
map from the `q`-adic or the `(q - 1)`-adic completion of `R[q]` extending the polynomial map:
`q - 1` is a unit in the first and `Φ_6 = q ^ 2 - q + 1` in the second. Over `ℤ`, and over `ℚ`,
the full completion is not an adic ring, and the topology it induces on `R[q]` is not ideal-adic.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion

example (ψ : AdicCompletion (Ideal.span {(X : ℤ[X])}) ℤ[X] →+* CycloCompletion ℤ {n | 0 < n}) :
    ψ.comp (algebraMap ℤ[X] _) ≠ (fromPoly ℤ {n | 0 < n}).toRingHom :=
  ringHom_comp_algebraMap_ne_fromPoly_span_X (by simp) ψ

example (ψ : AdicCompletion (Ideal.span {(X - 1 : ℤ[X])}) ℤ[X] →+*
      CycloCompletion ℤ {n | 0 < n}) :
    ψ.comp (algebraMap ℤ[X] _) ≠ (fromPoly ℤ {n | 0 < n}).toRingHom :=
  ringHom_comp_algebraMap_ne_fromPoly_span_X_sub_one (by simp) ψ

example (ψ : AdicCompletion (Ideal.span {(X - 1 : (ZMod 2)[X])}) (ZMod 2)[X] →+*
      CycloCompletion (ZMod 2) {n | 0 < n}) :
    ψ.comp (algebraMap (ZMod 2)[X] _) ≠ (fromPoly (ZMod 2) {n | 0 < n}).toRingHom :=
  ringHom_comp_algebraMap_ne_fromPoly_span_X_sub_one (by simp) ψ

example (J : Ideal (CycloCompletion ℤ {n | 0 < n})) : ¬IsAdic J :=
  not_isAdic (Set.Ioi_infinite 0) J

example (I : Ideal ℚ[X]) :
    TopologicalSpace.induced (fromPoly ℚ {n | 0 < n}) inferInstance ≠ I.adicTopology :=
  induced_fromPoly_ne_adicTopology (Set.Ioi_infinite 0) I

example : ¬∃ J : Ideal (CycloCompletion ℤ {n | 0 < n}), IsAdic J := by
  rw [exists_isAdic_iff_finite]
  exact Set.Ioi_infinite 0

end TauCeti.Examples
