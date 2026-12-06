/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Ring homomorphisms from characteristic `p` into a quotient ring

If some ring of characteristic `p` maps to `R ⧸ I`, then `p` vanishes in `R ⧸ I`, that is,
`(p : R) ∈ I` (`Ideal.natCast_mem_of_ringHom_charP`). Mathlib's
`Ideal.natCast_mem_of_charP_quotient` is the case of the identity of `R ⧸ I`; unlike it, the
statement here does not need `R ⧸ I` to have characteristic exactly `p`, so it also covers
`I = ⊤`. An ideal lying over `(p)` in `ℤ` gives a quotient of characteristic exactly `p`.
-/

public section

/-- If a ring of characteristic `p` maps to `R ⧸ I`, then `p ∈ I`. -/
theorem Ideal.natCast_mem_of_ringHom_charP (p : ℕ) {S R : Type*} [NonAssocSemiring S] [CharP S p]
    [Ring R] {I : Ideal R} [I.IsTwoSided] (f : S →+* R ⧸ I) : (p : R) ∈ I :=
  Ideal.Quotient.eq_zero_iff_mem.mp <| by
    rw [map_natCast, ← map_natCast f, CharP.cast_eq_zero, map_zero]

/-- A quotient by a two-sided ideal lying over `(p)` in `ℤ` has characteristic `p`. -/
theorem Ideal.charP_quotient_of_liesOver {R : Type*} [Ring R] (p : ℕ) (P : Ideal R)
    [P.IsTwoSided] [P.LiesOver (Ideal.span {(p : ℤ)})] : CharP (R ⧸ P) p := by
  refine ⟨fun n ↦ ?_⟩
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  exact P.natCast_mem_iff_dvd_of_liesOver
