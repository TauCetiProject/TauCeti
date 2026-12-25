/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.FractionalIdeal.RelNorm

/-!
# Relative norms of fractional ideals of number fields

For a number field `F`, the relative norm of fractional ideals for the extension `F / F` is the
identity. `FractionalIdeal.relNorm_ringOfIntegers_self` states this for the group of all
invertible fractional ideals, and `Finset.idealsAwayRelNorm_ringOfIntegers_self` for the subgroup
of those away from a finite set of primes.

The general identities `Units.relNorm_self` and `Subtype.idealsAwayRelNorm_self` take a Dedekind
domain as an algebra over itself through `Algebra.id`. An extension of number fields instead puts
`NumberField.inst_ringOfIntegersAlgebra` on its rings of integers. For `F / F` the two agree by
definition, but `simp` does not unfold them that far, so the lemmas here are stated for the second.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.NumberFieldArithmetic

variable (F : Type*) [Field F] [NumberField F]

/-- The norm of invertible fractional ideals for the number field extension `F / F` is the
identity homomorphism. -/
@[simp]
theorem _root_.FractionalIdeal.relNorm_ringOfIntegers_self :
    letI := NumberField.inst_ringOfIntegersAlgebra F F
    FractionalIdeal.relNorm (𝓞 F) F (B := 𝓞 F) (L := F) = MonoidHom.id _ :=
  MonoidHom.ext fun I ↦ I.relNorm_self

variable {F} in
/-- The norm for `F / F` is the identity homomorphism on fractional ideals away from `S`. -/
@[simp]
theorem _root_.Finset.idealsAwayRelNorm_ringOfIntegers_self
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    letI := NumberField.inst_ringOfIntegersAlgebra F F
    idealsAwayRelNorm F (S := S) (T := S) (L := F) (fun _ hw ↦ hw) = MonoidHom.id _ :=
  MonoidHom.ext fun I ↦ I.idealsAwayRelNorm_self

end TauCeti.NumberFieldArithmetic
