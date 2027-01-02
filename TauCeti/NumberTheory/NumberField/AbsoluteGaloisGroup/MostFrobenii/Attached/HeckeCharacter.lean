/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Attached.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.GaloisCharacter
public import TauCeti.RepresentationTheory.Continuous.Determinant.Basic
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.MostFrobenii.Density

/-!
# Attachment to a rank-one Hecke system

An algebraic Hecke character `χ` gives a `p`-adic Galois character. When a system of
polynomials agrees with `X - χ_w(ϖ)` at most Frobenius data, the character line is attached
to the system after embedding the coefficients. An attached representation of a topological
monoid on a finite-dimensional module with its module topology then has characteristic polynomial
`X - χ(j x)`, and hence the same determinant and trace as the Galois character at `j x`.

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.isAttached_ofCharacter_galoisCharacter`:
  the character line is attached to the linear Hecke system.
* `TauCeti.ContinuousRep.IsAttached.charpoly_eq_X_sub_C_galoisCharacter`,
  `TauCeti.ContinuousRep.IsAttached.linearMap_det_eq_galoisCharacter`,
  `TauCeti.ContinuousRep.IsAttached.trace_eq_galoisCharacter`: for a topological monoid `H`, the
  characteristic polynomial, determinant, and trace of an attached finite-dimensional representation
  with the module topology agree with the avatar, including for attachment through an open map.
* `TauCeti.ContinuousRep.IsAttached.det_eq_galoisCharacter`: the unit-valued determinant
  character specialization for a topological group `H`.

## References

The determinant comparison is the Galois-character part of
`New.GaloisRep.Attached.exists_det_eq_avatar`
(`grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean`) of [grh-lean][short-proof] at
commit `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC).
There the Hecke character is constructed from a rank-one eigenform.

[short-proof]: https://github.com/lsernau/grh-lean
-/

public section

open Filter IsDedekindDomain NumberField Polynomial
open TauCeti.GaloisRep TauCeti.GlobalNumberFields
open scoped Polynomial WithZero

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {χ : HeckeCharacter F} {n : AlgebraicInfinityType F}
  {P : HeightOneSpectrum (𝓞 F) → ℂ[X]}

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable (χ) in
/-- The character line of the `p`-adic avatar of `χ` is attached to the image of the system `P`
if `P_w = X - χ_w(ϖ)` at most Frobenius data, for some uniformizer `ϖ` at each such place. -/
theorem isAttached_ofCharacter_galoisCharacter
    (hn : χ.infinityType = n.toContinuous) (ι : ℂ →+* PadicAlgCl p)
    (hP : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∃ ϖ : (y.place.adicCompletion F)ˣ,
      Valued.v (ϖ : y.place.adicCompletion F) = WithZero.exp (-1) ∧
        P y.place = X - C (χ.finiteComponent y.place ϖ : ℂ)) :
    (ContinuousRep.ofCharacter (χ.galoisCharacter hn ι)).IsAttached
      (fun w ↦ (P w).map ι) id := by
  refine ContinuousRep.IsAttached.of_eventually_charpoly_eq ?_ IsOpenMap.id ?_
  · rw [ContinuousRep.toRepresentation_ofCharacter]
    infer_instance
  · choose ϖ hϖ using fun w : HeightOneSpectrum (𝓞 F) ↦ w.exists_unit_valued_eq_exp F (-1)
    filter_upwards [hP, χ.eventually_coe_galoisCharacter_frob hn ι ϖ hϖ,
      eventually_mostFrobenii χ.eventually_conductorExponent_eq_zero] with y hy hχ hcond
    obtain ⟨ϖ', hϖ', hpoly⟩ := hy
    have heq := χ.finiteComponent_eq_of_valued_eq hcond ((hϖ y.place).trans hϖ'.symm)
    intro g hg
    rw [id_eq] at hg
    rw [hg, ContinuousRep.charpoly_ofCharacter_apply, hχ, heq, hpoly, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C]

end TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.ContinuousRep.IsAttached

section Monoid

variable {H M : Type*} [Monoid H] [TopologicalSpace H] [AddCommGroup M]
  [Module (PadicAlgCl p) M] [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M]
  [IsModuleTopology (PadicAlgCl p) M]

/-- Suppose a system of Hecke polynomials is `X - χ_w(ϖ)` at most Frobenius data, for some
uniformizer `ϖ` at each such place. If `ρ` is a continuous representation of a topological monoid
on a finite-dimensional module with its module topology and is attached to the image of this
system through `j`, its characteristic polynomial at `x` is `X - C (r_χ (j x))`. -/
theorem charpoly_eq_X_sub_C_galoisCharacter {ρ : ContinuousRep H (PadicAlgCl p) M}
    {ι : ℂ →+* PadicAlgCl p} {j : H → Field.absoluteGaloisGroup F}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (hn : χ.infinityType = n.toContinuous)
    (hP : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∃ ϖ : (y.place.adicCompletion F)ˣ,
      Valued.v (ϖ : y.place.adicCompletion F) = WithZero.exp (-1) ∧
        P y.place = X - C (χ.finiteComponent y.place ϖ : ℂ)) (x : H) :
    (ρ x).charpoly = X - C (χ.galoisCharacter hn ι (j x) : PadicAlgCl p) :=
  (hρ.charpoly_eq (χ.isAttached_ofCharacter_galoisCharacter hn ι hP) (x := x) (x' := j x) rfl).trans
    (ContinuousRep.charpoly_ofCharacter_apply _ _)

/-- Suppose a system of Hecke polynomials is `X - χ_w(ϖ)` at most Frobenius data, for some
uniformizer `ϖ` at each such place. If `ρ` is a continuous representation of a topological monoid
on a finite-dimensional module with its module topology and is attached to the image of this
system through `j`, then `LinearMap.det (ρ x)` is the avatar of `χ` evaluated at `j x`. -/
theorem linearMap_det_eq_galoisCharacter {ρ : ContinuousRep H (PadicAlgCl p) M}
    {ι : ℂ →+* PadicAlgCl p} {j : H → Field.absoluteGaloisGroup F}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (hn : χ.infinityType = n.toContinuous)
    (hP : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∃ ϖ : (y.place.adicCompletion F)ˣ,
      Valued.v (ϖ : y.place.adicCompletion F) = WithZero.exp (-1) ∧
        P y.place = X - C (χ.finiteComponent y.place ϖ : ℂ)) (x : H) :
    LinearMap.det (ρ x) = (χ.galoisCharacter hn ι (j x) : PadicAlgCl p) := by
  have hχ := χ.isAttached_ofCharacter_galoisCharacter hn ι hP
  simpa only [LinearMap.det_ring, ContinuousRep.ofCharacter_apply, mul_one] using
    hρ.det_eq hχ (x := x) (x' := j x) rfl

/-- Suppose a system of Hecke polynomials is `X - χ_w(ϖ)` at most Frobenius data, for some
uniformizer `ϖ` at each such place. If `ρ` is a continuous representation of a topological monoid
on a finite-dimensional module with its module topology and is attached to the image of this
system through `j`, its trace at `x` is the avatar of `χ` evaluated at `j x`. -/
theorem trace_eq_galoisCharacter {ρ : ContinuousRep H (PadicAlgCl p) M}
    {ι : ℂ →+* PadicAlgCl p} {j : H → Field.absoluteGaloisGroup F}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (hn : χ.infinityType = n.toContinuous)
    (hP : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∃ ϖ : (y.place.adicCompletion F)ˣ,
      Valued.v (ϖ : y.place.adicCompletion F) = WithZero.exp (-1) ∧
        P y.place = X - C (χ.finiteComponent y.place ϖ : ℂ)) (x : H) :
    LinearMap.trace (PadicAlgCl p) M (ρ x) = (χ.galoisCharacter hn ι (j x) : PadicAlgCl p) := by
  rw [LinearMap.trace_eq_neg_charpoly_nextCoeff, hρ.charpoly_eq_X_sub_C_galoisCharacter hn hP x]
  simp [Polynomial.nextCoeff_X_sub_C]

end Monoid

section Group

variable {H M : Type*} [Group H] [TopologicalSpace H] [AddCommGroup M]
  [Module (PadicAlgCl p) M] [FiniteDimensional (PadicAlgCl p) M] [TopologicalSpace M]
  [IsModuleTopology (PadicAlgCl p) M]

/-- Suppose a system of Hecke polynomials is `X - χ_w(ϖ)` at most Frobenius data, for some
uniformizer `ϖ` at each such place. If `ρ` is a continuous representation on a finite-dimensional
module with its module topology and is attached to the image of this system through `j`, its
determinant at `x` is the avatar of `χ` evaluated at `j x`. -/
theorem det_eq_galoisCharacter {ρ : ContinuousRep H (PadicAlgCl p) M}
    {ι : ℂ →+* PadicAlgCl p} {j : H → Field.absoluteGaloisGroup F}
    (hρ : ρ.IsAttached (fun w ↦ (P w).map ι) j) (hn : χ.infinityType = n.toContinuous)
    (hP : ∀ᶠ y : FrobeniusDatum F in mostFrobenii F, ∃ ϖ : (y.place.adicCompletion F)ˣ,
      Valued.v (ϖ : y.place.adicCompletion F) = WithZero.exp (-1) ∧
        P y.place = X - C (χ.finiteComponent y.place ϖ : ℂ)) (x : H) :
    ρ.det x = χ.galoisCharacter hn ι (j x) := by
  apply Units.ext
  simpa only [← coe_det_apply_eq_linearMap_det] using
    hρ.linearMap_det_eq_galoisCharacter hn hP x

end Group

end TauCeti.ContinuousRep.IsAttached
