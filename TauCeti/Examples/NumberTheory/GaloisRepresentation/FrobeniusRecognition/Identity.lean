/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FrobeniusRecognition.Identity

/-!
# Check: a nontrivial scalar character fails the Frobenius identity for the trivial representation

Let `ρ` be the trivial representation of rank `m` and `s = χ` the representation of a continuous
character on the line `A`. Then `P_ρ(g) = (X - 1)^m` and `P_ρ(g)(s(g))` is multiplication by
`(χ(g) - 1)^m`. Over a domain this is nonzero as soon as `χ(g) ≠ 1`, so for a nontrivial
character the identity `P_ρ(g)(s(g)) = 0` fails somewhere on `G_F`. By the Frobenius identities
(`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobeniusSet`) it then cannot hold at all the
Frobenius lifts above a set of places of Dirichlet density one.
-/

public section

open NumberField IsDedekindDomain Polynomial Module

namespace TauCeti.Examples.FrobeniusIdentity

open ContinuousRep

section Algebraic

variable {Γ A M : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A] [TopologicalSpace A]
  [IsTopologicalRing A] [AddCommGroup M] [Module A M] [TopologicalSpace M] [Module.Free A M]
  [Module.Finite A M]

/-- For `ρ` trivial of rank `m` and `s` the character `χ`, `P_ρ(g)(s(g))` is multiplication by
`(χ(g) - 1)^m` on the line `A`. -/
theorem aeval_ofCharacter_charpoly_trivial_apply (χ : Γ →ₜ* Aˣ) (g : Γ) (a : A) :
    aeval (ofCharacter χ g) (trivial Γ A M g).charpoly a = ((χ g : A) - 1) ^ finrank A M * a := by
  rw [charpoly_trivial_apply, map_pow, map_sub, aeval_X, map_one]
  induction finrank A M generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.sub_apply, ofCharacter_apply,
      one_apply_eq_self, pow_succ]
    ring

/-- Over a domain, `P_ρ(g)(s(g)) ≠ 0` for `ρ` trivial and `s` a character with `χ(g) ≠ 1`. -/
theorem aeval_ofCharacter_charpoly_trivial_ne_zero [IsDomain A] (χ : Γ →ₜ* Aˣ) {g : Γ}
    (hg : χ g ≠ 1) : aeval (ofCharacter χ g) (trivial Γ A M g).charpoly ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h 1
  rw [aeval_ofCharacter_charpoly_trivial_apply, mul_one, LinearMap.zero_apply] at h1
  exact hg (Units.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h1)))

end Algebraic

section Galois

variable {F A M : Type*} [Field F] [NumberField F] [CommRing A] [IsDomain A] [TopologicalSpace A]
  [IsTopologicalRing A] [T2Space A] [AddCommGroup M] [Module A M] [Module.Free A M]
  [Module.Finite A M] [TopologicalSpace M] [IsModuleTopology A M]

/-- **A nontrivial scalar character fails the Frobenius identity on a density-one set.** For `ρ`
trivial and `s = χ` a nontrivial continuous character of `G_F` with values in a Hausdorff
topological domain, `P_ρ(Φ)(s(Φ)) = 0` fails at some Frobenius lift `Φ` above every set of places
of Dirichlet density one. -/
theorem exists_mem_frobeniusSet_aeval_charpoly_ne_zero
    (χ : Field.absoluteGaloisGroup F →ₜ* Aˣ) (hχ : χ ≠ 1)
    {Pl : Set (HeightOneSpectrum (𝓞 F))} (hPl : NumberField.Set.HasDirichletDensity Pl 1) :
    ∃ Φ ∈ GaloisRep.frobeniusSet Pl,
      aeval (ofCharacter χ Φ) (trivial (Field.absoluteGaloisGroup F) A M Φ).charpoly ≠ 0 := by
  by_contra! h
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h'
    exact hχ (ContinuousMonoidHom.ext h')
  exact aeval_ofCharacter_charpoly_trivial_ne_zero χ hg
    (aeval_charpoly_eq_zero_of_frobeniusSet hPl h g)

end Galois

end TauCeti.Examples.FrobeniusIdentity
