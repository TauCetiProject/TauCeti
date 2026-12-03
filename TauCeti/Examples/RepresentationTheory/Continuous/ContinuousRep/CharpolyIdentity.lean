/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.ContinuousRep.Charpoly

/-!
# Checks for the Frobenius identities

These are the checks of ArithmeticGaloisRepresentations §5.11 for the identity
`P_ρ(g)(s(g)) = 0`, `P_ρ(g) = det(X - ρ(g))`, proved on `G_F` from its Frobenius lifts in
`TauCeti.ContinuousRep.aeval_charpoly_eq_zero_of_frobenius`.

* For `s = ρ` the identity is Cayley–Hamilton at every group element.
* For `ρ` trivial of rank `m`, `P_ρ(g)(s(g)) = (s(g) - 1) ^ m`. When `m ≥ 2` every `s` with
  `(s(g) - 1) ^ 2 = 0`, such as a nontrivial unipotent representation of rank two, satisfies the
  identity, so annihilation alone does not force `s` to be semisimple; when `m = 1` the identity
  forces `s(g) = 1`.
-/

public section

open Polynomial Module

namespace TauCeti.Examples.CharpolyIdentity

variable {Γ A M N : Type*} [Monoid Γ] [TopologicalSpace Γ] [CommRing A]
  [AddCommGroup M] [Module A M] [TopologicalSpace M] [Module.Free A M] [Module.Finite A M]
  [AddCommGroup N] [Module A N] [TopologicalSpace N]

omit [TopologicalSpace Γ] [TopologicalSpace M] in
/-- For `s = ρ`, the identity is Cayley–Hamilton. -/
example [Module.Free A N] [Module.Finite A N] (ρ : ContinuousRep Γ A N) (g : Γ) :
    aeval (ρ g) (ρ g).charpoly = 0 :=
  LinearMap.aeval_self_charpoly (ρ g)

/-- For `ρ` trivial of rank `m`, `P_ρ(g)(s(g)) = (s(g) - 1) ^ m`. -/
theorem aeval_charpoly_trivial_apply (s : ContinuousRep Γ A N) (g : Γ) :
    aeval (s g) (ContinuousRep.trivial Γ A M g).charpoly = (s g - 1) ^ finrank A M := by
  simp [ContinuousRep.charpoly_trivial_apply]

/-- For `ρ` trivial of rank at least two, any `s` with `(s(g) - 1) ^ 2 = 0` satisfies the
identity at `g`: annihilation does not imply semisimplicity of `s`. -/
example (s : ContinuousRep Γ A N) (g : Γ) (hM : 2 ≤ finrank A M) (hs : (s g - 1) ^ 2 = 0) :
    aeval (s g) (ContinuousRep.trivial Γ A M g).charpoly = 0 := by
  rw [aeval_charpoly_trivial_apply]
  exact pow_eq_zero_of_le hM hs

/-- For `ρ` trivial of rank one, the identity at `g` forces `s(g) = 1`. -/
example (s : ContinuousRep Γ A N) (g : Γ) (hM : finrank A M = 1)
    (h : aeval (s g) (ContinuousRep.trivial Γ A M g).charpoly = 0) : s g = 1 := by
  rwa [aeval_charpoly_trivial_apply, hM, pow_one, sub_eq_zero] at h

end TauCeti.Examples.CharpolyIdentity
