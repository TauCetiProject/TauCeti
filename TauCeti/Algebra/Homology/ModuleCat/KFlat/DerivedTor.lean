/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Commutative
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Projective

/-!
# `Tor` of modules and the derived tensor product

For modules `M` and `N` over a commutative ring `R`, the homology `H⁻ⁿ(M ⊗ᴸ N)` of the derived
tensor product, which is `TauCeti.derivedTor (ModuleCat R) n`, is Mathlib's `Tor_n^R(M, N)`,
naturally in both modules.

## Main declarations

* `ModuleCat.derivedTorIsoTor`: `TauCeti.derivedTor (ModuleCat R) n ≅ Tor (ModuleCat R) n`.
-/

public section

noncomputable section

universe u w

open CategoryTheory Limits TauCeti

namespace ModuleCat

variable (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **The homology of the derived tensor product of modules is `Tor`**: `H⁻ⁿ(M ⊗ᴸ N)` is
`Tor_n^R(M, N)`, naturally in the `R`-modules `M` and `N`. -/
def derivedTorIsoTor (n : ℕ) : derivedTor (ModuleCat.{u} R) n ≅ Tor (ModuleCat.{u} R) n :=
  derivedTorIsoTor' (ModuleCat.{u} R) n ≪≫ (torIsoTor' R n).symm

/-- The isomorphism `H⁻ⁿ(M ⊗ᴸ N) ≅ Tor_n^R(M, N)` is the identification of `H⁻ⁿ(M ⊗ᴸ N)` with the
`n`-th left derived functor of `- ⊗ N` at `M`, followed by the balance of `Tor`. -/
lemma derivedTorIsoTor_def (n : ℕ) :
    derivedTorIsoTor R n = derivedTorIsoTor' (ModuleCat.{u} R) n ≪≫ (torIsoTor' R n).symm :=
  (rfl)

end ModuleCat
