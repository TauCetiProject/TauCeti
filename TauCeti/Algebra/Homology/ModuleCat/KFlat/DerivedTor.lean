/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ProjectiveDimension
public import TauCeti.Algebra.Homology.BalancedTor.Commutative
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTor.Projective
import TauCeti.Algebra.Homology.ModuleCat.KFlat.Basic

/-!
# `Tor` of modules and the derived tensor product

For modules `M` and `N` over a commutative ring `R`, the homology `H⁻ⁿ(M ⊗ᴸ N)` of the derived
tensor product, which is `TauCeti.derivedTor (ModuleCat R) n`, is Mathlib's `Tor_n^R(M, N)`,
naturally in both modules. In particular it vanishes for `n` above the projective dimension of `M`
or of `N`.

## Main declarations

* `ModuleCat.derivedTorIsoTor`: `TauCeti.derivedTor (ModuleCat R) n ≅ Tor (ModuleCat R) n`.
* `ModuleCat.isZero_derivedTor_of_hasProjectiveDimensionLE_left`,
  `ModuleCat.isZero_derivedTor_of_hasProjectiveDimensionLE_right`: the vanishing above the
  projective dimension.
-/

public section

noncomputable section

universe u w

open CategoryTheory Limits TauCeti

namespace ModuleCat

variable (R : Type u) [CommRing R]

variable {R} in
/-- A projective resolution of a module is a K-flat complex. -/
instance isKFlat_projectiveResolution_cochainComplex {M : ModuleCat.{u} R}
    (P : ProjectiveResolution M) : P.cochainComplex.IsKFlat :=
  CochainComplex.isKFlat_of_boundedAbove_flat_moduleCat P.cochainComplex 0 fun _ ↦ inferInstance

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **The homology of the derived tensor product of modules is `Tor`**: `H⁻ⁿ(M ⊗ᴸ N)` is
`Tor_n^R(M, N)`, naturally in the `R`-modules `M` and `N`. -/
def derivedTorIsoTor (n : ℕ) : derivedTor (ModuleCat.{u} R) n ≅ Tor (ModuleCat.{u} R) n :=
  derivedTorIsoTor' (ModuleCat.{u} R) n ≪≫ (torIsoTor' R n).symm

/-- The isomorphism `H⁻ⁿ(M ⊗ᴸ N) ≅ Tor_n^R(M, N)` is the identification of `H⁻ⁿ(M ⊗ᴸ N)` with the
`n`-th left derived functor of `- ⊗ N` at `M`, followed by the balance of `Tor`. -/
lemma derivedTorIsoTor_def (n : ℕ) :
    derivedTorIsoTor R n = derivedTorIsoTor' (ModuleCat.{u} R) n ≪≫ (torIsoTor' R n).symm :=
  (rfl)

variable {R} {M N : ModuleCat.{u} R} {d n : ℕ}

/-- `H⁻ⁿ(M ⊗ᴸ N)` vanishes for `n` above the projective dimension of `M`. -/
theorem isZero_derivedTor_of_hasProjectiveDimensionLE_left (N : ModuleCat.{u} R)
    (h : HasProjectiveDimensionLE M d) (hn : d < n) :
    IsZero (((derivedTor (ModuleCat.{u} R) n).obj M).obj N) :=
  (isZero_Tor_of_hasProjectiveDimensionLE M N h hn).of_iso (((derivedTorIsoTor R n).app M).app N)

/-- `H⁻ⁿ(M ⊗ᴸ N)` vanishes for `n` above the projective dimension of `N`. -/
theorem isZero_derivedTor_of_hasProjectiveDimensionLE_right (M : ModuleCat.{u} R)
    (h : HasProjectiveDimensionLE N d) (hn : d < n) :
    IsZero (((derivedTor (ModuleCat.{u} R) n).obj M).obj N) :=
  (isZero_derivedTor_of_hasProjectiveDimensionLE_left M h hn).of_iso
    (((derivedTorBraiding (ModuleCat.{u} R) n).app M).app N)

end ModuleCat
