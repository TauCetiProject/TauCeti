/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.ArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap

/-!
# Injectivity and valuation of the geometric Artin symbol at a place

At a place of a number field `K` given by `e : Ω →+* ℚ_pᵃˡᵍ`, the geometric Artin map of the
completion `K_v`, transported to the decomposition group in `Gal(Ω/K)`, is injective, since the
local field has characteristic zero. Hence an element whose Artin symbol is the inverse of a
Frobenius of degree `n` has normalized valuation `n`: equal symbols have equal local preimages.

## Main results

* `TauCeti.PadicAlgCl.injective_geometricArtinMapAt`
* `TauCeti.PadicAlgCl.normalizedValuation_eq_of_geometricArtinMapAt_eq`

Adapted from `New.IsIwahoriEigen.eq_of_localArtin_eq` in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open ValuativeRel IsLocalRing IsDedekindDomain NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- The transported geometric Artin map at a number-field place is injective. -/
theorem injective_geometricArtinMapAt : Function.Injective (geometricArtinMapAt K e) := by
  intro x y h
  apply ClassFieldTheory.injective_geometricArtinMap Kᵥ
  apply (absoluteGaloisGroupEquivDecompositionSubgroup K e).topologicalAbelianizationCongr.injective
  simpa only [← geometricArtinMapAt_apply] using h

/-- If the local Artin symbol of `x` is inverse to a Frobenius of degree `n`, then `x` has
normalized valuation `n`. -/
theorem normalizedValuation_eq_of_geometricArtinMapAt_eq
    {x : (Kᵥ)ˣ} {g : ((integerValuationSubring p).comap e).decompositionSubgroup K} {n : ℕ}
    (hg : ∀ y : (integerValuationSubring p).comap e,
      residue _ (g⁻¹ • y) = residue _ y ^ Nat.card 𝓀[Kᵥ] ^ n)
    (hx : geometricArtinMapAt K e x = (g : TopologicalAbelianization _)) :
    normalizedValuation Kᵥ x = Multiplicative.ofAdd (n : ℤ) := by
  obtain ⟨y, hy, hy'⟩ := exists_normalizedValuation_eq_and_geometricArtinMapAt_eq K e hg
  rw [injective_geometricArtinMapAt K e (hx.trans hy'.symm)]
  exact hy

end TauCeti.PadicAlgCl
