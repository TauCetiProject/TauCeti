/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.HilbertSymbol.Norm.Character
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.LocalSymbol
import TauCeti.Data.ZMod.Two
/-! # Norm signs and the mod-two Kummer pairing

An identification `tr : H²(G_K, μ₂) ≃+ ZMod 2` gives norm index dividing two for `K[√d]`.
For a primitive second root `ζ`, the sign at `a` is −1 exactly when the Kummer pair `(a,d)`
has invariant one under `tr`. -/
public section
open TauCeti TauCeti.ClassFieldTheory
variable {K : Type*} [Field K] (d : Kˣ) {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
  (tr : continuousCohomology 2 (muNRep 2 K) ≃+ ZMod 2)
/-- For a primitive second root `ζ`, the sign at `a` is −1 iff `tr` sends the cup of the
Kummer classes of `a` and `d`, in that order under `kummerCupPairing ζ hζ`, to one. -/
theorem Units.normCharacter_eq_neg_one_iff_localSymbol_eq_one (a : Kˣ) :
    normCharacter K (QuadraticAlgebra K (d : K) 0) a = -1 ↔
      localSymbol (kummerCupPairing ζ hζ) tr
        (kummerClass K hζ.neZero'.out.isUnit a)
        (kummerClass K hζ.neZero'.out.isUnit d) = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero (by simpa using hζ.neZero'.out)
  have hi :=
    d.index_normGroup_quadraticAlgebra_dvd_two_of_continuousCohomology_muNRep_addEquiv_zmod_two tr
  rw [normGroup_def, range_normUnits_quadraticAlgebra] at hi
  rw [normCharacter_quadraticAlgebra_apply _ hi, hilbertSymbol_comm, ← Int.units_ne_iff_eq_neg]
  exact (not_congr (localSymbol_eq_zero_iff_hilbertSymbol_eq_one hζ tr a d).symm).trans
    ZMod.ne_zero_iff_eq_one
