/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Global.QuadraticCharacter.Local
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Ramification
/-! # Finite norm signs of quadratic candidate genus extensions

Unramifiedness at every finite prime gives positive signs on minus one. -/
public section
open IsDedekindDomain NumberField
namespace TauCeti.ClassFieldTheory
open Multiquadratic
/-- For a quadratic candidate genus extension, all finite signs at minus one are positive. -/
theorem finiteNormCharacter_neg_one_candidateGenusField {d : ℤ} (hd : Squarefree d)
    [Algebra.IsQuadraticExtension (candidateGenusFieldBase hd) (candidateGenusField hd)]
    (v : HeightOneSpectrum (𝓞 (candidateGenusFieldBase hd))) :
    finiteNormCharacter (candidateGenusFieldBase hd) (candidateGenusField hd) v (-1) = 1 := by
  apply finiteNormCharacter_neg_one_of_notMem_ramifiedPrimes
  rw [Chebotarev.notMem_ramifiedPrimes_iff_isUnramifiedIn]
  exact isUnramifiedIn_candidateGenusField hd v.asIdeal
end TauCeti.ClassFieldTheory
