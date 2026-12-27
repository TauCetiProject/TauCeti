/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Stupid

/-!
# Check: the brutal filtration of `X = X` does not degenerate at the first page

Let `X` be a nonzero object of an abelian category and `K` the complex `𝟙 : X ⟶ X` in degrees `0`
and `1`, with its brutal filtration. The first differential of the spectral sequence is the identity
of `X`, so the spectral sequence does not degenerate at the first page
(`not_degeneratesAt_one`), and `H¹(σ^{≥ 1} K) = X ⟶ H¹(K) = 0` is not a monomorphism
(`not_mono_homologyMap`).
-/

public section

open CategoryTheory Limits CochainComplex

namespace TauCeti.Examples.StupidFiltration

variable {C : Type*} [Category* C] [Abelian C] {X : C}

/-- The differential of the complex `𝟙 : X ⟶ X` in degrees `0` and `1` vanishes only if `X = 0`. -/
theorem double_id_d_eq_zero_iff :
    (HomologicalComplex.double (𝟙 X) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl).d 0 1 = 0 ↔
      IsZero X := by
  rw [HomologicalComplex.double_d _ _ (by decide), IsZero.iff_id_eq_zero,
    Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

/-- The spectral sequence of the brutal filtration of `𝟙 : X ⟶ X` does not degenerate at the first
page if `X` is nonzero. -/
theorem not_degeneratesAt_one (hX : ¬ IsZero X) :
    ¬ (stupidFiltrationSpectralSequence
      (HomologicalComplex.double (𝟙 X) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl)).DegeneratesAt 1 :=
  fun h ↦ hX <| double_id_d_eq_zero_iff.1 <|
    (degeneratesAt_one_stupidFiltrationSpectralSequence_iff _).1 h 0 1

/-- For the complex `K` given by `𝟙 : X ⟶ X` in degrees `0` and `1` with `X` nonzero, the map
`H¹(σ^{≥ 1} K) ⟶ H¹(K)` is not a monomorphism. -/
theorem not_mono_homologyMap (hX : ¬ IsZero X) :
    ¬ Mono (HomologicalComplex.homologyMap (stupidFiltration
      (HomologicalComplex.double (𝟙 X) (c := .up ℤ) (i₀ := 0) (i₁ := 1) rfl) (-1)).arrow 1) :=
  fun h ↦ hX <| double_id_d_eq_zero_iff.1 <|
    (mono_homologyMap_stupidFiltration_arrow_iff _ (-1)).1 h

end TauCeti.Examples.StupidFiltration
