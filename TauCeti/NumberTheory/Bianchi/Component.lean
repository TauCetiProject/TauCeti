/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Projective
public import TauCeti.NumberTheory.Bianchi.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Congruence.Level.Commensurable
import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient

/-!
# Projective images of Bianchi component groups

Over any number field, for every nonzero level and nonzero fractional ideal, the projective
component group is commensurable with `bianchi K ι`.

With one infinite place the determinant-one image has index two at every level and in every
component. At unit level in the principal component this gives index two for `bianchi K ι`
in the projective image of `GL₂(𝓞 K)`. The factor of two comes from the square classes of
the **integral units**.

See J. E. Cremona, *Hyperbolic tessellations, modular symbols, and elliptic curves over
complex quadratic fields*, §2.2, p. 283.
-/

public section

open Matrix NumberField
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti.Gamma0Component

variable {K : Type*} [Field K] (ι : K →+* ℂ)

variable (𝔫 : Ideal (𝓞 K)) (𝔞 : FractionalIdeal (𝓞 K)⁰ K)

/-- In the principal component the special linear image is the Bianchi image of the
integral `SL₂` level `Γ₀`. -/
theorem map_bianchiGLMap_detOnePart_one [IsFractionRing (𝓞 K) K] :
    (Gamma0Component 𝔫 (1 : FractionalIdeal (𝓞 K)⁰ K)).detOnePart.map
      (bianchiGLMap ι) = ((GL2K0 𝔫).comap SpecialLinearGroup.toGL).map (bianchiMap K ι) := by
  have hcomp :
      (bianchiGLMap ι).comp
        ((GeneralLinearGroup.map (algebraMap (𝓞 K) K)).comp SpecialLinearGroup.toGL) =
        bianchiMap K ι :=
    MonoidHom.ext (bianchiGLMap_map_toGL ι)
  rw [detOnePart_one, Subgroup.map_map, hcomp]

/-- The projective determinant-one image at full level in the principal component
is the classical Bianchi group. -/
theorem map_bianchiGLMap_detOnePart_top_one [IsFractionRing (𝓞 K) K] :
    (Gamma0Component ⊤ (1 : FractionalIdeal (𝓞 K)⁰ K)).detOnePart.map (bianchiGLMap ι) =
      bianchi K ι := by
  rw [map_bianchiGLMap_detOnePart_one, GL2K0_top, Subgroup.comap_top, Subgroup.map_top,
    bianchi_def]

/-- The classical Bianchi group lies in the projective image of the full integral group. -/
theorem bianchi_le_map_bianchiGLMap_top_one [IsFractionRing (𝓞 K) K] :
    bianchi K ι ≤ (Gamma0Component ⊤ (1 : FractionalIdeal (𝓞 K)⁰ K)).map
      (bianchiGLMap ι) := by
  rw [← map_bianchiGLMap_detOnePart_top_one]
  exact Subgroup.map_mono (Subgroup.detOnePart_le _)

variable [NumberField K]

/-- The index of the special linear image in a projective component group over a number
field is `2 ^ (r + 1)`, where `r` is the unit rank. -/
theorem relIndex_map_bianchiGLMap_detOnePart :
    ((Gamma0Component 𝔫 𝔞).detOnePart.map (bianchiGLMap ι)).relIndex
      ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) = 2 ^ (NumberField.Units.rank K + 1) := by
  rw [← units_sq_index_eq, ← relIndex_map_mk_detOnePart 𝔫 𝔞]
  simp only [Subgroup.relIndex_map_map, ker_bianchiGLMap, ProjGenLinGroup.ker_mk]

/-- Over a number field with one infinite place the projective `SL₂` image has index two
at every level and in every component. -/
theorem relIndex_map_bianchiGLMap_detOnePart_of_card_infinitePlace_eq_one
    (hK : Fintype.card (InfinitePlace K) = 1) :
    ((Gamma0Component 𝔫 𝔞).detOnePart.map (bianchiGLMap ι)).relIndex
      ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)) = 2 := by
  rw [relIndex_map_bianchiGLMap_detOnePart,
    (NumberField.Units.rank_eq_zero_iff_card_infinitePlace_eq_one K).mpr hK, zero_add, pow_one]

/-- At unit level the classical Bianchi group has index two in the projective image of
`GL₂(𝓞 K)` for a number field with one infinite place. -/
theorem relIndex_bianchi_map_bianchiGLMap_top_one
    (hK : Fintype.card (InfinitePlace K) = 1) :
    (bianchi K ι).relIndex ((Gamma0Component ⊤ (1 : FractionalIdeal (𝓞 K)⁰ K)).map
      (bianchiGLMap ι)) = 2 := by
  rw [← map_bianchiGLMap_detOnePart_top_one]
  exact relIndex_map_bianchiGLMap_detOnePart_of_card_infinitePlace_eq_one ι ⊤ 1 hK

variable {𝔫 𝔞}

/-- At nonzero level the projective component group is commensurable with the classical
Bianchi group, for every nonzero fractional ideal. -/
theorem commensurable_map_bianchiGLMap_bianchi (h𝔫 : 𝔫 ≠ ⊥) (h𝔞 : 𝔞 ≠ 0) :
    ((Gamma0Component 𝔫 𝔞).map (bianchiGLMap ι)).Commensurable (bianchi K ι) := by
  refine ((commensurable h𝔫 top_ne_bot h𝔞 one_ne_zero).map (bianchiGLMap ι)).trans ?_
  constructor
  · exact Subgroup.isFiniteRelIndex_of_le_right _ (bianchi_le_map_bianchiGLMap_top_one ι)
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      ← map_bianchiGLMap_detOnePart_top_one, relIndex_map_bianchiGLMap_detOnePart]
    positivity

end TauCeti.Gamma0Component
