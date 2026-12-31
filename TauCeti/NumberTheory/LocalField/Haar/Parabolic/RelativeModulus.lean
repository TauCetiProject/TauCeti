/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RelativeModulus
public import TauCeti.NumberTheory.LocalField.Haar.Parabolic.Modulus
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.LeviProjection
import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.ConjModulus
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Modulus

/-!
# The relative modulus of a standard parabolic subgroup of `GL_n` is its modulus character

Let `F` be a nonarchimedean local field with residue field of order `q`, and let `A` be a
commutative semiring in which `q` is the unit `u`. The general linear group `GL m F` is unimodular
for `A`-valued Haar measures: right translations preserve them. Let `P = M ⋉ N` be the standard
parabolic subgroup of the block upper triangular matrices for a ranking `b` of the indices. Its
relative modulus `δ_P / δ_{GL m F}` (`TauCeti.HaarMeasureWithValues.relativeModulus`), the
character by which the smooth dual of a representation compactly induced from `P` differs from the
induction of the smooth dual, is then the modulus character `δ_P` defined through the conjugation
action of `P` on `N` (`TauCeti.blockModulusChar`).

So `δ_P`, written with the adjoint action on the Lie algebra of `N`, is the modular character of
`P`, with coefficients in `A`. For a square root of `q` in `A` the character `blockModulusChar` is
`δ_P^{1/2}`, the twist in normalized parabolic induction.

## Main results

* `Matrix.GeneralLinearGroup.rightTranslationCharacter_eq_one`: `GL m F` is unimodular for
  `A`-valued Haar measures.
* `TauCeti.relativeModulus_blockTriangularGroup`: the relative modulus of the standard parabolic
  subgroup `P` is the modulus character `δ_P`.
* `TauCeti.relativeModulus_blockTriangularGroup_id`: for the upper triangular subgroup it is
  `∏_{i < j} u ^ (v(p_j) - v(p_i))` in terms of the diagonal entries `p_i`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open Matrix ValuativeRel TauCeti

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : Type*}

/-- **`GL m F` is unimodular** for Haar measures with values in a semiring `A`, over a
nonarchimedean local field `F`: right translations preserve them. -/
@[simp]
theorem Matrix.GeneralLinearGroup.rightTranslationCharacter_eq_one {m : Type*} [Fintype m]
    [DecidableEq m] [Semiring A] {U₀ : OpenSubgroup (GL m F)} (hU₀ : IsCompact (U₀ : Set (GL m F)))
    (h : HasUnitProOrder A U₀) :
    HaarMeasureWithValues.rightTranslationCharacter A hU₀ h = 1 := by
  have : NonarchimedeanGroup (GL m F) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  exact HaarMeasureWithValues.rightTranslationCharacter_eq_one_of_modulus_conj_eq_one hU₀ h
    GeneralLinearGroup.modulus_conj_eq_one

namespace TauCeti

variable [CommSemiring A]

section Block

variable {m α : Type*} [Fintype m] [DecidableEq m] [LinearOrder α] {b : m → α}
  {U₀ : OpenSubgroup (GL m F)} (hU₀ : IsCompact (U₀ : Set (GL m F))) (h : HasUnitProOrder A U₀)

/-- **The relative modulus of a standard parabolic subgroup is its modulus character.** Over a
nonarchimedean local field `F` whose residue field has order `q`, and for a unit `u` of `A` equal
to `q`, the relative modulus `δ_P / δ_{GL m F}` of the standard parabolic subgroup `P` with
`A`-valued Haar measures is `blockModulusChar F b u`, the character `δ_P` defined through the
adjoint action of `P` on the Lie algebra of its unipotent radical. -/
theorem relativeModulus_blockTriangularGroup {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F]) :
    HaarMeasureWithValues.relativeModulus A hU₀ h (isClosed_blockTriangularGroup (b := b)) =
      blockModulusChar F b u := by
  have : NonarchimedeanGroup (GL m F) :=
    IsTopologicalGroup.nonarchimedeanGroup_of_weaklyLocallyCompactSpace
  refine MonoidHom.ext fun p ↦ ?_
  rw [Units.blockModulusChar_apply]
  refine HaarMeasureWithValues.relativeModulus_apply_of_modulus_conj_eq_zpow hU₀ h _
    (GeneralLinearGroup.rightTranslationCharacter_eq_one hU₀ h) hu ?_
  rw [modulus_conj_blockTriangularGroup, conjModulus_unitriangularSubgroup_eq_zpow]

end Block

section Borel

variable {m : Type*} [Fintype m] [LinearOrder m] {U₀ : OpenSubgroup (GL m F)}
  (hU₀ : IsCompact (U₀ : Set (GL m F))) (h : HasUnitProOrder A U₀)

/-- **The relative modulus of the upper triangular subgroup.** For a unit `u` of `A` equal to the
order `q` of the residue field, the relative modulus of the upper triangular subgroup of `GL m F`
is `∏_{i < j} u ^ (v(p_j) - v(p_i))`, in terms of the diagonal entries `p_i`. -/
theorem relativeModulus_blockTriangularGroup_id {u : Aˣ} (hu : (u : A) = Nat.card 𝓀[F])
    (p : upperTriangularGroup m F) :
    HaarMeasureWithValues.relativeModulus A hU₀ h (isClosed_blockTriangularGroup (b := id))
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) =
      borelModulusChar ((zpowersHom Aˣ u⁻¹).comp (normalizedValuation F))
        (UpperTriangularGroup.diag p) := by
  rw [relativeModulus_blockTriangularGroup hU₀ h hu, Units.blockModulusChar_id]

end Borel

end TauCeti
