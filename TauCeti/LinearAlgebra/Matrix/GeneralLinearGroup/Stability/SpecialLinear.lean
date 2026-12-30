/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DeterminantK1
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stability
public import TauCeti.RingTheory.StableRange.Commutative
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Elementary reduction over commutative rings

Let `R` be a commutative ring of Bass stable range at most `1`
(`TauCeti.HasStableRangeLE R 1`), for instance a commutative semilocal or local ring. Surjective
stability makes every class of `K₁(R)` the class of a `1 × 1` matrix, so a class of determinant
one is trivial: `SK₁(R) = 1` and the determinant is an isomorphism `K₁(R) ≃* Rˣ`. Injective
stability then identifies the elementary subgroup in every size `n ≥ 2` with the kernel of
`GLₙ(R) → K₁(R)`, so

  `Eₙ(R) = SLₙ(R)`, the invertible matrices of determinant one,

for every finite index type. In sizes `0` and `1` both groups are trivial.

The last step works in any stable range once `SK₁(R) = 1` is known: if `R` has stable range at most
`s` and `SK₁(R) = 1`, then `Eₙ(R) = SLₙ(R)` for every `n ≥ s + 1`.

## Main results

* `TauCeti.specialAlgebraicK1_eq_bot_of_hasStableRangeLE_one`: `SK₁(R) = 1` for a commutative
  ring of stable range at most `1`.
* `TauCeti.AlgebraicK1.mk_eq_one_iff_det_eq_one_of_hasStableRangeLE_one`: over such a ring the
  class of an invertible matrix in `K₁(R)` is trivial exactly when its determinant is one.
* `TauCeti.elementarySubgroup_eq_ker_det_of_specialAlgebraicK1_eq_bot`: over a commutative ring of
  stable range at most `s` with `SK₁(R) = 1`, an invertible matrix of size at least `s + 1` is a
  product of elementary matrices exactly when its determinant is one.
* `TauCeti.elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one`: over a commutative ring of stable
  range at most `1`, an invertible matrix of any finite size is a product of elementary matrices
  exactly when its determinant is one.
* `RingHom.specialLinearGroup_map_surjective_of_hasStableRangeLE_one`: a surjection onto a ring
  of stable range at most one lifts all special linear matrices. Mathlib's
  `Matrix.SpecialLinearGroup.range_toGL_eq_ker_det` identifies determinant-one lifts, using
  `TauCeti.elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one` for elementary generation
  and `RingHom.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq` to lift elementary matrices.
* `TauCeti.specialAlgebraicK1_eq_bot_of_finite_maximalSpectrum` and
  `TauCeti.elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum`: the same for commutative
  semilocal rings, in particular for commutative local rings.
* `TauCeti.AlgebraicK1.map_algebraMap_injective`: for a commutative semilocal ring `R` and an
  `R`-algebra `B` with injective structure map, `K₁(R) → K₁(B)` is injective.
* `TauCeti.specialAlgebraicK1_zmod_eq_bot`: `SK₁(ℤ ⧸ n) = 1` for every `n`, the ring `ℤ ⧸ n`
  being finite, hence semilocal, for `n ≠ 0`, and `ℤ` for `n = 0`.

## References

* H. Bass, *K-theory and stable algebra*, Publ. Math. IHÉS 22 (1964), §4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Chapter III, Lemma 1.4 and Example 1.1.1.
-/

public section

open Matrix

namespace TauCeti

variable {R : Type*} [CommRing R]

/-- **`SK₁` vanishes in stable range one.** Over a commutative ring of Bass stable range at most
`1`, every class of `K₁(R)` is represented by a `1 × 1` matrix, so the determinant
`K₁(R) →* Rˣ` is injective and `SK₁(R)` is trivial. -/
theorem specialAlgebraicK1_eq_bot_of_hasStableRangeLE_one (hR : HasStableRangeLE R 1) :
    specialAlgebraicK1 R = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨g, rfl⟩ := AlgebraicK1.mk_surjective hR le_rfl x
  have hg : g ∈ (GeneralLinearGroup.det : GL (Fin 1) R →* Rˣ).ker :=
    AlgebraicK1.mk_mem_specialAlgebraicK1_iff.1 hx
  rw [GeneralLinearGroup.ker_det_eq_bot_of_subsingleton, Subgroup.mem_bot] at hg
  rw [hg, map_one]

/-- In stable range one, the class of an invertible matrix in `K₁(R)` is trivial exactly when its
determinant is one, since `SK₁(R)` vanishes. -/
theorem AlgebraicK1.mk_eq_one_iff_det_eq_one_of_hasStableRangeLE_one (hR : HasStableRangeLE R 1)
    {n : ℕ} {u : GL (Fin n) R} :
    AlgebraicK1.mk R n u = 1 ↔ GeneralLinearGroup.det u = 1 := by
  rw [← AlgebraicK1.mk_mem_specialAlgebraicK1_iff,
    specialAlgebraicK1_eq_bot_of_hasStableRangeLE_one hR, Subgroup.mem_bot]

/-- **Elementary reduction when `SK₁` vanishes.** Over a commutative ring of Bass stable range at
most `s` with `SK₁(R) = 1`, an invertible matrix of size at least `s + 1` is a product of elementary
matrices exactly when its determinant is one: injective stability identifies `E n R` with the kernel
of `GLₙ(R) → K₁(R)`. -/
theorem elementarySubgroup_eq_ker_det_of_specialAlgebraicK1_eq_bot {s : ℕ}
    (hR : HasStableRangeLE R s) (h : specialAlgebraicK1 R = ⊥) {n : Type*} [Fintype n]
    [DecidableEq n] (hn : s + 1 ≤ Fintype.card n) :
    elementarySubgroup n R = GeneralLinearGroup.det.ker := by
  refine le_antisymm elementarySubgroup_le_ker_det fun g hg ↦ ?_
  rw [← (Fintype.equivFin n).symm.map_reindexGL_elementarySubgroup]
  refine ⟨(Fintype.equivFin n).reindexGL R g, ?_, by simp⟩
  rw [← AlgebraicK1.ker_mk_eq_elementarySubgroup hR hn, SetLike.mem_coe, MonoidHom.mem_ker,
    ← Subgroup.mem_bot, ← h, AlgebraicK1.mk_mem_specialAlgebraicK1_iff, Equiv.det_reindexGL]
  exact hg

/-- **Elementary reduction in stable range one.** Over a commutative ring of Bass stable range at
most `1`, an invertible matrix of any finite size is a product of elementary matrices exactly when
its determinant is one: `E n R = SL n R`. -/
theorem elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one (hR : HasStableRangeLE R 1)
    (n : Type*) [Fintype n] [DecidableEq n] :
    elementarySubgroup n R = GeneralLinearGroup.det.ker := by
  rcases le_or_gt (Fintype.card n) 1 with hn | hn
  · -- In size at most one both groups are trivial.
    have : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp hn
    refine le_antisymm elementarySubgroup_le_ker_det ?_
    rw [GeneralLinearGroup.ker_det_eq_bot_of_subsingleton]
    exact bot_le
  · exact elementarySubgroup_eq_ker_det_of_specialAlgebraicK1_eq_bot hR
      (specialAlgebraicK1_eq_bot_of_hasStableRangeLE_one hR) hn

/-- **`SK₁` of a semilocal ring vanishes.** For a commutative ring with finitely many maximal
ideals, in particular a commutative local ring, `SK₁(R)` is trivial, so the determinant is an
isomorphism `K₁(R) ≃* Rˣ`. -/
theorem specialAlgebraicK1_eq_bot_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)] :
    specialAlgebraicK1 R = ⊥ :=
  specialAlgebraicK1_eq_bot_of_hasStableRangeLE_one
    (hasStableRangeLE_one_of_finite_maximalSpectrum R)

/-- For a commutative semilocal ring `R`, such as a local ring, and an `R`-algebra `B` with
injective structure map, the map `K₁(R) → K₁(B)` is injective. For a discrete valuation ring `O`
with fraction field `L` this is exactness of `1 → K₁(O) → K₁(L)`. -/
theorem AlgebraicK1.map_algebraMap_injective [Finite (MaximalSpectrum R)] {B : Type*}
    [CommRing B] [Algebra R B] [FaithfulSMul R B] :
    Function.Injective (AlgebraicK1.map (algebraMap R B)) :=
  AlgebraicK1.map_injective_of_specialAlgebraicK1_eq_bot
    specialAlgebraicK1_eq_bot_of_finite_maximalSpectrum (FaithfulSMul.algebraMap_injective R B)

/-- Over a commutative ring with finitely many maximal ideals, in particular a commutative local
ring, an invertible matrix is a product of elementary matrices exactly when its determinant is
one. -/
theorem elementarySubgroup_eq_ker_det_of_finite_maximalSpectrum [Finite (MaximalSpectrum R)]
    (n : Type*) [Fintype n] [DecidableEq n] :
    elementarySubgroup n R = GeneralLinearGroup.det.ker :=
  elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one
    (hasStableRangeLE_one_of_finite_maximalSpectrum R) n

/-- **`SK₁(ℤ ⧸ n)` vanishes**, so the determinant is an isomorphism `K₁(ℤ ⧸ n) ≃* (ℤ ⧸ n)ˣ`: for
`n ≠ 0` the ring `ℤ ⧸ n` is finite, hence semilocal, and `ZMod 0` is the Euclidean domain `ℤ`. -/
theorem specialAlgebraicK1_zmod_eq_bot (n : ℕ) : specialAlgebraicK1 (ZMod n) = ⊥ := by
  rcases n with _ | n
  · -- `ZMod 0` is `ℤ` by definition.
    exact specialAlgebraicK1_eq_bot_of_euclideanDomain ℤ
  · exact specialAlgebraicK1_eq_bot_of_finite_maximalSpectrum

end TauCeti

open Matrix.SpecialLinearGroup TauCeti

/-- A surjective ring homomorphism into a commutative ring of Bass stable range at most one
induces a surjection on special linear groups in every finite matrix size. -/
theorem RingHom.specialLinearGroup_map_surjective_of_hasStableRangeLE_one
    {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (hS : HasStableRangeLE S 1) :
    Function.Surjective (SpecialLinearGroup.map (n := n) f) := by
  intro A
  have hA : toGL A ∈ elementarySubgroup n S := by
    rw [elementarySubgroup_eq_ker_det_of_hasStableRangeLE_one hS, MonoidHom.mem_ker]
    exact coeToGL_det A
  obtain ⟨B, hB, hmap⟩ := f.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq hf hA
  have hdet : B ∈ (GeneralLinearGroup.det : GeneralLinearGroup n R →* Rˣ).ker :=
    elementarySubgroup_le_ker_det hB
  rw [← range_toGL_eq_ker_det] at hdet
  obtain ⟨C, rfl⟩ := hdet
  exact ⟨C, toGL_injective ((toGL_map f C).trans hmap)⟩
