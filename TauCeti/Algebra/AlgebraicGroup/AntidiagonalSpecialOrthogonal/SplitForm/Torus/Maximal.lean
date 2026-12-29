/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Torus.Even
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# The split maximal tori of the split special orthogonal groups

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`) over any commutative ring `R`, with no assumption on `2`. The
diagonal torus

```text
diag(t₁, …, tₙ, (1), tₙ⁻¹, …, t₁⁻¹),    n = l / 2,
```

is a split maximal torus, over every `R` and on every geometric fiber, of

* the determinant-one subgroup scheme `ker(det) ⊆ O(q_l)`, for every `l`; for odd `l` this is the
  special orthogonal group scheme `SO(q_l)`;
* the special orthogonal group scheme `SO(q_{2n})`, the kernel of the Dickson invariant.

In characteristic two the determinant is trivial on `O(q_{2n})`, so the two groups differ for even
`l`, and `ker(det) = O(q_{2n})` is disconnected there. The torus is maximal in both.

The content is that a diagonal matrix which preserves `q_l` and has determinant one lies in the
torus, over every commutative ring. Its entries in mirror-image positions multiply to one because it
preserves the polar form, and for odd `l` the middle entry is one because of the determinant. (The
form only gives that its square is one.) Maximality follows by
`TauCeti.SplitMaximalTorus.ofDiagonalPoints`, since the weights `±εᵢ` and `0` of the diagonal
entries are pairwise distinct in every characteristic.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal`:

* `exists_eq_diagonal_torusCharacter_of_isDiag`: a diagonal matrix in `ker(det) ⊆ O(q_l)` is the
  matrix of a point of the torus.
* `mem_range_splitFormDiagonalTorusPoints_iff_isDiag`,
  `mem_range_splitEvenDiagonalTorusPoints_iff_isDiag`: the points of the torus are the points with a
  diagonal matrix.
* `splitFormSplitMaximalTorus`: the split maximal torus of `ker(det) ⊆ O(q_l)`.
* `splitEvenSplitMaximalTorus`: the split maximal torus of `SO(q_{2n})`.

## References

* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the diagonal maximal tori of the
  orthogonal groups.
* B. Conrad, *Reductive group schemes*, Appendix C, for the special orthogonal group scheme of
  the standard split form over any ring.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm mul_rev_eq_one_of_splitForm_diagonal_mulVec)

namespace TauCeti.AntidiagonalSpecialOrthogonal

universe u w

variable (R : Type u) [CommRing R]

/-! ### The determinant-one subgroup of `O(q_l)` -/

section SplitForm

variable (l : ℕ)

/-- **A diagonal matrix in `ker(det) ⊆ O(q_l)` lies in the diagonal torus**: over every commutative
ring, its entries are the values at some torus point of the characters `±εᵢ`, and `0` in the
middle. -/
theorem exists_eq_diagonal_torusCharacter_of_isDiag {A : Type w} [CommRing A] [Algebra R A]
    {g : GL (Fin l) A}
    (hg : g ∈ QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A)
    (hdiag : (g : Matrix (Fin l) (Fin l) A).IsDiag) :
    ∃ s : ULift.{u} (Fin (l / 2)) → Aˣ,
      g = GeneralLinearGroup.diagonal fun i ↦ torusCharacter s (diagonalTorusWeight.{u} l i) := by
  obtain ⟨d, rfl⟩ := mem_range_diagGL_iff.mpr hdiag
  obtain ⟨hform, hdet⟩ := (QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff _).mp hg
  rw [GeneralLinearGroup.coe_diagonal_apply] at hform hdet
  rw [det_diagonal] at hdet
  have hpair (i : Fin l) (hi : i ≠ i.rev) : d i * d i.rev = 1 :=
    Units.ext (mul_rev_eq_one_of_splitForm_diagonal_mulVec hform hi)
  let s : ULift.{u} (Fin (l / 2)) → Aˣ := fun k ↦ d (Fin.castLE (Nat.div_le_self l 2) k.down)
  -- The entries away from the middle.
  have key (i : Fin l) (hi : i ≠ i.rev) :
      d i = torusCharacter s (diagonalTorusWeight.{u} l i) := by
    by_cases h : (i : ℕ) < l / 2
    · obtain ⟨k, rfl⟩ : ∃ k : Fin (l / 2), Fin.castLE (Nat.div_le_self l 2) k = i :=
        ⟨⟨i, h⟩, Fin.ext rfl⟩
      exact (torusCharacter_diagonalTorusWeight_castLE l s k).symm
    · have hlt : (i.rev : ℕ) < l / 2 := by
        have h1 := Fin.val_rev i
        have h2 : (i : ℕ) ≠ i.rev := fun e ↦ hi (Fin.ext e)
        omega
      obtain ⟨k, hk⟩ : ∃ k : Fin (l / 2), Fin.castLE (Nat.div_le_self l 2) k = i.rev :=
        ⟨⟨i.rev, hlt⟩, Fin.ext rfl⟩
      have hinv : d i.rev = (d i)⁻¹ := eq_inv_of_mul_eq_one_right (hpair i hi)
      have hs : s (ULift.up k) = d i.rev := congrArg d hk
      rw [← Fin.rev_rev i, ← hk, torusCharacter_diagonalTorusWeight_rev_castLE, hs, hinv, inv_inv,
        hk, Fin.rev_rev]
  refine ⟨s, congrArg _ (funext fun i ↦ ?_)⟩
  by_cases hi : i = i.rev
  · -- The middle entry: both diagonal matrices have determinant one.
    have hprod : ∏ j, d j = ∏ j, torusCharacter s (diagonalTorusWeight.{u} l j) := Units.ext (by
      rw [Units.coe_prod, Units.coe_prod, hdet, prod_torusCharacter_diagonalTorusWeight])
    have herase : ∏ j ∈ Finset.univ.erase i, d j =
        ∏ j ∈ Finset.univ.erase i, torusCharacter s (diagonalTorusWeight.{u} l j) := by
      refine Finset.prod_congr rfl fun j hj ↦ key j fun h ↦ Finset.ne_of_mem_erase hj ?_
      have e1 := congrArg Fin.val hi
      have e2 := congrArg Fin.val h
      rw [Fin.val_rev] at e1 e2
      exact Fin.ext (by omega)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), herase,
      ← Finset.mul_prod_erase _ (fun j ↦ torusCharacter s (diagonalTorusWeight.{u} l j))
        (Finset.mem_univ i)] at hprod
    exact mul_right_cancel hprod
  · exact key i hi

/-- **The points of the diagonal torus of `ker(det) ⊆ O(q_l)`** are the points with a diagonal
matrix, over every commutative ring. -/
theorem mem_range_splitFormDiagonalTorusPoints_iff_isDiag {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv
      (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) →ₐ[R] A)) :
    p ∈ Set.range (splitFormDiagonalTorusPoints R l A) ↔
      ((QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A p : GL (Fin l) A) :
        Matrix (Fin l) (Fin l) A).IsDiag := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [detKernelPointsMulEquiv_splitFormDiagonalTorusPoints,
      GeneralLinearGroup.coe_diagonal_apply]
    exact isDiag_diagonal _
  · intro hp
    obtain ⟨s, hs⟩ := exists_eq_diagonal_torusCharacter_of_isDiag R l (Subtype.property _) hp
    obtain ⟨t, rfl⟩ := (SplitTorus.pointsMulEquiv (R := R) (A := A)).surjective s
    refine ⟨t, (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A).injective
      (Subtype.ext ?_)⟩
    rw [detKernelPointsMulEquiv_splitFormDiagonalTorusPoints]
    exact hs.symm

/-- Pre-composition with the coordinate morphism of the diagonal torus of `ker(det) ⊆ O(q_l)` is
the homomorphism `splitFormDiagonalTorusPoints`. -/
theorem mapDomain_splitFormDiagonalTorusCoordinateMap (A : Type w) [CommRing A] [Algebra R A] :
    BialgHom.mapDomain (A := A) (splitFormDiagonalTorusCoordinateMap R l).hom =
      splitFormDiagonalTorusPoints R l A :=
  -- The components of `mapPointsFunctor` are the maps `BialgHom.mapDomain` by definition.
  MonoidHom.ext fun p ↦ (splitFormDiagonalTorusPoints_apply R l A p).symm

/-- **The diagonal torus is a split maximal torus of `ker(det) ⊆ O(q_l)`**, of rank `l / 2`, over
every commutative ring and in every characteristic. For odd `l` the group is `SO(q_l)`. -/
noncomputable def splitFormSplitMaximalTorus :
    SplitMaximalTorus R (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
      (l / 2) :=
  SplitMaximalTorus.ofDiagonalPoints (splitFormDiagonalTorusCoordinateMap R l)
    (splitFormDiagonalTorusCoordinateMap_surjective R l)
    (fun k _ _ ↦ (QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) k).subtype.comp
      (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) k).toMonoidHom)
    (diagonalTorusWeight l) diagonalTorusWeight_injective
    (fun k _ _ t ↦ by
      rw [mapDomain_splitFormDiagonalTorusCoordinateMap]
      exact detKernelPointsMulEquiv_splitFormDiagonalTorusPoints R l k t)
    (fun k _ _ _ p hp ↦ by
      rw [mapDomain_splitFormDiagonalTorusCoordinateMap]
      exact (mem_range_splitFormDiagonalTorusPoints_iff_isDiag R l p).mpr hp)

/-- The coordinate map of the chosen torus of `ker(det) ⊆ O(q_l)` is restriction of functions to the
diagonal torus. -/
@[simp]
theorem splitFormSplitMaximalTorus_coordinateMap :
    (splitFormSplitMaximalTorus R l).coordinateMap = splitFormDiagonalTorusCoordinateMap R l := by
  rw [splitFormSplitMaximalTorus, SplitMaximalTorus.ofDiagonalPoints_coordinateMap]

end SplitForm

/-! ### The special orthogonal group in even rank -/

section Even

variable (n : ℕ) [NeZero n]

/-- The matrix of a point of `SO(q_{2n})` has determinant one and preserves `q_{2n}`. -/
theorem pointsMulEquiv_quotientPointsHom_mem_detKernelPointsSubgroup {A : Type w} [CommRing A]
    [Algebra R A]
    (p : WithConv (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n →ₐ[R] A)) :
    (QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) : GL (Fin (2 * n)) A) ∈
      QuadraticOrthogonal.detKernelPointsSubgroup R (2 * n) (splitForm R (2 * n)) A := by
  rw [← SplitFormUpperTriangular.pointsMulEquiv_mapPointsFunctor_evenRestriction]
  exact SplitFormUpperTriangular.pointsMulEquiv_mapPointsFunctor_evenRestriction_mem R n p

/-- **The points of the diagonal torus of `SO(q_{2n})`** are the points with a diagonal matrix, over
every commutative ring. -/
theorem mem_range_splitEvenDiagonalTorusPoints_iff_isDiag {A : Type w} [CommRing A] [Algebra R A]
    (p : WithConv (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n →ₐ[R] A)) :
    p ∈ Set.range (splitEvenDiagonalTorusPoints R n A) ↔
      ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).IsDiag := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [pointsMulEquiv_quotientPointsHom_splitEvenDiagonalTorusPoints,
      GeneralLinearGroup.coe_diagonal_apply]
    exact isDiag_diagonal _
  · intro hp
    obtain ⟨s, hs⟩ := exists_eq_diagonal_torusCharacter_of_isDiag R (2 * n)
      (pointsMulEquiv_quotientPointsHom_mem_detKernelPointsSubgroup R n p) hp
    obtain ⟨t, rfl⟩ := (SplitTorus.pointsMulEquiv (R := R) (A := A)).surjective s
    refine ⟨t, CommHopfAlgCat.quotientPointsHom_injective _ _ _
      ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A).injective
        (Subtype.ext ?_))⟩
    rw [pointsMulEquiv_quotientPointsHom_splitEvenDiagonalTorusPoints]
    exact hs.symm

/-- Pre-composition with the coordinate morphism of the diagonal torus of `SO(q_{2n})` is the
homomorphism `splitEvenDiagonalTorusPoints`. -/
theorem mapDomain_splitEvenDiagonalTorusCoordinateMap (A : Type w) [CommRing A] [Algebra R A] :
    BialgHom.mapDomain (A := A) (splitEvenDiagonalTorusCoordinateMap R n).hom =
      splitEvenDiagonalTorusPoints R n A :=
  -- The components of `mapPointsFunctor` are the maps `BialgHom.mapDomain` by definition.
  MonoidHom.ext fun p ↦ (splitEvenDiagonalTorusPoints_apply p).symm

/-- **The diagonal torus is a split maximal torus of `SO(q_{2n})`**, the kernel of the Dickson
invariant, of rank `2n / 2 = n`, over every commutative ring and in every characteristic. -/
noncomputable def splitEvenSplitMaximalTorus :
    SplitMaximalTorus R (QuadraticOrthogonal.splitDicksonKernelCoordinateHopfAlgebra R n)
      (2 * n / 2) :=
  SplitMaximalTorus.ofDiagonalPoints (splitEvenDiagonalTorusCoordinateMap R n)
    (splitEvenDiagonalTorusCoordinateMap_surjective R n)
    (fun k _ _ ↦
      (QuadraticOrthogonal.pointsSubgroup R (2 * n) (splitForm R (2 * n)) k).subtype.comp
        ((QuadraticOrthogonal.pointsMulEquiv R (2 * n) (splitForm R (2 * n)) k).toMonoidHom.comp
          (CommHopfAlgCat.quotientPointsHom _ (QuadraticOrthogonal.splitDicksonKernelHopfIdeal R n)
            (CommAlgCat.of R k)).hom))
    (diagonalTorusWeight (2 * n)) diagonalTorusWeight_injective
    (fun k _ _ t ↦ by
      rw [mapDomain_splitEvenDiagonalTorusCoordinateMap]
      exact pointsMulEquiv_quotientPointsHom_splitEvenDiagonalTorusPoints t)
    (fun k _ _ _ p hp ↦ by
      rw [mapDomain_splitEvenDiagonalTorusCoordinateMap]
      exact (mem_range_splitEvenDiagonalTorusPoints_iff_isDiag R n p).mpr hp)

/-- The coordinate map of the chosen torus of `SO(q_{2n})` is restriction of functions to the
diagonal torus. -/
@[simp]
theorem splitEvenSplitMaximalTorus_coordinateMap :
    (splitEvenSplitMaximalTorus R n).coordinateMap = splitEvenDiagonalTorusCoordinateMap R n := by
  rw [splitEvenSplitMaximalTorus, SplitMaximalTorus.ofDiagonalPoints_coordinateMap]

end Even

end TauCeti.AntidiagonalSpecialOrthogonal
