/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Faithful.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Differential
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ClosedSubgroup
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Differential
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Maximal
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.OffDiagonal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Tangent
import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.SmoothConnected

/-!
# Tangent vectors of a maximal torus

The Lie algebra of a split maximal torus `T` of an affine group `G` is the image of the differential
of the inclusion of `T`, and it is abelian. This holds over every commutative ring.

Over an algebraically closed field of characteristic zero, `T` accounts for all semisimple tangent
vectors which commute with it: a tangent vector `d` of `G` that is fixed by the adjoint action of
`T` and acts semisimply in a faithful representation `V` lies in the Lie algebra of `T`.

For the proof, `T` and `d` have a joint eigenbasis in `V`. The closed subgroup of `G` acting
diagonally in this basis is diagonalizable, contains `T`, and has `d` as a tangent vector. In
characteristic zero its identity component is a torus with the same Lie algebra, and it equals `T`
by maximality.

## Main declarations

* `TauCeti.SplitMaximalTorus.lieSubalgebra_definingIdeal`: `Lie T` is the image of the differential
  of the inclusion of `T`.
* `TauCeti.SplitMaximalTorus.lie_eq_zero_of_mem_lieSubalgebra_definingIdeal`: `Lie T` is abelian.
* `TauCeti.SplitMaximalTorus.mem_lieSubalgebra_of_isSemisimple_differential`: semisimple tangent
  vectors fixed by a maximal torus are tangent to it.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 12 and 17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§8 and 11.
-/

public section

open CategoryTheory Module TauCeti

universe u

namespace TauCeti

/-- The elements of a closed subgroup `G` of `GLₙ` which are diagonal matrices form a
diagonalizable group. This is separate from the proof below, where unifying the coordinate algebra
of `GLₙ` with a finite-type Hopf algebra is slow. -/
private theorem groupLikeSpanned_quotient_map_diagonalTorus {k : Type u} [Field k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) {n : ℕ}
    (φ : GeneralLinear.coordinateHopfAlgebra k n →ₐc[k] G) (hφ : Function.Surjective φ) :
    DiagonalizableGroup.groupLikeSpannedProperty k (FiniteTypeCommHopfAlgCat.quotient G
      ((GeneralLinear.diagonalTorusDefiningIdeal k n).map φ)) :=
  DiagonalizableGroup.groupLikeSpannedProperty.quotient_map k
    (Q := FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k n))
    (CommHopfAlgCat.ofHom φ) hφ
    ((GeneralLinear.splitTorusCommHopfAlgProperty_quotient_diagonalTorusDefiningIdeal
      k _).groupLikeSpanned k _)

namespace SplitMaximalTorus

/-- The Lie algebra of a split maximal torus is the image of the differential of its inclusion. -/
theorem lieSubalgebra_definingIdeal {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R}
    [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r) :
    T.definingIdeal.lieSubalgebra (B := R) =
      (derivationCompLieHom (B := R) T.coordinateMap.hom).range := by
  rw [← HopfIdeal.lieSubalgebra_kerOfSurjective _ T.surjective]
  congr 1
  ext x
  simp

/-- The Lie algebra of a split maximal torus is abelian: two of its tangent vectors commute. -/
theorem lie_eq_zero_of_mem_lieSubalgebra_definingIdeal {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r)
    {x y : Derivation R H (Bialgebra.CounitAlgebra R H R)}
    (hx : x ∈ T.definingIdeal.lieSubalgebra (B := R))
    (hy : y ∈ T.definingIdeal.lieSubalgebra (B := R)) : ⁅x, y⁆ = 0 := by
  rw [lieSubalgebra_definingIdeal, LieHom.mem_range] at hx hy
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  rw [← LieHom.map_lie, trivial_lie_zero, map_zero]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {r : ℕ}

/-- **A semisimple tangent vector commuting with a maximal torus is tangent to the torus.** Here
commuting means that the adjoint action of the torus fixes `x`, and semisimplicity is tested in a
faithful representation `V`. -/
theorem mem_lieSubalgebra_of_isSemisimple_differential (T : SplitMaximalTorus k H r)
    (V : Type u) [AddCommGroup V] [Module k V] [Comodule k H V]
    (hV : Comodule.IsFaithful (k := k) (H := H) (V := V))
    {x : Dual k (Bialgebra.CotangentSpace k H)}
    (hx : x ∈ Derivation.adjointWeightSpace T.coordinateMap.hom 1)
    (hss : (Comodule.differential (R := k) (H := H) (M := V)
      (Derivation.cotangentLinearEquiv (B := k) x)).IsSemisimple) :
    Derivation.cotangentLinearEquiv (B := k) x ∈ T.definingIdeal.lieSubalgebra (B := k) := by
  classical
  set d := Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k) x
  have := hV.finite
  obtain ⟨b, χ, μ, hb⟩ := DiagonalizableGroup.exists_basis_mem_weightSpace_and_eigenspace
    T.coordinateMap.hom.toCoalgHom hss
    fun _ _ hv ↦ Derivation.differential_mem_weightSpace_of_mem_adjointWeightSpace_one hx hv
  let φ := Comodule.coordinateBialgHom (H := H) b
  have hφ : Function.Surjective φ :=
    (Comodule.coordinateBialgHom_surjective_iff_isFaithful b).mpr hV
  let D := GeneralLinear.diagonalTorusDefiningIdeal k (finrank k V)
  let I : HopfIdeal k H := D.map φ
  have hD := GeneralLinear.diagonalTorusDefiningIdeal_toIdeal_eq_span k (N := finrank k V)
  have hX (i j : Fin (finrank k V)) : φ (GeneralLinear.coordinateHopfAlgebraAlgEquiv k _
      (GeneralLinear.coordinateRingMap k _ (MvPolynomial.X (i, j)))) =
      Comodule.matrixCoefficient (R := k) (C := H) (b.coord i) (b j) :=
    (Comodule.coordinateBialgHom_X b i j).trans (Comodule.coefficientMatrix_apply ..)
  have hIT : I ≤ T.definingIdeal := by
    refine HopfIdeal.map_le_iff.mpr fun y hy ↦ ?_
    rw [← HopfIdeal.mem_toIdeal, hD] at hy
    refine Ideal.span_le (I := T.definingIdeal.toIdeal.comap (φ : _ →+* H)).mpr ?_ hy
    intro z hz
    obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.mem_offDiagonalCoordinateSet k).mp hz
    have h := DiagonalizableGroup.map_matrixCoefficient_of_mem_weightSpace
      T.coordinateMap.hom.toCoalgHom (hb j).1 (b.coord i)
    rw [SetLike.mem_coe, Ideal.mem_comap, HopfIdeal.mem_toIdeal, T.mem_definingIdeal,
      RingHom.coe_coe, hX]
    refine h.trans ?_
    simp [Finsupp.single_eq_of_ne hij]
  have hdI : d ∈ I.lieSubalgebra (B := k) := by
    rw [HopfIdeal.lieSubalgebra_map, LieSubalgebra.mem_comap, derivationCompLieHom_apply,
      HopfIdeal.mem_lieSubalgebra_iff_of_toIdeal_eq_span _ hD]
    intro z hz
    obtain ⟨i, j, hij, rfl⟩ := (GeneralLinear.mem_offDiagonalCoordinateSet k).mp hz
    apply (Bialgebra.CounitAlgebra.algEquivSelf k _ k).injective
    rw [algEquivSelf_derivationComp_apply, map_zero]
    refine (congrArg (fun y ↦ Bialgebra.CounitAlgebra.algEquivSelf k H k (d y)) (hX i j)).trans ?_
    rw [d.apply_matrixCoefficient, (hb j).2]
    simp [Finsupp.single_eq_of_ne hij]
  let G := FiniteTypeCommHopfAlgCat.of k H
  let J : HopfIdeal k G := HopfIdeal.identityComponent (H := G) I
  have hJT : J ≤ T.definingIdeal := HopfIdeal.identityComponent_le_of_le hIT
    (torusCommHopfAlgProperty.geometricallyConnected k _
      (splitTorusCommHopfAlgProperty.torus k _ T.splitTorus_quotient))
  have hJ : torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G J) :=
    torus_quotient_identityComponent (G := G) (groupLikeSpanned_quotient_map_diagonalTorus G φ hφ)
  have hTJ := ((HopfIdeal.isMaximalTorus_iff _ _ _).mp T.isMaximalTorus).2 J hJ hJT
  rw [← HopfIdeal.lieSubalgebra_identityComponent (H := G) I] at hdI
  exact HopfIdeal.lieSubalgebra_antitone hTJ hdI

end SplitMaximalTorus

end TauCeti
