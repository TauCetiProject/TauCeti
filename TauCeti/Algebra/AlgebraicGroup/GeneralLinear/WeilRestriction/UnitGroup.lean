/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.Basic
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction.BaseChange
import TauCeti.Algebra.Matrix.BaseChange
import TauCeti.RingTheory.WeilRestriction.Smooth

/-!
# The Weil restriction of `GLₙ` as the unit group of a matrix algebra

Let `B` be a commutative `A`-algebra that is finitely generated and projective as an `A`-module,
and suppose that the `A`-algebra `Mₙ(B)` has a finite basis `b`. The points of `Res_{B/A} GLₙ` over
a commutative `A`-algebra `T` are the units of `Mₙ(B ⊗[A] T) ≅ Mₙ(B) ⊗[A] T`, so `Res_{B/A} GLₙ` is
the unit group of `Mₙ(B)`: the principal open `N ≠ 0` in the affine space of `Mₙ(B)`, where `N` is
the norm form of `Mₙ(B)` over `A` in the basis `b`. For `n = 1` this is
`TauCeti.Algebra.WeilRestriction.multiplicativeGroupUnitEquiv`.

Consequently the coordinate ring of `Res_{B/A} GLₙ` is a domain when `A` is a domain: since it is
flat over `A`, it embeds into its scalar extension to the fraction field of `A`, over which `B`
becomes free. The algebra `B` need not be reduced: for `B = A[X] ⧸ (X ^ N)` this is the integrality
of the group of jets of `GLₙ` of order `N`.

## Main declarations

* `TauCeti.Algebra.WeilRestriction.generalLinearUnitEquiv`: the coordinate ring of `Res_{B/A} GLₙ`
  is that of the unit group of `Mₙ(B)`.
* `TauCeti.Algebra.WeilRestriction.generalLinearPoints_comp_generalLinearUnitEquiv`: this
  isomorphism preserves the invertible matrix classified by a point.
* `TauCeti.Algebra.WeilRestriction.isDomain_generalLinear`,
  `TauCeti.Algebra.WeilRestriction.isDomain_generalLinear_iff`: the coordinate ring of
  `Res_{B/A} GLₙ` is a domain exactly when `A` is.

## References

* J. S. Milne, *Algebraic Groups* (2017), §2.i.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.Algebra.WeilRestriction

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

section Equiv

variable [Module.Finite A B] [Module.Projective A B] {ι : Type*} [Finite ι]
  (b : Module.Basis ι A (Matrix (Fin n) (Fin n) B))

variable (A B n) in
/-- The universal invertible matrix, as a unit of `Mₙ(B) ⊗[A] H` for the coordinate ring `H` of
`Res_{B/A} GLₙ`. -/
private noncomputable def universalUnit :
    (Matrix (Fin n) (Fin n) B ⊗[A]
      WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n))ˣ :=
  (Units.mapEquiv (matrixCoeffTensorAlgEquiv A (Fin n) B _).toMulEquiv).symm
    (generalLinearPoints A B n _ (toConv (.id A _)))

private theorem matrixCoeffTensorAlgEquiv_universalUnit :
    matrixCoeffTensorAlgEquiv A (Fin n) B _ (universalUnit A B n).val =
      (generalLinearPoints A B n _ (toConv (.id A _))).val := by
  simp [universalUnit]

/-- The point `f` of `Res_{B/A} GLₙ` is the image under `f` of the universal invertible matrix. -/
private theorem map_universalUnit {T : Type*} [CommRing T] [Algebra A T]
    (f : WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) :
    Units.map (Algebra.TensorProduct.map (.id A (Matrix (Fin n) (Fin n) B)) f :
        Matrix (Fin n) (Fin n) B ⊗[A] _ →* Matrix (Fin n) (Fin n) B ⊗[A] T)
          (universalUnit A B n) =
      (Units.mapEquiv (matrixCoeffTensorAlgEquiv A (Fin n) B T).toMulEquiv).symm
        (generalLinearPoints A B n T (toConv f)) := by
  rw [MulEquiv.eq_symm_apply]
  have h := generalLinearPoints_naturality f (toConv (.id A _))
  rw [ofConv_toConv, AlgHom.comp_id] at h
  rw [h]
  ext i j
  refine (congrFun₂ (matrixCoeffTensorAlgEquiv_map f _) i j).trans ?_
  rw [Matrix.map_apply, matrixCoeffTensorAlgEquiv_universalUnit,
    Matrix.GeneralLinearGroup.map_apply]
  -- `B ⊗[A] f` as a map of `A`-algebras and as a map of `B`-algebras are the same function
  rfl

private theorem bijective_map_universalUnit (T : Type*) [CommRing T] [Algebra A T] :
    Function.Bijective fun f :
        WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T ↦
      Units.map (Algebra.TensorProduct.map (.id A (Matrix (Fin n) (Fin n) B)) f :
        Matrix (Fin n) (Fin n) B ⊗[A] _ →* Matrix (Fin n) (Fin n) B ⊗[A] T)
          (universalUnit A B n) := by
  simp only [map_universalUnit]
  exact (MulEquiv.bijective _).comp
    ((generalLinearPoints A B n T).bijective.comp (WithConv.equiv _).symm.bijective)

/-- **`Res_{B/A} GLₙ` is the unit group of `Mₙ(B)`.** The coordinate ring of the Weil restriction
of `GLₙ` is isomorphic as an `A`-algebra to the coordinate ring `A[X][1 / N]` of the unit group of
the matrix algebra `Mₙ(B)` in the basis `b`, where `N` is its norm form. -/
noncomputable def generalLinearUnitEquiv :
    WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) ≃ₐ[A]
      UnitGroup.CoordinateRing b :=
  UnitGroup.algEquivOfUniversalUnit b (universalUnit A B n) (bijective_map_universalUnit _).1
    (bijective_map_universalUnit _).2

/-- The invertible matrix of the point of `Res_{B/A} GLₙ` attached to a point `f` of the unit group
of `Mₙ(B)` is the unit of `Mₙ(B) ⊗[A] T` classified by `f`, read as a matrix over `B ⊗[A] T`: its
`(i, j)` entry is the image under `M ⊗ t ↦ M i j ⊗ t`. -/
theorem generalLinearPoints_comp_generalLinearUnitEquiv {T : Type*} [CommRing T] [Algebra A T]
    (f : UnitGroup.CoordinateRing b →ₐ[A] T) (i j : Fin n) :
    generalLinearPoints A B n T (toConv (f.comp (generalLinearUnitEquiv b).toAlgHom)) i j =
      (Matrix.entryLinearMap A B i j).rTensor T (UnitGroup.pointsEquiv b T f) := by
  have h := map_universalUnit (f.comp (generalLinearUnitEquiv b).toAlgHom)
  rw [generalLinearUnitEquiv, UnitGroup.map_comp_algEquivOfUniversalUnit, MulEquiv.eq_symm_apply]
    at h
  have h' : (generalLinearPoints A B n T (toConv (f.comp (generalLinearUnitEquiv b).toAlgHom)) :
      Matrix (Fin n) (Fin n) (B ⊗[A] T)) =
        matrixCoeffTensorAlgEquiv A (Fin n) B T (UnitGroup.pointsEquiv b T f) := by
    rw [generalLinearUnitEquiv, ← h]
    simp
  rw [h']
  induction (UnitGroup.pointsEquiv b T f : Matrix (Fin n) (Fin n) B ⊗[A] T)
    using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, Matrix.add_apply, hx, hy, map_add]
  | tmul M t => simp

end Equiv

variable [Module.Finite A B]

/-- For `B` finite free over a domain `A`, the coordinate ring of `Res_{B/A} GLₙ` is a domain. -/
private theorem isDomain_generalLinear_of_free [Module.Free A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) :=
  -- it is a localization of a polynomial ring over `A`
  (generalLinearUnitEquiv
    (Module.Free.chooseBasis A (Matrix (Fin n) (Fin n) B))).toMulEquiv.isDomain_iff.2
      ((UnitGroup.isDomain_iff _).2 ‹_›)

/-- For `B` finite projective over a domain `A`, the coordinate ring of `Res_{B/A} GLₙ` is a
domain. The algebra `B` need not be reduced. -/
instance isDomain_generalLinear [Module.Projective A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) := by
  -- The coordinate ring is flat, so it embeds into its scalar extension to the fraction field `K`
  -- of `A`, which is the coordinate ring of `Res_{(K ⊗ B)/K} GLₙ`.
  let K := FractionRing A
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := K) (B := B)
  have : IsDomain (K ⊗[A] WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) :=
    (generalLinearBaseChangeAlgEquiv A B K (K ⊗[A] B) n).toMulEquiv.isDomain_iff.2
      isDomain_generalLinear_of_free
  exact (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A K)).isDomain
    (Algebra.TensorProduct.includeRight :
      WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] K ⊗[A] _).toRingHom

variable (A B n) in
/-- **Integrality of `Res_{B/A} GLₙ`.** For a finite projective commutative `A`-algebra `B`, which
may be nonreduced, the coordinate ring of `Res_{B/A} GLₙ` is a domain exactly when `A` is a
domain. -/
theorem isDomain_generalLinear_iff [Module.Projective A B] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) ↔ IsDomain A :=
  ⟨fun _ ↦ (Bialgebra.algebraMap_injective
      (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n))).isDomain (algebraMap A _),
    fun _ ↦ inferInstance⟩

end TauCeti.Algebra.WeilRestriction
