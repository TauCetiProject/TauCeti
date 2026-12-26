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
* `TauCeti.Algebra.WeilRestriction.isDomain_generalLinear_iff`: the coordinate ring of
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

/-- The points of `Res_{B/A} GLₙ` over `T` are the points of the unit group of `Mₙ(B)`: both are the
invertible matrices over `B ⊗[A] T`. -/
private noncomputable def unitPoints (T : Type*) [CommRing T] [Algebra A T] :
    (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) ≃
      (UnitGroup.CoordinateRing b →ₐ[A] T) :=
  (WithConv.equiv _).symm.trans <| (generalLinearPoints A B n T).toEquiv.trans <|
    (Units.mapEquiv (matrixCoeffTensorAlgEquiv A T (Fin n) B).toMulEquiv).symm.toEquiv.trans
      (UnitGroup.pointsEquiv b T).symm

/-- `unitPoints` matches the matrix of a point of `Res_{B/A} GLₙ` with the unit of a point of the
unit group. -/
private theorem coe_generalLinearPoints_unitPoints {T : Type*} [CommRing T] [Algebra A T]
    (f : WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) :
    (generalLinearPoints A B n T (toConv f) : Matrix (Fin n) (Fin n) (B ⊗[A] T)) =
      matrixCoeffTensorAlgEquiv A T (Fin n) B (UnitGroup.pointsEquiv b T (unitPoints b T f)) := by
  rw [unitPoints, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    MulEquiv.toEquiv_eq_coe, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, EquivLike.coe_coe,
    Units.mapEquiv_symm, Units.coe_mapEquiv]
  exact ((matrixCoeffTensorAlgEquiv A T (Fin n) B).apply_symm_apply _).symm

private theorem unitPoints_comp {T T' : Type*} [CommRing T] [Algebra A T] [CommRing T']
    [Algebra A T'] (g : T →ₐ[A] T')
    (f : WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) :
    unitPoints b T' (g.comp f) = g.comp (unitPoints b T f) := by
  apply (UnitGroup.pointsEquiv b T').injective
  ext1
  apply (matrixCoeffTensorAlgEquiv A T' (Fin n) B).injective
  rw [← coe_generalLinearPoints_unitPoints, UnitGroup.pointsEquiv_comp]
  have h := congrArg Units.val (generalLinearPoints_naturality g (toConv f))
  rw [ofConv_toConv] at h
  refine h.trans ?_
  refine Eq.trans ?_ (matrixCoeffTensorAlgEquiv_map g _).symm
  rw [← coe_generalLinearPoints_unitPoints]
  exact Matrix.ext fun i j ↦ Matrix.GeneralLinearGroup.map_apply ..

/-- **`Res_{B/A} GLₙ` is the unit group of `Mₙ(B)`.** The coordinate ring of the Weil restriction
of `GLₙ` is isomorphic as an `A`-algebra to the coordinate ring `A[X][1 / N]` of the unit group of
the matrix algebra `Mₙ(B)` in the basis `b`, where `N` is its norm form. -/
noncomputable def generalLinearUnitEquiv :
    WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) ≃ₐ[A]
      UnitGroup.CoordinateRing b :=
  .ofAlgHom ((unitPoints b _).symm (.id A _)) (unitPoints b _ (.id A _))
    (by rw [← unitPoints_comp, AlgHom.comp_id, Equiv.apply_symm_apply])
    ((unitPoints b _).injective <| by
      rw [unitPoints_comp, Equiv.apply_symm_apply, AlgHom.comp_id])

/-- The invertible matrix of the point of `Res_{B/A} GLₙ` attached to a point `f` of the unit group
of `Mₙ(B)` is the unit of `Mₙ(B) ⊗[A] T` classified by `f`, read as a matrix over `B ⊗[A] T`: its
`(i, j)` entry is the image under `M ⊗ t ↦ M i j ⊗ t`. -/
theorem generalLinearPoints_comp_generalLinearUnitEquiv {T : Type*} [CommRing T] [Algebra A T]
    (f : UnitGroup.CoordinateRing b →ₐ[A] T) (i j : Fin n) :
    generalLinearPoints A B n T (toConv (f.comp (generalLinearUnitEquiv b).toAlgHom)) i j =
      (Matrix.entryLinearMap A B i j).rTensor T (UnitGroup.pointsEquiv b T f) := by
  have h : f.comp (generalLinearUnitEquiv b).toAlgHom = (unitPoints b T).symm f := by
    apply (unitPoints b T).injective
    rw [unitPoints_comp, generalLinearUnitEquiv, AlgEquiv.toAlgHom_ofAlgHom,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, AlgHom.comp_id]
  rw [h, coe_generalLinearPoints_unitPoints b, Equiv.apply_symm_apply]
  induction (UnitGroup.pointsEquiv b T f : Matrix (Fin n) (Fin n) B ⊗[A] T)
    using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, Matrix.add_apply, hx, hy, map_add]
  | tmul M t => simp [matrixCoeffTensorAlgEquiv_tmul_apply]

end Equiv

variable [Module.Finite A B]

/-- For `B` free over a domain `A`, the coordinate ring of `Res_{B/A} GLₙ` is a localization of a
polynomial ring over `A`. -/
private theorem isDomain_generalLinear_of_free [Module.Free A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) :=
  (generalLinearUnitEquiv
    (Module.Free.chooseBasis A (Matrix (Fin n) (Fin n) B))).toMulEquiv.isDomain_iff.2
      ((UnitGroup.isDomain_iff _).2 ‹_›)

/-- The coordinate ring `H` of `Res_{B/A} GLₙ` is flat, so it embeds into its scalar extension to
the fraction field `K` of `A`, which is the coordinate ring of `Res_{(K ⊗ B)/K} GLₙ`. -/
private theorem isDomain_generalLinear_of_isDomain [Module.Projective A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) := by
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
    fun _ ↦ isDomain_generalLinear_of_isDomain⟩

end TauCeti.Algebra.WeilRestriction
