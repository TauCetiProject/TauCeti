/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.WeilRestriction
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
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

variable (A B n) in
/-- Matrices over `B ⊗[A] T` are the scalar extension to `T` of the matrices over `B`. -/
private noncomputable def matrixTensorEquiv (T : Type*) [CommRing T] [Algebra A T] :
    Matrix (Fin n) (Fin n) B ⊗[A] T ≃ₐ[A] Matrix (Fin n) (Fin n) (B ⊗[A] T) :=
  (Algebra.TensorProduct.comm A _ T).trans
    (((matrixCoeffBaseChangeAlgEquiv A T (Fin n) B).restrictScalars A).trans
      (Algebra.TensorProduct.comm A T B).mapMatrix)

private theorem matrixTensorEquiv_tmul_apply {T : Type*} [CommRing T] [Algebra A T]
    (M : Matrix (Fin n) (Fin n) B) (t : T) (i j : Fin n) :
    matrixTensorEquiv A B n T (M ⊗ₜ t) i j = M i j ⊗ₜ t := by
  simp [matrixTensorEquiv]

private theorem matrixTensorEquiv_map {T T' : Type*} [CommRing T] [Algebra A T] [CommRing T']
    [Algebra A T'] (g : T →ₐ[A] T') (x : Matrix (Fin n) (Fin n) B ⊗[A] T) :
    matrixTensorEquiv A B n T' (Algebra.TensorProduct.map (.id A _) g x) =
      (matrixTensorEquiv A B n T x).map (Algebra.TensorProduct.lTensor (S := B) B g) := by
  ext i j
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Matrix.add_apply, Matrix.map_apply] at hx hy ⊢; rw [hx, hy]
  | tmul M t => simp [matrixTensorEquiv_tmul_apply]

variable [Module.Finite A B] [Module.Projective A B] {ι : Type*} [Finite ι]
  (b : Module.Basis ι A (Matrix (Fin n) (Fin n) B))

/-- The points of `Res_{B/A} GLₙ` over `T` are the points of the unit group of `Mₙ(B)`: both are the
invertible matrices over `B ⊗[A] T`. -/
private noncomputable def unitPoints (T : Type*) [CommRing T] [Algebra A T] :
    (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) ≃
      (UnitGroup.CoordinateRing b →ₐ[A] T) :=
  (WithConv.equiv _).symm.trans <| (generalLinearPoints A B n T).toEquiv.trans <|
    (Units.mapEquiv (matrixTensorEquiv A B n T).toMulEquiv).symm.toEquiv.trans
      (UnitGroup.pointsEquiv b T).symm

/-- `unitPoints` matches the matrix of a point of `Res_{B/A} GLₙ` with the unit of a point of the
unit group. -/
private theorem coe_generalLinearPoints_unitPoints {T : Type*} [CommRing T] [Algebra A T]
    (f : WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) :
    (generalLinearPoints A B n T (toConv f) : Matrix (Fin n) (Fin n) (B ⊗[A] T)) =
      matrixTensorEquiv A B n T (UnitGroup.pointsEquiv b T (unitPoints b T f)) := by
  rw [unitPoints, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (congrArg Units.val ((Units.mapEquiv
    (matrixTensorEquiv A B n T).toMulEquiv).apply_symm_apply _)).symm

private theorem unitPoints_comp {T T' : Type*} [CommRing T] [Algebra A T] [CommRing T']
    [Algebra A T'] (g : T →ₐ[A] T')
    (f : WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n) →ₐ[A] T) :
    unitPoints b T' (g.comp f) = g.comp (unitPoints b T f) := by
  apply (UnitGroup.pointsEquiv b T').injective
  ext1
  apply (matrixTensorEquiv A B n T').injective
  rw [← coe_generalLinearPoints_unitPoints, UnitGroup.pointsEquiv_comp]
  have h := congrArg Units.val (generalLinearPoints_naturality g (toConv f))
  rw [ofConv_toConv] at h
  refine h.trans ?_
  refine Eq.trans ?_ (matrixTensorEquiv_map g _).symm
  rw [← coe_generalLinearPoints_unitPoints]
  -- the entries of `GeneralLinearGroup.map` are the images of the entries
  rfl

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
  | tmul M t => simp [matrixTensorEquiv_tmul_apply]

end Equiv

variable [Module.Finite A B]

/-- For `B` free over a domain `A`, the coordinate ring of `Res_{B/A} GLₙ` is a localization of a
polynomial ring over `A`. -/
private theorem isDomain_generalLinear_of_free [Module.Free A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) :=
  (generalLinearUnitEquiv
    (Module.Free.chooseBasis A (Matrix (Fin n) (Fin n) B))).toMulEquiv.isDomain_iff.2
      ((UnitGroup.isDomain_iff _).2 ‹_›)

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The coordinate ring `H` of `Res_{B/A} GLₙ` is flat, so it embeds into its scalar extension to
the fraction field `K` of `A`, which is the coordinate ring of `Res_{(K ⊗ B)/K} GLₙ`. -/
private theorem isDomain_generalLinear_of_isDomain [Module.Projective A B] [IsDomain A] :
    IsDomain (WeilRestriction A B (GeneralLinear.coordinateHopfAlgebra B n)) := by
  let K := FractionRing A
  let B' := K ⊗[A] B
  let C := GeneralLinear.coordinateHopfAlgebra B n
  let C' := GeneralLinear.coordinateHopfAlgebra B' n
  let e : B' ⊗[B] C ≃ₐ[B'] C' :=
    (GeneralLinear.coordinateHopfAlgebraBaseChangeBialgEquiv B B' n).toAlgEquiv
  let φ : K ⊗[A] WeilRestriction A B C →ₐ[K] WeilRestriction K B' C' :=
    (WeilRestriction.map K B' e.toAlgHom).comp
      (baseChangeAlgEquiv A B C K B' (B' ⊗[B] C)).toAlgHom
  have he : Function.LeftInverse
      (WeilRestriction.map K B' (C := C') (D := B' ⊗[B] C) e.symm.toAlgHom)
      (WeilRestriction.map K B' (C := B' ⊗[B] C) (D := C') e.toAlgHom) := fun x ↦ by
    rw [← AlgHom.comp_apply, ← WeilRestriction.map_comp, AlgEquiv.symm_comp,
      WeilRestriction.map_id, AlgHom.id_apply]
  have hφ : Function.Injective φ :=
    he.injective.comp (baseChangeAlgEquiv A B C K B' (B' ⊗[B] C)).injective
  have : IsDomain (WeilRestriction K B' C') := isDomain_generalLinear_of_free
  have : IsDomain (K ⊗[A] WeilRestriction A B C) := hφ.isDomain φ.toRingHom
  exact (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective A K)).isDomain
    (Algebra.TensorProduct.includeRight : WeilRestriction A B C →ₐ[A] K ⊗[A] _).toRingHom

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
