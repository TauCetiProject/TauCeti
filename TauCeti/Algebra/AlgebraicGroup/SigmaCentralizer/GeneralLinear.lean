/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.SigmaCentralizer.Representable
public import TauCeti.LinearAlgebra.Matrix.TwistedCommutant
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Geometry
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.SplitTorus
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# The twisted centralizer of a point of the general linear group

Let `L / K` be an extension of fields, possibly of infinite degree, let `σ` be an endomorphism of
`L` over `K` whose fixed elements all lie in `K`, and let `b ∈ GL_n(L)`. The twisted centralizer of
`b` is the affine group `J_b` over `K` with `J_b(A) = {g ∈ GL_n(A ⊗[K] L) | g b = b σ(g)}`
(`TauCeti.CommHopfAlgCat.twistedCentralizer`).

The matrices `g ∈ M_n(L)` with `g b = b σ(g)` form a finite-dimensional `K`-algebra `C`
(`Matrix.twistedCommutant`), and we show that `J_b` is the affine group of units of `C`. So `J_b` is
smooth and geometrically connected, and its dimension is that of `C`. These properties hold for
every `b`; no decent representative is needed. If `b` is diagonal with entries `d i` and no nonzero
`x ∈ L` satisfies `d i * σ x = d j * x` for some `i ≠ j`, then `J_b` is the diagonal torus.

## Main definitions

* `TauCeti.GeneralLinear.unitsTensorEquivTwistedCentralizer`: the units of `C ⊗[K] A` are the points
  `g` of `GL_n` over `A ⊗[K] L` with `g b = b σ(g)`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerIsoUnitGroup`: the twisted centralizer of `b` is the
  unit group of `C`.
* `TauCeti.CommHopfAlgCat.twistedCentralizerIsoSplitTorus`: the case of a diagonal matrix.

## Main results

* `TauCeti.CommHopfAlgCat.smooth_twistedCentralizer_generalLinear`,
  `TauCeti.CommHopfAlgCat.geometricallyConnected_twistedCentralizer_generalLinear` and
  `TauCeti.CommHopfAlgCat.ringKrullDim_twistedCentralizer_generalLinear`: smoothness, geometric
  connectedness and the dimension.

## References

* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  §§4.3–4.4.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

namespace GeneralLinear

section Points

variable {K L C A B : Type*} [CommRing K] [CommRing L] [Algebra K L] [Ring C]
  [Algebra K C] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {n : ℕ} {σ : L →ₐ[K] L}
  {b : WithConv (coordinateHopfAlgebra K n →ₐ[K] L)}

/-- A point `g` of `GL_n` over `A ⊗[K] L` satisfies `g b = b (id ⊗ σ)(g)` exactly when its matrix is
a unit of the twisted commutant of the matrix of `b`. -/
theorem mem_twistedCentralizerBaseChange_iff_pointsMulEquiv_mem
    {g : WithConv (coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)} :
    g ∈ AlgHom.twistedCentralizerBaseChange σ A b ↔
      pointsMulEquiv n g ∈ (Matrix.twistedCommutant (Algebra.TensorProduct.map (.id A A) σ)
        ((pointsMulEquiv n b : Matrix (Fin n) (Fin n) L).map
          (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L))).toSubmonoid.units := by
  rw [Matrix.mem_units_twistedCommutant_iff, AlgHom.mem_twistedCentralizerBaseChange_iff,
    ← (pointsMulEquiv n).injective.eq_iff, map_mul, map_mul, pointsMulEquiv_mapValue,
    pointsMulEquiv_mapValue, Units.ext_iff, Units.val_mul, Units.val_mul,
    Matrix.GeneralLinearGroup.val_map_apply, Matrix.GeneralLinearGroup.val_map_apply]
  -- The two sides differ in whether `id ⊗ σ` is linear over `K` or over `A`.
  have h := funext (Algebra.TensorProduct.map_id_left_restrictScalars_apply (S := A) A σ)
  simp only [RingHom.coe_coe, h]

variable [Module.Flat K A]

variable (A) in
/-- Let `e` identify a `K`-algebra `C` with the algebra of the matrices `g` over `L` with
`g b = b σ(g)`. The units of `C ⊗[K] A` are then the points `g` of `GL_n` over `A ⊗[K] L` with
`g b = b (id ⊗ σ)(g)`, for every flat commutative `K`-algebra `A`. The matrix of `g` is given by
`coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer`. -/
noncomputable def unitsTensorEquivTwistedCentralizer
    (e : C ≃ₐ[K] Matrix.twistedCommutant σ (pointsMulEquiv n b : Matrix (Fin n) (Fin n) L)) :
    (C ⊗[K] A)ˣ ≃* AlgHom.twistedCentralizerBaseChange σ A b :=
  (Units.mapEquiv (Matrix.tensorEquivTwistedCommutant A e).toMulEquiv).trans <|
    (Submonoid.unitsEquivUnitsType _).symm.trans <|
      Subgroup.congrOfMapEq (pointsMulEquiv (R := K) (A := A ⊗[K] L) n).symm <| by
        ext g
        exact Subgroup.mem_map_equiv.trans
          mem_twistedCentralizerBaseChange_iff_pointsMulEquiv_mem.symm

/-- The matrix of the point attached to a unit `u` of `C ⊗[K] A` is the image of `u` under the
isomorphism of algebras `Matrix.tensorEquivTwistedCommutant`, which sends `c ⊗ a` to the matrix with
entries `a ⊗ (e c) i j`. -/
theorem coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer
    (e : C ≃ₐ[K] Matrix.twistedCommutant σ (pointsMulEquiv n b : Matrix (Fin n) (Fin n) L))
    (u : (C ⊗[K] A)ˣ) :
    (pointsMulEquiv n (unitsTensorEquivTwistedCentralizer A e u :
        WithConv (coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)) : Matrix (Fin n) (Fin n) (A ⊗[K] L)) =
      Matrix.tensorEquivTwistedCommutant A e (u : C ⊗[K] A) := by
  simp only [unitsTensorEquivTwistedCentralizer, MulEquiv.trans_apply,
    Subgroup.coe_congrOfMapEq_apply, MulEquiv.apply_symm_apply]
  rw [Submonoid.val_unitsEquivUnitsType_symm_apply_coe, Units.coe_mapEquiv]
  -- `AlgEquiv.toMulEquiv` is a structure projection, which keeps the underlying function.
  rfl

/-- The identification `unitsTensorEquivTwistedCentralizer` is natural in the `K`-algebra `A`. -/
theorem mapValue_unitsTensorEquivTwistedCentralizer [Module.Flat K B]
    (e : C ≃ₐ[K] Matrix.twistedCommutant σ (pointsMulEquiv n b : Matrix (Fin n) (Fin n) L))
    (φ : A →ₐ[K] B) (u : (C ⊗[K] A)ˣ) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ (.id K L))
        (unitsTensorEquivTwistedCentralizer A e u :
          WithConv (coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)) =
      unitsTensorEquivTwistedCentralizer B e
        (Units.map (Algebra.TensorProduct.map (.id K C) φ : C ⊗[K] A →* C ⊗[K] B) u) := by
  apply (pointsMulEquiv n).injective
  apply Units.ext
  rw [pointsMulEquiv_mapValue, Matrix.GeneralLinearGroup.val_map_apply,
    coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer,
    coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer, Units.coe_map, RingHom.coe_coe,
    MonoidHom.coe_ofClass, Matrix.coe_tensorEquivTwistedCommutant_map]

end Points

end GeneralLinear

namespace CommHopfAlgCat

variable {K L C : Type u} [Field K] [Field L] [Algebra K L] [Ring C] [Algebra K C]
  [Module.Finite K C] {n : ℕ} {σ : L →ₐ[K] L} (hσ : ∀ x, σ x = x → x ∈ Set.range (algebraMap K L))
  {b : WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] L)}
  (e : C ≃ₐ[K] Matrix.twistedCommutant σ
    (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) L))

/-- The points of the unit group of `C` as elements of the twisted centralizer of `b`. -/
private noncomputable def unitGroupPointsEquiv (A : CommAlgCat.{u} K) :
    HopfAlgebra.points (R := K) (H := UnitGroup.coordinateHopfAlgebra K C) A ≃*
      AlgHom.twistedCentralizerBaseChange σ A b :=
  (UnitGroup.pointsMulEquiv K C A).trans (GeneralLinear.unitsTensorEquivTwistedCentralizer A e)

private theorem mapValue_unitGroupPointsEquiv {A B : CommAlgCat.{u} K} (φ : A ⟶ B)
    (x : HopfAlgebra.points (R := K) (H := UnitGroup.coordinateHopfAlgebra K C) A) :
    AlgHom.mapValue (Algebra.TensorProduct.map φ.hom (.id K L)) (unitGroupPointsEquiv e A x :
        WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)) =
      unitGroupPointsEquiv e B
        (AlgHom.mapValue (H := UnitGroup.coordinateHopfAlgebra K C) φ.hom x) := by
  rw [unitGroupPointsEquiv, unitGroupPointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply,
    UnitGroup.pointsMulEquiv_mapValue, GeneralLinear.mapValue_unitsTensorEquivTwistedCentralizer]

/-- **The twisted centralizer of a point of `GL_n` is the unit group of an algebra.** Let
`b ∈ GL_n(L)` and let `e` identify a `K`-algebra `C` with the algebra of the matrices `g` over `L`
with `g b = b σ(g)`. The twisted centralizer of `b` is then the affine group of units of `C`. The
isomorphism matches a unit of `C ⊗[K] A` with the same matrix over `A ⊗[K] L`
(`twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_hom`).

The algebra `C` is always finite-dimensional (`Matrix.finiteDimensional_twistedCommutant`). The
instance is an argument because the affine group of units is only defined for finite algebras. -/
noncomputable def twistedCentralizerIsoUnitGroup :
    twistedCentralizer hσ b ≅ UnitGroup.coordinateHopfAlgebra K C :=
  twistedCentralizerIsoOfPoints hσ b _ (unitGroupPointsEquiv e) (mapValue_unitGroupPointsEquiv e)

variable {A : Type u} [CommRing A] [Algebra K A]

/-- Precomposition with `twistedCentralizerIsoUnitGroup` sends a point of the unit group of `C` to
the point of the twisted centralizer with the same matrix. -/
theorem twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_hom
    (x : WithConv (UnitGroup.coordinateHopfAlgebra K C →ₐ[K] A)) :
    twistedCentralizerPointsMulEquiv hσ b A (toConv (x.ofConv.comp
      ((twistedCentralizerIsoUnitGroup hσ e).hom.hom :
        twistedCentralizer hσ b →ₐ[K] UnitGroup.coordinateHopfAlgebra K C))) =
      GeneralLinear.unitsTensorEquivTwistedCentralizer A e (UnitGroup.pointsMulEquiv K C A x) := by
  unfold twistedCentralizerIsoUnitGroup
  exact twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoOfPoints_hom hσ b _
    (unitGroupPointsEquiv e) (mapValue_unitGroupPointsEquiv e) (.of K A) x

/-- Precomposition with the inverse of `twistedCentralizerIsoUnitGroup` sends a point of the twisted
centralizer to the point of the unit group of `C` with the same matrix. -/
theorem unitsTensorEquiv_pointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_inv
    (y : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    GeneralLinear.unitsTensorEquivTwistedCentralizer A e (UnitGroup.pointsMulEquiv K C A
      (toConv (y.ofConv.comp ((twistedCentralizerIsoUnitGroup hσ e).inv.hom :
        UnitGroup.coordinateHopfAlgebra K C →ₐ[K] twistedCentralizer hσ b)))) =
      twistedCentralizerPointsMulEquiv hσ b A y := by
  unfold twistedCentralizerIsoUnitGroup
  exact apply_comp_twistedCentralizerIsoOfPoints_inv hσ b _
    (unitGroupPointsEquiv e) (mapValue_unitGroupPointsEquiv e) (.of K A) y

section Geometry

variable (b)

/-- The twisted centralizer of every point of `GL_n` is smooth. -/
theorem smooth_twistedCentralizer_generalLinear : Algebra.Smooth K (twistedCentralizer hσ b) := by
  have := Matrix.finiteDimensional_twistedCommutant hσ (GeneralLinear.pointsMulEquiv n b).isUnit
  exact .of_equiv (_root_.CommHopfAlgCat.ofIso
    (twistedCentralizerIsoUnitGroup hσ (b := b) .refl)).toAlgEquiv.symm

/-- The twisted centralizer of every point of `GL_n` is geometrically connected. -/
theorem geometricallyConnected_twistedCentralizer_generalLinear :
    geometricallyConnectedCommHopfAlgProperty K (twistedCentralizer hσ b) := by
  have := Matrix.finiteDimensional_twistedCommutant hσ (GeneralLinear.pointsMulEquiv n b).isUnit
  exact (geometricallyConnectedCommHopfAlgProperty K).prop_of_iso
    (twistedCentralizerIsoUnitGroup hσ (b := b) .refl).symm
    (UnitGroup.geometricallyConnected_coordinateHopfAlgebra K _)

/-- The dimension of the twisted centralizer of a point `b` of `GL_n` is the dimension over `K` of
the algebra of the matrices `g` with `g b = b σ(g)`. -/
theorem ringKrullDim_twistedCentralizer_generalLinear :
    ringKrullDim (twistedCentralizer hσ b) = Module.finrank K (Matrix.twistedCommutant σ
      (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) L)) := by
  have := Matrix.finiteDimensional_twistedCommutant hσ (GeneralLinear.pointsMulEquiv n b).isUnit
  exact (ringKrullDim_eq_of_ringEquiv (_root_.CommHopfAlgCat.ofIso
    (twistedCentralizerIsoUnitGroup hσ (b := b) .refl)).toAlgEquiv.toRingEquiv).trans
      (UnitGroup.ringKrullDim_coordinateHopfAlgebra K _)

end Geometry

section Diagonal

variable {d : Fin n → L}
  (h : (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) L) = Matrix.diagonal d)
  (hd : ∀ i j, i ≠ j → ∀ x, d i * σ x = d j * x → x = 0)

/-- The twisted commutant of the matrix of `b` is `K ^ n`. -/
private noncomputable def diagonalEquiv :
    (Fin n → K) ≃ₐ[K] Matrix.twistedCommutant σ
      (GeneralLinear.pointsMulEquiv n b : Matrix (Fin n) (Fin n) L) :=
  (Matrix.diagonalEquivTwistedCommutant hσ (fun i ↦
    (Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1
      (h ▸ (GeneralLinear.pointsMulEquiv n b).isUnit)) i).isRegular.left) hd).trans
        (Subalgebra.equivOfEq _ _ (by rw [h]))

private theorem coe_diagonalEquiv_apply (f : Fin n → K) :
    (diagonalEquiv hσ h hd f : Matrix (Fin n) (Fin n) L) =
      Matrix.diagonal fun i ↦ algebraMap K L (f i) := by
  rw [diagonalEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply]
  exact Matrix.coe_diagonalEquivTwistedCommutant_apply hσ _ hd f

/-- **The twisted centralizer of a diagonal point of `GL_n`.** Let the matrix of `b` be diagonal
with entries `d i`, and suppose that for `i ≠ j` the equation `d i * σ x = d j * x` has only the
solution `x = 0`. The twisted centralizer of `b` is then the split torus of rank `n`, embedded as
the diagonal matrices
(`coe_twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoSplitTorus_hom`). -/
noncomputable def twistedCentralizerIsoSplitTorus :
    twistedCentralizer hσ b ≅
      (DiagonalizableGroup.coordinateRing K (SplitTorus.characterGroup (Fin n))).obj :=
  twistedCentralizerIsoUnitGroup hσ (diagonalEquiv hσ h hd) ≪≫
    UnitGroup.coordinateHopfAlgebraIsoSplitTorus K (Fin n)

/-- Precomposition with `twistedCentralizerIsoSplitTorus` sends the point of the split torus with
coordinates `c i ∈ Aˣ` to the point of the twisted centralizer with matrix
`diagonal (c i ⊗ 1)`. -/
theorem coe_twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoSplitTorus_hom
    (x : WithConv (MonoidAlgebra K (Multiplicative (Fin n →₀ ℤ)) →ₐ[K] A)) :
    (GeneralLinear.pointsMulEquiv n (twistedCentralizerPointsMulEquiv hσ b A (toConv (x.ofConv.comp
      ((twistedCentralizerIsoSplitTorus hσ h hd).hom.hom :
        twistedCentralizer hσ b →ₐ[K] MonoidAlgebra K (Multiplicative (Fin n →₀ ℤ))))) :
          WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)) :
            Matrix (Fin n) (Fin n) (A ⊗[K] L)) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv x i : A) ⊗ₜ 1 := by
  let y : WithConv (UnitGroup.coordinateHopfAlgebra K (Fin n → K) →ₐ[K] A) :=
    toConv (x.ofConv.comp ((UnitGroup.coordinateHopfAlgebraIsoSplitTorus K (Fin n)).hom.hom :
      UnitGroup.coordinateHopfAlgebra K (Fin n → K) →ₐ[K]
        MonoidAlgebra K (Multiplicative (Fin n →₀ ℤ))))
  have h₁ := congrArg (fun g : AlgHom.twistedCentralizerBaseChange σ A b ↦
    (GeneralLinear.pointsMulEquiv n g.val : Matrix (Fin n) (Fin n) (A ⊗[K] L)))
      (twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoUnitGroup_hom hσ
        (diagonalEquiv hσ h hd) y)
  refine Eq.trans ?_ (h₁.trans ?_)
  · -- Precomposition with a composite isomorphism is by definition the composite precomposition.
    rfl
  · rw [← UnitGroup.splitPointsMulEquiv_comp_coordinateHopfAlgebraIsoSplitTorus_hom x]
    refine (GeneralLinear.coe_pointsMulEquiv_unitsTensorEquivTwistedCentralizer _ _).trans ?_
    simp only [UnitGroup.coe_splitPointsMulEquiv_apply]
    generalize (UnitGroup.pointsMulEquiv K (Fin n → K) A y : (Fin n → K) ⊗[K] A) = t
    induction t with
    | tmul f a =>
      ext i j
      rw [Matrix.coe_tensorEquivTwistedCommutant_tmul_apply, coe_diagonalEquiv_apply]
      obtain rfl | hij := eq_or_ne i j
      · simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      · simp [hij]
    | add s t hs ht =>
      simp only [map_add, AddMemClass.coe_add, hs, ht, Matrix.diagonal_add, TensorProduct.add_tmul]

/-- Precomposition with the inverse of `twistedCentralizerIsoSplitTorus` sends a point `y` of the
twisted centralizer to the point of the split torus whose coordinates `c i ∈ Aˣ` are the diagonal
entries of the matrix of `y`: this matrix is `diagonal (c i ⊗ 1)`. -/
theorem coe_twistedCentralizerPointsMulEquiv_eq_diagonal
    (y : WithConv (twistedCentralizer hσ b →ₐ[K] A)) :
    (GeneralLinear.pointsMulEquiv n (twistedCentralizerPointsMulEquiv hσ b A y :
      WithConv (GeneralLinear.coordinateHopfAlgebra K n →ₐ[K] A ⊗[K] L)) :
        Matrix (Fin n) (Fin n) (A ⊗[K] L)) =
      Matrix.diagonal fun i ↦ (SplitTorus.pointsMulEquiv (toConv (y.ofConv.comp
        ((twistedCentralizerIsoSplitTorus hσ h hd).inv.hom :
          MonoidAlgebra K (Multiplicative (Fin n →₀ ℤ)) →ₐ[K] twistedCentralizer hσ b))) i : A)
            ⊗ₜ 1 := by
  rw [← coe_twistedCentralizerPointsMulEquiv_comp_twistedCentralizerIsoSplitTorus_hom hσ h hd]
  have hy := toConv_comp_inv_comp_hom (twistedCentralizerIsoSplitTorus hσ h hd) (A := .of K A) y
  exact congrArg (fun z ↦ (GeneralLinear.pointsMulEquiv n
    (twistedCentralizerPointsMulEquiv hσ b A z).val : Matrix (Fin n) (Fin n) (A ⊗[K] L))) hy.symm

end Diagonal

end CommHopfAlgCat

end TauCeti
