/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.NumberTheory.NumberField.CMType.RealTensor
import Mathlib.Algebra.Module.Rat
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.RingTheory.TensorProduct.LiftEquiv

/-!
# The Deligne homomorphism of a CM type

For a CM type `Φ` on `E`, its complex scalar map `ℂ → ℝ ⊗[ℚ] E` induces the homomorphism from
the Deligne torus to the real extension of `Res_{E/ℚ} 𝔾ₘ`. On points over a real algebra `R`
the target is `(R ⊗[ℚ] E)ˣ`. Over a complex algebra the `φ`-coordinate is the first Deligne
coordinate for `φ ∈ Φ` and the second for `φ ∉ Φ`. Thus the associated cocharacter has exponent
one at precisely the embeddings in the type and zero elsewhere.

These maps on points are natural in `R`, so by the Yoneda lemma they come from a homomorphism of
real algebraic groups `h_Φ : S → (Res_{E/ℚ} 𝔾ₘ)_ℝ`. It is the homomorphism of the CM torus attached
to `(E, Φ)`.

## Main declarations

* `TauCeti.CMType.delignePoints`: the homomorphism `h_Φ` on the points over a real algebra.
* `TauCeti.CMType.liftEquiv_delignePoints`: its coordinates over a complex algebra.
* `TauCeti.CMType.deligneHom`: the homomorphism `h_Φ` of algebraic groups, as a map of coordinate
  Hopf algebras.
* `TauCeti.CMType.multiplicativeGroupPoints_mapDomain_deligneHom`: on points `deligneHom` is
  `delignePoints`.

## References

* J. S. Milne, *Introduction to Shimura varieties*, Example 12.4(b).
-/

public section

open scoped TensorProduct LaurentPolynomial
open Algebra.TensorProduct CategoryTheory WithConv
open TauCeti.Algebra.WeilRestriction

namespace TauCeti.CMType

variable {E : Type*} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E]
variable (Φ : CMType E) (R : Type*) [CommRing R] [Algebra ℝ R] [Algebra ℚ R]

/-- Extension of the complex scalar map of `Φ` to a real algebra `R`, on the algebras whose
units give the two tori. -/
noncomputable def deligneScalarHom : ℂ ⊗[ℝ] R →ₐ[ℝ] R ⊗[ℚ] E :=
  productMap ((rTensor E (Algebra.ofId ℝ R)).comp Φ.complexScalarHom) includeLeft

@[simp]
theorem deligneScalarHom_tmul (z : ℂ) (r : R) :
    Φ.deligneScalarHom R (z ⊗ₜ[ℝ] r) =
      rTensor E (Algebra.ofId ℝ R) (Φ.complexScalarHom z) * (r ⊗ₜ[ℚ] 1) := by
  rw [deligneScalarHom, productMap_apply_tmul, AlgHom.comp_apply, includeLeft_apply]

/-- The CM homomorphism `h_Φ` on points with values in a real algebra. -/
noncomputable def delignePoints :
    WithConv (DeligneTorus.S →ₐ[ℝ] R) →* (R ⊗[ℚ] E)ˣ :=
  (Units.map (Φ.deligneScalarHom R).toMonoidHom).comp (DeligneTorus.pointsMulEquiv R).toMonoidHom

@[simp]
theorem coe_delignePoints (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    (Φ.delignePoints R f : R ⊗[ℚ] E) =
      Φ.deligneScalarHom R (DeligneTorus.pointsMulEquiv R f) :=
  (rfl)

/-- Under the identification of real Deligne points with `ℂˣ`, the CM map is induced by the
complex scalar homomorphism. -/
@[simp]
theorem delignePoints_realPointsMulEquiv_symm (z : ℂˣ) :
    Φ.delignePoints ℝ (DeligneTorus.realPointsMulEquiv.symm z) =
      Units.map Φ.complexScalarHom.toMonoidHom z := by
  apply Units.ext
  simp [rTensor, ← Algebra.TensorProduct.one_def]

variable {R} {R' : Type*} [CommRing R'] [Algebra ℝ R'] [Algebra ℚ R']

/-- The scalar homomorphism inducing the CM map commutes with maps of real algebras. -/
theorem deligneScalarHom_comp_lTensor (g : R →ₐ[ℝ] R') :
    (Φ.deligneScalarHom R').comp (lTensor ℂ g) =
      (rTensor E g).comp (Φ.deligneScalarHom R) := by
  have hcomp : (rTensor E g).comp (rTensor E (Algebra.ofId ℝ R)) =
      rTensor (R := ℚ) E (Algebra.ofId ℝ R') := by
    simp [← map_comp (R := ℚ)]
  simp only [deligneScalarHom, comp_productMap, ← AlgHom.comp_assoc, hcomp, map_comp_includeLeft]
  exact Algebra.TensorProduct.ext' fun z r ↦ by simp

/-- The CM homomorphism is natural in the real algebra of points. -/
theorem delignePoints_mapValue (g : R →ₐ[ℝ] R') (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    Φ.delignePoints R' (AlgHom.mapValue g f) =
      Units.map (rTensor E g).toMonoidHom (Φ.delignePoints R f) := by
  apply Units.ext
  simp only [coe_delignePoints, DeligneTorus.pointsMulEquiv_mapValue, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact DFunLike.congr_fun (Φ.deligneScalarHom_comp_lTensor g) _

variable [Algebra ℂ R] [IsScalarTower ℝ ℂ R]

/-- Evaluating the CM scalar homomorphism at an embedding selects the corresponding projection
of the complex tensor splitting. -/
theorem liftEquiv_comp_deligneScalarHom (φ : E →+* ℂ) [Decidable (φ ∈ Φ)] :
    (AlgHom.restrictScalars ℝ
      (AlgHom.liftEquiv ℚ R E R ((IsScalarTower.toAlgHom ℚ ℂ R).comp φ.toRatAlgHom))).comp
        (Φ.deligneScalarHom R) =
      (if φ ∈ Φ then AlgHom.fst ℝ R R else AlgHom.snd ℝ R R).comp
        (complexTensorProductEquivProd R).toAlgHom := by
  -- Use the given real and rational algebras to infer the scalar towers.
  let : Module ℝ R := Algebra.toModule
  let : Module ℚ R := Algebra.toModule
  have hbase (x : ℝ ⊗[ℚ] E) :
      AlgHom.liftEquiv ℚ R E R ((IsScalarTower.toAlgHom ℚ ℂ R).comp φ.toRatAlgHom)
          (rTensor E (Algebra.ofId ℝ R) x) =
        algebraMap ℂ R (AlgHom.liftEquiv ℚ ℝ E ℂ φ.toRatAlgHom x) :=
    φ.toRatAlgHom.liftEquiv_rTensor_apply ((Algebra.ofId ℝ R).restrictScalars ℚ)
      (IsScalarTower.toAlgHom ℚ ℂ R) (fun r ↦ (IsScalarTower.algebraMap_apply ℝ ℂ R r).symm) x
  split_ifs with hφ <;> apply Algebra.TensorProduct.ext' <;> intro z r <;>
    simp [Algebra.smul_def, hbase, hφ]

/-- In split coordinates `h_Φ(z₁,z₂)` has component `z₁` at a selected embedding and `z₂` at
an unselected one. -/
@[simp↓]
theorem liftEquiv_delignePoints (φ : E →+* ℂ) [Decidable (φ ∈ Φ)]
    (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    AlgHom.liftEquiv ℚ R E R ((IsScalarTower.toAlgHom ℚ ℂ R).comp φ.toRatAlgHom)
        (Φ.delignePoints R f : R ⊗[ℚ] E) =
      if φ ∈ Φ then ((DeligneTorus.complexSplitting R f).1 : R) else
        ((DeligneTorus.complexSplitting R f).2 : R) := by
  have h := DFunLike.congr_fun (Φ.liftEquiv_comp_deligneScalarHom (R := R) φ)
    (DeligneTorus.pointsMulEquiv R f).val
  simp only [coe_delignePoints, DeligneTorus.coe_complexSplitting_fst,
    DeligneTorus.coe_complexSplitting_snd]
  split_ifs at h ⊢ <;> exact h

/-- The CM cocharacter has exponent one on the type and zero on its complement. -/
theorem liftEquiv_delignePoints_mu (φ : E →+* ℂ) [Decidable (φ ∈ Φ)] (z : Rˣ) :
    AlgHom.liftEquiv ℚ R E R ((IsScalarTower.toAlgHom ℚ ℂ R).comp φ.toRatAlgHom)
        (Φ.delignePoints R (DeligneTorus.mu R z) : R ⊗[ℚ] E) =
      if φ ∈ Φ then (z : R) else 1 := by
  simp only [Φ.liftEquiv_delignePoints, DeligneTorus.complexSplitting_mu, Units.val_one]

/-! ### The homomorphism of algebraic groups -/

section Hom

variable {E : Type} [CommRing E] [Algebra ℚ E] [Module.Finite ℚ E] [IsReduced E] (Φ : CMType E)

/-- The homomorphism `h_Φ` on points, with values in the points of the real extension of the
coordinate algebra of `Res_{E/ℚ} 𝔾ₘ`. -/
private noncomputable def restrictionPoints (R : Type*) [CommRing R] [Algebra ℝ R] [Algebra ℚ R] :
    WithConv (DeligneTorus.S →ₐ[ℝ] R) →*
      WithConv (ℝ ⊗[ℚ] Algebra.WeilRestriction ℚ E E[T;T⁻¹] →ₐ[ℝ] R) :=
  AlgHom.baseChangePointsMulEquiv.toMonoidHom.comp <|
    (multiplicativeGroupPoints ℚ E R).symm.toMonoidHom.comp <|
      (Units.map (Algebra.TensorProduct.comm ℚ R E : R ⊗[ℚ] E →* E ⊗[ℚ] R)).comp
        (Φ.delignePoints R)

private theorem multiplicativeGroupPoints_restrictionPoints (R : Type*) [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    multiplicativeGroupPoints ℚ E R
        (AlgHom.baseChangePointsMulEquiv.symm (Φ.restrictionPoints R f)) =
      Units.map (Algebra.TensorProduct.comm ℚ R E : R ⊗[ℚ] E →* E ⊗[ℚ] R)
        (Φ.delignePoints R f) := by
  simp [restrictionPoints]

private theorem restrictionPoints_mapValue {R R' : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    [CommRing R'] [Algebra ℝ R'] [Algebra ℚ R'] (g : R →ₐ[ℝ] R')
    (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    Φ.restrictionPoints R' (AlgHom.mapValue g f) =
      AlgHom.mapValue g (Φ.restrictionPoints R f) := by
  apply AlgHom.baseChangePointsMulEquiv.symm.injective
  apply (multiplicativeGroupPoints ℚ E R').injective
  rw [multiplicativeGroupPoints_restrictionPoints, delignePoints_mapValue,
    AlgHom.baseChangePointsMulEquiv_symm_mapValue, AlgHom.mapValue_apply,
    multiplicativeGroupPoints_naturality, multiplicativeGroupPoints_restrictionPoints]
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  -- the base changes of `g` over `ℝ`, `E` and `ℚ` have the same underlying function
  exact Algebra.TensorProduct.comm_comp_map_apply (g.restrictScalars ℚ) (AlgHom.id ℚ E) _

/-- The homomorphisms `restrictionPoints` as a map of group functors on real algebras. -/
private noncomputable def restrictionPointsMap :
    HopfAlgebra.pointsFunctor.{0, 0, 0} (R := ℝ) (H := CommHopfAlgCat.of ℝ DeligneTorus.S) ⟶
      HopfAlgebra.pointsFunctor (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ)
        (.of ℚ (Algebra.WeilRestriction ℚ E E[T;T⁻¹]))) where
  app A := GrpCat.ofHom (letI := Algebra.compHom A (algebraMap ℚ ℝ); Φ.restrictionPoints A)
  naturality A B g := by
    let := Algebra.compHom A (algebraMap ℚ ℝ)
    let := Algebra.compHom B (algebraMap ℚ ℝ)
    -- a composite of morphisms in `GrpCat` and `GrpCat.ofHom` are evaluated by definition
    refine GrpCat.ext fun (x : HopfAlgebra.points (R := ℝ) (H := DeligneTorus.S) A) ↦ ?_
    exact (congrArg (Φ.restrictionPoints B) (HopfAlgebra.pointsFunctor_map_eq_mapValue g x)).trans
      ((Φ.restrictionPoints_mapValue g.hom x).trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue g _).symm)

private theorem restrictionPointsMap_app_apply (A : CommAlgCat ℝ) [Algebra ℚ A]
    (f : WithConv (DeligneTorus.S →ₐ[ℝ] A)) :
    Φ.restrictionPointsMap.app A f = Φ.restrictionPoints A f := by
  obtain rfl : ‹Algebra ℚ A› = Algebra.compHom A (algebraMap ℚ ℝ) := Subsingleton.elim _ _
  -- the component is `GrpCat.ofHom` of `restrictionPoints`, which is evaluated by definition
  rfl

/-- **The Deligne homomorphism `h_Φ : S → (Res_{E/ℚ} 𝔾ₘ)_ℝ` of a CM type `Φ` on `E`**, as a map of
coordinate Hopf algebras. On points it is `TauCeti.CMType.delignePoints`, by
`TauCeti.CMType.multiplicativeGroupPoints_mapDomain_deligneHom`. -/
noncomputable def deligneHom :
    CommHopfAlgCat.baseChange (K := ℝ) (.of ℚ (Algebra.WeilRestriction ℚ E E[T;T⁻¹])) ⟶
      CommHopfAlgCat.of ℝ DeligneTorus.S :=
  CommHopfAlgCat.homOfPointsMap Φ.restrictionPointsMap

private theorem mapDomain_deligneHom {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    BialgHom.mapDomain Φ.deligneHom.hom f = Φ.restrictionPoints R f := by
  let := Algebra.compHom DeligneTorus.S (algebraMap ℚ ℝ)
  rw [BialgHom.mapDomain_apply, deligneHom]
  -- the values of the points functor at `CommAlgCat.of ℝ R` reduce to the points over `R`
  refine (CommHopfAlgCat.Hom.mapPointsFunctor_app_apply
    (CommHopfAlgCat.homOfPointsMap Φ.restrictionPointsMap) (CommAlgCat.of ℝ R) f).symm.trans ?_
  rw [CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app, restrictionPointsMap_app_apply,
    ← restrictionPoints_mapValue, AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id,
    toConv_ofConv]

/-- **The Deligne homomorphism `h_Φ` on points.** For a real algebra `R`, the point `h_Φ(f)` of
`Res_{E/ℚ} 𝔾ₘ` over `R` has the unit `delignePoints Φ R f` of `R ⊗[ℚ] E`. -/
theorem multiplicativeGroupPoints_mapDomain_deligneHom {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (f : WithConv (DeligneTorus.S →ₐ[ℝ] R)) :
    multiplicativeGroupPoints ℚ E R
        (AlgHom.baseChangePointsMulEquiv.symm (BialgHom.mapDomain Φ.deligneHom.hom f)) =
      Units.map (Algebra.TensorProduct.comm ℚ R E : R ⊗[ℚ] E →* E ⊗[ℚ] R)
        (Φ.delignePoints R f) := by
  rw [mapDomain_deligneHom, multiplicativeGroupPoints_restrictionPoints]

end Hom

end TauCeti.CMType
