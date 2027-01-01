/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Projective
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Basis
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ScalarExtension
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.Module.Equiv.AutCongr
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Representability
import TauCeti.Algebra.Module.Equiv.Retract
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv
import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# The general linear group scheme of a finite projective module

Let `R` be a commutative ring and `V` a finite projective `R`-module. The *general linear group
scheme* `GL(V)` is the affine group scheme over `R` whose points over a commutative `R`-algebra `A`
are the `A`-linear automorphisms of `A ⊗[R] V`. No basis of `V` enters this description. A basis of
`V` with `n` elements, if there is one, identifies `GL(V)` with the matrix group scheme `GLₙ`
(`TauCeti.GeneralLinear.ProjectiveModule.isoOfBasis`).

The module `V` is a retract of some `Rⁿ`, say by `i : V → Rⁿ` and `r : Rⁿ → V` with `r ∘ i = 1`. An
automorphism of `A ⊗[R] V` extends to one of `A ⊗[R] Rⁿ` by the identity on the kernel of `r`
(`LinearEquiv.autOfRetract`), and the automorphisms obtained in this way are the solutions of linear
equations (`LinearEquiv.mem_range_autOfRetract_iff`). These equations cut out `GL(V)` as a closed
subgroup scheme of `GLₙ`. The presentation of `V` as a retract is chosen, but `GL(V)` does not
depend on it, since an affine group scheme is determined by its points. The API of this file uses
the points only.

## Main declarations

* `TauCeti.GeneralLinear.ProjectiveModule.coordinateHopfAlgebra` and
  `TauCeti.GeneralLinear.ProjectiveModule.groupScheme`: the group scheme `GL(V)`, which is of finite
  type over `R` (`algebraFiniteType_coordinateHopfAlgebra`).
* `TauCeti.GeneralLinear.ProjectiveModule.pointsMulEquiv`: its points over `A` are the automorphisms
  of `A ⊗[R] V`, naturally in `A` (`pointsMulEquiv_mapValue_rTensor`).
* `TauCeti.GeneralLinear.ProjectiveModule.pointsFunctorIso`: the isomorphism of its functor of
  points with `TauCeti.GeneralLinear.scalarExtensionAutomorphismsFunctor`.
* `TauCeti.GeneralLinear.ProjectiveModule.isoOfBasis` and
  `TauCeti.GeneralLinear.ProjectiveModule.groupSchemeIsoOfBasis`: the comparison with `GLₙ` for a
  basis of `V`.
* `TauCeti.GeneralLinear.ProjectiveModule.congr`: transport along a linear equivalence, which is
  conjugation on points.

The base change of `GL(V)` is in
`TauCeti.Algebra.AlgebraicGroup.GeneralLinear.ProjectiveModule.BaseChange`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2, for `GL_V` as the functor of automorphisms of
  the scalar extensions of `V`.
-/

public section

open CategoryTheory TensorProduct WithConv

namespace TauCeti.GeneralLinear.ProjectiveModule

universe u v v' v'' w

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Projective R V] [Module.Finite R V]
  {V' : Type v'} [AddCommGroup V'] [Module R V'] [Module.Projective R V'] [Module.Finite R V']

/-! ### `V` as a retract of a free module -/

section Retract

variable (R V)

/-- The rank of a chosen free module of which `V` is a retract. -/
private noncomputable def size : ℕ :=
  (Module.Finite.exists_comp_eq_id_of_projective R V).choose

/-- The free module of which `V` is a retract. -/
private abbrev Ambient : Type u := Fin (size R V) → R

/-- The inclusion of `V` into the free module. -/
private noncomputable def incl : V →ₗ[R] Ambient R V :=
  (Module.Finite.exists_comp_eq_id_of_projective R V).choose_spec.choose_spec.choose

/-- The retraction of the free module onto `V`. -/
private noncomputable def retr : Ambient R V →ₗ[R] V :=
  (Module.Finite.exists_comp_eq_id_of_projective R V).choose_spec.choose

private theorem retr_comp_incl : retr R V ∘ₗ incl R V = .id :=
  (Module.Finite.exists_comp_eq_id_of_projective R V).choose_spec.choose_spec.choose_spec.2.2

variable (A : Type w) [CommRing A] [Algebra R A]

private theorem baseChange_retr_comp_incl :
    (retr R V).baseChange A ∘ₗ (incl R V).baseChange A = .id := by
  rw [← LinearMap.baseChange_comp, retr_comp_incl, LinearMap.baseChange_id]

/-- The projection of the free module onto the complement of `V`. -/
private noncomputable def compl : Ambient R V →ₗ[R] Ambient R V := .id - incl R V ∘ₗ retr R V

private theorem compl_baseChange (x : A ⊗[R] Ambient R V) :
    (compl R V).baseChange A x =
      x - (incl R V).baseChange A ((retr R V).baseChange A x) := by
  rw [compl, LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.baseChange_comp,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]

/-- The automorphisms of `A ⊗[R] V`, as a subgroup of those of `A ⊗[R] Rⁿ`. -/
private noncomputable abbrev extendSubgroup :
    Subgroup ((A ⊗[R] Ambient R V) ≃ₗ[A] (A ⊗[R] Ambient R V)) :=
  (LinearEquiv.autOfRetract (baseChange_retr_comp_incl R V A)).range

variable {R V A} in
private theorem mem_extendSubgroup_iff
    {f : (A ⊗[R] Ambient R V) ≃ₗ[A] (A ⊗[R] Ambient R V)} :
    f ∈ extendSubgroup R V A ↔ ∀ v : Ambient R V,
      f (1 ⊗ₜ compl R V v) = 1 ⊗ₜ compl R V v ∧
        (compl R V).baseChange A (f (1 ⊗ₜ v)) = 1 ⊗ₜ compl R V v := by
  rw [extendSubgroup, LinearEquiv.mem_range_autOfRetract_iff]
  simp only [← compl_baseChange]
  refine ⟨fun h v ↦ by simpa using h (1 ⊗ₜ v), fun h ↦ ?_⟩
  have h1 : f.toLinearMap ∘ₗ (compl R V).baseChange A = (compl R V).baseChange A :=
    TensorProduct.AlgebraTensorModule.curry_injective <| by
      ext v : 3; simpa using (h (Pi.single v 1)).1
  have h2 : (compl R V).baseChange A ∘ₗ f.toLinearMap = (compl R V).baseChange A :=
    TensorProduct.AlgebraTensorModule.curry_injective <| by
      ext v : 3; simpa using (h (Pi.single v 1)).2
  exact fun x ↦ ⟨LinearMap.congr_fun h1 x, LinearMap.congr_fun h2 x⟩

/-! ### The equations of `GL(V)` in `GLₙ` -/

/-- The points of `GLₙ` as the automorphisms of `A ⊗[R] Rⁿ`, through the standard basis. -/
private noncomputable abbrev ambientPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R (size R V))
        (CommAlgCat.of R A) ≃* ((A ⊗[R] Ambient R V) ≃ₗ[A] (A ⊗[R] Ambient R V)) :=
  pointsMulEquivOfBasis (Pi.basisFun R (Fin (size R V))) A

/-- The automorphism of the generic point of `GLₙ`. -/
private noncomputable def genericAut :
    (GeneralLinear.coordinateHopfAlgebra R (size R V) ⊗[R] Ambient R V)
      ≃ₗ[GeneralLinear.coordinateHopfAlgebra R (size R V)]
        (GeneralLinear.coordinateHopfAlgebra R (size R V) ⊗[R] Ambient R V) :=
  ambientPointsMulEquiv R V (GeneralLinear.coordinateHopfAlgebra R (size R V))
    (toConv (AlgHom.id R _))

/-- The differences of the two sides of the equations of `mem_extendSubgroup_iff`, for the generic
point. -/
private noncomputable def equation (v : Ambient R V) :
    Bool → GeneralLinear.coordinateHopfAlgebra R (size R V) ⊗[R] Ambient R V
  | true => genericAut R V (1 ⊗ₜ compl R V v) - 1 ⊗ₜ compl R V v
  | false => (compl R V).baseChange _ (genericAut R V (1 ⊗ₜ v)) - 1 ⊗ₜ compl R V v

/-- The ideal of the coordinates of the equations. -/
private noncomputable def equationIdeal :
    Ideal (GeneralLinear.coordinateHopfAlgebra R (size R V)) :=
  Ideal.span (Set.range fun x : Ambient R V × Bool × Fin (size R V) ↦
    ((Pi.basisFun R (Fin (size R V))).baseChange _).repr (equation R V x.1 x.2.1) x.2.2)

variable {R V A} in
/-- A point kills the ideal of the equations exactly when its automorphism is extended from
`A ⊗[R] V`. -/
private theorem equationIdeal_le_ker_iff
    (p : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R (size R V))
      (CommAlgCat.of R A)) :
    equationIdeal R V ≤ RingHom.ker
        (p.ofConv : GeneralLinear.coordinateHopfAlgebra R (size R V) →+* A) ↔
      ambientPointsMulEquiv R V A p ∈ extendSubgroup R V A := by
  have hp : AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R (size R V)) p.ofConv
      (toConv (AlgHom.id R _)) = p := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  have hg (v : Ambient R V) : p.ofConv.toLinearMap.rTensor (Ambient R V)
      (genericAut R V (1 ⊗ₜ v)) = ambientPointsMulEquiv R V A p (1 ⊗ₜ v) := by
    rw [genericAut, ← pointsMulEquivOfBasis_mapValue_rTensor, hp, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]
  have hz (z : GeneralLinear.coordinateHopfAlgebra R (size R V) ⊗[R] Ambient R V) :
      (∀ j, p.ofConv (((Pi.basisFun R (Fin (size R V))).baseChange _).repr z j) = 0) ↔
        p.ofConv.toLinearMap.rTensor (Ambient R V) z = 0 := by
    rw [← ((Pi.basisFun R (Fin (size R V))).baseChange A).repr.map_eq_zero_iff, Finsupp.ext_iff]
    exact forall_congr' fun j ↦ by
      rw [← AlgHom.toLinearMap_apply, Module.Basis.map_baseChange_repr, zero_apply,
        LinearMap.rTensor]
  rw [equationIdeal, Ideal.span_le, Set.range_subset_iff, mem_extendSubgroup_iff]
  simp only [SetLike.mem_coe, RingHom.mem_ker, RingHom.coe_coe, Prod.forall, Bool.forall_bool,
    hz, equation, map_sub, hg, sub_eq_zero, LinearMap.rTensor_baseChange]
  simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, and_comm]

/-- The Hopf ideal of `GL(V)` in the coordinate Hopf algebra of `GLₙ`. -/
private noncomputable def ambientHopfIdeal :
    HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R (size R V)) :=
  HopfIdeal.ofIdealOfPointsSubgroup (equationIdeal R V)
    (fun A ↦ (extendSubgroup R V A).comap
      (ambientPointsMulEquiv R V A).toMonoidHom)
    fun _ p ↦ (equationIdeal_le_ker_iff p).symm

private theorem ambientHopfIdeal_toIdeal : (ambientHopfIdeal R V).toIdeal = equationIdeal R V :=
  HopfIdeal.ofIdealOfPointsSubgroup_toIdeal _ _ _

variable {R V A} in
private theorem mem_quotientPointsSubgroup_ambientHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R (size R V))
      (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (ambientHopfIdeal R V) (CommAlgCat.of R A) ↔
      ambientPointsMulEquiv R V A p ∈ extendSubgroup R V A := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, ambientHopfIdeal_toIdeal]
  exact equationIdeal_le_ker_iff p

end Retract

/-! ### The group scheme `GL(V)` and its points -/

variable (R V) in
/-- **The coordinate Hopf algebra of `GL(V)`**, for a finite projective module `V`. Its points over
`A` are the automorphisms of `A ⊗[R] V` (`pointsMulEquiv`). It is defined as a quotient of the
coordinate Hopf algebra of `GLₙ`, for `Rⁿ` a free module of which `V` is a retract, but does not
depend on this choice. -/
noncomputable def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient _ (ambientHopfIdeal R V)

variable (R V) in
/-- **`GL(V)` is of finite type** over the base ring. -/
instance algebraFiniteType_coordinateHopfAlgebra :
    Algebra.FiniteType R (coordinateHopfAlgebra R V) := by
  unfold coordinateHopfAlgebra
  infer_instance

variable (R V) in
/-- **The general linear group scheme `GL(V)`** of a finite projective module. -/
noncomputable abbrev groupScheme :
    Grp (Over (AlgebraicGeometry.Spec (CommRingCat.of R))) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj (Opposite.op (coordinateHopfAlgebra R V))

variable (R V) in
/-- **The points of `GL(V)`** over a commutative `R`-algebra `A` are the `A`-linear automorphisms of
`A ⊗[R] V`. -/
noncomputable def pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A) ≃*
      ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) :=
  (CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ (ambientHopfIdeal R V)
      (ambientPointsMulEquiv R V A) (extendSubgroup R V A)
      mem_quotientPointsSubgroup_ambientHopfIdeal_iff).trans
    (LinearEquiv.autEquivOfRetract (baseChange_retr_comp_incl R V A)).symm

/-- The automorphism of a point of `GL(V)` extends to that of the corresponding point of
`GLₙ`. -/
private theorem autOfRetract_pointsMulEquiv (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    LinearEquiv.autOfRetract (baseChange_retr_comp_incl R V A) (pointsMulEquiv R V A p) =
      ambientPointsMulEquiv R V A
        (CommHopfAlgCat.quotientPointsHom _ (ambientHopfIdeal R V) (CommAlgCat.of R A) p) := by
  rw [← LinearEquiv.coe_autEquivOfRetract]
  -- `pointsMulEquiv` is by definition the composite of the points of the quotient with the inverse
  -- of `autEquivOfRetract`.
  exact (congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)).trans
    (CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff _ _ _ _
      mem_quotientPointsSubgroup_ambientHopfIdeal_iff p)

/-- A point of `GL(V)` acts on `A ⊗[R] V` through the action of the corresponding point of `GLₙ`
on `A ⊗[R] Rⁿ`. -/
private theorem pointsMulEquiv_apply_eq (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    pointsMulEquiv R V A p x = (retr R V).baseChange A
      (ambientPointsMulEquiv R V A
        (CommHopfAlgCat.quotientPointsHom _ (ambientHopfIdeal R V) (CommAlgCat.of R A) p)
        ((incl R V).baseChange A x)) := by
  rw [← autOfRetract_pointsMulEquiv, LinearEquiv.apply_autOfRetract_apply]
  exact congrArg _ (LinearMap.congr_fun (baseChange_retr_comp_incl R V A) x).symm

/-- **The points of `GL(V)` are natural in the value algebra**: the map `A ⊗[R] V → B ⊗[R] V`
induced by `φ : A →ₐ[R] B` intertwines a point over `A` with its image over `B`. This determines the
image, since `V` spans `B ⊗[R] V` over `B`. -/
theorem pointsMulEquiv_mapValue_rTensor {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (x : A ⊗[R] V) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)
        (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V (pointsMulEquiv R V A p x) := by
  rw [pointsMulEquiv_apply_eq, pointsMulEquiv_apply_eq, LinearMap.rTensor_baseChange,
    ← pointsMulEquivOfBasis_mapValue_rTensor, LinearMap.rTensor_baseChange]
  exact congrArg (fun y ↦ (retr R V).baseChange B (ambientPointsMulEquiv R V B y _))
    (CommHopfAlgCat.mapValue_quotientPointsHom _ (ambientHopfIdeal R V) φ p).symm

/-- The image of a point of `GL(V)` along `φ : A →ₐ[R] B`, on a vector `v` of `V`. -/
theorem pointsMulEquiv_mapValue_one_tmul {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) (v : V) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p) (1 ⊗ₜ v) =
      φ.toLinearMap.rTensor V (pointsMulEquiv R V A p (1 ⊗ₜ v)) := by
  rw [← pointsMulEquiv_mapValue_rTensor]
  simp

/-- **The points of `GL(V)` are natural in the value algebra**, as elements of the general linear
groups of the scalar extensions of `V`: change of value algebra is `Module.End.mapValueGL`. -/
theorem generalLinearEquiv_symm_pointsMulEquiv_mapValue {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv B (B ⊗[R] V)).symm (pointsMulEquiv R V B
        (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ p)) =
      Module.End.mapValueGL φ ((LinearMap.GeneralLinearGroup.generalLinearEquiv A
        (A ⊗[R] V)).symm (pointsMulEquiv R V A p)) := by
  refine Units.ext ?_
  rw [Module.End.mapValueGL_coe]
  exact Module.End.eq_mapValue φ _ _ (LinearMap.ext (pointsMulEquiv_mapValue_rTensor φ p))

/-- **The functor of points of `GL(V)` is the functor of automorphisms of the scalar extensions of
`V`** (`TauCeti.GeneralLinear.scalarExtensionAutomorphismsFunctor`). The module is in the universe
of `R`, so that both functors take values in the same category. -/
noncomputable def pointsFunctorIso (V : Type u) [AddCommGroup V] [Module R V]
    [Module.Projective R V] [Module.Finite R V] :
    HopfAlgebra.pointsFunctor.{u, u, w} (R := R) (H := coordinateHopfAlgebra R V) ≅
      scalarExtensionAutomorphismsFunctor.{u, u, w} (R := R) (V := V) :=
  NatIso.ofComponents (fun A ↦ ((pointsMulEquiv R V A).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V)).symm).toGrpIso) fun φ ↦ by
    ext p
    -- By definition, `HopfAlgebra.pointsFunctor` and `scalarExtensionAutomorphismsFunctor` send `φ`
    -- to `AlgHom.mapValue φ.hom` and `mapScalarExtensionAutomorphisms φ`, and a composite in
    -- `GrpCat` with a `MulEquiv.toGrpIso` evaluates to the composite of the functions.
    exact (generalLinearEquiv_symm_pointsMulEquiv_mapValue φ.hom p).trans <| Units.ext <|
      (Module.End.mapValueGL_coe φ.hom _).trans (val_mapScalarExtensionAutomorphisms φ _).symm

/-- The forward component of `pointsFunctorIso` sends a point of `GL(V)` to its automorphism of
`A ⊗[R] V`, as an element of the general linear group. -/
@[simp]
theorem pointsFunctorIso_hom_app_apply (V : Type u) [AddCommGroup V] [Module R V]
    [Module.Projective R V] [Module.Finite R V] (A : CommAlgCat.{w} R)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) A) :
    (pointsFunctorIso V).hom.app A p =
      (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V)).symm
        (pointsMulEquiv R V A p) :=
  (rfl)

/-- The inverse component of `pointsFunctorIso` sends an element of the general linear group of
`A ⊗[R] V` to the point of `GL(V)` with that automorphism. -/
@[simp]
theorem pointsFunctorIso_inv_app_apply (V : Type u) [AddCommGroup V] [Module R V]
    [Module.Projective R V] [Module.Finite R V] (A : CommAlgCat.{w} R)
    (g : LinearMap.GeneralLinearGroup A (A ⊗[R] V)) :
    (pointsFunctorIso V).inv.app A g =
      (pointsMulEquiv R V A).symm
        (LinearMap.GeneralLinearGroup.generalLinearEquiv A (A ⊗[R] V) g) :=
  (rfl)

/-! ### Comparison with `GLₙ` -/

section Basis

variable {n : ℕ} (b : Module.Basis (Fin n) R V)

/-- Points of `GL(V)` and `GLₙ` with the same automorphism still have the same automorphism after
changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_eq_ofBasis {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R n)
      (CommAlgCat.of R A))
    (h : pointsMulEquiv R V A x = pointsMulEquivOfBasis b A y) :
    pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ x) =
      pointsMulEquivOfBasis b B
        (AlgHom.mapValue (H := GeneralLinear.coordinateHopfAlgebra R n) φ y) := by
  refine LinearEquiv.eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue_rTensor φ x) ?_
  rw [h]
  exact pointsMulEquivOfBasis_mapValue_rTensor b φ y

/-- **`GL(V)` in a basis.** For every basis `b` of `V`, the coordinate Hopf algebra of `GLₙ` is
isomorphic to that of `GL(V)`. The isomorphism matches the points with the same action on
`A ⊗[R] V` (`pointsMulEquivOfBasis_comp_isoOfBasis_hom`). -/
noncomputable def isoOfBasis :
    GeneralLinear.coordinateHopfAlgebra R n ≅ coordinateHopfAlgebra R V :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V))
    (fun A ↦ pointsMulEquiv R V A) (fun A ↦ pointsMulEquivOfBasis b A)
    fun φ ↦ pointsMulEquiv_mapValue_eq_ofBasis b φ.hom

/-- **The comparison with `GLₙ` preserves the action on `A ⊗[R] V`**: a point of `GL(V)` and the
point of `GLₙ` that it induces through the basis `b` are the same automorphism. -/
@[simp]
theorem pointsMulEquivOfBasis_comp_isoOfBasis_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A)) :
    pointsMulEquivOfBasis b A (toConv (p.ofConv.comp ((isoOfBasis b).hom.hom :
        GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] coordinateHopfAlgebra R V))) =
      pointsMulEquiv R V A p := by
  unfold isoOfBasis
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquiv_mapValue_eq_ofBasis b φ.hom) (pointsMulEquiv R V A)
    (pointsMulEquivOfBasis b A) (fun _ φ ↦ pointsMulEquiv_mapValue_eq_ofBasis b φ) p

/-- **The point of `GL(V)` induced by a matrix**: through the basis `b`, a point of `GLₙ` induces
the point of `GL(V)` with the same action on `A ⊗[R] V`. -/
@[simp]
theorem pointsMulEquiv_comp_isoOfBasis_inv (A : Type w) [CommRing A] [Algebra R A]
    (x : HopfAlgebra.points (R := R) (H := GeneralLinear.coordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    pointsMulEquiv R V A (toConv (x.ofConv.comp ((isoOfBasis b).inv.hom :
        coordinateHopfAlgebra R V →ₐ[R] GeneralLinear.coordinateHopfAlgebra R n))) =
      pointsMulEquivOfBasis b A x :=
  (pointsMulEquivOfBasis_comp_isoOfBasis_hom b A _).symm.trans
    (congrArg _ (CommHopfAlgCat.toConv_comp_inv_comp_hom (isoOfBasis b) x))

/-- **`GL(V)` is the matrix group scheme `GLₙ` through every basis** `b` of `V`. -/
noncomputable def groupSchemeIsoOfBasis : groupScheme R V ≅ GeneralLinear.groupScheme R n :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op ≪≫
    eqToIso (groupScheme_def R n).symm

/-- The comparison of group schemes is the spectrum of the comparison of coordinate algebras,
followed by the presentation of `GLₙ` as a spectrum. -/
theorem groupSchemeIsoOfBasis_def :
    groupSchemeIsoOfBasis b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (isoOfBasis b).op ≪≫
        eqToIso (groupScheme_def R n).symm :=
  (rfl)

end Basis

/-! ### Transport along linear equivalences -/

section Congr

variable {V'' : Type v''} [AddCommGroup V''] [Module R V''] [Module.Projective R V'']
  [Module.Finite R V'']

/-- Points of `GL(V)` and `GL(V')` whose automorphisms are conjugate by `e` still have this property
after changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_congr (e : V ≃ₗ[R] V')
    {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V) (CommAlgCat.of R A))
    (h : pointsMulEquiv R V' A x =
      LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A y)) :
    pointsMulEquiv R V' B (AlgHom.mapValue (H := coordinateHopfAlgebra R V') φ x) =
      LinearEquiv.autCongr (e.baseChange R B V V')
        (pointsMulEquiv R V B (AlgHom.mapValue (H := coordinateHopfAlgebra R V) φ y)) := by
  refine LinearEquiv.eq_of_forall_apply_rTensor (pointsMulEquiv_mapValue_rTensor φ x) ?_
  rw [h]
  exact LinearEquiv.autCongr_baseChange_apply_rTensor e (pointsMulEquiv_mapValue_rTensor φ y)

/-- **Isomorphic modules have isomorphic general linear groups**, on coordinate Hopf algebras. On
points it is conjugation by the linear equivalence (`autCongr_pointsMulEquiv_comp_congr_hom`). -/
noncomputable def congr (e : V ≃ₗ[R] V') : coordinateHopfAlgebra R V ≅ coordinateHopfAlgebra R V' :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ (A ⊗[R] V') ≃ₗ[A] (A ⊗[R] V'))
    (fun A ↦ pointsMulEquiv R V' A)
    (fun A ↦ (pointsMulEquiv R V A).trans (LinearEquiv.autCongr (e.baseChange R A V V')))
    fun φ ↦ pointsMulEquiv_mapValue_congr e φ.hom

/-- **Transport along a linear equivalence is conjugation on points**: a point of `GL(V')` is the
conjugate by `e` of the point of `GL(V)` that it induces. -/
@[simp]
theorem autCongr_pointsMulEquiv_comp_congr_hom (e : V ≃ₗ[R] V') (A : Type w) [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R V') (CommAlgCat.of R A)) :
    LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A
      (toConv (p.ofConv.comp ((congr e).hom.hom :
        coordinateHopfAlgebra R V →ₐ[R] coordinateHopfAlgebra R V')))) =
      pointsMulEquiv R V' A p := by
  unfold congr
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ ↦ pointsMulEquiv_mapValue_congr e φ.hom) (pointsMulEquiv R V' A)
    (fun y ↦ LinearEquiv.autCongr (e.baseChange R A V V') (pointsMulEquiv R V A y))
    (fun _ φ ↦ pointsMulEquiv_mapValue_congr e φ) p

variable (R V) in
/-- Transport along the identity is the identity. -/
@[simp]
theorem congr_refl : congr (.refl R V) = Iso.refl (coordinateHopfAlgebra R V) :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points (fun A ↦ pointsMulEquiv R V A)
    (fun A ↦ (pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := autCongr_pointsMulEquiv_comp_congr_hom (.refl R V) A p
      rw [LinearEquiv.baseChange_refl, LinearEquiv.autCongr_refl, MulEquiv.refl_apply] at h
      rw [h, Iso.refl_hom, CommHopfAlgCat.toConv_comp_id_hom]

/-- Transport respects composition of linear equivalences. -/
@[simp]
theorem congr_trans (e : V ≃ₗ[R] V') (e' : V' ≃ₗ[R] V'') :
    congr (e.trans e') = congr e ≪≫ congr e' :=
  Iso.ext <| CommHopfAlgCat.hom_ext_of_apply_points
    (fun A x ↦ LinearEquiv.autCongr ((e.trans e').baseChange R A V V'') (pointsMulEquiv R V A x))
    (fun A ↦ (MulEquiv.injective _).comp (pointsMulEquiv R V A).injective) fun A p ↦ by
      have h := autCongr_pointsMulEquiv_comp_congr_hom e A
        (toConv (p.ofConv.comp ((congr e').hom.hom :
          coordinateHopfAlgebra R V' →ₐ[R] coordinateHopfAlgebra R V'')))
      rw [autCongr_pointsMulEquiv_comp_congr_hom, LinearEquiv.baseChange_trans,
        ← LinearEquiv.autCongr_trans, MulEquiv.trans_apply,
        ← autCongr_pointsMulEquiv_comp_congr_hom e' A p, ← h, Iso.trans_hom,
        CommHopfAlgCat.toConv_comp_comp_hom]

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem congr_symm (e : V ≃ₗ[R] V') : (congr e).symm = congr e.symm :=
  Iso.ext ((Iso.hom_comp_eq_id (congr e)).1 (by
    rw [← Iso.trans_hom, ← congr_trans, LinearEquiv.self_trans_symm, congr_refl,
      Iso.refl_hom])).symm

/-- **Isomorphic modules have isomorphic general linear group schemes.** -/
noncomputable def groupSchemeCongr (e : V ≃ₗ[R] V') : groupScheme R V ≅ groupScheme R V' :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op

/-- The isomorphism of general linear group schemes is the spectrum of the one of coordinate
algebras. -/
theorem groupSchemeCongr_def (e : V ≃ₗ[R] V') :
    groupSchemeCongr e =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (congr e).symm.op :=
  (rfl)

variable (R V) in
/-- Transport of group schemes along the identity is the identity. -/
@[simp]
theorem groupSchemeCongr_refl : groupSchemeCongr (.refl R V) = Iso.refl (groupScheme R V) := by
  rw [groupSchemeCongr_def, congr_refl, Iso.refl_symm, Iso.op_refl, Functor.mapIso_refl]

/-- Transport of group schemes respects composition of linear equivalences. -/
@[simp]
theorem groupSchemeCongr_trans (e : V ≃ₗ[R] V') (e' : V' ≃ₗ[R] V'') :
    groupSchemeCongr (e.trans e') = groupSchemeCongr e ≪≫ groupSchemeCongr e' := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, groupSchemeCongr_def, congr_trans,
    Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]

/-- The inverse of transport of group schemes along `e` is transport along `e.symm`. -/
@[simp]
theorem groupSchemeCongr_symm (e : V ≃ₗ[R] V') :
    (groupSchemeCongr e).symm = groupSchemeCongr e.symm := by
  rw [groupSchemeCongr_def, groupSchemeCongr_def, ← congr_symm, ← Functor.mapIso_symm,
    ← Iso.op_symm]

end Congr

end TauCeti.GeneralLinear.ProjectiveModule
