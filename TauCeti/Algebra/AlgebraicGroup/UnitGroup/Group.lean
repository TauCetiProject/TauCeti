/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Functor
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import Mathlib.Algebra.DualNumber
import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
import TauCeti.Algebra.Coalgebra.Convolution
import TauCeti.CategoryTheory.Yoneda

/-!
# The affine group of units of a finite free algebra

The functor `S ↦ (A ⊗[R] S)ˣ` takes values in groups, including when `A` is noncommutative.
For `A` finite free over `R`, its underlying set-valued functor is corepresented by the
localization of a polynomial ring at the generic determinant of left multiplication.

The group-valued Yoneda theorem `TauCeti.CommHopfAlgCat.essImage_pointsFunctor` upgrades this
set-valued corepresentation to a group-valued one by a commutative Hopf algebra.
Uniqueness of corepresenting objects identifies the underlying algebra with the
coordinate ring of the principal open, for any choice of finite basis.
The comparison recovers the explicit point correspondence of `TauCeti.UnitGroup.pointsEquiv`.
In coordinates, multiplication is given by the structure constants of the basis, the identity
by the coefficients of one, and inversion by the coefficients of the inverse universal unit.
The coordinates and their images under the antipode generate the coordinate algebra
(`TauCeti.UnitGroup.adjoin_coordinate_union_antipode_eq_top`).

The unit group of `A` is commutative exactly when `A` is
(`TauCeti.UnitGroup.isCocomm_coordinateHopfAlgebra_iff`).
-/

public section

noncomputable section

open scoped TensorProduct
open CategoryTheory Opposite

namespace TauCeti.UnitGroup

universe u

section FiniteIndex

variable {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    {ι : Type u} [Finite ι] (b : Module.Basis ι R A)

/-- The principal open defined by the norm corepresents the underlying functor of points. -/
def corepresentableBy :
    (functor.{u,u,u} R A ⋙ forget GrpCat.{u}).CorepresentableBy
      (CommAlgCat.of R (CoordinateRing b)) where
  homEquiv {S} := ConcreteCategory.homEquiv.trans
    ((pointsEquiv b S).trans (functorObjEquiv R A S).symm.toEquiv)
  homEquiv_comp {S T} g f := by
    apply (functorObjEquiv R A T).injective
    refine ((functorObjEquiv R A T).apply_symm_apply _).trans ?_
    refine (pointsEquiv_comp b g.hom f.hom).trans ?_
    exact ((functorObjEquiv_map R A g
      ((functorObjEquiv R A S).symm (pointsEquiv b S f.hom))).trans
      (congrArg (Units.map _) ((functorObjEquiv R A S).apply_symm_apply _))).symm

/-- The classifying map in the basis coordinates is the point correspondence. -/
theorem corepresentableBy_homEquiv_apply {S : CommAlgCat.{u} R}
    (f : CommAlgCat.of R (CoordinateRing b) ⟶ S) :
    functorObjEquiv R A S ((corepresentableBy b).homEquiv f) = pointsEquiv b S f.hom := by
  -- The concrete hom equivalence extracts f.hom. The corepresentation then
  -- applies pointsEquiv and the inverse of the displayed identification.
  exact (functorObjEquiv R A S).apply_symm_apply _

variable (R A) [Module.Finite R A] [Module.Free R A]

/-- The group of units of a finite free algebra is an affine group scheme. -/
theorem mem_essImage_pointsFunctor :
    (CommHopfAlgCat.pointsFunctor (R := R)).essImage (functor.{u,u,u} R A) := by
  rw [CommHopfAlgCat.essImage_pointsFunctor]
  exact (corepresentableBy (Module.Free.chooseBasis R A)).isCorepresentable

/-- A commutative Hopf algebra representing the unit group, independent of a choice of basis. -/
def coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  (mem_essImage_pointsFunctor R A).choose.unop

/-- The identification with units is an isomorphism of *group*-valued functors. -/
def pointsFunctorIso :
    CommHopfAlgCat.pointsFunctor.obj (op (coordinateHopfAlgebra R A)) ≅ functor.{u,u,u} R A :=
  (mem_essImage_pointsFunctor R A).choose_spec.some

/-- The convolution group of points is multiplicatively equivalent to the units. -/
def pointsMulEquiv (S : Type u) [CommRing S] [Algebra R S] :
    WithConv (coordinateHopfAlgebra R A →ₐ[R] S) ≃* (A ⊗[R] S)ˣ :=
  ((pointsFunctorIso R A).app (CommAlgCat.of R S)).groupIsoToMulEquiv.trans
    (functorObjEquiv R A (CommAlgCat.of R S))

/-- On base points the convolution law recovers the original multiplication of units. -/
def basePointsMulEquiv : WithConv (coordinateHopfAlgebra R A →ₐ[R] R) ≃* Aˣ :=
  (pointsMulEquiv R A R).trans (Units.mapEquiv (Algebra.TensorProduct.rid R R A).toMulEquiv)

variable {R A}

/-- The unit of a base point is obtained by contracting the scalar factor of its
point in the tensor product. -/
theorem basePointsMulEquiv_apply (f : WithConv (coordinateHopfAlgebra R A →ₐ[R] R)) :
    basePointsMulEquiv R A f =
      Units.mapEquiv (Algebra.TensorProduct.rid R R A).toMulEquiv (pointsMulEquiv R A R f) := by
  rw [basePointsMulEquiv, MulEquiv.trans_apply]

/-- The convolution point of a unit becomes that unit tensored with one. -/
@[simp]
theorem pointsMulEquiv_basePointsMulEquiv_symm (x : Aˣ) :
    pointsMulEquiv R A R ((basePointsMulEquiv R A).symm x) =
      Units.mapEquiv (Algebra.TensorProduct.rid R R A).symm.toMulEquiv x := by
  rw [basePointsMulEquiv, MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  -- The inverse algebra equivalence has the inverse underlying multiplicative map.
  exact DFunLike.congr_fun
    (Units.mapEquiv_symm (Algebra.TensorProduct.rid R R A).toMulEquiv) x

/-- The group isomorphism on points is natural with respect to the value algebra. -/
theorem pointsMulEquiv_mapValue {S T : Type u} [CommRing S] [CommRing T] [Algebra R S]
    [Algebra R T] (g : S →ₐ[R] T) (f : WithConv (coordinateHopfAlgebra R A →ₐ[R] S)) :
    pointsMulEquiv R A T (AlgHom.mapValue g f) = Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) g : A ⊗[R] S →* A ⊗[R] T)
      (pointsMulEquiv R A S f) := by
  exact (congrArg (functorObjEquiv R A (CommAlgCat.of R T))
    ((pointsFunctorIso R A).hom.naturality_apply (CommAlgCat.ofHom g) f)).trans
      (functorObjEquiv_map R A (CommAlgCat.ofHom g) _)

/-- **Homomorphisms into the unit group are determined by one unit.** Two homomorphisms from
`Spec H` to the affine group of units of `A` are equal if the points of the unit group with values
in `H` that they define are the same unit of `A ⊗[R] H`. -/
theorem hom_ext {H : _root_.CommHopfAlgCat.{u} R} {φ ψ : coordinateHopfAlgebra R A ⟶ H}
    (h : pointsMulEquiv R A H (WithConv.toConv φ.hom.toAlgHom) =
      pointsMulEquiv R A H (WithConv.toConv ψ.hom.toAlgHom)) : φ = ψ :=
  _root_.CommHopfAlgCat.hom_ext <| BialgHom.coe_toAlgHom_injective <|
    WithConv.toConv_injective <| (pointsMulEquiv R A H).injective h

/-- The corepresentation by the Hopf algebra with its prescribed group isomorphism on points.
Keeping the point map explicit lets us compare it with polynomial coordinates. -/
def hopfCorepresentableBy :
    (functor.{u,u,u} R A ⋙ forget GrpCat.{u}).CorepresentableBy
      (CommAlgCat.of R (coordinateHopfAlgebra R A)) :=
  (HopfAlgebra.pointsCorepresentableBy (R := R) (coordinateHopfAlgebra R A)).ofIso
    (Functor.isoWhiskerRight (pointsFunctorIso R A) (forget GrpCat))

/-- The classifying map in Hopf coordinates sends the convolution point to its unit. -/
theorem hopfCorepresentableBy_homEquiv_apply {S : CommAlgCat.{u} R}
    (f : CommAlgCat.of R (coordinateHopfAlgebra R A) ⟶ S) :
    functorObjEquiv R A S (hopfCorepresentableBy.homEquiv f) =
      pointsMulEquiv R A S (WithConv.toConv f.hom) := by
  -- CorepresentableBy.ofIso postcomposes the original hom equivalence with the
  -- component of the isomorphism. Whiskering forgets the group law.
  have e := HopfAlgebra.pointsCorepresentableBy_homEquiv (R := R) (coordinateHopfAlgebra R A) S
  exact congrArg (fun p ↦ functorObjEquiv R A S ((pointsFunctorIso R A).hom.app S p))
    ((DFunLike.congr_fun e f).trans
      (HopfAlgebra.pointsHomEquiv_apply (coordinateHopfAlgebra R A) f))

/-- The underlying algebra of the representing Hopf algebra in coordinates. -/
def coordinateHopfAlgebraAlgEquiv : coordinateHopfAlgebra R A ≃ₐ[R] CoordinateRing b :=
  CommAlgCat.algEquivOfIso (hopfCorepresentableBy.uniqueUpToIso (corepresentableBy b))

/-- Evaluating a point of the principal open through the Hopf algebra gives exactly
the unit obtained from its coordinates. -/
theorem pointsMulEquiv_comp_coordinateHopfAlgebraAlgEquiv
    {S : Type u} [CommRing S] [Algebra R S] (f : CoordinateRing b →ₐ[R] S) :
    pointsMulEquiv R A S (WithConv.toConv (f.comp (coordinateHopfAlgebraAlgEquiv b).toAlgHom)) =
      pointsEquiv b S f := by
  let e := hopfCorepresentableBy (R := R) (A := A)
  have hc : f.comp (coordinateHopfAlgebraAlgEquiv b).toAlgHom =
      ((e.uniqueUpToIso (corepresentableBy b)).hom ≫ CommAlgCat.ofHom f).hom := by
    rw [CommAlgCat.hom_comp, CommAlgCat.hom_ofHom]
    ext x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
      coordinateHopfAlgebraAlgEquiv, CommAlgCat.algEquivOfIso_apply]
  rw [hc]
  refine (hopfCorepresentableBy_homEquiv_apply
    ((e.uniqueUpToIso (corepresentableBy b)).hom ≫ CommAlgCat.ofHom f)).symm.trans ?_
  rw [e.homEquiv_uniqueUpToIso_hom_comp]
  exact corepresentableBy_homEquiv_apply b (CommAlgCat.ofHom f)

section Coordinates

open MvPolynomial WithConv

local notation "H" => coordinateHopfAlgebra R A
local notation "x" => fun i ↦ AlgEquiv.symm (coordinateHopfAlgebraAlgEquiv b)
  (algebraMap (MvPolynomial ι R) (CoordinateRing b) (X i))

variable {S : Type u} [CommRing S] [Algebra R S]

/-- Passing from Hopf coordinates to the principal open preserves the classified unit. -/
theorem pointsMulEquiv_toConv (f : H →ₐ[R] S) :
    pointsMulEquiv R A S (toConv f) =
      pointsEquiv b S (f.comp (coordinateHopfAlgebraAlgEquiv b).symm.toAlgHom) := by
  rw [← pointsMulEquiv_comp_coordinateHopfAlgebraAlgEquiv]
  simp [AlgHom.comp_assoc]

/-- Evaluating a coordinate amounts to extracting the corresponding coefficient from the
unit in the scalar extension. -/
theorem apply_coordinate (f : H →ₐ[R] S) (i : ι) :
    f (x i) = (Algebra.TensorProduct.basis S b).repr
      (Algebra.TensorProduct.comm R A S (pointsMulEquiv R A S (toConv f) : A ⊗[R] S)) i := by
  rw [pointsMulEquiv_toConv b, ← pointsEquiv_symm_apply_X, Equiv.symm_apply_apply,
    AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]

/-- The counit gives the coordinates of the identity element of the algebra. -/
theorem counitAlgHom_coordinate (i : ι) :
    _root_.Bialgebra.counitAlgHom R H (x i) = b.repr 1 i := by
  rw [apply_coordinate b, Bialgebra.toConv_counitAlgHom, map_one (pointsMulEquiv R A R),
    Units.val_one, map_one (Algebra.TensorProduct.comm R A R)]
  rw [Algebra.TensorProduct.one_def]
  simp [Algebra.TensorProduct.basis_repr_tmul]

/-- The antipode gives the coefficients of the inverse universal unit. -/
theorem antipodeAlgHom_coordinate (i : ι) :
    _root_.HopfAlgebra.antipodeAlgHom R H (x i) =
      (Algebra.TensorProduct.basis H b).repr (Algebra.TensorProduct.comm R A H
        ((pointsMulEquiv R A H (toConv (AlgHom.id R H)))⁻¹ : (A ⊗[R] H)ˣ)) i := by
  rw [apply_coordinate b, eq_inv_of_mul_eq_one_left (AlgHom.antipode_id_cancel (R := R) (A := H)),
    map_inv (pointsMulEquiv R A H)]

end Coordinates

end FiniteIndex

section Coordinates

open MvPolynomial WithConv

variable {R A ι : Type u} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A) [Module.Finite R A] [Module.Free R A]
    {S : Type u} [CommRing S] [Algebra R S]

local notation "H" => coordinateHopfAlgebra R A
local notation "x" => fun i ↦ AlgEquiv.symm (coordinateHopfAlgebraAlgEquiv b)
  (algebraMap (MvPolynomial ι R) (CoordinateRing b) (X i))

/-- The underlying tensor of a convolution point in the chosen coordinates. -/
theorem coe_pointsMulEquiv (f : H →ₐ[R] S) :
    (pointsMulEquiv R A S (toConv f) : A ⊗[R] S) = ∑ i, b i ⊗ₜ[R] f (x i) := by
  rw [pointsMulEquiv_toConv b, coe_pointsEquiv]
  simp

/-- Comultiplication expresses multiplication in the basis via its structure constants. -/
theorem comulAlgHom_coordinate (i : ι) :
    _root_.Bialgebra.comulAlgHom R H (x i) =
      ∑ j, ∑ k, b.repr (b j * b k) i • (x j ⊗ₜ[R] x k) := by
  rw [apply_coordinate b, Bialgebra.comulPoint_eq_include_mul,
    map_mul (pointsMulEquiv R A (H ⊗[R] H)), Units.val_mul,
    coe_pointsMulEquiv b, coe_pointsMulEquiv b, Finset.sum_mul]
  simp [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.basis_repr_tmul,
    Algebra.smul_def, mul_comm]

omit [Fintype ι] in
/-- **The coordinates and their antipodes generate the coordinate algebra.** The universal unit and
its inverse are defined over the subalgebra that they generate. -/
theorem adjoin_coordinate_union_antipode_eq_top [Finite ι] :
    Algebra.adjoin R (Set.range x ∪ Set.range fun i ↦ _root_.HopfAlgebra.antipodeAlgHom R H (x i)) =
      ⊤ := by
  have := Fintype.ofFinite ι
  set B := Algebra.adjoin R
    (Set.range x ∪ Set.range fun i ↦ _root_.HopfAlgebra.antipodeAlgHom R H (x i))
  have hB i : x i ∈ B := Algebra.subset_adjoin (.inl ⟨i, rfl⟩)
  have hB' i : _root_.HopfAlgebra.antipodeAlgHom R H (x i) ∈ B :=
    Algebra.subset_adjoin (.inr ⟨i, rfl⟩)
  let φ : A ⊗[R] B →ₐ[R] A ⊗[R] H := Algebra.TensorProduct.map (AlgHom.id R A) B.val
  have hφ : Function.Injective φ :=
    Module.Flat.lTensor_preserves_injective_linearMap B.val.toLinearMap Subtype.val_injective
  let u : (A ⊗[R] H)ˣ := pointsMulEquiv R A H (toConv (AlgHom.id R H))
  have hu : φ (∑ i, b i ⊗ₜ[R] ⟨_, hB i⟩) = u := by
    simp [φ, u, coe_pointsMulEquiv b]
  have hv : φ (∑ i, b i ⊗ₜ[R] ⟨_, hB' i⟩) = (u⁻¹ : (A ⊗[R] H)ˣ) := by
    rw [← map_inv, ← eq_inv_of_mul_eq_one_left (AlgHom.antipode_id_cancel (R := R) (A := H)),
      coe_pointsMulEquiv b]
    simp [φ]
  -- Since `A` is flat, the universal unit is a unit already over `B`.
  let u' : (A ⊗[R] B)ˣ :=
    ⟨∑ i, b i ⊗ₜ[R] ⟨_, hB i⟩, ∑ i, b i ⊗ₜ[R] ⟨_, hB' i⟩,
      hφ (by rw [map_mul, hu, hv, Units.mul_inv, map_one]),
      hφ (by rw [map_mul, hu, hv, Units.inv_mul, map_one])⟩
  -- Hence the identity of `H` factors through `B`.
  have h : AlgHom.mapValue B.val ((pointsMulEquiv R A B).symm u') = toConv (AlgHom.id R H) := by
    refine (pointsMulEquiv R A H).injective (Units.ext ?_)
    rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, Units.coe_map, MonoidHom.coe_ofClass]
    exact hu
  refine Algebra.eq_top_iff.mpr fun y ↦ ?_
  have hy := DFunLike.congr_fun (congrArg ofConv h) y
  rw [AlgHom.mapValue_apply, ofConv_toConv, ofConv_toConv, AlgHom.id_apply, AlgHom.comp_apply,
    Subalgebra.val_apply] at hy
  exact hy ▸ SetLike.coe_mem _

end Coordinates

open scoped IsMulCommutative in
/-- The unit group of a commutative algebra is commutative. -/
instance isCocomm_coordinateHopfAlgebra (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    [IsMulCommutative A] [Module.Finite R A] [Module.Free R A] :
    Coalgebra.IsCocomm R (coordinateHopfAlgebra R A) := by
  refine (HopfAlgebra.commute_includeLeft_includeRight_iff_isCocomm R _).mp ?_
  refine (pointsMulEquiv R A _).injective (Units.ext ?_)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, mul_comm]

/-- If the unit group of `A` is commutative, so is `A`: over `E ⊗[R] E`, for `E` the dual numbers,
the units `1 + a (ε ⊗ 1)` and `1 + b (1 ⊗ ε)` commute, and the coefficients of `ε ⊗ ε` in their two
products are `a * b` and `b * a`. -/
private theorem mul_comm_of_isCocomm {R A E : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] [Coalgebra.IsCocomm R (coordinateHopfAlgebra R A)]
    [CommRing E] [Algebra R E] {ε : E} (hε : ε * ε = 0) {φ : E →ₗ[R] R} (hφ : φ ε = 1) (a b : A) :
    a * b = b * a := by
  let g (c : A) (s : E ⊗[R] E) (hs : s * s = 0) : (A ⊗[R] (E ⊗[R] E))ˣ :=
    ⟨1 + c ⊗ₜ s, 1 - c ⊗ₜ s, by simp [mul_sub, add_mul, hs], by simp [mul_add, sub_mul, hs]⟩
  let x := g a (ε ⊗ₜ 1) (by simp [hε])
  let y := g b (1 ⊗ₜ ε) (by simp [hε])
  have h : x * y = y * x := by
    obtain ⟨p, hp⟩ := (pointsMulEquiv R A (E ⊗[R] E)).surjective x
    obtain ⟨q, hq⟩ := (pointsMulEquiv R A (E ⊗[R] E)).surjective y
    rw [← hp, ← hq, ← map_mul, mul_comm, map_mul]
  -- Subtracting `1` from both units leaves the two pure tensors, which therefore commute.
  have h₁ : Commute (1 + a ⊗ₜ[R] (ε ⊗ₜ[R] (1 : E))) (1 + b ⊗ₜ[R] ((1 : E) ⊗ₜ[R] ε)) := by
    rw [commute_iff_eq]
    simpa only [x, y, g, Units.val_mul] using congrArg Units.val h
  have h₂ : Commute (a ⊗ₜ[R] (ε ⊗ₜ[R] (1 : E))) (b ⊗ₜ[R] ((1 : E) ⊗ₜ[R] ε)) := by
    simpa only [add_sub_cancel_left] using
      (h₁.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  have h₃ : (a * b) ⊗ₜ[R] (ε ⊗ₜ[R] ε) = (b * a) ⊗ₜ[R] (ε ⊗ₜ[R] ε) := by
    simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h₂.eq
  -- Now read off the coefficient of `ε ⊗ ε`.
  let ψ : A ⊗[R] (E ⊗[R] E) →ₗ[R] A :=
    TensorProduct.rid R A ∘ₗ LinearMap.lTensor A (LinearMap.mul' R R ∘ₗ TensorProduct.map φ φ)
  have hψ (c : A) : ψ (c ⊗ₜ (ε ⊗ₜ ε)) = c := by simp [ψ, hφ]
  rw [← hψ (a * b), h₃, hψ]

/-- **The unit group of an algebra is commutative exactly when the algebra is.** -/
theorem isCocomm_coordinateHopfAlgebra_iff {R A : Type u} [CommRing R] [Ring A] [Algebra R A]
    [Module.Finite R A] [Module.Free R A] :
    Coalgebra.IsCocomm R (coordinateHopfAlgebra R A) ↔ IsMulCommutative A :=
  ⟨fun _ ↦ ⟨⟨mul_comm_of_isCocomm (E := DualNumber R) (φ := TrivSqZeroExt.sndHom R R)
    DualNumber.eps_mul_eps (by simp)⟩⟩, fun _ ↦ inferInstance⟩

end TauCeti.UnitGroup
