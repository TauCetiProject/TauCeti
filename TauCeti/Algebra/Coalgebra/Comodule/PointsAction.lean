/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.EvalBaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
public import TauCeti.LinearAlgebra.End.ScalarExtension
import Mathlib.RingTheory.Polynomial.Tower
import TauCeti.LinearAlgebra.End.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# The points action of a comodule

A right comodule `V` over a bialgebra `H` makes the `A`-points of `H` — those of the
corresponding affine monoid scheme, when `H` is commutative — act on the scalar
extension `A ⊗[R] V`: a point `g : H →ₐ[R] A` acts by
pushing the coaction coefficients through `g`, `A`-linearly. The two comodule axioms
are exactly the two monoid-action laws: the counit law sends the convolution unit to
the identity, and coassociativity sends convolution products to composites. (The
upgrade to automorphisms over a Hopf algebra is in
`TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic`, with the group of
points.) On the comodule attached to a group-like element `x`, this action is scalar
multiplication by `g x`.

This is the comodule-to-representation direction of the "representations = comodules" dictionary: it
realizes a comodule as an action of the functor of points on scalar extensions of `V`.

A point fixes `1 ⊗ v` whenever `v` is fixed by the coaction, that is, whenever `v` lies in
`TauCeti.Comodule.fixedSubcomodule`. The converse holds with no hypothesis on `R`, `H` or `V`
for one point `g` for which `V ⊗[R] H → V ⊗[R] A` is injective. When `H` is commutative the
identity of `H` is such a point, the universal point: the fixed vectors of the comodule are
exactly the vectors fixed by the universal point, hence exactly the vectors fixed by every point
with values in every commutative `R`-algebra. The universal point is needed here. For the group
`μ_p` over `𝔽_p` and its weight-one line, every point with values in a field acts trivially, and
no nonzero vector is fixed by the coaction. Detection on the geometric points of a reduced
bialgebra of finite type over a field is in `TauCeti.Algebra.Coalgebra.Comodule.PointAction`, and
the criterion is restated for natural point representations in
`TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Invariants`.

A regular one-cochain `b : V ⊗[R] H` can likewise be evaluated at any point by pushing its
`H`-factor through the point. Evaluation at the universal tensor-factor points recovers the
tensor expressions in the regular cocycle identity.

## Main declarations

* `TauCeti.Comodule.pointCochain`: evaluation of a regular one-cochain at a point.
* `TauCeti.Comodule.rTensor_pointCochain` and `TauCeti.Comodule.pointCochain_rTensor`: this
  evaluation is natural in the value algebra and in the coefficient module.
* `TauCeti.Comodule.pointCochain_ofId_comp` and
  `TauCeti.Comodule.liftBaseChange_pointCochain_ofId_comp`: the value at the image in `A` of an
  `R`-valued point.
* `TauCeti.Comodule.endOfPoint_pointCochain`: a point acts on the value of a cochain by coacting
  on its coefficients.
* `TauCeti.Comodule.endOfPoint_comm_lTensor`, `TauCeti.Comodule.endOfPoint_comm_lTensor_coact`:
  the same for tensors evaluated at a linear map; on the coaction of a vector, the point acts
  by convolving itself with the linear map.
* `TauCeti.Comodule.liftBaseChange_lTensor_coact_comm_lTensor`,
  `TauCeti.Comodule.liftBaseChange_lTensor_coact_comm_lTensor_coact`: the same with the point
  replaced by an arbitrary linear map `H → A`.
* `TauCeti.Comodule.exists_pow_endOfPoint_one_tmul_eq`: every vector of the orbit of `1 ⊗ v` under
  a point is the coaction of `v` evaluated at a linear map.
* `TauCeti.Comodule.pointCochain_convMul`: the value of a cochain at a product of points.
* `TauCeti.Comodule.pointCochain_lTensor_antipode`: the antipode inverts the point at which a
  cochain is evaluated.
* `TauCeti.Comodule.pointCochain_includeLeft` and
  `TauCeti.Comodule.endOfPoint_includeLeft_pointCochain_includeRight`: cochain evaluation at the
  universal pair of points.

* `TauCeti.Comodule.endOfPoint`: the endomorphism of `A ⊗[R] V` attached to a point.
* `TauCeti.Comodule.endOfPoint_one_tmul_eq_iff`: a point fixes `1 ⊗ v` exactly when it sends the
  coefficients of `coact v` to those of `v ⊗ 1`.
* `TauCeti.Comodule.comp_endOfPoint_eq_smul_iff`: a linear form `ψ` satisfies `ψ ∘ g = c • ψ`
  exactly when this holds at the elements `1 ⊗ v`.
* `TauCeti.Comodule.mem_fixedSubcomodule_iff_endOfPoint_of_injective`: a point at which
  `V ⊗[R] H → V ⊗[R] A` is injective detects the fixed vectors.
* `TauCeti.Comodule.mem_fixedSubcomodule_iff_endOfPoint_algEquiv` and
  `TauCeti.Comodule.mem_fixedSubcomodule_iff_endOfPoint_id`: the universal point, and every point
  that is an isomorphism, detects the fixed vectors.
* `TauCeti.Comodule.mem_fixedSubcomodule_iff_forall_endOfPoint`: the fixed vectors are the
  vectors fixed by every point with values in every commutative algebra.
* `TauCeti.Comodule.endOfPoint_corestrict`: compatibility with corestriction in the coalgebra.
* `TauCeti.Comodule.baseChange_comp_endOfPoint_of_coact`: a linear map carrying one coaction to
  another pushed forward along an algebra map intertwines the corresponding point actions.
* `LinearMap.baseChange_comp_endOfPoint_comp_of_coact`: the same for two coactions that are
  both pushed forward along algebra maps.
* `TauCeti.Comodule.endOfPoint_tensor` and `TauCeti.Comodule.endOfPoint_tensor_eq_conj`: point
  actions preserve the diagonal tensor product, acting there as the conjugate of the tensor product
  of the actions on the factors.
* `TauCeti.Comodule.endOfPoint_tensor_eq_smul_id`: if a point acts by scalars on two comodules,
  then it acts on their tensor product by the product of the scalars.
* `TauCeti.Comodule.endOfPoint_groupLike`: on a group-like comodule a point acts by the scalar
  given by its value on the group-like element.
* `TauCeti.Comodule.endOfPoint_trivial`: every point acts identically on a trivial comodule.
* `TauCeti.Comodule.pointsRepresentation`: the action, as a `Representation` of the
  convolution monoid of points on the scalar extension.
* `TauCeti.Comodule.tensorPointsRepresentation`: the action of the points on `M ⊗[R] V` for an
  `A`-module `M`, with value `TauCeti.Comodule.tensorPointsRepresentation_tmul` on a pure tensor.
* `TauCeti.Comodule.rTensor_tensorPointsRepresentation`: this action is natural in the value algebra
  and in the module `M` together. It is functorial in `M`
  (`TauCeti.Comodule.rTensor_restrictScalars_tensorPointsRepresentation`) and in `V`
  (`TauCeti.Comodule.lTensor_tensorPointsRepresentation`).
* `TauCeti.Comodule.pointsMulDistribMulAction`: the action of the convolution monoid of points
  on the scalar extension written multiplicatively, with formula `WithConv.points_smul_def`.
* `TauCeti.Comodule.rTensor_comp_endOfPoint`: the action is natural in the value algebra;
  `TauCeti.Comodule.cancelBaseChange_baseChange_endOfPoint`: for a tower `R → A → A'`, the scalar
  extension to `A'` of the action of an `A`-valued point is the action of its image;
  `TauCeti.Comodule.mapValue_endOfPoint`: the same for the transport along `A → A'`.
* `TauCeti.Comodule.conj_cancelBaseChange_baseChange_endOfPoint_comp`: the scalar extension of the
  composite of the action of a point with a linear endomorphism `F` of the comodule.
* `TauCeti.Comodule.aeval_endOfPoint_comp_eq_zero_iff`: on a flat comodule, a polynomial over the
  base annihilates `g ∘ F` exactly when it does so after an injective change of coefficients.
* `TauCeti.Comodule.baseChange_comp_endOfPoint`: the action is functorial in the
  comodule.
* `TauCeti.Comodule.isNilpotent_endOfPoint_sub_one_of_injective`: nilpotence of `ρ(g) - 1` pulls
  back along a comodule morphism with injective scalar extension.
* `TauCeti.Comodule.Hom.tmul_apply_eq_tmul_apply`: a morphism between two comodules on which a
  point acts by scalars.
* `TauCeti.Comodule.Hom.map_endOfPoint_baseChange_eq_iff`: injective comodule morphisms
  preserve and reflect subspace stabilizers after flat scalar extension.
* `BialgHom.baseChange_comp_endOfPoint_regular`: bialgebra morphisms intertwine regular actions.
* `TauCeti.Comodule.baseChange_comp_endOfPoint_mul_inv_eq_iff`: two points agree after a linear
  map exactly when the quotient of the points fixes the linear map.
* `TauCeti.Comodule.surjective_liftBaseChange_coact`: for a surjective linear map `π`, the elements
  `∑ v₍₁₎ ⊗ π v₍₀₎` span the scalar extension to the Hopf algebra.
* `TauCeti.Comodule.map_endOfPoint_eq_of_mapsTo`: inverse points preserving a submodule
  carry it onto itself.
* `TauCeti.Comodule.map_endOfPoint_eq_iff_mapsTo`: a point carries a submodule onto itself
  exactly when it and its inverse preserve it.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.8 and I.2.10, for the fixed vectors
  of a comodule as the vectors fixed by all points.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §3.1–3.2.
* J. S. Milne, *Algebraic Groups* (2017), §§4.5 and 9.4, for the tensor and unit
  compatibility of point actions.
-/

public section

namespace TauCeti

namespace Comodule

open Coalgebra WithConv _root_.TensorProduct

section Cochain

variable {R H V A : Type*} [CommSemiring R]

variable [Semiring H] [Algebra R H] [AddCommMonoid V] [Module R V]
  [CommSemiring A] [Algebra R A]

variable (V) in
/-- The value at an `A`-point `g` of a regular one-cochain `b : V ⊗[R] H`: the `H`-factor of `b`
is pushed through `g`, and the result is read in the scalar extension `A ⊗[R] V`. This is
`TensorProduct.evalBaseChange` over the base ring `R`. -/
noncomputable def pointCochain (g : H →ₐ[R] A) : V ⊗[R] H →ₗ[R] A ⊗[R] V :=
  TensorProduct.evalBaseChange R V g.toLinearMap

variable (V) in
theorem pointCochain_apply (g : H →ₐ[R] A) (b : V ⊗[R] H) :
    pointCochain V g b = TensorProduct.comm R V A (LinearMap.lTensor V g.toLinearMap b) := by
  induction b using TensorProduct.inductionOn with
  | tmul v h => simp [pointCochain]
  | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (V) in
@[simp]
theorem pointCochain_tmul (g : H →ₐ[R] A) (v : V) (h : H) :
    pointCochain V g (v ⊗ₜ[R] h) = g h ⊗ₜ[R] v :=
  TensorProduct.evalBaseChange_tmul g.toLinearMap v h

variable (V) in
/-- Evaluating the cochain of `x : H ⊗[R] V` at a point `g` pushes the `H`-factor of `x` through
`g`. At the universal point `g = AlgHom.id R H` this recovers `x`. -/
@[simp]
theorem pointCochain_comm (g : H →ₐ[R] A) (x : H ⊗[R] V) :
    pointCochain V g (TensorProduct.comm R H V x) = LinearMap.rTensor V g.toLinearMap x := by
  induction x using TensorProduct.inductionOn with
  | tmul h v => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (V) in
/-- Evaluation of regular cochains is natural in the value algebra. -/
@[simp]
theorem rTensor_pointCochain {B : Type*} [CommSemiring B] [Algebra R B] (φ : A →ₐ[R] B)
    (g : H →ₐ[R] A) (b : V ⊗[R] H) :
    LinearMap.rTensor V φ.toLinearMap (pointCochain V g b) = pointCochain V (φ.comp g) b := by
  induction b using TensorProduct.inductionOn with
  | tmul v h => simp
  | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (V) in
/-- Evaluation of regular cochains is natural in the coefficient module. -/
@[simp]
theorem pointCochain_rTensor {W : Type*} [AddCommMonoid W] [Module R W] (u : V →ₗ[R] W)
    (g : H →ₐ[R] A) (b : V ⊗[R] H) :
    pointCochain W g (u.rTensor H b) = u.baseChange A (pointCochain V g b) := by
  rw [pointCochain, pointCochain, TensorProduct.baseChange_evalBaseChange,
    LinearMap.restrictScalars_self]

variable (V) in
/-- **Values at base-valued points.** The value of a regular cochain `b : V ⊗[R] H` at the image in
`A` of a point `s` with values in `R` is `1 ⊗ b(s)`, where `b(s)` is read in `R ⊗[R] V ≃ V`. -/
theorem pointCochain_ofId_comp (s : H →ₐ[R] R) (b : V ⊗[R] H) :
    pointCochain V ((Algebra.ofId R A).comp s) b =
      1 ⊗ₜ[R] TensorProduct.lid R V (pointCochain V s b) := by
  induction b using TensorProduct.inductionOn with
  | tmul v h => simp [Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  | add b₁ b₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]

variable (V) in
/-- **Values of a family of cochains at base-valued points.** Let `u : W → V ⊗[R] H` be a linear
family of regular cochains. Evaluation at the image in `A` of a point `s` with values in `R`,
extended to `A ⊗[R] W`, is the base change to `A` of the evaluation at `s`. -/
theorem liftBaseChange_pointCochain_ofId_comp {W : Type*} [AddCommMonoid W] [Module R W]
    (s : H →ₐ[R] R) (u : W →ₗ[R] V ⊗[R] H) :
    (pointCochain V ((Algebra.ofId R A).comp s) ∘ₗ u).liftBaseChange A =
      ((TensorProduct.lid R V).toLinearMap ∘ₗ pointCochain V s ∘ₗ u).baseChange A := by
  refine TensorProduct.AlgebraTensorModule.ext fun a w ↦ ?_
  simp [pointCochain_ofId_comp, TensorProduct.smul_tmul']

end Cochain

section LinearMapAction

variable {R H V A : Type*} [CommSemiring R] [AddCommMonoid H] [Module R H] [Coalgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [CommSemiring A] [Algebra R A]

/-- The `A`-linear operator `1 ⊗ v ↦ ∑ f(v₁) ⊗ v₀` of a linear map `f : H →ₗ[R] A` acts on the
value at a linear map `φ` of a tensor `b : V ⊗[R] K` by coacting on the `V`-factor of `b`: the
result is the value of `(ρ ⊗ id) b` at the linear map `x ⊗ y ↦ f x * φ y` on `H ⊗[R] K`. -/
theorem liftBaseChange_lTensor_coact_comm_lTensor {K : Type*} [AddCommMonoid K] [Module R K]
    (f : H →ₗ[R] A) (φ : K →ₗ[R] A) (b : V ⊗[R] K) :
    LinearMap.liftBaseChange A
        ((TensorProduct.comm R V A).toLinearMap ∘ₗ f.lTensor V ∘ₗ coact (R := R) (C := H))
        (TensorProduct.comm R V A (φ.lTensor V b)) =
      TensorProduct.comm R V A
        ((LinearMap.mul' R A ∘ₗ TensorProduct.map f φ).lTensor V
          (TensorProduct.assoc R V H K ((coact (R := R) (C := H) (M := V)).rTensor K b))) := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul v y =>
    rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.rTensor_tmul]
    induction coact (R := R) (C := H) (M := V) v using TensorProduct.inductionOn with
    | add c₁ c₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, smul_add, h₁, h₂]
    | tmul w z => simp [TensorProduct.smul_tmul', mul_comm]

/-- The `A`-linear operator `1 ⊗ v ↦ ∑ f(v₁) ⊗ v₀` of a linear map `f : H →ₗ[R] A` acts on the
coaction of a vector evaluated at a linear map `φ : H →ₗ[R] A` by convolving `φ` with `f`: this is
coassociativity of the coaction. -/
theorem liftBaseChange_lTensor_coact_comm_lTensor_coact (f φ : H →ₗ[R] A) (v : V) :
    LinearMap.liftBaseChange A
        ((TensorProduct.comm R V A).toLinearMap ∘ₗ f.lTensor V ∘ₗ coact (R := R) (C := H))
        (TensorProduct.comm R V A (φ.lTensor V (coact (R := R) (C := H) v))) =
      TensorProduct.comm R V A
        ((LinearMap.mul' R A ∘ₗ TensorProduct.map f φ ∘ₗ Coalgebra.comul).lTensor V
          (coact (R := R) (C := H) v)) := by
  rw [liftBaseChange_lTensor_coact_comm_lTensor, coassoc_apply, ← LinearMap.comp_apply,
    ← LinearMap.lTensor_comp, LinearMap.comp_assoc]

end LinearMapAction

section Coalgebra

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [CommSemiring A] [Algebra R A]

variable (V) in
/-- The endomorphism of the scalar extension `A ⊗[R] V` attached to an `A`-point:
push the coaction coefficients through the point. Only the coalgebra structure of `H`
enters; the bialgebra compatibility is needed for the action laws, not the map. -/
noncomputable def endOfPoint (g : H →ₐ[R] A) : A ⊗[R] V →ₗ[A] A ⊗[R] V :=
  LinearMap.liftBaseChange A
    ((TensorProduct.comm R V A).toLinearMap ∘ₗ
      LinearMap.lTensor V g.toLinearMap ∘ₗ coact (R := R) (C := H))

variable (V) in
@[simp]
lemma endOfPoint_tmul (g : H →ₐ[R] A) (a : A) (v : V) :
    endOfPoint V g (a ⊗ₜ[R] v) =
      a • TensorProduct.comm R V A (LinearMap.lTensor V g.toLinearMap (coact v)) := by
  simp [endOfPoint]

/-- Every algebra-valued point fixes the scalar extension of a rationally fixed vector. -/
lemma endOfPoint_tmul_of_coact_eq_tmul_one {v : V}
    (hv : coact (R := R) (C := H) v = v ⊗ₜ[R] (1 : H))
    (g : H →ₐ[R] A) (a : A) :
    endOfPoint V g (a ⊗ₜ[R] v) = a ⊗ₜ[R] v := by
  simp [endOfPoint_tmul, hv, TensorProduct.smul_tmul']

/-- A point `g` fixes the scalar extension `1 ⊗ v` of a vector exactly when pushing the
coefficients of `coact v` through `g` gives `v ⊗ 1`. -/
theorem endOfPoint_one_tmul_eq_iff (g : H →ₐ[R] A) (v : V) :
    endOfPoint V g (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v ↔
      g.toLinearMap.lTensor V (coact (R := R) (C := H) v) = v ⊗ₜ[R] (1 : A) := by
  rw [endOfPoint_tmul, one_smul, ← TensorProduct.comm_tmul R V A v 1,
    (TensorProduct.comm R V A).injective.eq_iff]

/-- A linear form `ψ` on `A ⊗ V` satisfies `ψ ∘ g = c • ψ` for a point `g` if and only if this holds
at the elements `1 ⊗ v`. The condition is stated in terms of the restriction `V → A` of `ψ`. -/
theorem comp_endOfPoint_eq_smul_iff {g : H →ₐ[R] A} {c : A} {ψ : Module.Dual A (A ⊗[R] V)} :
    ψ ∘ₗ endOfPoint V g = c • ψ ↔
      ∀ v : V, LinearMap.liftBaseChange A ((LinearMap.liftBaseChangeEquiv A).symm ψ)
        (endOfPoint V g (1 ⊗ₜ[R] v)) = c * (LinearMap.liftBaseChangeEquiv A).symm ψ v := by
  rw [LinearMap.liftBaseChange, LinearEquiv.apply_symm_apply]
  refine ⟨fun h v ↦ by simpa using LinearMap.congr_fun h (1 ⊗ₜ[R] v), fun h ↦ ?_⟩
  ext v
  simpa using h v

section BaseChange

variable {A' : Type*} [CommSemiring A'] [Algebra R A']

variable (V) in
/-- Base-change compatibility of the action: pushing a point forward along a morphism
of value algebras and acting agrees with acting first and then extending scalars.
Stated on the underlying `R`-linear maps, where both composites live. -/
lemma rTensor_comp_endOfPoint (φ : A →ₐ[R] A') (g : H →ₐ[R] A) :
    LinearMap.rTensor V φ.toLinearMap ∘ₗ (endOfPoint V g).restrictScalars R =
      (endOfPoint V (φ.comp g)).restrictScalars R ∘ₗ
        LinearMap.rTensor V φ.toLinearMap := by
  have hcol : LinearMap.rTensor V φ.toLinearMap ∘ₗ
      (TensorProduct.comm R V A).toLinearMap ∘ₗ LinearMap.lTensor V g.toLinearMap =
      (TensorProduct.comm R V A').toLinearMap ∘ₗ
        LinearMap.lTensor V (φ.comp g).toLinearMap := by
    refine TensorProduct.ext' fun w x => ?_
    simp
  refine TensorProduct.ext' fun a v => ?_
  have hc := DFunLike.congr_fun hcol (coact (R := R) (C := H) v)
  simp only [LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_toLinearMap] at hc
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.rTensor_tmul, endOfPoint_tmul, AlgHom.rTensor_toLinearMap_apply_smul, hc,
    AlgHom.toLinearMap_apply]

/-- Cancelling the base change `A' ⊗[A] (A ⊗[R] V) ≃ A' ⊗[R] V` carries the scalar extension of the
action of a point to the action of its image in the value algebra `A'`. -/
theorem cancelBaseChange_baseChange_endOfPoint [Algebra A A'] [IsScalarTower R A A']
    (g : H →ₐ[R] A) (x : A' ⊗[A] (A ⊗[R] V)) :
    AlgebraTensorModule.cancelBaseChange R A A' A' V ((endOfPoint V g).baseChange A' x) =
      endOfPoint V ((IsScalarTower.toAlgHom R A A').comp g)
        (AlgebraTensorModule.cancelBaseChange R A A' A' V x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    have h := LinearMap.congr_fun (rTensor_comp_endOfPoint V (IsScalarTower.toAlgHom R A A') g) y
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply] at h
    rw [LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor,
      AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor, map_smul, h]

/-- Transport along a homomorphism of value algebras takes the action of a point to the action of
its image. -/
@[simp]
theorem mapValue_endOfPoint (φ : A →ₐ[R] A') (g : H →ₐ[R] A) :
    LinearMap.mapValue φ (endOfPoint V g) = endOfPoint V (φ.comp g) :=
  (LinearMap.eq_mapValue φ _ _ (rTensor_comp_endOfPoint V φ g).symm).symm

/-- The scalar extension to `A'` of the composite `g ∘ F` of the action of a point with a linear
endomorphism `F` of `V` is the composite for the image of `g` in the value algebra `A'`. -/
theorem conj_cancelBaseChange_baseChange_endOfPoint_comp [Algebra A A'] [IsScalarTower R A A']
    (g : H →ₐ[R] A) (F : Module.End R V) :
    (AlgebraTensorModule.cancelBaseChange R A A' A' V).conj
        ((endOfPoint V g ∘ₗ F.baseChange A).baseChange A') =
      endOfPoint V ((IsScalarTower.toAlgHom R A A').comp g) ∘ₗ F.baseChange A' := by
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_baseChange]
  refine LinearMap.ext fun z ↦ ?_
  simp [LinearEquiv.conj_apply, cancelBaseChange_baseChange_endOfPoint]

section Aeval

open Polynomial

/-- A change of coefficients `f : A → A'` takes the value of a polynomial over `R` at `g ∘ F`, on
the scalar extension of `V` to `A`, to its value at `f(g) ∘ F` on the scalar extension to `A'`. -/
theorem _root_.Module.End.rTensor_aeval_endOfPoint_comp (F : Module.End R V) (g : H →ₐ[R] A)
    (f : A →ₐ[R] A') (m : R[X]) (x : A ⊗[R] V) :
    f.toLinearMap.rTensor V (aeval (endOfPoint V g ∘ₗ F.baseChange A) m x) =
      aeval (endOfPoint V (f.comp g) ∘ₗ F.baseChange A') m (f.toLinearMap.rTensor V x) := by
  rw [← LinearMap.mapValue_rTensor_apply, ← aeval_map_algebraMap A, Module.End.mapValue_aeval,
    LinearMap.mapValue_linearMap_comp, mapValue_endOfPoint, LinearMap.mapValue_baseChange,
    Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap, aeval_map_algebraMap]

/-- If a polynomial over `R` annihilates `g ∘ F` on the scalar extension of `V` to `A`, then it also
does so after a change of coefficients `A → A'`. -/
theorem aeval_endOfPoint_comp_eq_zero {F : Module.End R V} {g : H →ₐ[R] A} {m : R[X]}
    (h : aeval (endOfPoint V g ∘ₗ F.baseChange A) m = 0) (f : A →ₐ[R] A') :
    aeval (endOfPoint V (f.comp g) ∘ₗ F.baseChange A') m = 0 := by
  refine AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext fun v ↦ ?_))
  simpa [h] using (F.rTensor_aeval_endOfPoint_comp g f m (1 ⊗ₜ v)).symm

/-- If `V` is flat, then a polynomial over `R` annihilates `g ∘ F` exactly when it does so after an
injective change of coefficients. -/
theorem aeval_endOfPoint_comp_eq_zero_iff [Module.Flat R V] {F : Module.End R V} {g : H →ₐ[R] A}
    {m : R[X]} {f : A →ₐ[R] A'} (hf : Function.Injective f) :
    aeval (endOfPoint V (f.comp g) ∘ₗ F.baseChange A') m = 0 ↔
      aeval (endOfPoint V g ∘ₗ F.baseChange A) m = 0 := by
  refine ⟨fun h ↦ LinearMap.ext fun x ↦ ?_, fun h ↦ aeval_endOfPoint_comp_eq_zero h f⟩
  refine Module.Flat.rTensor_preserves_injective_linearMap f.toLinearMap hf ?_
  rw [Module.End.rTensor_aeval_endOfPoint_comp, h, LinearMap.zero_apply, LinearMap.zero_apply,
    map_zero]

end Aeval

/-- Acting with a point on the first factor of `(A ⊗[R] V) ⊗[R] B` is acting with its image in the
value algebra `A ⊗[R] B`. -/
theorem rightComm_rTensor_endOfPoint {B : Type*} [CommSemiring B] [Algebra R B] (g : H →ₐ[R] A)
    (t : (A ⊗[R] V) ⊗[R] B) :
    TensorProduct.rightComm R A V B (((endOfPoint V g).restrictScalars R).rTensor B t) =
      endOfPoint V ((Algebra.TensorProduct.includeLeft (S := R) (B := B)).comp g)
        (TensorProduct.rightComm R A V B t) := by
  induction t with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z b =>
    induction z with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, TensorProduct.rightComm_tmul, endOfPoint_tmul,
        LinearMap.restrictScalars_apply, endOfPoint_tmul]
      induction coact (R := R) (C := H) v with
      | add x y hx hy => simp only [map_add, smul_add, TensorProduct.add_tmul, hx, hy]
      | tmul v h => simp [TensorProduct.smul_tmul']

end BaseChange

section Functorial

variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R H W]

/-- Scalar extension of a comodule morphism intertwines the point actions: the action
is functorial in the comodule. -/
lemma baseChange_comp_endOfPoint (f : Hom R H V W) (g : H →ₐ[R] A) :
    f.toLinearMap.baseChange A ∘ₗ endOfPoint V g =
      endOfPoint W g ∘ₗ f.toLinearMap.baseChange A := by
  have hcol : (f.toLinearMap.baseChange A).restrictScalars R ∘ₗ
      (TensorProduct.comm R V A).toLinearMap ∘ₗ LinearMap.lTensor V g.toLinearMap =
      (TensorProduct.comm R W A).toLinearMap ∘ₗ LinearMap.lTensor W g.toLinearMap ∘ₗ
        TensorProduct.map f.toLinearMap LinearMap.id := by
    refine TensorProduct.ext' fun w x => ?_
    simp
  apply LinearMap.restrictScalars_injective R
  refine TensorProduct.ext' fun a v => ?_
  have hc := DFunLike.congr_fun hcol (coact (R := R) (C := H) v)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap] at hc
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    endOfPoint_tmul, map_smul, LinearMap.baseChange_tmul, hc, Hom.map_coact_apply,
    Hom.coe_toLinearMap]

/-- Nilpotence of a point action after subtracting the identity restricts along a comodule
morphism whose scalar extension to the value algebra is injective. -/
theorem isNilpotent_endOfPoint_sub_one_of_injective {B : Type*} [CommRing B] [Algebra R B]
    {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R H W] (f : Hom R H V W)
    (g : H →ₐ[R] B) (hf : Function.Injective (f.toLinearMap.baseChange B))
    (hg : IsNilpotent (endOfPoint W g - 1)) :
    IsNilpotent (endOfPoint V g - 1) := by
  obtain ⟨n, hn⟩ := hg
  have h : Function.Semiconj (f.toLinearMap.baseChange B) (endOfPoint V g) (endOfPoint W g) :=
    fun x ↦ LinearMap.congr_fun (baseChange_comp_endOfPoint f g) x
  refine ⟨n, LinearMap.ext fun z ↦ hf ?_⟩
  rw [Module.End.map_pow_sub_one_apply (f.toLinearMap.baseChange B) h n z,
    LinearMap.zero_apply, map_zero]
  exact LinearMap.congr_fun hn _

/-- Suppose that a point acts on `V` by the scalar `a` and on `W` by the scalar `b`. Then every
morphism of comodules `f : V → W` satisfies `a ⊗ f v = b ⊗ f v`. -/
theorem Hom.tmul_apply_eq_tmul_apply (f : Hom R H V W) {g : H →ₐ[R] A} {a b : A}
    (hV : endOfPoint V g = a • LinearMap.id) (hW : endOfPoint W g = b • LinearMap.id) (v : V) :
    a ⊗ₜ[R] f v = b ⊗ₜ[R] f v := by
  have h := LinearMap.congr_fun (baseChange_comp_endOfPoint f g) (1 ⊗ₜ[R] v)
  simpa [hV, hW, TensorProduct.smul_tmul'] using h

/-- An injective comodule morphism preserves and reflects the stabilizer of a subspace
after flat scalar extension. Thus a subspace has the same stabilizer in a subrepresentation
and in the ambient representation. -/
theorem Hom.map_endOfPoint_baseChange_eq_iff [Module.Flat R A]
    (f : Hom R H V W) (hf : Function.Injective f) (L : Submodule R V)
    (g : H →ₐ[R] A) :
    ((L.map f.toLinearMap).baseChange A).map (endOfPoint W g) =
        (L.map f.toLinearMap).baseChange A ↔
      (L.baseChange A).map (endOfPoint V g) = L.baseChange A := by
  have hinj : Function.Injective (f.toLinearMap.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf
  rw [Submodule.baseChange_map, ← Submodule.map_comp,
    ← baseChange_comp_endOfPoint, Submodule.map_comp]
  exact (Submodule.map_injective_of_injective hinj).eq_iff

end Functorial

section CochainAction

/-- A point `g` of `H` acts on the value at a linear map `φ` of a tensor `b : V ⊗[R] K` by
coacting on the `V`-factor of `b`: the result is the value of `(ρ ⊗ id) b` at the linear map
`x ⊗ y ↦ g x * φ y` on `H ⊗[R] K`. -/
theorem endOfPoint_comm_lTensor {K : Type*} [AddCommMonoid K] [Module R K] (g : H →ₐ[R] A)
    (φ : K →ₗ[R] A) (b : V ⊗[R] K) :
    endOfPoint V g (TensorProduct.comm R V A (φ.lTensor V b)) =
      TensorProduct.comm R V A
        ((LinearMap.mul' R A ∘ₗ TensorProduct.map g.toLinearMap φ).lTensor V
          (TensorProduct.assoc R V H K ((coact (R := R) (C := H) (M := V)).rTensor K b))) :=
  liftBaseChange_lTensor_coact_comm_lTensor g.toLinearMap φ b

/-- A point `g` acts on the coaction of a vector evaluated at a linear map `φ : H →ₗ[R] A` by
convolving `φ` with `g`: this is coassociativity of the coaction. -/
theorem endOfPoint_comm_lTensor_coact (g : H →ₐ[R] A) (φ : H →ₗ[R] A) (v : V) :
    endOfPoint V g (TensorProduct.comm R V A (φ.lTensor V (coact (R := R) (C := H) v))) =
      TensorProduct.comm R V A
        ((LinearMap.mul' R A ∘ₗ TensorProduct.map g.toLinearMap φ ∘ₗ Coalgebra.comul).lTensor V
          (coact (R := R) (C := H) v)) :=
  liftBaseChange_lTensor_coact_comm_lTensor_coact g.toLinearMap φ v

/-- Every vector of the orbit of `1 ⊗ v` under a point is the coaction of `v` evaluated at a
linear map: the `k`-th one is evaluated at the `k`-fold convolution power of the point, which is
a linear map but, without bialgebra compatibility on `H`, need not be an algebra map. -/
theorem exists_pow_endOfPoint_one_tmul_eq (g : H →ₐ[R] A) (v : V) (k : ℕ) :
    ∃ φ : H →ₗ[R] A, (endOfPoint V g ^ k) (1 ⊗ₜ[R] v) =
      TensorProduct.comm R V A (φ.lTensor V (coact (R := R) (C := H) v)) := by
  induction k with
  | zero =>
    refine ⟨Algebra.linearMap R A ∘ₗ Coalgebra.counit, ?_⟩
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, lTensor_counit_coact,
      LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one, TensorProduct.comm_tmul,
      pow_zero, one_apply_eq_self]
  | succ k ih =>
    obtain ⟨φ, hφ⟩ := ih
    exact ⟨_, by rw [pow_succ', mul_apply_eq_comp, hφ, endOfPoint_comm_lTensor_coact]⟩

variable {K : Type*} [Semiring K] [Algebra R K]

/-- The orbit map of a vector is the evaluation of its coaction: a point `g` sends `1 ⊗ v` to
the value at `g` of the cochain `coact v`. -/
theorem endOfPoint_one_tmul (g : H →ₐ[R] A) (v : V) :
    endOfPoint V g (1 ⊗ₜ[R] v) = pointCochain V g (coact (R := R) (C := H) v) := by
  rw [endOfPoint_tmul, one_smul, pointCochain_apply]

/-- A point `h` of `H` acts on the value at a point `g` of a cochain `b : V ⊗[R] K` with
coefficients in a second algebra `K` by coacting on the `V`-factor of `b`: the result is the
value of `(ρ ⊗ id) b` at the pair `(h, g)`, a point of `H ⊗[R] K`. -/
theorem endOfPoint_pointCochain (h : H →ₐ[R] A) (g : K →ₐ[R] A) (b : V ⊗[R] K) :
    endOfPoint V h (pointCochain V g b) =
      pointCochain V (Algebra.TensorProduct.lift h g fun _ _ ↦ .all _ _)
        (TensorProduct.assoc R V H K ((coact (R := R) (C := H) (M := V)).rTensor K b)) := by
  have hlift : (Algebra.TensorProduct.lift h g fun _ _ ↦ .all _ _).toLinearMap =
      LinearMap.mul' R A ∘ₗ TensorProduct.map h.toLinearMap g.toLinearMap :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [pointCochain_apply, endOfPoint_comm_lTensor, pointCochain_apply, hlift]

end CochainAction

end Coalgebra

section Fixed

universe u v w x y

variable {R : Type u} {H : Type v} {V : Type w}
variable [CommSemiring R] [AddCommMonoid V] [Module R V]

section Semiring

variable {A : Type x} [Semiring H] [Algebra R H] [Coalgebra R H] [Comodule R H V]
variable [CommSemiring A] [Algebra R A]

/-- A point `g : H →ₐ[R] A` for which `V ⊗[R] H → V ⊗[R] A` is injective detects the fixed
vectors of the comodule `V`: a vector is fixed by the coaction exactly when `g` fixes its scalar
extension.

The injectivity holds for the universal point, and for every injective `g` when `V` is flat. -/
theorem mem_fixedSubcomodule_iff_endOfPoint_of_injective (g : H →ₐ[R] A)
    (hg : Function.Injective (g.toLinearMap.lTensor V)) {v : V} :
    v ∈ fixedSubcomodule R H V ↔ endOfPoint V g (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v := by
  rw [endOfPoint_one_tmul_eq_iff, mem_fixedSubcomodule, ← hg.eq_iff]
  simp

/-- A point that is an isomorphism of algebras detects the fixed vectors of a comodule. Examples
are the universal point and its universe lifts. -/
theorem mem_fixedSubcomodule_iff_endOfPoint_algEquiv (e : H ≃ₐ[R] A) {v : V} :
    v ∈ fixedSubcomodule R H V ↔ endOfPoint V (e : H →ₐ[R] A) (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v :=
  mem_fixedSubcomodule_iff_endOfPoint_of_injective _ <| by
    rw [AlgEquiv.toAlgHom_toLinearMap, ← LinearEquiv.coe_lTensor, LinearEquiv.coe_toLinearMap]
    exact (e.toLinearEquiv.lTensor V).injective

end Semiring

section CommSemiring

variable [CommSemiring H] [Algebra R H] [Coalgebra R H] [Comodule R H V]

/-- The universal point of a commutative `H`, the identity of `H`, detects the fixed vectors of a
comodule: a vector is fixed by the coaction exactly when the universal point fixes its scalar
extension. -/
theorem mem_fixedSubcomodule_iff_endOfPoint_id {v : V} :
    v ∈ fixedSubcomodule R H V ↔
      endOfPoint V (AlgHom.id R H) (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v :=
  mem_fixedSubcomodule_iff_endOfPoint_of_injective _ <| by
    simpa using Function.injective_id

/-- The fixed vectors of a comodule are the vectors whose scalar extension is fixed by every
point with values in every commutative algebra: for an affine group, the invariants of the
comodule are the vectors fixed by the functor of points.

The value algebras range over a universe containing that of `H`, so that a universe lift of `H`,
with its universal point, is among them. -/
theorem mem_fixedSubcomodule_iff_forall_endOfPoint {v : V} :
    v ∈ fixedSubcomodule R H V ↔
      ∀ (A : Type max v y) [CommSemiring A] [Algebra R A] (g : H →ₐ[R] A),
        endOfPoint V g (1 ⊗ₜ[R] v) = 1 ⊗ₜ[R] v := by
  refine ⟨fun hv A _ _ g ↦ endOfPoint_tmul_of_coact_eq_tmul_one (mem_fixedSubcomodule.mp hv) g 1,
    fun h ↦ ?_⟩
  exact (mem_fixedSubcomodule_iff_endOfPoint_algEquiv
    (ULift.algEquiv (R := R) (A := H)).symm).mpr (h (ULift.{y} H) _)

end CommSemiring

end Fixed

section Universal

variable {R H V : Type*} [CommSemiring R]

/-! ### Cochains at the universal pair of points

For a commutative bialgebra `H`, the two tensor-factor inclusions `H → H ⊗[R] H` form the
universal pair of points, whose convolution product is the comultiplication
(`TauCeti.Bialgebra.comulPoint_eq_include_mul`). The values of a cochain at these points recover
the two tensors appearing in the regular cocycle identity. The left-point evaluation only
requires an algebra, and the coaction formula only requires a coalgebra over that algebra. -/

variable [CommSemiring H] [Algebra R H] [AddCommMonoid V] [Module R V]

variable (V) in
/-- The value of a cochain `b` at the left universal point is `b ⊗ 1`, read in
`(H ⊗[R] H) ⊗[R] V`. -/
theorem pointCochain_includeLeft (b : V ⊗[R] H) :
    pointCochain V (Algebra.TensorProduct.includeLeft (S := R)) b =
      TensorProduct.comm R V _ (TensorProduct.assoc R V H H (b ⊗ₜ[R] 1)) := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
  | tmul v y => simp

variable [Coalgebra R H] [Comodule R H V]

/-- The left universal point acts on the value of a cochain `b` at the right universal point by
the coaction on the `V`-factor of `b`. -/
theorem endOfPoint_includeLeft_pointCochain_includeRight (b : V ⊗[R] H) :
    endOfPoint V (Algebra.TensorProduct.includeLeft (S := R))
        (pointCochain V Algebra.TensorProduct.includeRight b) =
      TensorProduct.comm R V _ (TensorProduct.assoc R V H H
        ((coact (R := R) (C := H) (M := V)).rTensor H b)) := by
  rw [endOfPoint_pointCochain, Algebra.TensorProduct.lift_includeLeft_includeRight,
    pointCochain_apply, AlgHom.toLinearMap_id, LinearMap.lTensor_id, LinearMap.id_apply]

end Universal

section CochainConvolution

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [CommSemiring A] [Algebra R A]

variable (V) in
/-- The value of a cochain `b` at a convolution product `g * h` of points is the value of
`(id ⊗ Δ) b` at the pair `(g, h)`, a point of `H ⊗[R] H`. -/
theorem pointCochain_convMul (g h : WithConv (H →ₐ[R] A)) (b : V ⊗[R] H) :
    pointCochain V (g * h).ofConv b =
      pointCochain V (Algebra.TensorProduct.lift g.ofConv h.ofConv fun _ _ ↦ .all _ _)
        ((comul (R := R) (A := H)).lTensor V b) :=
  evalBaseChange_convMul g h b

end CochainConvolution

section CochainAntipode

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [CommSemiring A] [Algebra R A]

variable (V) in
/-- Applying the antipode to the `H`-factor of a cochain inverts the point at which it is
evaluated: the value of `(id ⊗ S) b` at a point `g` is the value of `b` at `g⁻¹`. -/
@[simp]
theorem pointCochain_lTensor_antipode (g : WithConv (H →ₐ[R] A)) (b : V ⊗[R] H) :
    pointCochain V g.ofConv ((HopfAlgebra.antipode R (A := H)).lTensor V b) =
      pointCochain V (g⁻¹).ofConv b := by
  induction b using TensorProduct.inductionOn with
  | add b₁ b₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul v x =>
    rw [LinearMap.lTensor_tmul, pointCochain_tmul, pointCochain_tmul, WithConv.algHom_inv_def,
      ofConv_toConv, AlgHom.antipodeComp_apply]

end CochainAntipode

section Corestrict

variable {R H₁ H₂ V A : Type*} [CommSemiring R]
variable [Semiring H₁] [Semiring H₂] [Bialgebra R H₁] [Bialgebra R H₂]
variable [AddCommMonoid V] [Module R V] [Comodule R H₁ V]
variable [CommSemiring A] [Algebra R A]

/-- Acting on a comodule corestricted along a bialgebra morphism agrees with acting by the
point precomposed with the underlying algebra morphism. -/
@[simp]
theorem endOfPoint_corestrict (φ : H₁ →ₐc[R] H₂) (g : H₂ →ₐ[R] A) :
    (letI : Comodule R H₂ V := Corestrict φ.toCoalgHom
     endOfPoint V g) = endOfPoint V (g.comp (φ : H₁ →ₐ[R] H₂)) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a v
  rw [endOfPoint_tmul, endOfPoint_tmul]
  simp only [corestrict_coact_apply, AlgHom.comp_toLinearMap]
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
  have hφ : φ.toCoalgHom.toLinearMap = (φ : H₁ →ₐ[R] H₂).toLinearMap :=
    (_root_.BialgHom.toAlgHom_toLinearMap φ).symm
  simp only [LinearMap.lTensor_def, hφ]

end Corestrict

section Pushforward

variable {R H₁ H₂ V W A : Type*} [CommSemiring R]
variable [Semiring H₁] [Algebra R H₁] [Coalgebra R H₁]
variable [Semiring H₂] [Algebra R H₂] [Coalgebra R H₂]
variable [AddCommMonoid V] [Module R V] [Comodule R H₂ V]
variable [AddCommMonoid W] [Module R W] [Comodule R H₁ W]
variable [CommSemiring A] [Algebra R A]

/-- Let the coactions of `V` and `W` be pushed forward along algebra maps `ψ₁ : H₂ → C` and
`ψ₂ : H₁ → C`. If a linear map `f : V → W` carries one to the other, then it intertwines the actions
of the points `g ∘ ψ₁` on `V` and `g ∘ ψ₂` on `W`, for each point `g` of `C`. For bialgebra maps the
hypothesis says that `f` is a map of `C`-comodules between the corestrictions of `V` and `W`. -/
theorem _root_.LinearMap.baseChange_comp_endOfPoint_comp_of_coact {C : Type*} [Semiring C]
    [Algebra R C] (f : V →ₗ[R] W) (ψ₁ : H₂ →ₐ[R] C) (ψ₂ : H₁ →ₐ[R] C)
    (hψ : ∀ x : V, TensorProduct.map f ψ₁.toLinearMap (coact (R := R) (C := H₂) x) =
      ψ₂.toLinearMap.lTensor W (coact (R := R) (C := H₁) (f x)))
    (g : C →ₐ[R] A) :
    f.baseChange A ∘ₗ endOfPoint V (g.comp ψ₁) =
      endOfPoint W (g.comp ψ₂) ∘ₗ f.baseChange A := by
  have hcol : (f.baseChange A).restrictScalars R ∘ₗ
      (TensorProduct.comm R V A).toLinearMap ∘ₗ LinearMap.lTensor V (g.comp ψ₁).toLinearMap =
      (TensorProduct.comm R W A).toLinearMap ∘ₗ LinearMap.lTensor W g.toLinearMap ∘ₗ
        TensorProduct.map f ψ₁.toLinearMap := by
    refine TensorProduct.ext' fun w x => ?_
    simp
  apply LinearMap.restrictScalars_injective R
  refine TensorProduct.ext' fun a v => ?_
  have hc := DFunLike.congr_fun hcol (coact (R := R) (C := H₂) v)
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    LinearEquiv.coe_toLinearMap] at hc
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.restrictScalars_apply,
    endOfPoint_tmul, map_smul, LinearMap.baseChange_tmul]
  rw [hc, hψ, AlgHom.comp_toLinearMap, LinearMap.lTensor_comp, LinearMap.comp_apply]

/-- If a linear map `f : V → W` carries the coaction of `V` to the coaction of `W` pushed forward
along an algebra map `ψ : H₁ → H₂`, then it intertwines the action of a point `g` on `V` with the
action of `g ∘ ψ` on `W`. For a bialgebra map `ψ` the hypothesis says that `f` is a comodule map
to the corestriction of `W` along `ψ`. -/
theorem baseChange_comp_endOfPoint_of_coact (f : V →ₗ[R] W) (ψ : H₁ →ₐ[R] H₂)
    (hψ : ∀ x : V, f.rTensor H₂ (coact (R := R) (C := H₂) x) =
      ψ.toLinearMap.lTensor W (coact (R := R) (C := H₁) (f x)))
    (g : H₂ →ₐ[R] A) :
    f.baseChange A ∘ₗ endOfPoint V g = endOfPoint W (g.comp ψ) ∘ₗ f.baseChange A := by
  simpa only [AlgHom.comp_id] using
    f.baseChange_comp_endOfPoint_comp_of_coact (AlgHom.id R H₂) ψ
      (fun x ↦ by rw [AlgHom.toLinearMap_id, ← LinearMap.rTensor_def, hψ]) g

end Pushforward

section GroupLike

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Algebra R H] [Coalgebra R H]
  [AddCommMonoid V] [Module R V] [CommSemiring A] [Algebra R A]

/-- On a group-like comodule, a point acts by scalar multiplication by its value on the
group-like element. -/
@[simp]
theorem endOfPoint_groupLike (x : GroupLike R H) (g : H →ₐ[R] A) :
    letI : Comodule R H V := groupLike (R := R) (C := H) (M := V) x
    endOfPoint V g = g x • LinearMap.id := by
  let _ : Comodule R H V := groupLike (R := R) (C := H) (M := V) x
  apply LinearMap.restrictScalars_injective R
  refine TensorProduct.ext' fun a v ↦ ?_
  simp only [LinearMap.restrictScalars_apply, endOfPoint_tmul, groupLike_coact_apply,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, TensorProduct.comm_tmul,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq, TensorProduct.smul_tmul', smul_eq_mul]
  rw [mul_comm]

end GroupLike

section Bialgebra

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [CommSemiring A] [Algebra R A]

section Tensor

variable {W : Type*} [AddCommMonoid W] [Module R W] [Comodule R H W]

/-- On pure tensors, acting separately on two comodules and applying the scalar-extension
tensor comparison agrees with acting on any tensor-product comodule whose coaction is the
diagonal one. -/
theorem endOfPoint_tensor_tmul_of_coact_eq [Comodule R H (V ⊗[R] W)]
    (hcoact : coact (R := R) (C := H) (M := V ⊗[R] W) =
      tensorCoact (R := R) (C := H) (M := V) (N := W))
    (g : H →ₐ[R] A) (a b : A) (v : V) (w : W) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm
        (endOfPoint V g (a ⊗ₜ[R] v) ⊗ₜ[A] endOfPoint W g (b ⊗ₜ[R] w)) =
      endOfPoint (V ⊗[R] W) g ((a * b) ⊗ₜ[R] (v ⊗ₜ[R] w)) := by
  have hid : TensorProduct.mapOfCompatibleSMul R R R V W = LinearMap.id :=
    TensorProduct.ext' fun _ _ ↦ by simp
  have h := g.distribBaseChange_evalBaseChange_tensorCombine (A := R)
    (coact (R := R) (C := H) v) (coact (R := R) (C := H) w)
  rw [hid, LinearMap.rTensor_id, LinearMap.id_apply] at h
  rw [LinearEquiv.symm_apply_eq]
  simp only [endOfPoint_tmul, hcoact, tensorCoact_tmul, map_smul, ← pointCochain_apply,
    pointCochain, h, TensorProduct.smul_tmul_smul]

/-- A point action preserves tensor products. Under the canonical comparison
`(A ⊗ M) ⊗[A] (A ⊗ N) ≃ A ⊗ (M ⊗ N)`, acting on the two factors separately
equals acting on any tensor-product comodule whose coaction is the diagonal one. -/
theorem endOfPoint_tensor_of_coact_eq [Comodule R H (V ⊗[R] W)]
    (hcoact : coact (R := R) (C := H) (M := V ⊗[R] W) =
      tensorCoact (R := R) (C := H) (M := V) (N := W)) (g : H →ₐ[R] A) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm.toLinearMap ∘ₗ
        TensorProduct.map (endOfPoint V g) (endOfPoint W g) =
      endOfPoint (V ⊗[R] W) g ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm.toLinearMap := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact congrArg₂ (fun a b ↦ a + b) hx₁ hx₂
  | tmul a v =>
      induction y using TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add]
          exact congrArg₂ (fun p q ↦ p + q) hy₁ hy₂
      | tmul b w =>
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap]
          rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
          exact endOfPoint_tensor_tmul_of_coact_eq hcoact g a b v w

attribute [local instance] tensor

/-- On pure tensors, acting separately on two comodules and applying the scalar-extension
tensor comparison agrees with acting on their diagonal tensor-product comodule. -/
theorem endOfPoint_tensor_tmul (g : H →ₐ[R] A) (a b : A) (v : V) (w : W) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm
        (endOfPoint V g (a ⊗ₜ[R] v) ⊗ₜ[A] endOfPoint W g (b ⊗ₜ[R] w)) =
      endOfPoint (V ⊗[R] W) g ((a * b) ⊗ₜ[R] (v ⊗ₜ[R] w)) :=
  endOfPoint_tensor_tmul_of_coact_eq tensor_coact g a b v w

/-- A point action preserves the diagonal tensor product of two comodules. -/
theorem endOfPoint_tensor (g : H →ₐ[R] A) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm.toLinearMap ∘ₗ
        TensorProduct.map (endOfPoint V g) (endOfPoint W g) =
      endOfPoint (V ⊗[R] W) g ∘ₗ
        (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm.toLinearMap :=
  endOfPoint_tensor_of_coact_eq tensor_coact g

/-- A point acts on the diagonal tensor product of two comodules as the conjugate, by the
scalar-extension tensor comparison, of the tensor product of its actions on the factors. -/
theorem endOfPoint_tensor_eq_conj (g : H →ₐ[R] A) :
    endOfPoint (V ⊗[R] W) g =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm.conj
        (TensorProduct.map (endOfPoint V g) (endOfPoint W g)) := by
  rw [LinearEquiv.conj_apply, LinearEquiv.eq_comp_toLinearMap_symm]
  exact (endOfPoint_tensor g).symm

/-- If a point acts on `V` by the scalar `a` and on `W` by the scalar `b`, then it acts on `V ⊗ W`
by the scalar `a * b`. -/
theorem endOfPoint_tensor_eq_smul_id {g : H →ₐ[R] A} {a b : A}
    (hV : endOfPoint V g = a • LinearMap.id) (hW : endOfPoint W g = b • LinearMap.id) :
    endOfPoint (V ⊗[R] W) g = (a * b) • LinearMap.id := by
  have h := endOfPoint_tensor (V := V) (W := W) g
  rw [hV, hW] at h
  refine (LinearMap.cancel_right (LinearEquiv.surjective
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A V W).symm)).mp ?_
  simpa only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, TensorProduct.map_id,
    smul_smul, mul_comm b a, LinearMap.comp_smul, LinearMap.comp_id, LinearMap.smul_comp,
    LinearMap.id_comp]
    using h.symm

end Tensor

variable (V) in
/-- The convolution unit acts as the identity: the counit law of the comodule. -/
@[simp]
lemma endOfPoint_convOne :
    endOfPoint V ((1 : WithConv (H →ₐ[R] A)).ofConv) = LinearMap.id := by
  ext v
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply, LinearMap.id_apply]
  rw [endOfPoint_one_tmul, pointCochain, evalBaseChange_one_coact]

variable (V) in
/-- Convolution products act as composites: the coassociativity law of the comodule. -/
@[simp]
lemma endOfPoint_convMul (g h : WithConv (H →ₐ[R] A)) :
    endOfPoint V ((g * h).ofConv) = endOfPoint V g.ofConv ∘ₗ endOfPoint V h.ofConv := by
  ext v
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.restrictScalars_apply, LinearMap.comp_apply]
  rw [endOfPoint_one_tmul, endOfPoint_one_tmul, endOfPoint_pointCochain, coassoc_apply,
    pointCochain_convMul]

variable (V) in
/-- If two points whose convolution product is one both preserve a submodule, the first
point carries that submodule onto itself. -/
theorem map_endOfPoint_eq_of_mapsTo (g h : WithConv (H →ₐ[R] A)) (hgh : g * h = 1)
    (p : Submodule A (A ⊗[R] V))
    (hg : Set.MapsTo (endOfPoint V g.ofConv) p p)
    (hh : Set.MapsTo (endOfPoint V h.ofConv) p p) :
    p.map (endOfPoint V g.ofConv) = p := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hg hx
  · intro x hx
    refine ⟨endOfPoint V h.ofConv x, hh hx, ?_⟩
    have heq := LinearMap.congr_fun (endOfPoint_convMul V g h) x
    simpa only [hgh, endOfPoint_convOne, LinearMap.id_apply, LinearMap.comp_apply] using heq.symm

variable (V) in
/-- The points action of a comodule, as a representation of the convolution monoid of
points on the scalar extension. -/
noncomputable def pointsRepresentation :
    Representation A (WithConv (H →ₐ[R] A)) (A ⊗[R] V) where
  toFun g := endOfPoint V g.ofConv
  map_one' := endOfPoint_convOne V
  map_mul' g h := endOfPoint_convMul V g h

variable (V) in
@[simp]
lemma pointsRepresentation_apply (g : WithConv (H →ₐ[R] A)) :
    pointsRepresentation V g = endOfPoint V g.ofConv := by
  -- `pointsRepresentation` has no equation lemma to rewrite with; `change` spells out
  -- its definitional unfolding once, explicitly.
  change endOfPoint V g.ofConv = _
  rfl

variable (V) in
/-- Powers of a point act as powers of its action. -/
@[simp]
lemma endOfPoint_pow (g : WithConv (H →ₐ[R] A)) (n : ℕ) :
    endOfPoint V (g ^ n).ofConv = endOfPoint V g.ofConv ^ n := by
  rw [← pointsRepresentation_apply, map_pow, pointsRepresentation_apply]

variable (V) in
/-- The points of an affine monoid act on the points of the vector group of a comodule `V`,
written multiplicatively: a point `g` sends `x` in `A ⊗[R] V` to `g • x`
(`TauCeti.Comodule.endOfPoint`). The action is by endomorphisms of the vector group, through
`TauCeti.Comodule.pointsRepresentation`. -/
noncomputable scoped instance pointsMulDistribMulAction :
    MulDistribMulAction (WithConv (H →ₐ[R] A)) (Multiplicative (A ⊗[R] V)) where
  smul g x := .ofAdd (pointsRepresentation V g x.toAdd)
  one_smul x := by
    -- `change` spells out the scalar action just defined.
    change Multiplicative.ofAdd (pointsRepresentation V 1 x.toAdd) = x
    rw [map_one, one_apply_eq_self, ofAdd_toAdd]
  mul_smul g h x := by
    -- As above, `change` spells out the scalar action on both sides.
    change Multiplicative.ofAdd (pointsRepresentation V (g * h) x.toAdd) =
      Multiplicative.ofAdd (pointsRepresentation V g (pointsRepresentation V h x.toAdd))
    rw [map_mul, mul_apply_eq_comp]
  smul_mul g x y :=
    congrArg Multiplicative.ofAdd (map_add (pointsRepresentation V g) x.toAdd y.toAdd)
  smul_one g := congrArg Multiplicative.ofAdd (map_zero (pointsRepresentation V g))

/-- The action of a point on the vector group is the points action of the comodule. -/
theorem _root_.WithConv.points_smul_def (g : WithConv (H →ₐ[R] A))
    (x : Multiplicative (A ⊗[R] V)) :
    g • x = Multiplicative.ofAdd (endOfPoint V g.ofConv x.toAdd) :=
  congrArg (fun f ↦ Multiplicative.ofAdd (f x.toAdd)) (pointsRepresentation_apply V g)

end Bialgebra

section Coefficients

open TensorProduct.AlgebraTensorModule (cancelBaseChange)

variable {R H A M V : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid V] [Module R V] [Comodule R H V]

variable (M V) in
/-- The action of the `A`-points `g` of `Spec H` on `M ⊗[R] V`, for an `A`-module `M` and a
comodule `V` over `H`: it sends `m ⊗ v` to `∑ g (v₁) • m ⊗ v₀`. It is the action
`TauCeti.Comodule.pointsRepresentation` on the free module `A ⊗[R] V`, tensored with `M`. -/
noncomputable def tensorPointsRepresentation :
    Representation A (WithConv (H →ₐ[R] A)) (M ⊗[R] V) :=
  ((cancelBaseChange R A A M V).conjRingEquiv.toMonoidHom.comp
    (Module.End.lTensorAlgHom A (A ⊗[R] V) M).toMonoidHom).comp (pointsRepresentation V)

/-- The action on `M ⊗[R] V` is the action on `A ⊗[R] V`, tensored with `M`. -/
theorem tensorPointsRepresentation_cancelBaseChange (g : WithConv (H →ₐ[R] A))
    (z : M ⊗[A] (A ⊗[R] V)) :
    tensorPointsRepresentation M V g (cancelBaseChange R A A M V z) =
      cancelBaseChange R A A M V ((endOfPoint V g.ofConv).lTensor M z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m y => simp [tensorPointsRepresentation, TensorProduct.liftAux_tmul]

/-- The action on a pure tensor. -/
@[simp]
theorem tensorPointsRepresentation_tmul (g : WithConv (H →ₐ[R] A)) (m : M) (v : V) :
    tensorPointsRepresentation M V g (m ⊗ₜ v) =
      cancelBaseChange R A A M V (m ⊗ₜ[A] endOfPoint V g.ofConv (1 ⊗ₜ v)) := by
  simpa using tensorPointsRepresentation_cancelBaseChange g (m ⊗ₜ[A] ((1 : A) ⊗ₜ[R] v))

/-- On the free module `A ⊗[R] V`, the action is `TauCeti.Comodule.endOfPoint`. -/
theorem tensorPointsRepresentation_self (g : WithConv (H →ₐ[R] A)) :
    tensorPointsRepresentation A V g = endOfPoint V g.ofConv := by
  ext v
  simp [TensorProduct.AlgebraTensorModule.cancelBaseChange_self_eq_lid]

/-- **The action is natural in the value algebra and in the module.** Let `φ : A → A'` be a map of
value algebras, and let `π : M → M'` be a map from an `A`-module to an `A'`-module that is
semilinear along `φ`. Then `π ⊗ V` takes the action of a point `g` to that of its image `φ ∘ g`. -/
theorem rTensor_tensorPointsRepresentation {A' M' : Type*} [CommSemiring A'] [Algebra R A']
    [AddCommMonoid M'] [Module R M'] [Module A' M'] [IsScalarTower R A' M'] {φ : A →ₐ[R] A'}
    {π : M →ₗ[R] M'} (hπ : ∀ (a : A) (m : M), π (a • m) = φ a • π m)
    (g : WithConv (H →ₐ[R] A)) (z : M ⊗[R] V) :
    π.rTensor V (tensorPointsRepresentation M V g z) =
      tensorPointsRepresentation M' V (AlgHom.mapValue φ g) (π.rTensor V z) := by
  have h (m : M) (y : A ⊗[R] V) : π.rTensor V (cancelBaseChange R A A M V (m ⊗ₜ[A] y)) =
      cancelBaseChange R A' A' M' V (π m ⊗ₜ[A'] φ.toLinearMap.rTensor V y) := by
    induction y with
    | add y y' hy hy' => simp only [TensorProduct.tmul_add, map_add, hy, hy']
    | tmul a v => simp [hπ]
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m v =>
    have hφ := LinearMap.congr_fun (rTensor_comp_endOfPoint V φ g.ofConv) (1 ⊗ₜ[R] v)
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at hφ
    rw [tensorPointsRepresentation_tmul, h, hφ]
    simp

/-- The action is functorial in the `A`-module `M`: it commutes with the `A`-linear maps. -/
theorem rTensor_restrictScalars_tensorPointsRepresentation {M' : Type*} [AddCommMonoid M']
    [Module R M'] [Module A M'] [IsScalarTower R A M'] (f : M →ₗ[A] M')
    (g : WithConv (H →ₐ[R] A)) (z : M ⊗[R] V) :
    (f.restrictScalars R).rTensor V (tensorPointsRepresentation M V g z) =
      tensorPointsRepresentation M' V g ((f.restrictScalars R).rTensor V z) := by
  simpa using rTensor_tensorPointsRepresentation (φ := .id R A) (π := f.restrictScalars R)
    (fun a m ↦ f.map_smul a m) g z

/-- The action is functorial in the comodule `V`. -/
theorem lTensor_tensorPointsRepresentation {W : Type*} [AddCommMonoid W] [Module R W]
    [Comodule R H W] (f : Hom R H V W) (g : WithConv (H →ₐ[R] A)) (z : M ⊗[R] V) :
    f.toLinearMap.lTensor M (tensorPointsRepresentation M V g z) =
      tensorPointsRepresentation M W g (f.toLinearMap.lTensor M z) := by
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m v =>
    have h := LinearMap.congr_fun (TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange
      R A A (M := M) f.toLinearMap) (m ⊗ₜ[A] endOfPoint V g.ofConv (1 ⊗ₜ[R] v))
    have hf : f.toLinearMap.lTensor A (endOfPoint V g.ofConv (1 ⊗ₜ[R] v)) =
        endOfPoint W g.ofConv (1 ⊗ₜ[R] f v) := by
      simpa [LinearMap.baseChange_eq_lTensor] using
        LinearMap.congr_fun (baseChange_comp_endOfPoint f g.ofConv) (1 ⊗ₜ[R] v)
    rw [tensorPointsRepresentation_tmul, LinearMap.lTensor_tmul, tensorPointsRepresentation_tmul,
      Hom.coe_toLinearMap, ← hf]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.AlgebraTensorModule.coe_lTensor, LinearMap.lTensor_tmul] using h

end Coefficients

section DiagonalCoaction

variable {R H V A : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [CommSemiring A] [Algebra R A] [Comodule R H A]

/-- The diagonal coaction on `A ⊗[R] V`, read in `(A ⊗[R] H) ⊗[R] V`: apply the coaction of `A`,
then act with the universal point of `Spec H`. -/
theorem rightComm_tensorCoact (z : A ⊗[R] V) :
    TensorProduct.rightComm R A V H (tensorCoact (R := R) (C := H) z) =
      endOfPoint V (Algebra.TensorProduct.includeRight : H →ₐ[R] A ⊗[R] H)
        ((coact (R := R) (C := H) (M := A)).rTensor V z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [LinearMap.rTensor_tmul, endOfPoint_tmul, tensorCoact_tmul]
    induction coact (R := R) (C := H) a with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, add_smul, hx, hy]
    | tmul a h =>
      induction coact (R := R) (C := H) v with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, smul_add, hx, hy]
      | tmul v h' => simp [TensorProduct.smul_tmul']

end DiagonalCoaction

section HopfAlgebra

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V]
  [CommSemiring A] [Algebra R A]

variable (V) in
/-- The inverse point action cancels the point action on the left. -/
lemma endOfPoint_inv_comp (g : WithConv (H →ₐ[R] A)) :
    endOfPoint V (g⁻¹).ofConv ∘ₗ endOfPoint V g.ofConv = LinearMap.id := by
  simpa only [inv_mul_cancel, endOfPoint_convOne] using (endOfPoint_convMul V g⁻¹ g).symm

variable (V) in
/-- The inverse point action cancels the point action on the right. -/
lemma endOfPoint_comp_inv (g : WithConv (H →ₐ[R] A)) :
    endOfPoint V g.ofConv ∘ₗ endOfPoint V (g⁻¹).ofConv = LinearMap.id := by
  simpa only [inv_inv] using endOfPoint_inv_comp V g⁻¹

/-- The points `g` and `g'` have the same effect after a linear map `ℓ` on a comodule if and only if
`ℓ` is fixed by `g g'⁻¹`. -/
theorem baseChange_comp_endOfPoint_mul_inv_eq_iff {W : Type*} [AddCommMonoid W] [Module R W]
    (ℓ : V →ₗ[R] W) (g g' : WithConv (H →ₐ[R] A)) :
    ℓ.baseChange A ∘ₗ endOfPoint V (g * g'⁻¹).ofConv = ℓ.baseChange A ↔
      ℓ.baseChange A ∘ₗ endOfPoint V g.ofConv = ℓ.baseChange A ∘ₗ endOfPoint V g'.ofConv := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · conv_rhs => rw [← h]
    rw [LinearMap.comp_assoc, ← endOfPoint_convMul, inv_mul_cancel_right]
  · rw [endOfPoint_convMul, ← LinearMap.comp_assoc, h, LinearMap.comp_assoc, endOfPoint_comp_inv,
      LinearMap.comp_id]

variable (V) in
/-- A point carries a submodule onto itself exactly when both the point and its inverse
preserve the submodule. -/
theorem map_endOfPoint_eq_iff_mapsTo (g : WithConv (H →ₐ[R] A))
    (p : Submodule A (A ⊗[R] V)) :
    p.map (endOfPoint V g.ofConv) = p ↔
      Set.MapsTo (endOfPoint V g.ofConv) p p ∧ Set.MapsTo (endOfPoint V (g⁻¹).ofConv) p p := by
  refine ⟨fun h ↦ ⟨fun z hz ↦ h ▸ Submodule.mem_map_of_mem hz, fun z hz ↦ ?_⟩,
    fun ⟨hg, hginv⟩ ↦ map_endOfPoint_eq_of_mapsTo V g g⁻¹ (mul_inv_cancel g) p hg hginv⟩
  rw [SetLike.mem_coe, ← h] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  have hinv := LinearMap.congr_fun (endOfPoint_inv_comp V g) z'
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
  rwa [SetLike.mem_coe, hinv]

end HopfAlgebra

section CommHopfAlgebra

variable {R H V W : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [AddCommMonoid W] [Module R W]

/-- For a surjective linear map `π : V → W` on a comodule over a Hopf algebra, the elements
`∑ v₍₁₎ ⊗ π v₍₀₎` span `H ⊗ W` over `H`. -/
theorem surjective_liftBaseChange_coact {π : V →ₗ[R] W} (hπ : Function.Surjective π) :
    Function.Surjective (LinearMap.liftBaseChange H ((TensorProduct.comm R W H).toLinearMap ∘ₗ
      π.rTensor H ∘ₗ coact (R := R) (C := H))) := by
  have h : LinearMap.liftBaseChange H ((TensorProduct.comm R W H).toLinearMap ∘ₗ
      π.rTensor H ∘ₗ coact (R := R) (C := H)) = π.baseChange H ∘ₗ endOfPoint V (.id R H) := by
    refine LinearMap.ext_one_tmul fun v ↦ ?_
    simp [endOfPoint_tmul, LinearMap.baseChange_eq_lTensor, LinearMap.lTensor_comm]
  rw [h, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
  exact (LinearMap.lTensor_surjective H hπ).comp fun y ↦
    ⟨_, LinearMap.congr_fun (endOfPoint_comp_inv V (toConv (.id R H))) y⟩

end CommHopfAlgebra

section Regular

variable {R H K A : Type*} [CommSemiring R] [Semiring H] [Semiring K]
  [Bialgebra R H] [Bialgebra R K] [CommSemiring A] [Algebra R A]

/-- A bialgebra morphism intertwines the regular point actions, with the point pulled back
along the morphism on the source. -/
theorem _root_.BialgHom.baseChange_comp_endOfPoint_regular (f : H →ₐc[R] K) (g : K →ₐ[R] A) :
    f.toLinearMap.baseChange A ∘ₗ endOfPoint H (g.comp f.toAlgHom) =
      endOfPoint K g ∘ₗ f.toLinearMap.baseChange A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a h
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, endOfPoint_tmul,
    map_smul, instSelf_coact]
  congr 1
  have ht (t : H ⊗[R] H) :
      f.toLinearMap.baseChange A
          (TensorProduct.comm R H A
            (LinearMap.lTensor H (g.comp f.toAlgHom).toLinearMap t)) =
        TensorProduct.comm R K A
          (LinearMap.lTensor K g.toLinearMap
            (TensorProduct.map f.toLinearMap f.toLinearMap t)) := by
    have hf : f.toLinearMap = f.toAlgHom.toLinearMap :=
      (_root_.BialgHom.toAlgHom_toLinearMap f).symm
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
          TensorProduct.comm_tmul, LinearMap.baseChange_tmul, TensorProduct.map_tmul, hf]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [ht]
  exact congrArg (fun t ↦ TensorProduct.comm R K A (LinearMap.lTensor K g.toLinearMap t))
    (CoalgHomClass.map_comp_comul_apply f.toCoalgHom h)

end Regular

section Trivial

variable {R H V A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  [AddCommMonoid V] [Module R V] [CommSemiring A] [Algebra R A]

attribute [local instance] trivial

/-- Every point acts as the identity on a trivial comodule. -/
theorem endOfPoint_trivial (g : H →ₐ[R] A) : endOfPoint V g = LinearMap.id := by
  simp only [endOfPoint_groupLike, GroupLike.val_one, map_one, one_smul]

end Trivial

end Comodule

end TauCeti
