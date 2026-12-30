/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.TwistedCentralizer
public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Semilinear.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Equivalence

/-!
# Twisted centralizers as tensor automorphisms commuting with a Frobenius

Let `H` be a bialgebra over `R`, let `σ` be an endomorphism of a commutative `R`-algebra `A`, and
let `θ` be a tensor automorphism of scalar extension `M ↦ A ⊗[R] M` on the finite `H`-comodules.
Every `A ⊗[R] M` then has the `σ`-semilinear operator `θ_M ∘ (σ ⊗ id)`, here
`TauCeti.Tannaka.twistedFrobenius σ θ M`. These operators are natural in `M` and compatible with
tensor products and the unit. When `θ` is the action of a point `b` of an affine group `G`, the
operator is `b σ`, that is, `TauCeti.Comodule.semilinearEndOfPoint M σ b`; for `A` the completed
maximal unramified extension of a local field and `σ` its Frobenius, these are the operators of the
`G`-isocrystal defined by `b`. This file works with the family of operators: it does not construct a
tensor functor to modules with a semilinear operator or to isocrystals.

The tensor automorphisms `η` of scalar extension that commute with all the operators form the
subgroup `TauCeti.Tannaka.frobeniusTensorAut σ θ`. For `H` a flat Hopf algebra over a noetherian
ring and `θ` the action of `b`, the main result identifies this group with the twisted centralizer
`{g | g * b = b * σ(g)}` of `b` in the group of points.

## Main definitions

* `TauCeti.Tannaka.twistedFrobenius σ θ M`: the operator `θ_M ∘ (σ ⊗ id)` on `A ⊗[R] M`.
* `TauCeti.Tannaka.frobeniusTensorAut σ θ`: the group of the tensor automorphisms that commute with
  the operators.
* `TauCeti.Tannaka.twistedCentralizerEquivFrobeniusTensorAut σ b`: the isomorphism from the twisted
  centralizer of `b` to the tensor automorphisms that commute with `b σ`, for `H` a flat Hopf
  algebra over a noetherian ring.

## Main results

* `TauCeti.Tannaka.twistedFrobenius_natural`, `TauCeti.Tannaka.twistedFrobenius_tensor` and
  `TauCeti.Tannaka.twistedFrobenius_tensorUnit`: the operators are natural and compatible with
  tensor products and the unit.
* `TauCeti.Tannaka.mem_frobeniusTensorAut_iff_mul_eq`: `η` commutes with the operators exactly when
  `η * θ = θ * σ(η)` for the base change `σ(η)` of `η` along `σ`.

## References

* R. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §3.
* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §III.4.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u v

section Frobenius

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [Bialgebra R H]
  {A : Type u} [CommSemiring A] [Algebra R A] (σ : A →ₐ[R] A)
  (θ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A))

/-- The `σ`-semilinear operator `θ_M ∘ (σ ⊗ id)` on the scalar extension `A ⊗[R] M` of a finite
comodule, for a tensor automorphism `θ` of scalar extension. When `θ` is the action of a point `b`,
it is `TauCeti.Comodule.semilinearEndOfPoint M σ b`
(`TauCeti.Tannaka.twistedFrobenius_fgPointTensorIso`). -/
noncomputable def twistedFrobenius (M : FGComoduleCat.{u, v, u} R H) :
    A ⊗[R] M →ₛₗ[(σ : A →+* A)] A ⊗[R] M :=
  (scalarExtensionComponent R H A θ M).comp
    ((LinearMap.id : M →ₗ[R] M).baseChangeₛₗ (τ := (σ : A →+* A)) fun r ↦ σ.commutes r)

/-- The operator applies `σ` to the coefficients and then the component of `θ`. -/
theorem twistedFrobenius_apply (M : FGComoduleCat.{u, v, u} R H) (x : A ⊗[R] M) :
    twistedFrobenius σ θ M x =
      scalarExtensionComponent R H A θ M (LinearMap.rTensor M σ.toLinearMap x) := by
  exact congrArg (scalarExtensionComponent R H A θ M)
    (congrFun (LinearMap.coe_baseChangeₛₗ_id σ) x)

/-- On a pure tensor, the operator is `a ⊗ m ↦ σ(a) • θ_M (1 ⊗ m)`. -/
@[simp]
theorem twistedFrobenius_tmul (M : FGComoduleCat.{u, v, u} R H) (a : A) (m : M) :
    twistedFrobenius σ θ M (a ⊗ₜ m) = σ a • scalarExtensionComponent R H A θ M (1 ⊗ₜ m) := by
  rw [twistedFrobenius_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, ← map_smul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The operators are natural in the comodule. -/
theorem twistedFrobenius_natural {M N : FGComoduleCat.{u, v, u} R H} (f : M ⟶ N)
    (x : A ⊗[R] M) :
    f.hom.toLinearMap.baseChange A (twistedFrobenius σ θ M x) =
      twistedFrobenius σ θ N (f.hom.toLinearMap.baseChange A x) := by
  rw [twistedFrobenius_apply, twistedFrobenius_apply, LinearMap.rTensor_baseChange]
  exact LinearMap.congr_fun (scalarExtensionComponent_natural R H A θ f) _

/-- The operator of a tensor product is the tensor product of the operators. -/
@[simp]
theorem twistedFrobenius_tensor (M N : FGComoduleCat.{u, v, u} R H) (x : A ⊗[R] M)
    (y : A ⊗[R] N) :
    twistedFrobenius σ θ (M ⊗ N : FGComoduleCat R H)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm (x ⊗ₜ[A] y)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm
        (twistedFrobenius σ θ M x ⊗ₜ[A] twistedFrobenius σ θ N y) := by
  rw [twistedFrobenius_apply, twistedFrobenius_apply, twistedFrobenius_apply,
    ← scalarExtensionComponent_tensor, AlgHom.distribBaseChange_symm_rTensor_tmul]
  -- The two sides differ only in the spelling of the module under `M ⊗ N`.
  rfl

/-- On the unit comodule the operator is `σ` on the coefficients. -/
@[simp]
theorem twistedFrobenius_tensorUnit (x : A ⊗[R] (𝟙_ (FGComoduleCat.{u, v, u} R H))) :
    twistedFrobenius σ θ (𝟙_ (FGComoduleCat R H)) x =
      LinearMap.rTensor (𝟙_ (FGComoduleCat.{u, v, u} R H)) σ.toLinearMap x := by
  rw [twistedFrobenius_apply, scalarExtensionComponent_tensorUnit, LinearMap.id_apply]

/-- A tensor automorphism `η` commutes with the operators `θ_M ∘ (σ ⊗ id)` on all finite comodules
exactly when `η * θ = θ * σ(η)`, where `σ(η)` is the base change of `η` along `σ`. -/
theorem forall_scalarExtensionComponent_twistedFrobenius_iff
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    (∀ (M : FGComoduleCat.{u, v, u} R H) (x : A ⊗[R] M),
        scalarExtensionComponent R H A η M (twistedFrobenius σ θ M x) =
          twistedFrobenius σ θ M (scalarExtensionComponent R H A η M x)) ↔
      η * θ = θ * tensorAutMapValue R H A A σ η := by
  -- The base change `σ(η)` satisfies `σ(η)_M ∘ (σ ⊗ id) = (σ ⊗ id) ∘ η_M`.
  have hσ (M : FGComoduleCat.{u, v, u} R H) (x : A ⊗[R] M) :
      scalarExtensionComponent R H A (tensorAutMapValue R H A A σ η) M
          (LinearMap.rTensor M σ.toLinearMap x) =
        LinearMap.rTensor M σ.toLinearMap (scalarExtensionComponent R H A η M x) :=
    LinearMap.congr_fun (scalarExtensionComponent_tensorAutMapValue_comp_rTensor R H A A σ η M) x
  refine ⟨fun h ↦ scalarExtensionComponent_ext R H A _ _ fun M ↦
    LinearMap.ext_of_comp_rTensor σ fun x ↦ ?_, fun h M x ↦ ?_⟩
  · rw [scalarExtensionComponent_mul, scalarExtensionComponent_mul, LinearMap.comp_apply,
      LinearMap.comp_apply, hσ, ← twistedFrobenius_apply, ← twistedFrobenius_apply, h]
  · rw [twistedFrobenius_apply, twistedFrobenius_apply, ← hσ, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← scalarExtensionComponent_mul, ← scalarExtensionComponent_mul, h]

/-- The group of the tensor automorphisms `η` of scalar extension whose components commute with the
semilinear operators `θ_M ∘ (σ ⊗ id)` on all finite comodules. By
`TauCeti.Tannaka.frobeniusTensorAut_eq_fixedSubgroup` and
`MonoidHom.twistedCentralizer_const_eq_fixedSubgroup` it is the group `TauCeti.twistedCentralizer`
for the base change of tensor automorphisms along `σ` and the element `θ`. -/
noncomputable def frobeniusTensorAut :
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) :=
  fixedSubgroup
    ((MulAut.conj θ : _ →* Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)).comp
      (tensorAutMapValueHom R H A A σ))

/-- The group `TauCeti.Tannaka.frobeniusTensorAut σ θ` is the fixed subgroup of the inner twist by
`θ` of the base change of tensor automorphisms along `σ`. -/
theorem frobeniusTensorAut_eq_fixedSubgroup :
    frobeniusTensorAut σ θ =
      fixedSubgroup
        ((MulAut.conj θ : _ →* Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)).comp
          (tensorAutMapValueHom R H A A σ)) :=
  (rfl)

/-- A tensor automorphism `η` commutes with the operators exactly when `η * θ = θ * σ(η)`. -/
@[simp]
theorem mem_frobeniusTensorAut_iff_mul_eq
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    η ∈ frobeniusTensorAut σ θ ↔ η * θ = θ * tensorAutMapValue R H A A σ η :=
  (MonoidHom.mem_fixedSubgroup_conj_comp_iff_mul_eq_mul _ θ η).trans
    (by rw [eq_comm, tensorAutMapValueHom_apply])

/-- The elements of `TauCeti.Tannaka.frobeniusTensorAut` are the tensor automorphisms whose
components commute with the semilinear operators. -/
theorem mem_frobeniusTensorAut_iff
    {η : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)} :
    η ∈ frobeniusTensorAut σ θ ↔
      ∀ (M : FGComoduleCat.{u, v, u} R H) (x : A ⊗[R] M),
        scalarExtensionComponent R H A η M (twistedFrobenius σ θ M x) =
          twistedFrobenius σ θ M (scalarExtensionComponent R H A η M x) :=
  (mem_frobeniusTensorAut_iff_mul_eq σ θ).trans
    (forall_scalarExtensionComponent_twistedFrobenius_iff σ θ).symm

/-- For `θ = 1`, the group consists of the tensor automorphisms fixed by the base change along
`σ`. -/
theorem frobeniusTensorAut_one :
    frobeniusTensorAut σ (1 : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) =
      fixedSubgroup (tensorAutMapValueHom R H A A σ) :=
  MonoidHom.fixedSubgroup_conj_one_comp _

/-- For the identity endomorphism, the group is the centralizer of `θ`. -/
theorem frobeniusTensorAut_id :
    frobeniusTensorAut (AlgHom.id R A) θ = Subgroup.centralizer {θ} := by
  rw [← MonoidHom.fixedSubgroup_conj_comp_id θ, frobeniusTensorAut,
    show tensorAutMapValueHom R H A A (AlgHom.id R A) = MonoidHom.id _ from
      MonoidHom.ext fun η ↦ by
        rw [tensorAutMapValueHom_apply, tensorAutMapValue_id, MonoidHom.id_apply]]

/-- For the identity endomorphism and `θ = 1`, every tensor automorphism commutes with the
operators. -/
theorem frobeniusTensorAut_id_one :
    frobeniusTensorAut (AlgHom.id R A)
      (1 : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)) = ⊤ := by
  rw [frobeniusTensorAut_one, fixedSubgroup_eq_top_iff]
  exact MonoidHom.ext fun η ↦ by
    rw [tensorAutMapValueHom_apply, tensorAutMapValue_id, MonoidHom.id_apply]

end Frobenius

section Points

variable {R : Type u} [CommSemiring R] {H : Type v} [Semiring H] [HopfAlgebra R H]
  {A : Type u} [CommSemiring A] [Algebra R A]

/-- For the action of a point `b`, the operator is `b σ`, the semilinear endomorphism
`TauCeti.Comodule.semilinearEndOfPoint` of the point `b`. -/
@[simp]
theorem twistedFrobenius_fgPointTensorIso (σ : A →ₐ[R] A) (b : WithConv (H →ₐ[R] A))
    (M : FGComoduleCat.{u, v, u} R H) :
    twistedFrobenius σ (fgPointTensorIso R H A b) M = Comodule.semilinearEndOfPoint M σ b := by
  refine LinearMap.ext fun x ↦ ?_
  rw [twistedFrobenius_apply, scalarExtensionComponent_fgPointTensorIso,
    Comodule.pointsAction_toLinearMap, Comodule.semilinearEndOfPoint_apply]

end Points

section Reconstruction

variable {k H A : Type u} [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H] [CommSemiring A] [Algebra k A] (σ : A →ₐ[k] A) (b : WithConv (H →ₐ[k] A))

/-- **The twisted centralizer is a group of tensor automorphisms.** For a flat Hopf algebra `H`
over a noetherian ring `k`, the twisted centralizer of `b`, that is, the group of the `A`-valued
points `g` with `g * b = b * σ(g)`, is isomorphic to the group of the tensor automorphisms of scalar
extension to `A` that commute with the operators `b σ` on all finite comodules. These operators are
the maps `TauCeti.Comodule.semilinearEndOfPoint M σ b`, by
`TauCeti.Tannaka.twistedFrobenius_fgPointTensorIso`.

The source is a subgroup of the `A`-valued points. The value of the functor
`AlgHom.twistedCentralizerFunctor σ b` at `k` is a subgroup of the points with values in `k ⊗[k] A`;
composition with `AlgHom.twistedCentralizerBaseChangeSelfEquiv` identifies this value with the same
tensor automorphisms. The target is the automorphism group of the family of operators `b σ`. For the
Frobenius `σ` of the completed maximal unramified extension of a local field, this family is the
data of the `G`-isocrystal defined by `b`; no isocrystal is constructed here. -/
noncomputable def twistedCentralizerEquivFrobeniusTensorAut :
    AlgHom.twistedCentralizer σ b ≃* frobeniusTensorAut σ (fgPointTensorIso k H A b) :=
  Subgroup.congrOfMapEq (fgPointTensorIsoEquiv k H A)
    (Subgroup.map_equiv_eq_of_forall_mem_iff _ fun g ↦ by
      rw [mem_frobeniusTensorAut_iff_mul_eq, AlgHom.mem_twistedCentralizer_iff,
        ← (fgPointTensorIsoEquiv k H A).injective.eq_iff, map_mul, map_mul]
      simp only [fgPointTensorIsoEquiv_apply, tensorAutMapValue_fgPointTensorIso])

/-- The isomorphism sends a point to its action on scalar extensions. -/
@[simp]
theorem coe_twistedCentralizerEquivFrobeniusTensorAut_apply (g : AlgHom.twistedCentralizer σ b) :
    (twistedCentralizerEquivFrobeniusTensorAut σ b g :
        Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A)) =
      fgPointTensorIso k H A g := by
  rw [twistedCentralizerEquivFrobeniusTensorAut, Subgroup.coe_congrOfMapEq_apply,
    fgPointTensorIsoEquiv_apply]

/-- The inverse isomorphism reconstructs the point of a tensor automorphism. In particular, the
reconstructed point `g` satisfies `g * b = b * σ(g)`. -/
@[simp]
theorem coe_twistedCentralizerEquivFrobeniusTensorAut_symm_apply
    (η : frobeniusTensorAut σ (fgPointTensorIso k H A b)) :
    ((twistedCentralizerEquivFrobeniusTensorAut σ b).symm η : WithConv (H →ₐ[k] A)) =
      reconstructedPoint k H A η := by
  rw [twistedCentralizerEquivFrobeniusTensorAut, Subgroup.coe_congrOfMapEq_symm_apply,
    fgPointTensorIsoEquiv_symm_apply]

end Reconstruction

end TauCeti.Tannaka
