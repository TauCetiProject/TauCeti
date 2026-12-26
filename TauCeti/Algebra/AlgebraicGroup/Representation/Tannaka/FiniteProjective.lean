/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Subcomodule.ResolutionProperty

import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.Unit
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Morphism
import TauCeti.Algebra.Coalgebra.Comodule.PointSeparation
import TauCeti.Algebra.Coalgebra.Subcomodule.Induced

/-!
# Tannakian reconstruction from finite projective comodules

Let `H` be a Hopf algebra over a commutative ring `R` with the resolution property: `H` is the
directed union of its subcomodules whose underlying modules are finitely generated and projective.
For every commutative `R`-algebra `A`, this file identifies the group of `A`-valued points of `H`
with the group of tensor automorphisms of scalar extension to `A` on the finite projective
`H`-comodules, naturally in `A`. So the representations of an affine group scheme on finite
projective modules determine its points.

`TauCeti.Tannaka.fgPointTensorIsoEquiv` is the corresponding result for all finitely generated
comodules of a flat Hopf algebra over a noetherian ring. Over a field the two source categories
agree. In general there are fewer finite projective comodules, so a tensor automorphism has fewer
components here, and `R` need not be noetherian.

To recover a point from a tensor automorphism, evaluate its component on a finite projective
subcomodule `N` of `H` at `1 ⊗ n`, and apply the counit. By naturality these functionals agree on
overlaps, and tensor compatibility makes them multiplicative. The coefficients of a functional `φ`
on a finite projective comodule `M` lie in one such `N`, so naturality along `M → N` computes the
value of `φ` on the component on `M`. These functionals separate the elements of `A ⊗ M`, because
`M` is projective.

For example, let `H = R[t, t⁻¹]` be the coordinate ring of the multiplicative group. A tensor
automorphism acts on the comodule `R` of weight `n` by a unit `aₙ` of `A`, and the tensor
compatibility gives `aₙ = a₁ⁿ`. So the group is `Aˣ`, which is the group of points.

## Main definitions

* `TauCeti.Tannaka.projectiveComponent`: the components of a tensor automorphism, as
  endomorphisms of `A ⊗[R] M`.
* `TauCeti.Tannaka.projectivePointTensorIsoHom`: the action of the points by tensor automorphisms.
* `TauCeti.Tannaka.projectivePointTensorIsoEquiv`: the isomorphism of groups for one `A`.
* `TauCeti.Tannaka.pointsFunctorIsoProjectiveTensorAutFunctor`: the isomorphism of group functors.

## Main results

* `TauCeti.Tannaka.existsUnique_algHom_projectiveComponent_eq_endOfPoint`: over a bialgebra, each
  tensor automorphism is the action of exactly one algebra homomorphism.
* `TauCeti.Tannaka.projectivePointTensorIsoHom_bijective`: the action of the points is bijective
  onto the tensor automorphisms.
* `TauCeti.Tannaka.tensorAutMapValue_projectivePointTensorIsoHom`: it is natural in the value
  algebra.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open CategoryTheory MonoidalCategory WithConv
open scoped TensorProduct

universe u v

namespace TauCeti

namespace Tannaka

section Points

open FGComoduleCat

-- The finite comodules form a monoidal category only in the universe of `R`, and the scalar
-- extension of a functor to `ModuleCat R` needs `A` in the same universe.
variable {R : Type u} {H : Type v} {A : Type u} [CommRing R] [Semiring H] [CommRing A]
  [Algebra R A]

section Bialgebra

variable [Bialgebra R H]

/-- The component of a tensor automorphism at a finite projective comodule `M`, as an endomorphism
of `A ⊗[R] M`. -/
noncomputable def projectiveComponent
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) :
    Module.End A (A ⊗[R] M.obj) :=
  (scalarExtensionForgetEquiv R H A M.obj).conj (θ.asIso.hom.hom.app M).hom

/-- `projectiveComponent` is the component of the natural transformation, read through the
identification of the scalar extension with `A ⊗[R] M`. -/
-- Not `simp`: `Functor.comp_obj` rewrites the carrier in the type of the left-hand side.
theorem projectiveComponent_scalarExtensionForgetEquiv
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory)
    (x : ((moduleFiberFunctor R H).scalarExtension A).obj M.obj) :
    projectiveComponent θ M (scalarExtensionForgetEquiv R H A M.obj x) =
      scalarExtensionForgetEquiv R H A M.obj ((θ.asIso.hom.hom.app M).hom x) :=
  -- The terms agree with the goal only by unfolding `projectiveComponent` and the full subcategory
  -- inclusion, through which `projectiveFiberFunctor` is `moduleFiberFunctor` at `M.obj`.
  (LinearEquiv.conj_apply_apply _ _ _).trans
    (congrArg (fun y ↦ scalarExtensionForgetEquiv R H A M.obj ((θ.asIso.hom.hom.app M).hom y))
      ((scalarExtensionForgetEquiv R H A M.obj).symm_apply_apply x))

variable (R H A) in
/-- A tensor automorphism is determined by its components. -/
theorem projectiveComponent_injective :
    Function.Injective (projectiveComponent (R := R) (H := H) (A := A)) := by
  intro θ θ' h
  ext M : 5
  -- `congrFun h M` is an equality of `projectiveComponent`s, which are by definition the
  -- conjugates of the two components.
  exact ModuleCat.hom_ext ((scalarExtensionForgetEquiv R H A M.obj).conj.injective (congrFun h M))

/-- The component of the identity tensor automorphism is the identity. -/
@[simp]
theorem projectiveComponent_one (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) :
    projectiveComponent
      (1 : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A))) M =
        LinearMap.id :=
  -- Definitionally, the component of the unit of `Aut` at `M` is the identity of `ModuleCat`,
  -- and `projectiveComponent` is its conjugate.
  LinearEquiv.conj_id (scalarExtensionForgetEquiv R H A M.obj)

/-- The component of a product of tensor automorphisms is the composition of the components. -/
@[simp]
theorem projectiveComponent_mul
    (θ θ' : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) :
    projectiveComponent (θ * θ') M = projectiveComponent θ M ∘ₗ projectiveComponent θ' M :=
  -- Definitionally, the component of a product in `Aut` is the composite in `ModuleCat` of the
  -- components, in reversed order, through the composition of monoidal natural transformations.
  LinearEquiv.conj_comp (scalarExtensionForgetEquiv R H A M.obj) _ _

/-- The components of a base-changed tensor automorphism are the base changes of the
components. -/
@[simp]
theorem projectiveComponent_tensorAutMapValue {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B)
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) :
    projectiveComponent ((projectiveFiberFunctor R H).tensorAutMapValue f θ) M =
      Module.End.mapValue f (projectiveComponent θ M) := by
  refine Module.End.eq_mapValue f _ _ (LinearMap.ext fun t ↦ ?_)
  rw [projectiveComponent, projectiveComponent,
    Functor.tensorAutMapValue_apply_asIso_hom_hom_app]
  -- `exact`, not `rw`: the lemma speaks of `moduleFiberFunctor` at `M.obj`, the goal of
  -- `projectiveFiberFunctor` at `M`. The two agree only by unfolding the inclusion
  -- `(isProjective R H).ι`, and `LinearEquiv.conj` is unfolded to its application.
  exact FGComoduleCat.scalarExtensionForgetEquiv_conj_rTensor R H A f M.obj
    (θ.asIso.hom.hom.app M) t

/-- The components of a tensor automorphism commute with the scalar extensions of comodule
morphisms. -/
theorem projectiveComponent_natural
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    {M N : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory}
    (q : Comodule.Hom R H M.obj N.obj) (x : A ⊗[R] M.obj) :
    q.toLinearMap.baseChange A (projectiveComponent θ M x) =
      projectiveComponent θ N (q.toLinearMap.baseChange A x) := by
  let f : M ⟶ N := ObjectProperty.homMk ⟨ComoduleCat.ofHom (R := R) (C := H) q⟩
  obtain ⟨x, rfl⟩ := (scalarExtensionForgetEquiv R H A M.obj).surjective x
  have h (y) : scalarExtensionForgetEquiv R H A N.obj
      ((((moduleFiberFunctor R H).scalarExtension A).map f.hom).hom y) =
        q.toLinearMap.baseChange A (scalarExtensionForgetEquiv R H A M.obj y) :=
    LinearMap.congr_fun (scalarExtensionForgetEquiv_naturality R H A f.hom) y
  have hθ := ConcreteCategory.congr_hom (θ.asIso.hom.hom.naturality f) x
  rw [← h]
  -- `exact`, not `rw`: `h` and `hθ` speak of the functor on all finite comodules at `f.hom`, the
  -- goal of the functor on finite projective comodules at `f`. The two agree only by unfolding
  -- the full subcategory inclusion, so `rw` does not find the terms.
  exact (congrArg _ (projectiveComponent_scalarExtensionForgetEquiv θ M x)).trans ((h _).symm.trans
    ((congrArg _ hθ.symm).trans (projectiveComponent_scalarExtensionForgetEquiv θ N _).symm))

/-- The component at a tensor product is the tensor product of the components. -/
theorem projectiveComponent_tensor
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M N : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) (x : A ⊗[R] M.obj)
    (y : A ⊗[R] N.obj) :
    projectiveComponent θ (M ⊗ N)
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A M.obj N.obj).symm (x ⊗ₜ y)) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M.obj N.obj).symm
        (projectiveComponent θ M x ⊗ₜ projectiveComponent θ N y) := by
  obtain ⟨x, rfl⟩ := (scalarExtensionForgetEquiv R H A M.obj).surjective x
  obtain ⟨y, rfl⟩ := (scalarExtensionForgetEquiv R H A N.obj).surjective y
  have hμ : Functor.LaxMonoidal.μ ((projectiveFiberFunctor R H).scalarExtension A) M N =
      Functor.LaxMonoidal.μ ((moduleFiberFunctor R H).scalarExtension A) M.obj N.obj := by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ]
    simp
  have hθ := ConcreteCategory.congr_hom
    (NatTrans.IsMonoidal.tensor (τ := θ.asIso.hom.hom) M N) (x ⊗ₜ y)
  have hr := scalarExtensionForgetEquiv_μ R H A M.obj N.obj ((θ.asIso.hom.hom.app M).hom x)
    ((θ.asIso.hom.hom.app N).hom y)
  rw [← hμ] at hr
  rw [projectiveComponent_scalarExtensionForgetEquiv,
    projectiveComponent_scalarExtensionForgetEquiv,
    ← scalarExtensionForgetEquiv_μ, ← hμ]
  -- `exact`, not `rw`: the tensor product of the full subcategory and that of the underlying
  -- comodules agree only by unfolding.
  exact (projectiveComponent_scalarExtensionForgetEquiv θ (M ⊗ N) _).trans
    ((congrArg _ hθ).trans hr)

/-- The component at the tensor unit is the identity. -/
@[simp]
theorem projectiveComponent_tensorUnit
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A))) :
    projectiveComponent θ (𝟙_ _) = LinearMap.id := by
  have hθ : θ.asIso.hom.hom.app (𝟙_ _) = 𝟙 _ :=
    (cancel_epi (Functor.LaxMonoidal.ε ((projectiveFiberFunctor R H).scalarExtension A))).mp
      ((NatTrans.IsMonoidal.unit (τ := θ.asIso.hom.hom)).trans (Category.comp_id _).symm)
  -- Definitionally, `projectiveComponent θ (𝟙_ _)` is the conjugate of this component, and the
  -- identity of the tensor unit is the identity of its underlying `ModuleCat` object.
  exact (congrArg (fun f ↦ (scalarExtensionForgetEquiv R H A (𝟙_ _)).conj f.hom) hθ).trans
    (LinearEquiv.conj_id _)

section Functional

-- The finite subcomodules of `H` are objects of the monoidal category of finite comodules, which
-- lies in the universe of `R`. So `H` lies in this universe too.
variable {H : Type u} [Semiring H] [Bialgebra R H] [Module.Flat R H]

/-- A finite projective subcomodule of the regular comodule, as an object of the category of finite
projective comodules. -/
-- Reducible, so that instance search in this file finds the module and comodule structures of `N`.
private noncomputable abbrev projectiveRegularObject (N : Subcomodule R H H)
    [Module.Finite R N.toSubmodule] [hN : Module.Projective R N.toSubmodule] :
    (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory :=
  ⟨finiteRegularObject R H ⟨N, Subcomodule.mem_finiteSubcomodules.mpr ‹_›⟩,
    (FGComoduleCat.isProjective_iff _).mpr hN⟩

variable (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))

/-- The functional `N → A` of the component of `θ` on a finite projective subcomodule `N` of the
regular comodule: apply the component to `1 ⊗ n`, then the counit. -/
private noncomputable def componentFunctional (N : Subcomodule R H H)
    [Module.Finite R N.toSubmodule] [Module.Projective R N.toSubmodule] : N →ₗ[R] A :=
  (counitEvaluation R H A N ∘ₗ
    projectiveComponent θ (projectiveRegularObject N)).restrictScalars R ∘ₗ TensorProduct.mk R A N 1

/-- The value of `componentFunctional`. -/
private theorem componentFunctional_apply (N : Subcomodule R H H)
    [Module.Finite R N.toSubmodule] [Module.Projective R N.toSubmodule] (n : N) :
    componentFunctional θ N n =
      counitEvaluation R H A N (projectiveComponent θ (projectiveRegularObject N) (1 ⊗ₜ n)) := (rfl)

/-- Along a comodule morphism `q : M → N`, the functional on `N` is `ε ∘ q` applied to the
component of `θ` on `M`. -/
private theorem componentFunctional_hom
    {M : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory}
    (N : Subcomodule R H H) [Module.Finite R N.toSubmodule] [Module.Projective R N.toSubmodule]
    (q : Comodule.Hom R H M.obj N) (m : M.obj) :
    componentFunctional θ N (q m) = Module.Dual.baseChange A
      (Coalgebra.counit ∘ₗ SMulMemClass.subtype N ∘ₗ q.toLinearMap)
        (projectiveComponent θ M (1 ⊗ₜ m)) := by
  have h := projectiveComponent_natural θ (N := projectiveRegularObject N) q (1 ⊗ₜ m)
  rw [LinearMap.baseChange_tmul] at h
  rw [← counitEvaluation_baseChange, h, componentFunctional_apply, Comodule.Hom.coe_toLinearMap]

/-- The functionals agree along inclusions. -/
private theorem componentFunctional_eq_of_le {N Q : Subcomodule R H H}
    [Module.Finite R N.toSubmodule] [Module.Projective R N.toSubmodule]
    [Module.Finite R Q.toSubmodule] [Module.Projective R Q.toSubmodule] (h : N ≤ Q) {x : H}
    (hx : x ∈ N) : componentFunctional θ Q ⟨x, h hx⟩ = componentFunctional θ N ⟨x, hx⟩ := by
  have hc : (Coalgebra.counit ∘ₗ SMulMemClass.subtype Q ∘ₗ
      (Subcomodule.inclusion h).toLinearMap : N →ₗ[R] R) =
        Coalgebra.counit ∘ₗ SMulMemClass.subtype N ∘ₗ (Comodule.Hom.id R H N).toLinearMap := by
    rw [Subcomodule.subtype_comp_inclusion_toLinearMap, Comodule.Hom.id_toLinearMap,
      LinearMap.comp_id]
  have hQ := componentFunctional_hom θ (M := projectiveRegularObject N) Q
    (Subcomodule.inclusion h) ⟨x, hx⟩
  have hN := componentFunctional_hom θ (M := projectiveRegularObject N) N
    (Comodule.Hom.id R H N) ⟨x, hx⟩
  rw [hc, ← hN] at hQ
  exact (congrArg _ (Subtype.ext (Subcomodule.coe_inclusion h ⟨x, hx⟩).symm)).trans hQ

/-- The functionals send `1` to `1`. -/
private theorem componentFunctional_one (N : Subcomodule R H H) [Module.Finite R N.toSubmodule]
    [Module.Projective R N.toSubmodule] (h1 : (1 : H) ∈ N) :
    componentFunctional θ N ⟨1, h1⟩ = 1 := by
  let N' : Subcomodule.finiteSubcomodules (R := R) (C := H) (M := H) :=
    ⟨N, Subcomodule.mem_finiteSubcomodules.mpr ‹_›⟩
  let _ : Comodule R H R := Comodule.trivial (R := R) (C := H) (M := R)
  let q : Comodule.Hom R H R N := (regularUnitHom R H N' h1).hom
  have hq : q (1 : R) = ⟨1, h1⟩ :=
    (regularUnitHom_apply R H N' h1 1).trans (Subtype.ext (one_smul R (1 : H)))
  have h := componentFunctional_hom θ (M := 𝟙_ _) N q (1 : R)
  rw [hq] at h
  rw [h, projectiveComponent_tensorUnit, LinearMap.id_apply]
  have h2 : (Coalgebra.counit ∘ₗ SMulMemClass.subtype N ∘ₗ q.toLinearMap) (1 : R) = (1 : R) := by
    simp only [LinearMap.comp_apply, Comodule.Hom.coe_toLinearMap, hq]
    simp
  -- The underlying module of the tensor unit is `R` by definition, so `1 ⊗ₜ 1` is a pure tensor.
  exact (Module.Dual.baseChange_apply_tmul A _ _ _).trans (by rw [h2, one_smul])

/-- The functionals are multiplicative. -/
private theorem componentFunctional_mul (N P Q : Subcomodule R H H)
    [Module.Finite R N.toSubmodule] [Module.Projective R N.toSubmodule]
    [Module.Finite R P.toSubmodule] [Module.Projective R P.toSubmodule]
    [Module.Finite R Q.toSubmodule] [Module.Projective R Q.toSubmodule]
    (h : ∀ (n : N) (p : P), (n : H) * (p : H) ∈ Q) (n : N) (p : P) :
    componentFunctional θ Q ⟨n * p, h n p⟩ =
      componentFunctional θ N n * componentFunctional θ P p := by
  let _ := Comodule.tensor (R := R) (C := H) (M := N) (N := P)
  have hq : Subcomodule.mulHom N P Q h (n ⊗ₜ p) = ⟨n * p, h n p⟩ :=
    Subtype.ext (Subcomodule.mulHom_tmul N P Q h n p)
  have h1 := projectiveComponent_natural θ
    (M := projectiveRegularObject N ⊗ projectiveRegularObject P) (N := projectiveRegularObject Q)
    (Subcomodule.mulHom N P Q h) (1 ⊗ₜ[R] (n ⊗ₜ[R] p))
  have h2 := projectiveComponent_tensor θ (projectiveRegularObject N) (projectiveRegularObject P)
    (1 ⊗ₜ[R] n) (1 ⊗ₜ[R] p)
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul, one_mul] at h2
  rw [LinearMap.baseChange_tmul, Comodule.Hom.coe_toLinearMap, hq, h2] at h1
  rw [componentFunctional_apply, componentFunctional_apply, componentFunctional_apply, ← h1]
  exact counitEvaluation_mul R H A N P Q h _ _

/-- Under the resolution property, the functionals of `θ` are the restrictions of one algebra
homomorphism `H → A`. -/
private theorem exists_algHom_eq_componentFunctional
    (hres : Coalgebra.HasResolutionProperty R H) :
    ∃ g : H →ₐ[R] A, ∀ (Q : Subcomodule R H H) [Module.Finite R Q.toSubmodule]
      [Module.Projective R Q.toSubmodule] (x : Q), g x = componentFunctional θ Q x := by
  obtain ⟨hdir, hmem⟩ := Coalgebra.hasResolutionProperty_iff_directedOn.mp hres
  -- Glue the functionals along the directed family of finite projective subcomodules.
  let S := {N : Subcomodule R H H |
    Module.Finite R N.toSubmodule ∧ Module.Projective R N.toSubmodule}
  have hfin (N : S) : Module.Finite R N.val.toSubmodule := N.property.1
  have hproj (N : S) : Module.Projective R N.val.toSubmodule := N.property.2
  have htop : ⊤ ≤ ⨆ N : S, N.val.toSubmodule := fun x _ ↦
    let ⟨N, hN, hx⟩ := hmem x
    Submodule.mem_iSup_of_mem (⟨N, hN⟩ : S) hx
  let l : H →ₗ[R] A := Submodule.iSupLift (fun N : S ↦ N.val.toSubmodule) hdir.directed_val
    (fun N ↦ componentFunctional θ N.val)
    (fun _ _ h ↦ LinearMap.ext fun n ↦ (componentFunctional_eq_of_le θ h n.property).symm)
    ⊤ htop ∘ₗ Submodule.topEquiv.symm.toLinearMap
  have hl (Q : Subcomodule R H H) [hQ : Module.Finite R Q.toSubmodule]
      [hQ' : Module.Projective R Q.toSubmodule] (x : Q) : l x = componentFunctional θ Q x :=
    Submodule.iSupLift_of_mem (i := (⟨Q, hQ, hQ'⟩ : S)) _ x.property
  refine ⟨AlgHom.ofLinearMap l ?_ fun x y ↦ ?_, hl⟩
  · obtain ⟨N, ⟨hN, hN'⟩, h1⟩ := hmem 1
    exact (hl N ⟨1, h1⟩).trans (componentFunctional_one θ N h1)
  · obtain ⟨N, ⟨hN, hN'⟩, hx⟩ := hmem x
    obtain ⟨P, ⟨hP, hP'⟩, hy⟩ := hmem y
    obtain ⟨K, hK, hK', hle⟩ := Coalgebra.hasResolutionProperty_iff.mp hres
      (N.toSubmodule * P.toSubmodule)
      ((Module.Finite.iff_fg.mp hN).mul (Module.Finite.iff_fg.mp hP))
    have h (n : N) (p : P) : (n : H) * (p : H) ∈ K :=
      hle (Submodule.mul_mem_mul n.property p.property)
    rw [hl N ⟨x, hx⟩, hl P ⟨y, hy⟩, ← componentFunctional_mul θ N P K h]
    exact hl K ⟨x * y, h ⟨x, hx⟩ ⟨y, hy⟩⟩

end Functional

/-- **Reconstruction for bialgebras.** Let `H` be a bialgebra with the resolution property. Each
tensor automorphism of scalar extension to `A` on finite projective `H`-comodules is the action of
exactly one algebra homomorphism `H → A`. No antipode is needed. -/
theorem existsUnique_algHom_projectiveComponent_eq_endOfPoint {H : Type u} [Semiring H] [Bialgebra
    R H]
    (hres : Coalgebra.HasResolutionProperty R H)
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A))) :
    ∃! g : H →ₐ[R] A, ∀ M, projectiveComponent θ M = Comodule.endOfPoint M.obj g := by
  have := hres.flat
  obtain ⟨g, hg⟩ := exists_algHom_eq_componentFunctional θ hres
  have hθ : ∀ M, projectiveComponent θ M = Comodule.endOfPoint M.obj g := fun M ↦
      LinearMap.ext_one_tmul fun m ↦
        TauCeti.Module.Dual.eq_of_baseChange_eq (A := A) fun φ ↦ ?_
  · refine ⟨g, hθ, fun g' hg' ↦ AlgHom.ext fun x ↦ ?_⟩
    -- `x` lies in a finite projective subcomodule `N`, so it is a matrix coefficient of `N`. The
    -- action of a point on `N` determines the values of the point at these coefficients.
    obtain ⟨N, ⟨hN, hN'⟩, hx⟩ := (Coalgebra.hasResolutionProperty_iff_directedOn.mp hres).2 x
    have hmem : x ∈ Subalgebra.toSubmodule
        (Comodule.matrixCoefficientSubalgebra (R := R) (C := H) (M := N)) :=
      Comodule.matrixCoefficientSubmodule_le Comodule.matrixCoefficient_mem_subalgebra
        (N.toSubmodule_le_matrixCoefficientSubmodule hx)
    exact Comodule.eqOn_matrixCoefficientSubalgebra_of_endOfPoint_eq g' g
      ((hg' (projectiveRegularObject N)).symm.trans (hθ (projectiveRegularObject N)))
      ((Subalgebra.mem_toSubmodule _).mp hmem)
  -- The coefficients of `φ` lie in one finite projective subcomodule.
  obtain ⟨K, hK, hK', hle⟩ := Coalgebra.hasResolutionProperty_iff.mp hres
    (Comodule.matrixCoefficientHom (C := H) φ).toLinearMap.range (Submodule.fg_range _)
  let q : Comodule.Hom R H M.obj K := (Comodule.matrixCoefficientHom (C := H) φ).codRestrict K
    fun m ↦ hle ⟨m, rfl⟩
  have hq (m : M.obj) : (q m : H) = Comodule.matrixCoefficient (C := H) φ m :=
    (Comodule.Hom.codRestrict_apply _ _ _ m).trans (Comodule.matrixCoefficientHom_apply φ m)
  have hφ : Coalgebra.counit ∘ₗ SMulMemClass.subtype K ∘ₗ q.toLinearMap = φ := by
    rw [← Module.Dual.counit_comp_matrixCoefficientHom (C := H) φ]
    ext m
    simp [hq]
  have hF := componentFunctional_hom θ K q m
  rw [hφ] at hF
  rw [Comodule.baseChange_endOfPoint_one_tmul, ← hF, ← hg K (q m), hq]

end Bialgebra

section Hopf

variable [HopfAlgebra R H]

variable (R H A) in
/-- The action of the `A`-valued points of `H` on the scalar extensions of finite projective
comodules, as a homomorphism to the tensor automorphisms. It is the restriction of the action on all
finitely generated comodules. -/
noncomputable def projectivePointTensorIsoHom : WithConv (H →ₐ[R] A) →*
    Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)) :=
  haveI : NatTrans.IsMonoidal (Iso.refl (projectiveFiberFunctor R H)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  (Functor.tensorAutMapOfIso (FGComoduleCat.isProjective R H).ι
    (Iso.refl (projectiveFiberFunctor R H)) A).comp
      ((fiberFunctorTensorAutEquiv R H A).symm.toMonoidHom.comp (fgPointTensorIsoHom R H A))

/-- The component at `M` of the tensor automorphism of a point is the action of the point on
`A ⊗[R] M`. -/
@[simp]
theorem projectiveComponent_projectivePointTensorIsoHom (g : WithConv (H →ₐ[R] A))
    (M : (FGComoduleCat.isProjective.{u, v, u} R H).FullSubcategory) :
    projectiveComponent (projectivePointTensorIsoHom R H A g) M =
      Comodule.endOfPoint M.obj g.ofConv := by
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := (scalarExtensionForgetEquiv R H A M.obj).surjective x
  have h := LinearMap.congr_fun (fiberFunctorTensorAutEquiv_symm_apply_asIso_hom_hom_app_hom R H A
    (fgPointTensorIso R H A g) M.obj) x
  rw [scalarExtensionComponent_fgPointTensorIso, Comodule.pointsAction_toLinearMap] at h
  rw [projectiveComponent_scalarExtensionForgetEquiv,
    projectivePointTensorIsoHom, MonoidHom.comp_apply,
    Functor.tensorAutMapOfIso_apply_asIso_hom_hom_app]
  simp only [Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Functor.comp_obj, ObjectProperty.ι_obj, Category.id_comp,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, fgPointTensorIsoHom_apply]
  -- `exact`, not `rw`: the source of `h` is the component for all finite comodules at `M.obj`,
  -- which the goal states through the full subcategory. They agree only by unfolding.
  exact (congrArg _ h).trans (LinearEquiv.apply_symm_apply _ _)

/-- The action of points on finite projective comodules is natural in the value algebra. -/
@[simp]
theorem tensorAutMapValue_projectivePointTensorIsoHom {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) :
    (projectiveFiberFunctor R H).tensorAutMapValue f (projectivePointTensorIsoHom R H A g) =
      projectivePointTensorIsoHom R H B (AlgHom.mapValue f g) := by
  have h : (fiberFunctorTensorAutEquiv R H B).symm (fgPointTensorIso R H B (AlgHom.mapValue f g)) =
      (moduleFiberFunctor R H).tensorAutMapValue f
        ((fiberFunctorTensorAutEquiv R H A).symm (fgPointTensorIso R H A g)) := by
    rw [MulEquiv.symm_apply_eq, fiberFunctorTensorAutEquiv_tensorAutMapValue,
      MulEquiv.apply_symm_apply, tensorAutMapValue_fgPointTensorIso]
  simp only [projectivePointTensorIsoHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    fgPointTensorIsoHom_apply, h, Functor.tensorAutMapOfIso_tensorAutMapValue]

section Reconstruction

variable {H : Type u} [Semiring H] [HopfAlgebra R H]

variable (A) in
/-- **Tannakian reconstruction from finite projective comodules.** Let `H` be a Hopf algebra with
the resolution property over a commutative ring `R`. Sending an `A`-valued point of `H` to its
action is a bijection onto the tensor automorphisms of scalar extension to `A` on finite projective
`H`-comodules. -/
theorem projectivePointTensorIsoHom_bijective (hH : Coalgebra.HasResolutionProperty R H) :
    Function.Bijective (projectivePointTensorIsoHom R H A) := by
  have := hH.flat
  refine ⟨fun g g' h ↦ WithConv.ofConv_injective ?_, fun θ ↦ ?_⟩
  · refine (existsUnique_algHom_projectiveComponent_eq_endOfPoint hH
      (projectivePointTensorIsoHom R H A g)).unique
      (projectiveComponent_projectivePointTensorIsoHom g) fun M ↦ ?_
    rw [h, projectiveComponent_projectivePointTensorIsoHom]
  · obtain ⟨g, hg, -⟩ := existsUnique_algHom_projectiveComponent_eq_endOfPoint hH θ
    refine ⟨toConv g, projectiveComponent_injective R H A (funext fun M ↦ ?_)⟩
    rw [projectiveComponent_projectivePointTensorIsoHom, hg M, ofConv_toConv]

variable (A) in
/-- The group of `A`-valued points of a Hopf algebra with the resolution property is the group of
tensor automorphisms of scalar extension to `A` on its finite projective comodules. -/
noncomputable def projectivePointTensorIsoEquiv (hH : Coalgebra.HasResolutionProperty R H) :
    WithConv (H →ₐ[R] A) ≃*
      Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)) :=
  MulEquiv.ofBijective _ (projectivePointTensorIsoHom_bijective A hH)

/-- The equivalence sends a point to its action. -/
@[simp]
theorem projectivePointTensorIsoEquiv_apply (hH : Coalgebra.HasResolutionProperty R H)
    (g : WithConv (H →ₐ[R] A)) :
    projectivePointTensorIsoEquiv A hH g = projectivePointTensorIsoHom R H A g :=
  (rfl)

/-- The point of a tensor automorphism `θ` acts on each finite projective comodule as `θ`. -/
@[simp]
theorem endOfPoint_projectivePointTensorIsoEquiv_symm (hH : Coalgebra.HasResolutionProperty R H)
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A)))
    (M : (FGComoduleCat.isProjective.{u, u, u} R H).FullSubcategory) :
    Comodule.endOfPoint M.obj ((projectivePointTensorIsoEquiv A hH).symm θ).ofConv =
      projectiveComponent θ M := by
  rw [← projectiveComponent_projectivePointTensorIsoHom, ← projectivePointTensorIsoEquiv_apply hH,
    MulEquiv.apply_symm_apply]

end Reconstruction

end Hopf

section Functor

variable {R H : Type u} [CommRing R] [Semiring H] [HopfAlgebra R H]

/-- The functor of points of a Hopf algebra with the resolution property, after a
universe lift, is the tensor-automorphism functor of the fibre functor of its finite projective
comodules. -/
noncomputable def pointsFunctorIsoProjectiveTensorAutFunctor
    (hH : Coalgebra.HasResolutionProperty R H) :
    HopfAlgebra.pointsFunctor (R := R) (H := H) ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅
      (projectiveFiberFunctor R H).tensorAutFunctor :=
  NatIso.ofComponents
    (fun A ↦ (MulEquiv.ulift.trans (projectivePointTensorIsoEquiv A hH)).toGrpIso) fun φ ↦ by
      refine GrpCat.hom_ext (MonoidHom.ext fun x ↦ ?_)
      -- Both sides of the square reduce definitionally to those of the lemma: this unfolds
      -- the composite `pointsFunctor ⋙ uliftFunctor`, `MulEquiv.ulift`, `MulEquiv.toGrpIso`,
      -- `tensorAutFunctor.map` and `projectivePointTensorIsoEquiv`.
      exact (tensorAutMapValue_projectivePointTensorIsoHom φ.hom x.down).symm

/-- The natural isomorphism sends a point to its action. -/
-- Not `simp`: the type of `x` is a value of a composite functor, which `simp` rewrites.
theorem pointsFunctorIsoProjectiveTensorAutFunctor_hom_app_apply
    (hH : Coalgebra.HasResolutionProperty R H) (A : CommAlgCat.{u} R)
    (x : ULift.{u + 1} (WithConv (H →ₐ[R] A))) :
    (pointsFunctorIsoProjectiveTensorAutFunctor hH).hom.app A x =
      projectivePointTensorIsoHom R H A x.down :=
  (rfl)

/-- The inverse of the natural isomorphism is the inverse of `projectivePointTensorIsoEquiv`. -/
-- Not `simp`, for the same reason as the previous lemma.
theorem pointsFunctorIsoProjectiveTensorAutFunctor_inv_app_apply
    (hH : Coalgebra.HasResolutionProperty R H) (A : CommAlgCat.{u} R)
    (θ : Aut (LaxMonoidalFunctor.of ((projectiveFiberFunctor R H).scalarExtension A))) :
    ((pointsFunctorIsoProjectiveTensorAutFunctor hH).inv.app A θ).down =
      (projectivePointTensorIsoEquiv A hH).symm θ :=
  (rfl)

end Functor

end Points

end Tannaka

end TauCeti
