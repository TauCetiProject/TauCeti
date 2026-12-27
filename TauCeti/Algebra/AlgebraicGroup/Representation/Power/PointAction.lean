/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Action
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.FiberFunctor
public import TauCeti.CategoryTheory.Action.FunctorLift
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# The coherent action of a homomorphism to the points of a group

Let `G` be an affine group over a commutative ring `R`, with coordinate Hopf algebra `H`, and let
`φ : Γ → G(R)` be a homomorphism. The functors that send a representation of `G^I` to its module,
on which `I → Γ` acts through `φ`, are a coherent action of the representations of the powers of
`G` (`TauCeti.PowerRepAction`). It is the standard example of this structure: when `G` is a dual
group and `Γ` a Weil group, `φ` is a Langlands parameter.

## Main definitions

* `TauCeti.PowerRepAction.pointPower`: the point of `G^I` of a tuple in `Γ`.
* `TauCeti.PowerRepAction.pointFunctor`: the functor for one finite type `I`.
* `TauCeti.PowerRepAction.pointAction`: the coherent action of `φ`.

## Main results

* `TauCeti.PowerRepAction.pointFunctor_ρ_apply`: a tuple acts through its point of `G^I`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv
open scoped TensorProduct

universe u v

namespace TauCeti

open FGComoduleCat PowerRep Functor.LaxMonoidal Functor.OplaxMonoidal

namespace PowerRepAction

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  (φ : Γ →* WithConv (H →ₐ[R] R)) {I J : Type} [Finite I] [Finite J]

/-! ### The points of the powers -/

variable (I) in
/-- The point of `G^I` of a tuple in `Γ`, for a homomorphism `φ` from `Γ` to the points of `G`. -/
noncomputable def pointPower : (I → Γ) →* WithConv (tensorPower R H I →ₐ[R] R) :=
  (iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) fun _ : I ↦ H).symm.toMonoidHom.comp
    (φ.compLeft I)

/-- On the factor `i` of the power, the point of a tuple `γ` is the point `φ (γ i)`. -/
theorem mapDomain_includeFactor_pointPower (γ : I → Γ) (i : I) :
    BialgHom.mapDomain (includeFactor R (fun _ : I ↦ H) i).hom (pointPower φ I γ) = φ (γ i) :=
  mapDomain_iteratedTensorProductPointsMulEquiv_symm R (CommAlgCat.of R R) _ _ i

/-- The points of tuples are compatible with the pullback along a map of finite types. -/
theorem mapDomain_reindex_pointPower (f : I → J) (γ : J → Γ) :
    BialgHom.mapDomain (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (pointPower φ J γ) =
      pointPower φ I (γ ∘ f) := by
  refine WithConv.ofConv_injective (AlgHom.ext fun c ↦ ?_)
  exact (BialgHom.mapDomain_apply_apply _ _ c).trans
    (iteratedTensorProductPointsMulEquiv_symm_reindex_apply R (CommAlgCat.of R R)
      (fun _ : J ↦ H) f (fun j ↦ φ (γ j)) c)

/-! ### The coherent action -/

/-- The linear map by which a tuple in `Γ` acts on a representation of `G^I`, through `φ`. -/
noncomputable def pointEnd (V : PowerRep R H I) (γ : I → Γ) : V.obj →ₗ[R] V.obj :=
  Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (pointPower φ I γ)

/-- The action of a tuple is the action of its point of the power of `G`. -/
theorem pointEnd_def (V : PowerRep R H I) (γ : I → Γ) : pointEnd φ V γ =
    Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (pointPower φ I γ) :=
  (rfl)

variable (I) in
/-- The action of `I → Γ` on the module of a representation of `G^I`, through `φ`. -/
noncomputable def pointRep (V : PowerRep R H I) :
    (I → Γ) →* End ((projectiveFiberFunctor R (tensorPower R H I)).obj V) :=
  (ModuleCat.endRingEquiv
    ((projectiveFiberFunctor R (tensorPower R H I)).obj V)).symm.toMonoidHom.comp
    ((Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj).comp
      (pointPower φ I))

/-- The linear map under the action of a tuple is `pointEnd`. -/
-- Not `simp`: `simp` first unfolds the value of `projectiveFiberFunctor` in its type.
theorem pointRep_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (pointRep φ I V γ).asHom.hom v = pointEnd φ V γ v :=
  (rfl)

private theorem pointRep_naturality (γ : I → Γ) {V W : PowerRep R H I} (f : V ⟶ W) :
    (pointRep φ I V γ).asHom ≫ (projectiveFiberFunctor R (tensorPower R H I)).map f =
      (projectiveFiberFunctor R (tensorPower R H I)).map f ≫ (pointRep φ I W γ).asHom :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦
    f.hom.hom.map_basePointsRepresentation (pointPower φ I γ) v

private theorem ε_comp_pointRep (γ : I → Γ) :
    ε (projectiveFiberFunctor R (tensorPower R H I)) ≫ (pointRep φ I (𝟙_ _) γ).asHom =
      ε (projectiveFiberFunctor R (tensorPower R H I)) := by
  refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
  let : Comodule R (tensorPower R H I) R := Comodule.trivial
  exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one (H := tensorPower R H I)
    (1 : R) (Comodule.trivial_coact_apply (1 : R)) (pointPower φ I γ)

private theorem pointRep_comp_μ (γ : I → Γ) (V W : PowerRep R H I) :
    ((pointRep φ I V γ).asHom ⊗ₘ (pointRep φ I W γ).asHom) ≫
        μ (projectiveFiberFunctor R (tensorPower R H I)) V W =
      μ (projectiveFiberFunctor R (tensorPower R H I)) V W ≫ (pointRep φ I (V ⊗ W) γ).asHom :=
  ModuleCat.MonoidalCategory.tensor_ext fun (v : V.obj) (w : W.obj) ↦
    (Comodule.basePointsRepresentation_tensor_tmul (R := R) (H := tensorPower R H I)
      (V := V.obj) (W := W.obj) (pointPower φ I γ) v w).symm

variable (I) in
/-- The functor of a representation to its module with the action through `φ`. -/
-- Exposed: the statements use that the module does not change. In the exposed bodies of this file
-- `by exact` hides the private lemmas.
@[expose]
noncomputable def pointFunctor : PowerRep R H I ⥤ Action (ModuleCat.{u} R) (I → Γ) :=
  (projectiveFiberFunctor R (tensorPower R H I)).toAction (pointRep φ I)
    (by exact pointRep_naturality φ)

noncomputable instance : (pointFunctor φ I).Monoidal :=
  (projectiveFiberFunctor R (tensorPower R H I)).toActionMonoidal (pointRep φ I)
    (by exact pointRep_naturality φ) (by exact ε_comp_pointRep φ) (by exact pointRep_comp_μ φ)

instance : (pointFunctor φ I).Additive :=
  (projectiveFiberFunctor R (tensorPower R H I)).toAction_additive _ _

instance : (pointFunctor φ I).Linear R :=
  (projectiveFiberFunctor R (tensorPower R H I)).toAction_linear _ _

/-- In the value of `pointFunctor` a tuple acts by `pointEnd`. -/
-- Not `simp`, like the next lemmas: `simp` first unfolds the objects in the types.
theorem pointFunctor_ρ_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (((pointFunctor φ I).obj V).ρ γ).asHom.hom v = pointEnd φ V γ v :=
  pointRep_apply φ V γ v

/-- The functor `pointFunctor` does not change the linear map under a morphism. -/
theorem pointFunctor_map_apply {V W : PowerRep R H I} (a : V ⟶ W) (v : V.obj) :
    ((pointFunctor φ I).map a).hom.hom v = a.hom.hom.toLinearMap v :=
  (rfl)

/-- The unit map of `pointFunctor` is the identity on `R`. -/
theorem pointFunctor_ε_apply (r : R) : (ε (pointFunctor φ I)).hom.hom r = r :=
  -- The structure maps of `projectiveFiberFunctor` are those of the forgetful functors, which are
  -- the identity by definition. The same holds for the next three lemmas.
  (congrArg (·.hom r) (Functor.toActionMonoidal_ε_hom
    (projectiveFiberFunctor R (tensorPower R H I)) (pointRep φ I) (pointRep_naturality φ)
    (ε_comp_pointRep φ) (pointRep_comp_μ φ))).trans rfl

/-- The inverse unit map of `pointFunctor` is the identity on `R`. -/
theorem pointFunctor_η_apply (r : R) : (η (pointFunctor φ I)).hom.hom r = r :=
  (congrArg (·.hom r) (Functor.toActionMonoidal_η_hom
    (projectiveFiberFunctor R (tensorPower R H I)) (pointRep φ I) (pointRep_naturality φ)
    (ε_comp_pointRep φ) (pointRep_comp_μ φ))).trans rfl

/-- The tensor map of `pointFunctor` is the identity on the tensor product. -/
theorem pointFunctor_μ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (μ (pointFunctor φ I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (Functor.toActionMonoidal_μ_hom
    (projectiveFiberFunctor R (tensorPower R H I)) (pointRep φ I) (pointRep_naturality φ)
    (ε_comp_pointRep φ) (pointRep_comp_μ φ) V W)).trans rfl

/-- The inverse tensor map of `pointFunctor` is the identity on the tensor product. -/
theorem pointFunctor_δ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (δ (pointFunctor φ I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (Functor.toActionMonoidal_δ_hom
    (projectiveFiberFunctor R (tensorPower R H I)) (pointRep φ I) (pointRep_naturality φ)
    (ε_comp_pointRep φ) (pointRep_comp_μ φ) V W)).trans rfl

/-- The comparison for a map of finite types is the identity of the module. -/
noncomputable def pointPullbackIso (f : I → J) :
    repPullbackProjective R H f ⋙ pointFunctor φ J ≅
      pointFunctor φ I ⋙ Action.res (ModuleCat.{u} R) (funLeftMonoidHom Γ f) :=
  -- By `Functor.comp_toAction` and the definition of `Action.res`, both composites are lifts of
  -- functors to modules.
  Functor.toActionIso
    (F := repPullbackProjective R H f ⋙ projectiveFiberFunctor R (tensorPower R H J))
    (ρ := fun V ↦ pointRep φ J ((repPullbackProjective R H f).obj V))
    (naturality := fun γ _ _ a ↦ pointRep_naturality φ γ ((repPullbackProjective R H f).map a))
    (projectiveFiberFunctor R (tensorPower R H I))
    (fun V ↦ (pointRep φ I V).comp (funLeftMonoidHom Γ f))
    (fun γ _ _ a ↦ pointRep_naturality φ (funLeftMonoidHom Γ f γ) a)
    (NatIso.ofComponents
      (fun V ↦ Iso.refl ((projectiveFiberFunctor R (tensorPower R H I)).obj V)) fun a ↦
        -- By definition the pullback keeps the module and the linear map of `a`.
        ModuleCat.hom_ext (LinearMap.ext fun v ↦ rfl)) fun γ V ↦ by
      refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
      refine (LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := V.obj)
        (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (pointPower φ J γ)) v).trans ?_
      rw [mapDomain_reindex_pointPower, ← funLeftMonoidHom_apply Γ f γ]
      rfl -- `pointRep` acts by `Comodule.basePointsRepresentation`, by definition

/-- The comparison for a map of finite types does not change the elements of the module. -/
theorem pointPullbackIso_hom_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((pointPullbackIso φ f).hom.app V).hom.hom v = v := by
  have h : ((pointPullbackIso φ f).hom.app V).hom =
      (Iso.refl ((projectiveFiberFunctor R (tensorPower R H I)).obj V)).hom :=
    Functor.toActionIso_hom_app_hom _ _ _ _ _ V
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

/-- The inverse of the comparison does not change the elements of the module. -/
theorem pointPullbackIso_inv_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((pointPullbackIso φ f).inv.app V).hom.hom v = v := by
  have h : ((pointPullbackIso φ f).inv.app V).hom =
      (Iso.refl ((projectiveFiberFunctor R (tensorPower R H I)).obj V)).inv :=
    Functor.toActionIso_inv_app_hom _ _ _ _ _ V
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) v

instance (f : I → J) : NatTrans.IsMonoidal (pointPullbackIso φ f).hom where
  unit := Action.Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext_ring <| by
    rw [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.comp_ε]
    refine Eq.trans ?_ (pointFunctor_ε_apply φ (H := H) (I := I) (1 : R)).symm
    refine (pointPullbackIso_hom_apply φ f _ _).trans ?_
    refine (congrArg (ε (repPullbackProjective R H f)).hom.hom.toLinearMap
      (pointFunctor_ε_apply φ (H := H) (I := J) (1 : R))).trans ?_
    exact LinearMap.congr_fun (repPullback_ε_toLinearMap R H f) 1
  tensor V W := Action.Hom.ext <| ModuleCat.MonoidalCategory.tensor_ext
    fun (v : V.obj) (w : W.obj) ↦ by
      rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
      refine Eq.trans ?_ (congrArg (μ (pointFunctor φ I) V W).hom.hom (congrArg₂
        (fun (a : V.obj) (b : W.obj) ↦ a ⊗ₜ[R] b) (pointPullbackIso_hom_apply φ f V v)
          (pointPullbackIso_hom_apply φ f W w))).symm
      refine Eq.trans ?_ (pointFunctor_μ_apply φ V W (v ⊗ₜ w)).symm
      refine (pointPullbackIso_hom_apply φ f _ _).trans ?_
      refine (congrArg (μ (repPullbackProjective R H f) V W).hom.hom.toLinearMap
        (pointFunctor_μ_apply φ ((repPullbackProjective R H f).obj V)
          ((repPullbackProjective R H f).obj W) (v ⊗ₜ w))).trans ?_
      exact LinearMap.congr_fun (repPullback_μ_toLinearMap R H f V.obj W.obj) (v ⊗ₜ w)

/-- **The coherent action of a homomorphism `φ : Γ → G(R)`.** The functor for `I` sends a
representation of `G^I` to its module, on which `I → Γ` acts through `φ`. -/
-- Exposed for the same reason as `pointFunctor`.
@[expose]
noncomputable def pointAction : PowerRepAction R H Γ (ModuleCat.{u} R) where
  functor I _ := pointFunctor φ I
  pullbackIso f := pointPullbackIso φ f
  pullbackIso_id I _ V := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    exact (pointPullbackIso_hom_apply φ _root_.id V v).trans (LinearMap.congr_fun
      ((congrArg (·.hom.toLinearMap) (repPullbackProjectiveId_hom_app_hom R H V)).trans
        (repPullbackId_hom_app_toLinearMap R H V.obj)) v).symm
  pullbackIso_comp f g V := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    refine (pointPullbackIso_hom_apply φ (g ∘ f) V
      (((repPullbackProjectiveComp R H f g).hom.app V).hom.hom.toLinearMap v)).trans ?_
    refine (LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
      (repPullbackProjectiveComp_hom_app_hom R H f g V)).trans
        (repPullbackComp_hom_app_toLinearMap R H f g V.obj)) v).trans ?_
    exact ((pointPullbackIso_hom_apply φ f V _).trans
      (pointPullbackIso_hom_apply φ g ((repPullbackProjective R H f).obj V) v)).symm

end PowerRepAction

end TauCeti
