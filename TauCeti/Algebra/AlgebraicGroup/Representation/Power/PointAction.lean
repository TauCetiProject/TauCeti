/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Excursion
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.CategoryTheory.Action.FunctorLift
import TauCeti.Algebra.Category.ModuleCat.Monoidal.TensorMk
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# The coherent action of a homomorphism to the points of a group

Let `G` be an affine group over a commutative ring `R`, with coordinate Hopf algebra `H`, and let
`φ : Γ → G(R)` be a homomorphism. The functors that send a representation of `G^I` to its module,
on which `I → Γ` acts through `φ`, are a coherent action of the representations of the powers of
`G`. This action is linear over the representations of the powers of each quotient `Q` of `G`.

So the excursion operators of a split extension `N → G → Q` with `Q` a finite constant group are
defined for this action. The operator of `(I, V, α, β, γ)` is the scalar `β (φ(γ) • α 1)`, which is
the usual value of the excursion datum at the parameter `φ`.

## Main definitions

* `TauCeti.PowerRepAction.pointAction`: the coherent action of `φ`.
* `TauCeti.PowerRepAction.pointLinear`: its linearity over the representations of the powers of `Q`.

## Main results

* `TauCeti.PowerRepAction.excursionOperator_pointLinear_apply`: the value of the excursion
  operators.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Definition VIII.4.2](https://arxiv.org/abs/2102.13459), for the excursion data
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat WithConv
open scoped TensorProduct

universe u v

namespace TauCeti

open FGComoduleCat ConstantGroup PowerRep Functor.LaxMonoidal Functor.OplaxMonoidal

namespace PowerRepAction

variable {R : Type u} [CommRing R] {H K : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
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
  let e (I : Type) [Finite I] :=
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) fun _ : I ↦ H
  refine (e I).injective (funext fun i ↦ ?_)
  refine (congrArg (e I · i) (TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f) (CommAlgCat.of R R) _)).trans ?_
  refine (iteratedTensorProductPointsMulEquiv_reindex R (CommAlgCat.of R R) (fun _ : J ↦ H) f
    (pointPower φ J γ) i).trans ?_
  exact (congrFun ((e J).apply_symm_apply fun j ↦ φ (γ j)) (f i)).trans
    (congrFun ((e I).apply_symm_apply fun i ↦ φ (γ (f i))) i).symm

/-- A homomorphism `G ⟶ Q` sends the point of a tuple to the point of the tuple in `Q`. -/
theorem mapDomain_map_pointPower (p : K ⟶ H) (γ : I → Γ) :
    BialgHom.mapDomain (iteratedTensorProductMap R fun _ : I ↦ p).hom (pointPower φ I γ) =
      pointPower ((BialgHom.mapDomain p.hom).comp φ) I γ := by
  let e (H : CommHopfAlgCat.{u} R) :=
    iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) fun _ : I ↦ H
  refine (e K).injective (funext fun i ↦ ?_)
  refine (congrArg (e K · i) (TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map
    (iteratedTensorProductMap R fun _ : I ↦ p) (CommAlgCat.of R R) _)).trans ?_
  refine (iteratedTensorProductPointsMulEquiv_map R (CommAlgCat.of R R) (fun _ : I ↦ p)
    (pointPower φ I γ) i).trans ?_
  refine (TauCeti.CommHopfAlgCat.mapDomain_eq_pointsFunctor_map p
    (CommAlgCat.of R R) _).symm.trans ?_
  exact (congrArg (BialgHom.mapDomain p.hom)
    (congrFun ((e H).apply_symm_apply fun i ↦ φ (γ i)) i)).trans
      (congrFun ((e K).apply_symm_apply fun i ↦ BialgHom.mapDomain p.hom (φ (γ i))) i).symm

/-! ### The coherent action -/

variable (R H I) in
/-- The functor of a representation of `G^I` to its module. -/
-- Reducible, so that its monoidal and linear structures come from the two factors.
noncomputable abbrev _root_.TauCeti.PowerRep.moduleFunctor : PowerRep R H I ⥤ ModuleCat.{u} R :=
  (FGComoduleCat.isProjective.{u, u, u} R (tensorPower R H I)).ι ⋙
    moduleFiberFunctor R (tensorPower R H I)

/-- The linear map by which a tuple in `Γ` acts on a representation of `G^I`, through `φ`. -/
noncomputable def pointEnd (V : PowerRep R H I) (γ : I → Γ) : V.obj →ₗ[R] V.obj :=
  Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (pointPower φ I γ)

/-- The action of a tuple is the action of its point of the power of `G`. -/
theorem pointEnd_def (V : PowerRep R H I) (γ : I → Γ) : pointEnd φ V γ =
    Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (pointPower φ I γ) :=
  (rfl)

variable (I) in
/-- The action of `I → Γ` on the module of a representation of `G^I`, through `φ`. -/
noncomputable def pointRep (V : PowerRep R H I) : (I → Γ) →* End ((moduleFunctor R H I).obj V) :=
  (ModuleCat.endRingEquiv ((moduleFunctor R H I).obj V)).symm.toMonoidHom.comp
    ((Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj).comp
      (pointPower φ I))

/-- The linear map under the action of a tuple is `pointEnd`. -/
-- Not `simp`: `simp` first unfolds the object `(moduleFunctor R H I).obj V` in its type.
theorem pointRep_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (pointRep φ I V γ).asHom.hom v = pointEnd φ V γ v :=
  (rfl)

private theorem pointRep_naturality (γ : I → Γ) {V W : PowerRep R H I} (f : V ⟶ W) :
    (pointRep φ I V γ).asHom ≫ (moduleFunctor R H I).map f =
      (moduleFunctor R H I).map f ≫ (pointRep φ I W γ).asHom :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦
    f.hom.hom.map_basePointsRepresentation (pointPower φ I γ) v

private theorem ε_comp_pointRep (γ : I → Γ) :
    ε (moduleFunctor R H I) ≫ (pointRep φ I (𝟙_ _) γ).asHom = ε (moduleFunctor R H I) := by
  refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
  let : Comodule R (tensorPower R H I) R := Comodule.trivial
  exact Comodule.basePointsRepresentation_eq_of_coact_eq_tmul_one (H := tensorPower R H I)
    (1 : R) (Comodule.trivial_coact_apply (1 : R)) (pointPower φ I γ)

private theorem pointRep_comp_μ (γ : I → Γ) (V W : PowerRep R H I) :
    ((pointRep φ I V γ).asHom ⊗ₘ (pointRep φ I W γ).asHom) ≫ μ (moduleFunctor R H I) V W =
      μ (moduleFunctor R H I) V W ≫ (pointRep φ I (V ⊗ W) γ).asHom :=
  ModuleCat.MonoidalCategory.tensor_ext fun (v : V.obj) (w : W.obj) ↦
    (Comodule.basePointsRepresentation_tensor_tmul (R := R) (H := tensorPower R H I)
      (V := V.obj) (W := W.obj) (pointPower φ I γ) v w).symm

variable (I) in
/-- The functor of a representation to its module with the action through `φ`. -/
-- Exposed: the statements use that the module does not change. In the exposed bodies of this file
-- `by exact` hides the private lemmas.
@[expose]
noncomputable def pointFunctor : PowerRep R H I ⥤ Action (ModuleCat.{u} R) (I → Γ) :=
  (moduleFunctor R H I).toAction (pointRep φ I) (by exact pointRep_naturality φ)

noncomputable instance : (pointFunctor φ I).Monoidal :=
  (moduleFunctor R H I).toActionMonoidal (pointRep φ I) (by exact pointRep_naturality φ)
    (by exact ε_comp_pointRep φ) (by exact pointRep_comp_μ φ)

instance : (pointFunctor φ I).Additive := (moduleFunctor R H I).toAction_additive _ _

instance : (pointFunctor φ I).Linear R := (moduleFunctor R H I).toAction_linear _ _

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
  -- The structure maps of `moduleFunctor` are those of the forgetful functors, which are the
  -- identity by definition. The same holds for the next three lemmas.
  (congrArg (·.hom r) (Functor.toActionMonoidal_ε_hom (moduleFunctor R H I) (pointRep φ I)
    (pointRep_naturality φ) (ε_comp_pointRep φ) (pointRep_comp_μ φ))).trans rfl

/-- The inverse unit map of `pointFunctor` is the identity on `R`. -/
theorem pointFunctor_η_apply (r : R) : (η (pointFunctor φ I)).hom.hom r = r :=
  (congrArg (·.hom r) (Functor.toActionMonoidal_η_hom (moduleFunctor R H I) (pointRep φ I)
    (pointRep_naturality φ) (ε_comp_pointRep φ) (pointRep_comp_μ φ))).trans rfl

/-- The tensor map of `pointFunctor` is the identity on the tensor product. -/
theorem pointFunctor_μ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (μ (pointFunctor φ I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (Functor.toActionMonoidal_μ_hom (moduleFunctor R H I) (pointRep φ I)
    (pointRep_naturality φ) (ε_comp_pointRep φ) (pointRep_comp_μ φ) V W)).trans rfl

/-- The inverse tensor map of `pointFunctor` is the identity on the tensor product. -/
theorem pointFunctor_δ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (δ (pointFunctor φ I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (Functor.toActionMonoidal_δ_hom (moduleFunctor R H I) (pointRep φ I)
    (pointRep_naturality φ) (ε_comp_pointRep φ) (pointRep_comp_μ φ) V W)).trans rfl

/-- The comparison for a map of finite types is the identity of the module. -/
noncomputable def pointPullbackIso (f : I → J) :
    repPullbackProjective R H f ⋙ pointFunctor φ J ≅
      pointFunctor φ I ⋙ Action.res (ModuleCat.{u} R) (funLeftMonoidHom Γ f) :=
  NatIso.ofComponents (fun V ↦ Action.mkIso (Iso.refl ((moduleFunctor R H I).obj V)) fun γ ↦ by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    refine (LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := V.obj)
      (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (pointPower φ J γ)) v).trans ?_
    rw [mapDomain_reindex_pointPower, ← funLeftMonoidHom_apply Γ f γ]
    -- By definition `Action.res` acts through `funLeftMonoidHom Γ f`, and the action of
    -- `Functor.toAction` is `pointRep`.
    rfl) fun a ↦ Action.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun v ↦
      -- By definition the pullback, `Functor.toAction` and `Action.res` keep the linear map of `a`.
      rfl))

/-- The comparison for a map of finite types does not change the elements of the module. -/
theorem pointPullbackIso_hom_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((pointPullbackIso φ f).hom.app V).hom.hom v = v :=
  (rfl)

/-- The inverse of the comparison does not change the elements of the module. -/
theorem pointPullbackIso_inv_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((pointPullbackIso φ f).inv.app V).hom.hom v = v :=
  (rfl)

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
    exact (LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
      (repPullbackProjectiveId_hom_app_hom R H V)).trans
        (repPullbackId_hom_app_toLinearMap R H V.obj)) v).symm
  pullbackIso_comp f g V := by
    refine ModuleCat.hom_ext <| LinearMap.ext fun v ↦ ?_
    exact LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
      (repPullbackProjectiveComp_hom_app_hom R H f g V)).trans
        (repPullbackComp_hom_app_toLinearMap R H f g V.obj)) v

/-! ### The linearity over the representations of `Q` -/

private theorem unit_hom_ext {X : ModuleCat.{u} R} {a b : 𝟙_ (ModuleCat.{u} R) ⟶ X}
    (h : a.hom (1 : R) = b.hom (1 : R)) : a = b :=
  (ModuleCat.homSelfLinearEquiv R X).injective <|
    (ModuleCat.homSelfLinearEquiv_apply (S := R) (M := X) a).trans <|
      h.trans (ModuleCat.homSelfLinearEquiv_apply (S := R) (M := X) b).symm

/-- On an inflated representation a tuple acts through its image in the points of the powers of
`Q`. -/
theorem pointEnd_repInflateProjective (p : K ⟶ H) (M : PowerRep R K I) (γ : I → Γ) (m : M.obj) :
    pointEnd φ ((repInflateProjective R p I).obj M) γ m =
      pointEnd ((BialgHom.mapDomain p.hom).comp φ) M γ m := by
  refine (LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := M.obj)
    (iteratedTensorProductMap R fun _ : I ↦ p).hom (pointPower φ I γ)) m).trans ?_
  rw [mapDomain_map_pointPower, pointEnd]

variable (I) in
private noncomputable abbrev inflated (p : K ⟶ H) (M : PowerRep R K I) : ModuleCat.{u} R :=
  ((pointAction φ).underlying I).obj ((repInflateProjective R p I).obj M)

private noncomputable abbrev ofElement (X : ModuleCat.{u} R) (x : X) : 𝟙_ (ModuleCat.{u} R) ⟶ X :=
  (ModuleCat.homSelfLinearEquiv R X).symm x

private theorem ofElement_apply (X : ModuleCat.{u} R) (x : X) (r : R) :
    (ofElement X x).hom r = r • x :=
  (congrArg (fun a : 𝟙_ (ModuleCat.{u} R) ⟶ X ↦ a.hom r)
    (ModuleCat.homSelfLinearEquiv_symm_apply (S := R) (M := X) x)).trans
    (LinearMap.toSpanSingleton_apply R X x r)

private theorem ofElement_apply_one (X : ModuleCat.{u} R) (x : X) :
    (ofElement X x).hom (1 : R) = x :=
  (ofElement_apply X x 1).trans (one_smul R x)

private theorem inflated_μ_apply (p : K ⟶ H) (M N : PowerRep R K I) (x : M.obj ⊗[R] N.obj) :
    (μ (repInflateProjective R p I ⋙ (pointAction φ).underlying I) M N).hom x = x := by
  rw [Functor.LaxMonoidal.comp_μ]
  exact (congrArg (μ (repInflateProjective R p I) M N).hom.hom.toLinearMap
    (pointFunctor_μ_apply φ _ _ x)).trans (repInflateProjective_μ_apply R p M N x)

private theorem ofElement_naturality (p : K ⟶ H) {M N : PowerRep R K I} (a : M ⟶ N) (m : M.obj) :
    ofElement (inflated φ I p N) (a.hom.hom.toLinearMap m) = ofElement (inflated φ I p M) m ≫
      ((pointAction φ).underlying I).map ((repInflateProjective R p I).map a) :=
  unit_hom_ext <| (ofElement_apply_one (inflated φ I p N) _).trans
    (congrArg a.hom.hom.toLinearMap (ofElement_apply_one (inflated φ I p M) m)).symm

private theorem ofElement_tmul (p : K ⟶ H) (M N : PowerRep R K I) (m : M.obj) (n : N.obj) :
    ofElement (inflated φ I p (M ⊗ N)) (m ⊗ₜ[R] n) = (λ_ (𝟙_ (ModuleCat.{u} R))).inv ≫
        (ofElement (inflated φ I p M) m ⊗ₘ ofElement (inflated φ I p N) n) ≫
          μ (repInflateProjective R p I ⋙ (pointAction φ).underlying I) M N := by
  refine unit_hom_ext ((ofElement_apply_one (inflated φ I p (M ⊗ N)) (m ⊗ₜ n)).trans ?_)
  refine (inflated_μ_apply φ p M N (m ⊗ₜ n)).symm.trans (congrArg
    (μ (repInflateProjective R p I ⋙ (pointAction φ).underlying I) M N).hom ?_)
  refine Eq.trans ?_ (congrArg (ofElement (inflated φ I p M) m ⊗ₘ ofElement (inflated φ I p N) n)
    (ModuleCat.MonoidalCategory.leftUnitor_inv_apply (M := 𝟙_ (ModuleCat.{u} R)) (1 : R))).symm
  exact (congrArg₂ (fun (a : M.obj) (b : N.obj) ↦ a ⊗ₜ[R] b)
    (ofElement_apply_one (inflated φ I p M) m)
    (ofElement_apply_one (inflated φ I p N) n)).symm

private theorem ofElement_comp_ρ (p : K ⟶ H) (M : PowerRep R K I) (m : M.obj) (γ : I → Γ) :
    ofElement (inflated φ I p M) m ≫
        (((pointAction φ).functor I).obj ((repInflateProjective R p I).obj M) |>.ρ γ).asHom =
      ofElement (inflated φ I p M) (Comodule.basePointsRepresentation (R := R)
        (H := tensorPower R K I) M.obj
          ((iteratedTensorProductPointsMulEquiv R (CommAlgCat.of R R) fun _ : I ↦ K).symm
            fun i ↦ (BialgHom.mapDomain p.hom).comp φ (γ i)) m) :=
  unit_hom_ext <| (congrArg (pointEnd φ ((repInflateProjective R p I).obj M) γ)
    (ofElement_apply_one (inflated φ I p M) m)).trans <|
      (pointEnd_repInflateProjective φ p M γ m).trans
        (ofElement_apply_one (inflated φ I p M) _).symm

private theorem ofElement_braiding (p : K ⟶ H) (M : PowerRep R K I) (m : M.obj)
    (V : PowerRep R H I) :
    (λ_ (((pointAction φ).underlying I).obj V)).inv ≫
        ofElement (inflated φ I p M) m ▷ ((pointAction φ).underlying I).obj V ≫
          μ ((pointAction φ).underlying I) ((repInflateProjective R p I).obj M) V ≫
            ((pointAction φ).underlying I).map (β_ ((repInflateProjective R p I).obj M) V).hom =
      (ρ_ (((pointAction φ).underlying I).obj V)).inv ≫
        ((pointAction φ).underlying I).obj V ◁ ofElement (inflated φ I p M) m ≫
          μ ((pointAction φ).underlying I) V ((repInflateProjective R p I).obj M) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun v : V.obj ↦ ?_
  let X := inflated φ I p M
  let Y := ((pointAction φ).underlying I).obj V
  have h1 : ((λ_ Y).inv ≫ ofElement X m ▷ Y).hom v = m ⊗ₜ[R] v :=
    (congrArg (ofElement X m ▷ Y).hom
      (ModuleCat.MonoidalCategory.leftUnitor_inv_apply (M := Y) v)).trans
        (congrArg (· ⊗ₜ[R] v) (ofElement_apply_one X m))
  have h2 : ((ρ_ Y).inv ≫ Y ◁ ofElement X m).hom v = v ⊗ₜ[R] m :=
    (congrArg (fun a : 𝟙_ (ModuleCat.{u} R) ⟶ X ↦ ((ρ_ Y).inv ≫ Y ◁ a).hom v)
      (ModuleCat.homSelfLinearEquiv_symm_apply (S := R) (M := X) m)).trans
        (ModuleCat.rightUnitor_inv_whiskerLeft_toSpanSingleton_apply (M := Y) (N := X) m v)
  refine Eq.trans ?_ ((pointFunctor_μ_apply φ V _ _).trans h2).symm
  refine (congrArg (β_ ((repInflateProjective R p I).obj M).obj V.obj).hom.hom.toLinearMap
    ((pointFunctor_μ_apply φ _ V _).trans h1)).trans ?_
  exact braiding_hom_apply (M := ((repInflateProjective R p I).obj M).obj) (N := V.obj) m v

private theorem ofElement_pullback (p : K ⟶ H) (f : I → J) (M : PowerRep R K I) (m : M.obj) :
    ofElement (inflated φ J p ((repPullbackProjective R K f).obj M)) m ≫
        ((pointAction φ).underlying J).map ((repInflateProjectivePullbackIso R p f).hom.app M) ≫
            (((pointAction φ).pullbackIso f).hom.app ((repInflateProjective R p I).obj M)).hom =
      ofElement (inflated φ I p M) m := by
  refine unit_hom_ext (Eq.trans ?_ (ofElement_apply_one (inflated φ I p M) m).symm)
  refine (pointPullbackIso_hom_apply φ f ((repInflateProjective R p I).obj M) _).trans ?_
  refine (LinearMap.congr_fun (repInflateProjectivePullbackIso_hom_app_toLinearMap R p f M) _).trans
    ?_
  exact ofElement_apply_one (inflated φ J p ((repPullbackProjective R K f).obj M)) m

private theorem underlyingPullbackIso_hom_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    (((pointAction φ).underlyingPullbackIso f).hom.app V).hom v = v :=
  (congrArg (·.hom v) ((pointAction φ).underlyingPullbackIso_hom_app f V)).trans
    (pointPullbackIso_hom_apply φ f V v)

private theorem underlyingPullbackIso_inv_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    (((pointAction φ).underlyingPullbackIso f).inv.app V).hom v = v :=
  (congrArg (·.hom v) ((pointAction φ).underlyingPullbackIso_inv_app f V)).trans
    (pointPullbackIso_inv_apply φ f V v)

/-- **The coherent action of `φ` is linear over the representations of `Q`**, for each homomorphism
`p` from `G` to a quotient `Q`, and for the homomorphism `Γ → Q(R)` that `φ` gives. The map
`M → Hom(R, M)` sends an element to its multiples. -/
noncomputable def pointLinear (p : K ⟶ H) :
    (pointAction φ).RepLinear p ((BialgHom.mapDomain p.hom).comp φ) where
  unitMap I _ M := (ModuleCat.homSelfLinearEquiv R (((pointAction φ).underlying I).obj
    ((repInflateProjective R p I).obj M))).symm.toLinearMap
  unitMap_naturality a m := by exact ofElement_naturality φ p a m
  unitMap_one I _ := by
    refine unit_hom_ext ?_
    rw [Functor.LaxMonoidal.comp_ε]
    refine (ofElement_apply_one (inflated φ I p (𝟙_ _)) (1 : R)).trans (Eq.symm ?_)
    exact (congrArg (ε (repInflateProjective R p I)).hom.hom.toLinearMap
      (pointFunctor_ε_apply φ 1)).trans (repInflateProjective_ε_apply R p 1)
  unitMap_tmul M N m n := by exact ofElement_tmul φ p M N m n
  unitMap_braiding M m V := by exact ofElement_braiding φ p M m V
  unitMap_pullback f M m := by exact ofElement_pullback φ p f M m
  unitMap_comp_ρ M m γ := by exact ofElement_comp_ρ φ p M m γ

/-- The value of `pointLinear` at `m` sends a scalar `r` to `r • m`. -/
-- Not `simp`, like the next three public lemmas: `simp` first unfolds the object in its type.
theorem pointLinear_unitMap_apply (p : K ⟶ H) (M : PowerRep R K I) (m : M.obj) (r : R) :
    ((pointLinear φ p).unitMap I M m).hom r = r • m :=
  ofElement_apply (inflated φ I p M) m r

/-! ### The excursion operators -/

variable {Q : Type u} [Group Q] [Finite Q] {N : CommHopfAlgCat.{u} R} {n : H ⟶ N}
  {p : .of R (coordinateRing R Q) ⟶ H} {s : Q →* WithConv (H →ₐ[R] R)} {ρ : Representation R Q N}

private theorem isExtension_pointLinear : (pointLinear φ p).IsExtension n fun V U a ↦
    ModuleCat.ofHom (X := (moduleFunctor R H Unit).obj V) (Y := (moduleFunctor R H Unit).obj U)
      a.hom.hom.toLinearMap where
  -- The linear map of a composite is the composite of the linear maps by definition.
  comp _ _ := (rfl)
  -- By definition the restriction to `N` and `pointFunctor` keep the linear map of a morphism.
  map _ := (rfl)
  whiskerLeft Z V U a := by
    refine ModuleCat.hom_ext <| TensorProduct.ext' fun (z : Z.obj) (v : V.obj) ↦ ?_
    let c := δ (repRestrictProjective n) Z V ≫ (repRestrictProjective n).obj Z ◁ a ≫
      μ (repRestrictProjective n) Z U
    have h1 : c.hom.hom.toLinearMap (z ⊗ₜ[R] v) = z ⊗ₜ[R] a.hom.hom.toLinearMap v := by
      refine (repRestrictProjective_μ_apply n Z U _).trans ?_
      refine (congrArg ((repRestrictProjective n).obj Z ◁ a).hom.hom.toLinearMap
        (repRestrictProjective_δ_apply n Z V (z ⊗ₜ[R] v))).trans ?_
      exact FGComoduleCat.tensorMap_tmul (𝟙 ((repRestrictProjective n).obj Z).obj) a.hom z v
    refine (congrArg c.hom.hom.toLinearMap (pointFunctor_μ_apply φ Z V (z ⊗ₜ[R] v))).trans ?_
    exact h1.trans (pointFunctor_μ_apply φ Z U (z ⊗ₜ[R] a.hom.hom.toLinearMap v)).symm
  unitMap M α := by
    refine ModuleCat.hom_ext <| LinearMap.ext_ring ?_
    refine (congrArg (η (repRestrictProjective n) ≫ α).hom.hom.toLinearMap
      (pointFunctor_ε_apply φ 1)).trans ?_
    exact (congrArg α.hom.hom.toLinearMap (repRestrictProjective_η_apply n 1)).trans
      (pointLinear_unitMap_apply φ p M _ 1 |>.trans (one_smul R _)).symm

variable (h : IsSplitExtension n.hom s ρ)
  (hp : ∀ y x, n.hom.restrictMulRight (s y) (p.hom x) = algebraMap R N (eval R Q y x))

/-- The extension to the `N`-equivariant maps does not change the underlying linear map. -/
theorem extension_pointLinear (V U : PowerRep R H Unit)
    (a : (repRestrictProjective n).obj V ⟶ (repRestrictProjective n).obj U) :
    (pointLinear φ p).extension h hp V U a = ModuleCat.ofHom a.hom.hom.toLinearMap :=
  (((pointLinear φ p).isExtension_iff h hp).mp (isExtension_pointLinear φ) V U a).symm

/-- The creation map of `α` is the linear map `α`. -/
theorem creation_pointLinear_apply (V : PowerRep R H I)
    (α : 𝟙_ _ ⟶ (repDiagonalRestrictProjective n I).obj V) (r : R) :
    ((pointLinear φ p).creation h hp V α).hom r = α.hom.hom.toLinearMap r := by
  rw [RepLinear.creation_apply, extension_pointLinear]
  refine (underlyingPullbackIso_hom_apply φ (fun _ : I ↦ ()) V _).trans ?_
  exact congrArg α.hom.hom.toLinearMap
    ((repRestrictProjective_η_apply n _).trans (pointFunctor_ε_apply φ r))

/-- The annihilation map of `β` is the linear map `β`. -/
theorem annihilation_pointLinear_apply (V : PowerRep R H I)
    (β : (repDiagonalRestrictProjective n I).obj V ⟶ 𝟙_ _) (v : V.obj) :
    ((pointLinear φ p).annihilation h hp V β).hom v = β.hom.hom.toLinearMap v := by
  rw [RepLinear.annihilation_apply, extension_pointLinear]
  refine (pointFunctor_η_apply φ _).trans ?_
  exact (repRestrictProjective_ε_apply n _).trans
    (congrArg β.hom.hom.toLinearMap (underlyingPullbackIso_inv_apply φ (fun _ : I ↦ ()) V v))

/-- **The value of the excursion operator**: it is the scalar `β (γ • α 1)`. -/
@[simp]
theorem excursionOperator_pointLinear_apply (A : ExcursionDatum n Γ) (r : R) :
    ((pointLinear φ p).excursionOperator h hp A).asHom.hom r =
      A.β.hom.hom.toLinearMap (pointEnd φ A.V A.γ (A.α.hom.hom.toLinearMap r)) := by
  rw [RepLinear.excursionOperator_def, RepLinear.asHom_excursion, Action.coefficient_def]
  refine (annihilation_pointLinear_apply φ h hp A.V A.β _).trans
    (congrArg A.β.hom.hom.toLinearMap ?_)
  exact (pointFunctor_ρ_apply φ A.V A.γ _).trans
    (congrArg (pointEnd φ A.V A.γ) (creation_pointLinear_apply φ h hp A.V A.α r))

end PowerRepAction

end TauCeti
