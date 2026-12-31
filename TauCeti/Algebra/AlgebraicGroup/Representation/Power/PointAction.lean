/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Power.Diagonal
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.FiberFunctor
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct

/-!
# The coherent action of a homomorphism to the points of a group

Let `G` be an affine group over a commutative ring `R`, with coordinate Hopf algebra `H`, and let
`φ : Γ → G(R)` be a homomorphism from a monoid. The functors that send a representation of `G^I` to
its module, on which `I → Γ` acts through `φ`, are a coherent action of the representations of the
powers of `G` (`TauCeti.PowerRepAction`).

The construction applies to the homomorphism that underlies a Langlands parameter. There `Γ` is a
Weil group and `G` is the L-group: the semidirect product of the dual group and a finite quotient
`Q` of `Γ` that acts on it. If the action of `Q` is trivial, the dual group is sufficient. A
Langlands parameter satisfies two more conditions, which this file does not assume or use: it is
continuous, and its projection to `Q` is the quotient map of `Γ`.

The module of a representation does not change under the restriction to the diagonal `G → G^I`. So
the coherent action comes from the fibre functor of `G` by the construction
`TauCeti.DiagonalRepAction.toPowerRepAction` of the file
`TauCeti/Algebra/AlgebraicGroup/Representation/Power/Diagonal.lean`.

## Main definitions

* `MonoidHom.pointEnd`, `MonoidHom.pointRep`: the action of `I → Γ` on the module of a
  representation of `G^I`.
* `MonoidHom.pointDiagonalRepAction`: the fibre functor of `G`, with these actions.
* `MonoidHom.pointAction`: the coherent action of `φ`.

## Main results

* `MonoidHom.pointEnd_repPullbackProjective`: on a pullback along `f : I → J`, a tuple `γ` acts as
  `γ ∘ f`.
* `MonoidHom.pointEnd_apply_of_coact_eq` and
  `MonoidHom.apply_pointEnd_repPullbackProjective_of_coact_eq`: for a coaction expanded in
  products of coordinate functions, the action and its matrix coefficients after pullback
  are finite sums with one point evaluation per factor.
* `MonoidHom.pointAction_functor_ρ_apply`: in the coherent action, a tuple acts through its point of
  `G^I`.
* `MonoidHom.pointAction_pullbackIso_hom_app_apply`: the comparison for a map of finite types is the
  identity on elements.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.4](https://arxiv.org/abs/2102.13459)
-/

public section

open CategoryTheory MonoidalCategory CommHopfAlgCat TauCeti TauCeti.FGComoduleCat
open TauCeti.PowerRep Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

universe u v

namespace MonoidHom

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} {Γ : Type v} [Monoid Γ]
  (φ : Γ →* WithConv (H →ₐ[R] R))

/-! ### The action on one representation -/

section Representation

variable {I J : Type*} [Finite I] [Finite J]

/-- The linear map by which a tuple in `Γ` acts on a representation of `G^I`, through `φ`. -/
noncomputable def pointEnd (V : PowerRep R H I) (γ : I → Γ) : V.obj →ₗ[R] V.obj :=
  Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (φ.pointPower I γ)

/-- The action of a tuple is the action of its point of the power of `G`. -/
theorem pointEnd_def (V : PowerRep R H I) (γ : I → Γ) : φ.pointEnd V γ =
    Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj (φ.pointPower I γ) :=
  (rfl)

/-- On the pullback of a representation along `f : I → J`, the tuple `γ` acts as `γ ∘ f`. -/
@[simp↓]
theorem pointEnd_repPullbackProjective (f : I → J) (V : PowerRep R H I) (γ : J → Γ) (v : V.obj) :
    φ.pointEnd ((repPullbackProjective R H f).obj V) γ v = φ.pointEnd V (γ ∘ f) v := by
  rw [pointEnd_def φ V, ← mapDomain_reindex_pointPower]
  exact LinearMap.congr_fun (Comodule.basePointsRepresentation_corestrict (M := V.obj)
    (iteratedTensorProductReindex R (fun _ : J ↦ H) f).hom (φ.pointPower J γ)) v

variable (I) in
/-- The action of `I → Γ` on the module of a representation of `G^I`, through `φ`. -/
noncomputable def pointRep (V : PowerRep R H I) :
    (I → Γ) →* End ((projectiveFiberFunctor R (tensorPower R H I)).obj V) :=
  (ModuleCat.endRingEquiv
    ((projectiveFiberFunctor R (tensorPower R H I)).obj V)).symm.toMonoidHom.comp
    ((Comodule.basePointsRepresentation (R := R) (H := tensorPower R H I) V.obj).comp
      (φ.pointPower I))

/-- The linear map under the action of a tuple is `pointEnd`. -/
-- `simp↓`, here and below: `simp` otherwise first unfolds the objects in the types.
@[simp↓]
theorem pointRep_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (φ.pointRep I V γ).asHom.hom v = φ.pointEnd V γ v :=
  (rfl)

section Coefficients

variable {κ : Type*} {s : Finset κ} {t : κ → Finset I} {a : κ → I → H}

/-- Given a finite expansion of the coaction with a product of coordinate functions in
each term, the tuple acts by evaluating each function at the corresponding point. -/
theorem pointEnd_apply_of_coact_eq (V : PowerRep R H I) (γ : I → Γ) {v : V.obj}
    {x : κ → V.obj}
    (hv : Comodule.coact (R := R) (C := tensorPower R H I) v =
      ∑ k ∈ s, x k ⊗ₜ[R] (∏ i ∈ t k, (includeFactor R (fun _ : I ↦ H) i).hom (a k i))) :
    φ.pointEnd V γ v = ∑ k ∈ s, (∏ i ∈ t k, (φ (γ i)).ofConv (a k i)) • x k := by
  rw [pointEnd_def, Comodule.basePointsRepresentation_apply_eq_tensorComponent, hv, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.tensorComponent_tmul, AlgHom.toLinearMap_apply, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  refine (BialgHom.mapDomain_apply_apply (includeFactor R (fun _ : I ↦ H) i).hom
    (φ.pointPower I γ) (a k i)).symm.trans ?_
  exact
    congrArg (fun g : WithConv (H →ₐ[R] R) ↦ g.ofConv (a k i))
      (φ.mapDomain_includeFactor_pointPower γ i)

/-- Given a finite expansion of the coaction in products of coordinate functions, the
matrix coefficient after pullback along `f` evaluates the factor at `i` on the point at
`f i`. This includes fusion when several indices have the same image. -/
theorem apply_pointEnd_repPullbackProjective_of_coact_eq (f : I → J) (V : PowerRep R H I)
    (γ : J → Γ) (β : Module.Dual R V.obj) {v : V.obj} {x : κ → V.obj}
    (hv : Comodule.coact (R := R) (C := tensorPower R H I) v =
      ∑ k ∈ s, x k ⊗ₜ[R] (∏ i ∈ t k, (includeFactor R (fun _ : I ↦ H) i).hom (a k i))) :
    β (φ.pointEnd ((repPullbackProjective R H f).obj V) γ v) =
      ∑ k ∈ s, (∏ i ∈ t k, (φ (γ (f i))).ofConv (a k i)) * β (x k) := by
  rw [pointEnd_repPullbackProjective, pointEnd_apply_of_coact_eq φ V _ hv]
  simp only [map_sum, map_smul, smul_eq_mul, Function.comp_apply]

end Coefficients

end Representation

/-! ### The structure maps of the restriction to the diagonal, followed by the fibre functor -/

section Diagonal

variable {I : Type*} [Finite I]

-- In the four proofs for the structure maps, the maps of `projectiveFiberFunctor` are those of the
-- forgetful functors, which are the identity by definition.

private theorem ε_diagonal_apply (r : R) :
    (ε (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit))).hom r = r := by
  rw [Functor.LaxMonoidal.comp_ε]
  exact LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
    (repPullbackProjective_ε_hom R H fun _ : I ↦ ())).trans (repPullback_ε_toLinearMap R H _)) r

private theorem η_diagonal_apply (r : R) :
    (η (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit))).hom r = r := by
  rw [Functor.OplaxMonoidal.comp_η]
  exact LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
    (repPullbackProjective_η_hom R H fun _ : I ↦ ())).trans (repPullback_η_toLinearMap R H _)) r

private theorem μ_diagonal_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (μ (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit)) V W).hom x = x := by
  rw [Functor.LaxMonoidal.comp_μ]
  exact LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
    (repPullbackProjective_μ_hom R H (fun _ : I ↦ ()) V W)).trans
      (repPullback_μ_toLinearMap R H _ V.obj W.obj)) x

private theorem δ_diagonal_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (δ (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit)) V W).hom x = x := by
  rw [Functor.OplaxMonoidal.comp_δ]
  exact LinearMap.congr_fun ((congrArg (·.hom.toLinearMap)
    (repPullbackProjective_δ_hom R H (fun _ : I ↦ ()) V W)).trans
      (repPullback_δ_toLinearMap R H _ V.obj W.obj)) x

end Diagonal

/-! ### The coherent action -/

variable {I J : Type} [Finite I] [Finite J]

-- The next three lemmas are the fields of `pointDiagonalRepAction`. The restriction to the diagonal
-- keeps the module of a representation and the linear map of a morphism, by definition.

private theorem pointRep_naturality (γ : I → Γ) {V W : PowerRep R H I} (a : V ⟶ W) :
    (φ.pointRep I V γ).asHom ≫
        (projectiveFiberFunctor R (tensorPower R H Unit)).map ((diagonal R H I).map a) =
      (projectiveFiberFunctor R (tensorPower R H Unit)).map ((diagonal R H I).map a) ≫
        (φ.pointRep I W γ).asHom :=
  ModuleCat.hom_ext <| LinearMap.ext fun v ↦
    a.hom.hom.map_basePointsRepresentation (φ.pointPower I γ) v

private theorem pointRep_tensor (γ : I → Γ) (V W : PowerRep R H I) :
    ((φ.pointRep I V γ).asHom ⊗ₘ (φ.pointRep I W γ).asHom) ≫
        μ (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit)) V W =
      μ (diagonal R H I ⋙ projectiveFiberFunctor R (tensorPower R H Unit)) V W ≫
        (φ.pointRep I (V ⊗ W) γ).asHom := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (v : V.obj) (w : W.obj) ↦ ?_
  refine (μ_diagonal_apply V W (φ.pointEnd V γ v ⊗ₜ[R] φ.pointEnd W γ w)).trans ?_
  refine Eq.trans ?_ (congrArg (φ.pointEnd (V ⊗ W) γ) (μ_diagonal_apply V W (v ⊗ₜ[R] w))).symm
  exact (Comodule.basePointsRepresentation_tensor_tmul (R := R) (H := tensorPower R H I)
    (V := V.obj) (W := W.obj) (φ.pointPower I γ) v w).symm

private theorem pointRep_pullback (f : I → J) (γ : J → Γ) (V : PowerRep R H I) :
    (φ.pointRep J ((repPullbackProjective R H f).obj V) γ).asHom ≫
        (projectiveFiberFunctor R (tensorPower R H Unit)).map ((diagonalComp R H f).hom.app V) =
      (projectiveFiberFunctor R (tensorPower R H Unit)).map ((diagonalComp R H f).hom.app V) ≫
        (φ.pointRep I V (γ ∘ f)).asHom := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun (v : V.obj) ↦ ?_
  have h := diagonalComp_hom_app_toLinearMap R H f V
  refine (LinearMap.congr_fun h _).trans ?_
  refine (φ.pointEnd_repPullbackProjective f V γ v).trans ?_
  exact (congrArg (φ.pointEnd V (γ ∘ f)) (LinearMap.congr_fun h v)).symm

/-- The fibre functor of `G`, with the action of `I → Γ` through `φ` on the module of each
representation of `G^I`. The module of the restriction to the diagonal is the module of the
representation. -/
-- Exposed: the statements below use that the module does not change.
@[expose]
noncomputable def pointDiagonalRepAction : DiagonalRepAction R H Γ (ModuleCat.{u} R) where
  functor := projectiveFiberFunctor R (tensorPower R H Unit)
  ρ I _ V := φ.pointRep I V
  -- `by exact` hides the private lemmas in the exposed body.
  ρ_naturality I _ γ V W a := by exact φ.pointRep_naturality γ a
  ρ_tensor I _ γ V W := by exact φ.pointRep_tensor γ V W
  ρ_pullback f γ V := by exact φ.pointRep_pullback f γ V

/-- The functor of `pointDiagonalRepAction` is the fibre functor. -/
@[simp]
theorem pointDiagonalRepAction_functor :
    φ.pointDiagonalRepAction.functor = projectiveFiberFunctor R (tensorPower R H Unit) :=
  (rfl)

/-- In `pointDiagonalRepAction` a tuple acts by `pointEnd`. -/
@[simp↓]
theorem pointDiagonalRepAction_ρ_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (φ.pointDiagonalRepAction.ρ I V γ).asHom.hom v = φ.pointEnd V γ v :=
  φ.pointRep_apply V γ v

/-- **The coherent action of a homomorphism `φ : Γ → G(R)`.** The functor for `I` sends a
representation of `G^I` to its module, on which `I → Γ` acts through `φ`. -/
-- Exposed for the same reason as `pointDiagonalRepAction`.
@[expose]
noncomputable def pointAction : PowerRepAction R H Γ (ModuleCat.{u} R) :=
  φ.pointDiagonalRepAction.toPowerRepAction

variable (I) in
/-- The functors of `pointAction`. -/
@[simp]
theorem pointAction_functor :
    φ.pointAction.functor I = φ.pointDiagonalRepAction.powerFunctor I :=
  (rfl)

/-- The comparisons of `pointAction`. -/
@[simp]
theorem pointAction_pullbackIso (f : I → J) :
    φ.pointAction.pullbackIso f = φ.pointDiagonalRepAction.powerFunctorPullbackIso f :=
  (rfl)

/-- The object under a value of `pointAction` is the module of the representation. -/
@[simp↓]
theorem pointAction_functor_obj_V (V : PowerRep R H I) :
    ((φ.pointAction.functor I).obj V).V = (projectiveFiberFunctor R (tensorPower R H I)).obj V :=
  (rfl)

/-- The action on a value of `pointAction` is `pointRep`. -/
@[simp↓]
theorem pointAction_functor_obj_ρ (V : PowerRep R H I) :
    ((φ.pointAction.functor I).obj V).ρ = φ.pointRep I V :=
  (rfl)

/-- On a value of `pointAction` a tuple acts by `pointEnd`. -/
@[simp↓]
theorem pointAction_functor_ρ_apply (V : PowerRep R H I) (γ : I → Γ) (v : V.obj) :
    (((φ.pointAction.functor I).obj V).ρ γ).asHom.hom v = φ.pointEnd V γ v :=
  φ.pointRep_apply V γ v

/-- The functors of `pointAction` do not change the linear map under a morphism. -/
@[simp↓]
theorem pointAction_functor_map_apply {V W : PowerRep R H I} (a : V ⟶ W) (v : V.obj) :
    ((φ.pointAction.functor I).map a).hom.hom v = a.hom.hom.toLinearMap v :=
  (rfl)

/-- The unit map of a functor of `pointAction` is the identity on `R`. -/
@[simp↓]
theorem pointAction_functor_ε_apply (r : R) : (ε (φ.pointAction.functor I)).hom.hom r = r :=
  (congrArg (·.hom r) (φ.pointDiagonalRepAction.powerFunctor_ε_hom I)).trans (ε_diagonal_apply r)

/-- The inverse unit map of a functor of `pointAction` is the identity on `R`. -/
@[simp↓]
theorem pointAction_functor_η_apply (r : R) : (η (φ.pointAction.functor I)).hom.hom r = r :=
  (congrArg (·.hom r) (φ.pointDiagonalRepAction.powerFunctor_η_hom I)).trans (η_diagonal_apply r)

/-- The tensor map of a functor of `pointAction` is the identity on the tensor product. -/
@[simp↓]
theorem pointAction_functor_μ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (μ (φ.pointAction.functor I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (φ.pointDiagonalRepAction.powerFunctor_μ_hom I V W)).trans
    (μ_diagonal_apply V W x)

/-- The inverse tensor map of a functor of `pointAction` is the identity on the tensor product. -/
@[simp↓]
theorem pointAction_functor_δ_apply (V W : PowerRep R H I) (x : V.obj ⊗[R] W.obj) :
    (δ (φ.pointAction.functor I) V W).hom.hom x = x :=
  (congrArg (·.hom x) (φ.pointDiagonalRepAction.powerFunctor_δ_hom I V W)).trans
    (δ_diagonal_apply V W x)

/-- The comparison for a map of finite types does not change the elements of the module. -/
@[simp↓]
theorem pointAction_pullbackIso_hom_app_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((φ.pointAction.pullbackIso f).hom.app V).hom.hom v = v :=
  (congrArg (·.hom v) (φ.pointDiagonalRepAction.powerFunctorPullbackIso_hom_app_hom f V)).trans
    (LinearMap.congr_fun (diagonalComp_hom_app_toLinearMap R H f V) v)

/-- The inverse of the comparison does not change the elements of the module. -/
@[simp↓]
theorem pointAction_pullbackIso_inv_app_apply (f : I → J) (V : PowerRep R H I) (v : V.obj) :
    ((φ.pointAction.pullbackIso f).inv.app V).hom.hom v = v :=
  (congrArg (·.hom v) (φ.pointDiagonalRepAction.powerFunctorPullbackIso_inv_app_hom f V)).trans
    (LinearMap.congr_fun (diagonalComp_inv_app_toLinearMap R H f V) v)

end MonoidHom
