/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Lift
public import TauCeti.Algebra.Category.ModuleCat.FirstOrderFamily.Restriction

/-!
# First-order transport does not change the reduction

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `R` be a
commutative `k`-algebra and `e ∈ R` a scalar with `e * e = 0`. For a character `χ : Z → R` let
`C(χ)` be the category of modules over `R ⊗[k] Λ` which are discrete over `Λ` and on which `Z` acts
through `χ`. A continuous derivation `D` of `Λ` gives the equivalence `T(D) : C(χ) ≌ C(χ')`, for
`χ' = χ + e (χ ∘ D)`, by restriction of scalars along `1 + e D`
(`TauCeti.derivationLieAlgebra.firstOrderTransport`).

Let `f : R ⟶ S` be a morphism with `f e = 0`. The automorphism `1 + e D` becomes the identity over
`S`, so `M` and `T(D) M` have the same reduction `S ⊗[R] M` along `f`, by `s ⊗ m ↦ s ⊗ m`. This file
shows that this identification is compatible with multiplications by elements of `R ⊗[k] Λ` which
are `1` over `S`, as in the comparison of `T(D)` with `T(D + ad b)` by `1 + e ⊗ b`, and, for the
transports of a first-order cocycle (`TauCeti.derivationLieAlgebra.FirstOrderCocycle`), with
identities and composition.

## Main definitions

* `TauCeti.derivationLieAlgebra.firstOrderTransportReductionIso`: the isomorphism of the reductions.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.transportReductionIso`: the same for the
  transports of a first-order cocycle.

## Main results

* `TauCeti.derivationLieAlgebra.map_comp_firstOrderTransportReductionIso_hom_app`: compatibility
  with multiplications by elements which reduce to `1`.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.transportReductionIso_id_hom_app` and
  `TauCeti.derivationLieAlgebra.FirstOrderCocycle.transportReductionIso_comp_hom_app`: compatibility
  with identities and composition.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the first-order deformations of modules given by outer derivations of
  the completed enveloping algebra.
-/

public section

open CategoryTheory CommAlgCat
open scoped TensorProduct ModuleCat.Algebra

universe w v u v₁ u₁ u₂

namespace TauCeti.derivationLieAlgebra

variable {k : Type w} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ]
  {R S : CommAlgCat.{u} k} {f : R ⟶ S} {e : R}

section Transport

variable {D E : derivationLieAlgebra k Λ} (he : e * e = 0) (hfe : f.hom e = 0)
  (hD : Continuous (D : Module.End k Λ)) {χ χ' : Subalgebra.center k Λ →ₐ[k] R}
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')

/-- **First-order transport does not change the reduction.** If `f e = 0`, a module `M` over
`R ⊗[k] Λ` and its restriction of scalars along `1 + e D` have the same reduction along `f`, as
discrete `Λ`-modules, by `s ⊗ m ↦ s ⊗ m`. -/
noncomputable def firstOrderTransportReductionIso :
    (firstOrderTransport.{u} e he hD h).functor ⋙
        relativeDiscreteCentralCharacterModulesInclusion.{u} χ' ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion.{u} χ ⋙ discreteReduction Λ f :=
  -- Transport, followed by the inclusion of the character fiber, is the inclusion followed by
  -- `discreteFirstOrderRestriction`, by definition.
  Functor.isoWhiskerLeft (relativeDiscreteCentralCharacterModulesInclusion.{u} χ)
    (discreteReductionRestrictionIso he hfe hD).symm

/-- The isomorphism of the reductions is the inverse of
`CommAlgCat.discreteReductionRestrictionIso`. -/
theorem firstOrderTransportReductionIso_hom_app
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    (firstOrderTransportReductionIso he hfe hD h).hom.app M =
      (discreteReductionRestrictionIso he hfe hD).inv.app
        ((relativeDiscreteCentralCharacterModulesInclusion.{u} χ).obj M) :=
  (rfl)

/-- The inverse of the isomorphism of the reductions is
`CommAlgCat.discreteReductionRestrictionIso`. -/
theorem firstOrderTransportReductionIso_inv_app
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) :
    (firstOrderTransportReductionIso he hfe hD h).inv.app M =
      (discreteReductionRestrictionIso he hfe hD).hom.app
        ((relativeDiscreteCentralCharacterModulesInclusion.{u} χ).obj M) :=
  (rfl)

/-- The isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`, where the first `m` is regarded as
an element of the transport of `M`, which has the same elements as `M`. -/
theorem firstOrderTransportReductionIso_hom_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S)
    (m : ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) :
    ((firstOrderTransportReductionIso he hfe hD h).hom.app M).hom.hom
        (moduleCatBaseChangeTmul Λ f s m) = moduleCatBaseChangeTmul Λ f s (N := M.obj) m := by
  rw [firstOrderTransportReductionIso_hom_app]
  refine (discreteReductionRestrictionIso_inv_app_hom_hom_apply he hfe hD _ _).trans ?_
  -- `m`, as an element of the restriction along `1 + e D`, is `toFirstOrderRestriction he D m`.
  exact (congrArg (fun y : (firstOrderRestriction he D).obj M.obj ↦
    ((reductionRestrictionIso he hfe D).inv.app M.obj).hom (moduleCatBaseChangeTmul Λ f s y))
      (toFirstOrderRestriction_apply he D (Y := M.obj) m).symm).trans
    (reductionRestrictionIso_inv_app_hom_tmul he hfe D M.obj s m)

/-- The inverse of the isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`. -/
theorem firstOrderTransportReductionIso_inv_app_hom_hom_tmul
    (M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory) (s : S) (m : M.obj) :
    ((firstOrderTransportReductionIso he hfe hD h).inv.app M).hom.hom
        (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s
        (N := ((firstOrderTransport.{u} e he hD h).functor.obj M).obj) m :=
  -- The transport of `M` is the restriction along `1 + e D` of `M`, by definition only, so the
  -- equations are composed as terms. As an element of it, `m` is `toFirstOrderRestriction he D m`.
  (congrArg (fun φ ↦ φ.hom.hom (moduleCatBaseChangeTmul Λ f s m))
    (firstOrderTransportReductionIso_inv_app he hfe hD h M)).trans <|
      (discreteReductionRestrictionIso_hom_app_hom_hom_apply he hfe hD _ _).trans <|
        (reductionRestrictionIso_hom_app_hom_tmul he hfe D M.obj s m).trans
          (congrArg (moduleCatBaseChangeTmul Λ f s (N := (firstOrderRestriction he D).obj M.obj))
            (toFirstOrderRestriction_apply he D m))

variable {hD h} in
/-- **Multiplication by an element which reduces to `1` induces the identity of the reductions.**
Let `φ` be a morphism between the transports of `M` along two derivations `D` and `E` which is
multiplication by an element `x` of `R ⊗[k] Λ` whose image in `S ⊗[k] Λ` is `1`, such as
`1 + e ⊗ b` (`Algebra.TensorProduct.map_one_add_tmul_of_map_eq_zero`). Under the identifications of
the reductions of the transports with that of `M`, the reduction of `φ` is the identity. -/
theorem map_comp_firstOrderTransportReductionIso_hom_app {hE : Continuous (E : Module.End k Λ)}
    {h' : (restrictCenter k Λ E).firstOrderCharacter e he χ = χ'}
    {M : (relativeDiscreteCentralCharacterModules.{u} χ).FullSubcategory}
    (φ : (firstOrderTransport.{u} e he hD h).functor.obj M ⟶
      (firstOrderTransport.{u} e he hE h').functor.obj M) {x : R ⊗[k] Λ}
    (hx : Algebra.TensorProduct.map f.hom (AlgHom.id k Λ) x = 1)
    (hφ : ∀ m : M.obj, φ.hom.hom m = x • m) :
    (relativeDiscreteCentralCharacterModulesInclusion.{u} χ' ⋙ discreteReduction Λ f).map φ ≫
        (firstOrderTransportReductionIso he hfe hE h').hom.app M =
      (firstOrderTransportReductionIso he hfe hD h).hom.app M := by
  have h₀ (s : S) (m : M.obj) :
      moduleCatBaseChangeTmul Λ f s (x • m) = moduleCatBaseChangeTmul Λ f s m := by
    rw [← tensorProductMap_smul_moduleCatBaseChangeTmul, hx, one_smul]
  refine discreteReduction_hom_ext f fun s m ↦ ?_
  -- Both sides send `s ⊗ m` to `s ⊗ m`. The transports of `M` have the elements of `M` by
  -- definition only, so the equations are composed as terms.
  refine (congrArg ((firstOrderTransportReductionIso he hfe hE h').hom.app M).hom.hom
    (discreteReduction_map_hom_hom_tmul f
      ((relativeDiscreteCentralCharacterModulesInclusion.{u} χ').map φ) s m)).trans ?_
  refine (firstOrderTransportReductionIso_hom_app_hom_hom_tmul he hfe hE h' M s _).trans ?_
  refine (congrArg (moduleCatBaseChangeTmul Λ f s (N := M.obj)) (hφ m)).trans ?_
  exact (h₀ s m).trans
    (firstOrderTransportReductionIso_hom_app_hom_hom_tmul he hfe hD h M s m).symm

end Transport

namespace FirstOrderCocycle

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H] {a : H →* RingAut (R ⊗[k] Λ)}
  {he : e * e = 0} {χ : Γ → (Subalgebra.center k Λ →ₐ[k] R)} (D : FirstOrderCocycle a e he χ)
  (hfe : f.hom e = 0)

/-- **The transports of a first-order cocycle do not change the reductions** along a morphism `f`
with `f e = 0`. -/
noncomputable def transportReductionIso {p q : Γ} (g : p ⟶ q) :
    (D.transport.{u} g).functor ⋙
        relativeDiscreteCentralCharacterModulesInclusion.{u} (χ q) ⋙ discreteReduction Λ f ≅
      relativeDiscreteCentralCharacterModulesInclusion.{u} (χ p) ⋙ discreteReduction Λ f :=
  firstOrderTransportReductionIso he hfe (D.continuous_derivation g) (D.firstOrderCharacter_eq g)

/-- The isomorphism of the reductions for the transport of a cocycle along `g` is the one for
first-order transport along the derivation of `g`. -/
theorem transportReductionIso_eq {p q : Γ} (g : p ⟶ q) :
    D.transportReductionIso hfe g =
      firstOrderTransportReductionIso (D := D.derivation g) (χ := χ p) (χ' := χ q) he hfe
        (D.continuous_derivation g) (D.firstOrderCharacter_eq g) :=
  (rfl)

/-- The isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`, where the first `m` is regarded as
an element of the transport of `M`, which has the same elements as `M`. -/
theorem transportReductionIso_hom_app_hom_hom_tmul {p q : Γ} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ p)).FullSubcategory) (s : S)
    (m : ((D.transport.{u} g).functor.obj M).obj) :
    ((D.transportReductionIso hfe g).hom.app M).hom.hom (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (N := M.obj) m := by
  rw [transportReductionIso_eq]
  exact firstOrderTransportReductionIso_hom_app_hom_hom_tmul he hfe _ _ M s m

/-- The inverse of the isomorphism of the reductions sends `s ⊗ m` to `s ⊗ m`. -/
theorem transportReductionIso_inv_app_hom_hom_tmul {p q : Γ} (g : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ p)).FullSubcategory) (s : S) (m : M.obj) :
    ((D.transportReductionIso hfe g).inv.app M).hom.hom (moduleCatBaseChangeTmul Λ f s m) =
      moduleCatBaseChangeTmul Λ f s (N := ((D.transport.{u} g).functor.obj M).obj) m := by
  rw [transportReductionIso_eq]
  exact firstOrderTransportReductionIso_inv_app_hom_hom_tmul he hfe _ _ M s m

/-- At an identity, the isomorphism of the reductions is the reduction of the unit isomorphism of
transport. -/
theorem transportReductionIso_id_hom_app (p : Γ)
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ p)).FullSubcategory) :
    (D.transportReductionIso hfe (𝟙 p)).hom.app M =
      (relativeDiscreteCentralCharacterModulesInclusion.{u} (χ p) ⋙ discreteReduction Λ f).map
        ((D.transportId p).hom.app M) := by
  refine discreteReduction_hom_ext f fun s m ↦ ?_
  -- Both sides send `s ⊗ m` to `s ⊗ m`. The transport of `M` has the elements of `M` by definition
  -- only, so the equations are composed as terms.
  refine (D.transportReductionIso_hom_app_hom_hom_tmul hfe (𝟙 p) M s m).trans ?_
  exact ((discreteReduction_map_hom_hom_tmul f
    ((relativeDiscreteCentralCharacterModulesInclusion.{u} (χ p)).map
      ((D.transportId p).hom.app M)) s m).trans
        (congrArg (moduleCatBaseChangeTmul Λ f s (N := M.obj))
          (D.transportId_hom_app_hom_hom_apply p M m))).symm

/-- The isomorphisms of the reductions are compatible with composition of arrows, along the
composition isomorphisms of transport. -/
theorem transportReductionIso_comp_hom_app {p q r : Γ} (g : p ⟶ q) (g' : q ⟶ r) (gg' : p ⟶ r)
    (hgg' : g ≫ g' = gg')
    (M : (relativeDiscreteCentralCharacterModules.{u} (χ p)).FullSubcategory) :
    (relativeDiscreteCentralCharacterModulesInclusion.{u} (χ r) ⋙ discreteReduction Λ f).map
          ((D.transportComp g g' gg' hgg').hom.app M) ≫
        (D.transportReductionIso hfe gg').hom.app M =
      (D.transportReductionIso hfe g').hom.app ((D.transport g).functor.obj M) ≫
        (D.transportReductionIso hfe g).hom.app M := by
  refine discreteReduction_hom_ext f fun s m ↦ ?_
  -- Both sides send `s ⊗ m` to `s ⊗ m`. The transports of `M` have the elements of `M` by
  -- definition only, so the equations are composed as terms.
  have h₁ := (discreteReduction_map_hom_hom_tmul f
    ((relativeDiscreteCentralCharacterModulesInclusion.{u} (χ r)).map
      ((D.transportComp g g' gg' hgg').hom.app M)) s m).trans
        (congrArg (moduleCatBaseChangeTmul Λ f s (N := ((D.transport gg').functor.obj M).obj))
          (D.transportComp_hom_app_hom_hom_apply g g' gg' hgg' M m))
  have h₂ := D.transportReductionIso_hom_app_hom_hom_tmul hfe g' ((D.transport g).functor.obj M) s m
  refine (congrArg ((D.transportReductionIso hfe gg').hom.app M).hom.hom h₁).trans ?_
  refine (D.transportReductionIso_hom_app_hom_hom_tmul hfe gg' M s m).trans ?_
  refine Eq.symm ((congrArg ((D.transportReductionIso hfe g).hom.app M).hom.hom h₂).trans ?_)
  exact D.transportReductionIso_hom_app_hom_hom_tmul hfe g M s m

end FirstOrderCocycle

end TauCeti.derivationLieAlgebra
