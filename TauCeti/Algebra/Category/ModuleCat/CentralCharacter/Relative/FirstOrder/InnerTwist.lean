/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Lift
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.InnerTwist

/-!
# Infinitesimal inner twists on strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra, and let `C(χ)` be the category of modules over `S ⊗[k] Λ` which are
discrete over `Λ` and on which `Z` acts through a character `χ : Z → S`. Let a monoid `H` act on
`S ⊗[k] Λ` by automorphisms `a h` which fix `S` and `Z` and whose inverses are coefficientwise
continuous, so that `H` acts on `C(χ)` by twists `T_h`.

Let `e` and `f` be scalars of `S` of square zero. Suppose that `a h = 1 + f • ad y` for an element
`y` of `S ⊗[k] Λ`. Multiplication by `1 + f • y` is then an isomorphism `θ : T_h M ≅ M` of modules
(`TauCeti.derivationLieAlgebra.firstOrderTwistIso`), and this file restricts it to the fibers
`C(χ)`.

A continuous derivation `D` of `Λ` gives the transport `T(D) : C(χ) ≌ C(χ')` by restriction of
scalars along `1 + e • D`, for `χ' = χ + e (χ ∘ D)`. An inner correction `b` of `D` makes it
equivariant. If `b h = -(f • D y)`, as the identity `[D, ad y] = ad (D y)` suggests, then `T(D)`
respects the isomorphisms `θ`: the triangle

```
T_h T(D) M ⟶ T(D) T_h M
        θ ↘    ↙ T(D) θ
          T(D) M
```

commutes. The same holds for the inverse of `T(D)`, for the transport functors of the coherent
equivariant lift given by a first-order cocycle, and for base change along a morphism of commutative
`k`-algebras.

The lineator in the triangle is multiplication by `1 + (e * f) • D y`. If `e * f = 0`, for instance
if `S` is an algebra of dual numbers over a field, it is the identity on elements. The case
`S = k[ε, η]`, with `e = ε` and `f = η`, sees the term of order `ε η`.

## Main definitions

* `TauCeti.derivationLieAlgebra.firstOrderFiberTwistIso`: the isomorphism `θ` on `C(χ)`.

## Main results

* `TauCeti.derivationLieAlgebra.firstOrderFiberTwistIso_zero` and
  `TauCeti.derivationLieAlgebra.firstOrderFiberTwistIso_add_hom_app`: compatibility of `θ` with the
  unitor and the associator of the twisting action.
* `leftLinearFirstOrderTransport_μₗ_hom_twistElem_of_eq_neg_smul` and
  `leftLinearFirstOrderTransport_δₗ_hom_twistElem_of_eq_neg_smul`, in the namespace
  `TauCeti.derivationLieAlgebra`: the lineators of `T(D)` are multiplication by `1 + (e * f) • D y`
  and by `1 - (e * f) • D y`.
* `leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso` and
  `inverseLeftLinear_firstOrderTransport_μₗ_comp_firstOrderFiberTwistIso`, in the same namespace:
  the commutative triangles for `T(D)` and for its inverse.
* `FirstOrderCocycle.lift_actionTransport_μₗ_comp_firstOrderFiberTwistIso`, in the same namespace:
  the triangle for the coherent lift of a first-order cocycle.
* `relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_comp_firstOrderFiberTwistIso`, in the
  namespace `CommAlgCat`: the triangle for base change.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the outer derivations of the completed enveloping algebra and the
  categories of modules with a fixed central character.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3, for the twisting action.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear
open scoped TensorProduct ModuleCat.Algebra

universe w v v₁ u₁

namespace TauCeti.derivationLieAlgebra

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  [TopologicalSpace Λ] {S : Type*} [CommRing S] [Algebra k S] {a : H →* RingAut (S ⊗[k] Λ)}
  (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : S) ⊗ₜ[k] l))
  (hS : ∀ h s, a h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  {f : S} (hf : f * f = 0)

section FiberTwistIso

variable (χ : Subalgebra.center k Λ →ₐ[k] S) (c : Discrete H) (y : S ⊗[k] Λ)
  (hy : ∀ x, a c.as x = firstOrderAlgEquiv f hf (innerDerivation S y) x)

/-- **An infinitesimal inner twist is isomorphic to the identity on the strict character fibers.**
If `c` acts on `S ⊗[k] Λ` by `1 + f • ad y`, multiplication by `1 + f • y` is an isomorphism
`T_c M ≅ M`, natural in the object `M` of the fiber of `χ`. It depends on `y`, and not only on the
derivation `ad y`. -/
noncomputable def firstOrderFiberTwistIso :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    actionLeft (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory c ≅ 𝟭 _ :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  haveI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  (relativeDiscreteCentralCharacterModules.{w} χ).actionLeftIsoId (firstOrderTwistIso hf a c y hy)

variable {χ c y}

/-- The map of modules underlying `T_c M ≅ M` is the one for all modules. -/
theorem firstOrderFiberTwistIso_hom_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderFiberTwistIso ha hS hz hf χ c y hy).hom.app M).hom =
      (firstOrderTwistIso hf a c y hy).hom.app M.obj :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  haveI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  ObjectProperty.actionLeftIsoId_hom_app_hom _ (firstOrderTwistIso hf a c y hy) M

/-- The map of modules underlying the inverse `M ≅ T_c M` is the one for all modules. -/
theorem firstOrderFiberTwistIso_inv_app_hom
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    ((firstOrderFiberTwistIso ha hS hz hf χ c y hy).inv.app M).hom =
      (firstOrderTwistIso hf a c y hy).inv.app M.obj :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  haveI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  ObjectProperty.actionLeftIsoId_inv_app_hom _ (firstOrderTwistIso hf a c y hy) M

/-- The isomorphism `T_c M ≅ M` multiplies the elements of `M` by `1 + f • y`. -/
theorem firstOrderFiberTwistIso_hom_app_hom_hom_twistElem
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    ((firstOrderFiberTwistIso ha hS hz hf χ c y hy).hom.app M).hom.hom (a.twistElem c x) =
      (1 + f • y) • x := by
  rw [firstOrderFiberTwistIso_hom_app_hom]
  exact firstOrderTwistIso_hom_app_twistElem hf hy M.obj x

/-- The inverse isomorphism `M ≅ T_c M` multiplies the elements of `M` by `1 - f • y`. -/
theorem firstOrderFiberTwistIso_inv_app_hom_hom_apply
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    ((firstOrderFiberTwistIso ha hS hz hf χ c y hy).inv.app M).hom.hom x =
      a.twistElem c ((1 - f • y) • x) := by
  rw [firstOrderFiberTwistIso_inv_app_hom]
  exact firstOrderTwistIso_inv_app_apply hf hy M.obj x

variable (χ) in
/-- At the identity of `H`, the element `0` gives the unitor of the twisting action. -/
@[simp]
theorem firstOrderFiberTwistIso_zero :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    firstOrderFiberTwistIso.{w} ha hS hz hf χ (𝟙_ (Discrete H)) 0 (by simp) =
      actionUnitNatIso (Discrete H) _ := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  refine Iso.ext <| NatTrans.ext <| funext fun M ↦ ObjectProperty.hom_ext _ ?_
  -- The unitor on the fiber has, by definition, the map of modules of the one on all modules.
  exact (firstOrderFiberTwistIso_hom_app_hom ha hS hz hf _ M).trans <|
    congrArg (fun i ↦ i.hom.app M.obj) (firstOrderTwistIso_zero hf a)

variable {c' : Discrete H} {y' : S ⊗[k] Λ}
  (hy' : ∀ x, a c'.as x = firstOrderAlgEquiv f hf (innerDerivation S y') x)

/-- **Products of infinitesimal inner twists add the elements `y`.** The isomorphism
`T_(c ⊗ c') M ≅ M` for `y + y'` is the composite `T_(c ⊗ c') M ≅ T_c T_c' M ≅ T_c M ≅ M`. -/
theorem firstOrderFiberTwistIso_add_hom_app
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    (firstOrderFiberTwistIso ha hS hz hf χ (c ⊗ c') (y + y') fun x ↦ by
        rw [Discrete.monoidal_tensorObj_as, map_mul, RingAut.mul_apply, hy', hy, map_add,
          firstOrderAlgEquiv_add, AlgEquiv.mul_apply]).hom.app M =
      (αₗ c c' M).hom ≫ c ⊴ₗ (firstOrderFiberTwistIso ha hS hz hf χ c' y' hy').hom.app M ≫
        (firstOrderFiberTwistIso ha hS hz hf χ c y hy).hom.app M :=
  ObjectProperty.hom_ext _ <| by
    have H := firstOrderTwistIso_add_hom_app hf hy hy' M.obj
    simp only [← firstOrderFiberTwistIso_hom_app_hom ha hS hz hf] at H
    -- The associator on the fiber has, by definition, the map of modules of the one on all modules.
    exact H

end FiberTwistIso

section Transport

variable {e : S} (he : e * e = 0) {D : derivationLieAlgebra k Λ}
  (hD : Continuous (D : Module.End k Λ))
  {b : H → S ⊗[k] Λ} (hb : IsInnerCorrection a (baseChange S D) b)
  {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')
  {c : Discrete H} {y : S ⊗[k] Λ}
  (hy : ∀ x, a c.as x = firstOrderAlgEquiv f hf (innerDerivation S y) x)
  (hby : b c.as = -(f • (baseChange S D : Module.End S (S ⊗[k] Λ)) y))

include hy hby in
/-- **The lineator of first-order transport at an infinitesimal inner twist** multiplies the
elements of `M` by `1 + (e * f) • D y`. -/
theorem leftLinearFirstOrderTransport_μₗ_hom_twistElem_of_eq_neg_smul
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    (μₗ (firstOrderTransport.{w} e he hD h).functor c M).hom.hom
        (a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).functor.obj M).obj) x) =
      a.twistElem c ((1 + (e * f) • (baseChange S D : Module.End S (S ⊗[k] Λ)) y) • x) := by
  rw [leftLinearFirstOrderTransport_μₗ_hom_twistElem, hby,
    smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv hy, sub_neg_eq_add]

include hy hby in
/-- **The inverse lineator of first-order transport at an infinitesimal inner twist** multiplies the
elements of `M` by `1 - (e * f) • D y`. -/
theorem leftLinearFirstOrderTransport_δₗ_hom_twistElem_of_eq_neg_smul
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    (δₗ (firstOrderTransport.{w} e he hD h).functor c M).hom.hom (a.twistElem c x) =
      a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).functor.obj M).obj)
        ((1 - (e * f) • (baseChange S D : Module.End S (S ⊗[k] Λ)) y) • x) := by
  rw [leftLinearFirstOrderTransport_δₗ_hom_twistElem, hby,
    smul_symm_apply_neg_smul_of_eq_firstOrderAlgEquiv hy, ← sub_eq_add_neg]

include hby in
/-- **First-order transport is compatible with infinitesimal inner twists.** The isomorphism
`T_c T(D) M ≅ T(D) M` is the composite of the lineator `T_c T(D) M ⟶ T(D) T_c M` with the image
under `T(D)` of the isomorphism `T_c M ≅ M`. -/
theorem leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI T := firstOrderTransport.{w} e he hD h
    μₗ T.functor c M ≫
        T.functor.map ((firstOrderFiberTwistIso ha hS hz hf χ c y hy).hom.app M) =
      (firstOrderFiberTwistIso ha hS hz hf χ' c y hy).hom.app (T.functor.obj M) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom, leftLinearFirstOrderTransport_μₗ_hom]
  have H := leftLinearRestrictScalarsFirstOrder_μₗ_comp_firstOrderTwistIso he hf hy hS hb hby M.obj
  rw [← firstOrderFiberTwistIso_hom_app_hom ha hS hz hf hy M] at H
  -- `T(D)` is by definition restriction of scalars on the underlying modules.
  exact H.trans (firstOrderFiberTwistIso_hom_app_hom ha hS hz hf hy
    ((firstOrderTransport.{w} e he hD h).functor.obj M)).symm

include hby in
/-- **The inverse of first-order transport is compatible with infinitesimal inner twists**, for its
equivariant structure `CategoryTheory.Equivalence.inverseLeftLinear`. -/
theorem inverseLeftLinear_firstOrderTransport_μₗ_comp_firstOrderFiberTwistIso
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI T := firstOrderTransport.{w} e he hD h
    letI := T.inverseLeftLinear (Discrete H)
    μₗ T.inverse c M ≫
        T.inverse.map ((firstOrderFiberTwistIso ha hS hz hf χ' c y hy).hom.app M) =
      (firstOrderFiberTwistIso ha hS hz hf χ c y hy).hom.app (T.inverse.obj M) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let T := firstOrderTransport.{w} e he hD h
  refine T.inverseLeftLinear_μₗ_comp_map ?_
  have h₁ := leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso ha hS hz hf he hD hb h
    hy hby (T.inverse.obj M)
  -- The lemmas are applied as terms, since `actionLeft _ c` and `𝟭 _` are not unfolded by `rw` in
  -- the types of the components of `firstOrderFiberTwistIso`.
  exact (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ T.counit.app M) h₁).trans
    ((firstOrderFiberTwistIso ha hS hz hf χ' c y hy).hom.naturality (T.counit.app M)).symm

end Transport

namespace FirstOrderCocycle

variable {Γ : Type u₁} [Category.{v₁} Γ] {e : S} {he : e * e = 0}
  {χ : Γ → (Subalgebra.center k Λ →ₐ[k] S)} (D : FirstOrderCocycle a e he χ) {p q : Γ} (g : p ⟶ q)
  {c : Discrete H} {y : S ⊗[k] Λ}
  (hy : ∀ x, a c.as x = firstOrderAlgEquiv f hf (innerDerivation S y) x)
  (hby : D.correction g c.as = -(f • (baseChange S (D.derivation g) : Module.End S (S ⊗[k] Λ)) y))

include hby in
/-- **Transport in the coherent lift of a first-order cocycle is compatible with infinitesimal inner
twists.** Let `D` be a first-order cocycle, let `g : p ⟶ q`, and let `c` act by `1 + f • ad y`. If
the correction of `g` at `c` is `-(f • D_g y)`, then the isomorphism `T_c M ≅ M` on the fiber of
`χ q` is obtained from the one on the fiber of `χ p` by transport along `g`. -/
theorem lift_actionTransport_μₗ_comp_firstOrderFiberTwistIso
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI T := (D.lift.{w} ha hS hz).actionTransport g
    μₗ T c M ≫ T.map ((firstOrderFiberTwistIso ha hS hz hf (χ p) c y hy).hom.app M) =
      (firstOrderFiberTwistIso ha hS hz hf (χ q) c y hy).hom.app (T.obj M) := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let := D.leftLinearTransport.{w} ha hS hz g
  have := D.isLeftLinear_liftActionTransportIso_hom.{w} ha hS hz g
  let i := D.liftActionTransportIso.{w} ha hS hz g
  -- `D.leftLinearTransport` is by definition the structure `leftLinearFirstOrderTransport` for the
  -- derivation and the correction of `g`.
  exact NatTrans.IsLeftLinear.μₗ_comp_map_eq i.inv
    ((firstOrderFiberTwistIso ha hS hz hf (χ q) c y hy).hom.naturality (i.inv.app M))
    (leftLinearFirstOrderTransport_μₗ_comp_firstOrderFiberTwistIso ha hS hz hf he _ _ _ hy hby M)

end FirstOrderCocycle

end TauCeti.derivationLieAlgebra

namespace CommAlgCat

open TauCeti TauCeti.derivationLieAlgebra

universe u' v' w'

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w'} [CommRing k] {Λ : Type v'} [Ring Λ] [Algebra k Λ]
  {R S : CommAlgCat.{u'} k} {H : Type*} [Monoid H]
  {aR : H →* RingAut (R ⊗[k] Λ)} {aS : H →* RingAut (S ⊗[k] Λ)} {g : R ⟶ S}
  (hR : ∀ h r, aR h (algebraMap R (R ⊗[k] Λ) r) = algebraMap R (R ⊗[k] Λ) r)
  (hS : ∀ h s, aS h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hg : ∀ h x, Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) (aR h x) =
    aS h (Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) x))
  {f : R} (hf : f * f = 0) {f' : S} (hf' : f' * f' = 0) (hff' : g.hom f = f')
  {c : Discrete H} {y : R ⊗[k] Λ} {y' : S ⊗[k] Λ}
  (hy : ∀ x, aR c.as x = firstOrderAlgEquiv f hf (innerDerivation R y) x)
  (hy' : ∀ x, aS c.as x = firstOrderAlgEquiv f' hf' (innerDerivation S y') x)
  (hyy' : Algebra.TensorProduct.map g.hom (AlgHom.id k Λ) y = y')

variable [TopologicalSpace Λ]
  (haR : ∀ h, IsCoefficientwiseContinuous fun l => (aR h).symm ((1 : R) ⊗ₜ[k] l))
  (hzR : ∀ h (z : Subalgebra.center k Λ), aR h ((1 : R) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  {χ : Subalgebra.center k Λ →ₐ[k] R} {ψ : Subalgebra.center k Λ →ₐ[k] S}
  (hχ : g.hom.comp χ = ψ)

include hff' hyy' in
/-- **Infinitesimal inner twists on the strict character fibers are compatible with base change.**
Let `c` act on `R ⊗[k] Λ` by `1 + f • ad y` and on `S ⊗[k] Λ` by `1 + f' • ad y'`, where `f'` and
`y'` are the images of `f` and `y`. The isomorphism `T_c (S ⊗[R] M) ≅ S ⊗[R] M` on the fiber of `ψ`
is the composite of the lineator `T_c (S ⊗[R] M) ⟶ S ⊗[R] T_c M` with the base change of the
isomorphism `T_c M ≅ M` on the fiber of `χ`. -/
theorem relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_comp_firstOrderFiberTwistIso
    (M : (relativeDiscreteCentralCharacterModules.{u'} χ).FullSubcategory) :
    letI := aR.relativeDiscreteCentralCharacterMonoidalLeftAction.{u'} χ haR hR hzR
    haveI haS h := isCoefficientwiseContinuous_symm_of_semiconj (hg h) (haR h)
    haveI hzS h (z : Subalgebra.center k Λ) := apply_one_tmul_of_semiconj hg (hzR h z)
    letI := aS.relativeDiscreteCentralCharacterMonoidalLeftAction.{u'} ψ haS hS hzS
    letI := relativeDiscreteCentralCharacterBaseChangeLeftLinear haR hR hzR hS hg hχ
    letI B := relativeDiscreteCentralCharacterBaseChange g hχ
    μₗ B c M ≫ B.map ((firstOrderFiberTwistIso haR hR hzR hf χ c y hy).hom.app M) =
      (firstOrderFiberTwistIso haS hS hzS hf' ψ c y' hy').hom.app (B.obj M) := by
  refine ObjectProperty.hom_ext _ ?_
  rw [ObjectProperty.FullSubcategory.comp_hom,
    relativeDiscreteCentralCharacterBaseChangeLeftLinear_μₗ_hom]
  have H := moduleCatBaseChangeLeftLinear_μₗ_comp_firstOrderTwistIso hR hS hg hf hf' hff' hy hy'
    hyy' M.obj
  rw [← firstOrderFiberTwistIso_hom_app_hom haR hR hzR hf hy M] at H
  -- Base change of an object of the fiber is by definition that of the underlying module.
  exact H.trans (firstOrderFiberTwistIso_hom_app_hom _ hS _ hf' hy'
    ((relativeDiscreteCentralCharacterBaseChange g hχ).obj M)).symm

end CommAlgCat
