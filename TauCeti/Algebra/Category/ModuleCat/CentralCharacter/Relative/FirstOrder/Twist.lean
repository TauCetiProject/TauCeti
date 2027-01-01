/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Basic
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Twist
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Twist

/-!
# Equivariance of first-order transport between strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra and `e ∈ S` a scalar with `e * e = 0`. A continuous derivation `D` of `Λ`
gives the equivalence `T(D) : C(χ) ≌ C(χ')` between the fibers of the characters `χ : Z → S` and
`χ' = χ + e (χ ∘ D)`, by restriction of scalars along `1 + e D`
(`TauCeti.derivationLieAlgebra.firstOrderTransport`).

Let a monoid `H` act on `S ⊗[k] Λ` by automorphisms `a h` which fix `S` and `Z` and whose inverses
are coefficientwise continuous. Then `H` acts on each fiber, by twisting. The derivation `D` need
not commute with `H`. Let `b` be an inner correction of `D`
(`TauCeti.derivationLieAlgebra.IsInnerCorrection`), so that
`a h ∘ D ∘ (a h)⁻¹ = D + ad (b h)` and `b (g * h) = b g + a g (b h)`. This file shows that `T(D)` is
then an `H`-equivariant equivalence: its lineators `T_h (T(D) M) ≅ T(D) (T_h M)`, for the twists
`T_h`, are multiplication by `1 - e (a h)⁻¹ (b h)`, and those of its inverse are multiplication by
`1 + e (a h)⁻¹ (b h)`. The unit and the counit of the equivalence are equivariant by
`CategoryTheory.Equivalence.isLeftLinear_unit` and `CategoryTheory.Equivalence.isLeftLinear_counit`.
The comparisons of `T(0)` with the identity, of `T(D + E)` with `T(D)` followed by
`T(E)`, and of `T(D)` with `T(D + ad c)` are equivariant too, for the corrections `0`, `b + b'` and
`b h + (a h c - c)`. So is the comparison of `T(D)` with `T(E)` for derivations and corrections
which act in the same way on the fiber of `χ`, up to `e`.

The equivariant structure depends on `b`, and not only on the derivations `ad (b h)`.

## Main definitions

* `TauCeti.derivationLieAlgebra.leftLinearFirstOrderTransport`: the equivariant structure on `T(D)`
  given by an inner correction of `D`. The one on the inverse is
  `CategoryTheory.Equivalence.inverseLeftLinear`.

## Main results

* `leftLinearFirstOrderTransport_μₗ_hom_twistElem`, `leftLinearFirstOrderTransport_δₗ_hom_twistElem`
  and their versions `inverseLeftLinear_firstOrderTransport_μₗ_hom_twistElem` and
  `inverseLeftLinear_firstOrderTransport_δₗ_hom_twistElem` for the inverse, in the namespace
  `TauCeti.derivationLieAlgebra`: the formulas for the lineators.
* `inverseLeftLinear_firstOrderTransport_μₗ_hom` and
  `inverseLeftLinear_firstOrderTransport_δₗ_hom`, in the same namespace: the lineators of the
  inverse are those of restriction of scalars along `1 - e D`.
* `isLeftLinear_firstOrderTransportZero_hom`, `isLeftLinear_firstOrderTransportAdd_hom`,
  `isLeftLinear_firstOrderTransportInnerIso_hom` and
  `isLeftLinear_firstOrderTransportIsoOfSMulEq_hom`, in the same namespace: the comparisons are
  equivariant.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  with the action of the loop group.
* Edward Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103, Cambridge University Press, 2007, §1.3, for the twisting action.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear
open scoped TensorProduct ModuleCat.Algebra

universe w v

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Type*} [Monoid H] {k : Type*} [CommRing k] {Λ : Type v} [Ring Λ] [Algebra k Λ]
  [TopologicalSpace Λ] {S : Type*} [CommRing S] [Algebra k S] {a : H →* RingAut (S ⊗[k] Λ)}
  (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : S) ⊗ₜ[k] l))
  (hS : ∀ h s, a h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))
  {e : S} (he : e * e = 0) {D E : derivationLieAlgebra k Λ}
  (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  {b b' b'' : H → S ⊗[k] Λ} (hb : IsInnerCorrection a (baseChange S D) b)
  (hb' : IsInnerCorrection a (baseChange S E) b')
  {χ χ' χ'' : Subalgebra.center k Λ →ₐ[k] S}
  (h : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ')

/-- **First-order transport is equivariant.** Let `b` be an inner correction of the extension of `D`
to `S ⊗[k] Λ`, for the action `a` of `H`. Then the transport `T(D) : C(χ) ≌ C(χ')` commutes
coherently with the twists by `H`. The lineators are those of
`TauCeti.derivationLieAlgebra.leftLinearRestrictScalarsFirstOrder`. -/
@[instance_reducible]
noncomputable def leftLinearFirstOrderTransport :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    (firstOrderTransport.{w} e he hD h).functor.LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  letI := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  -- The functor is by definition the lift of the restriction of scalars to the fiber of `χ'`.
  ObjectProperty.leftLinearLift _ ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙
    ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom) _

/-- The lax lineators of first-order transport are those of restriction of scalars. -/
@[simp]
theorem leftLinearFirstOrderTransport_μₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
    (μₗ (firstOrderTransport.{w} e he hD h).functor c M).hom =
      μₗ (ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom) c
        M.obj := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  -- The transport is by definition the lift of `ι ⋙ restrictScalars` to the fiber of `χ'`. The goal
  -- is not stated for this lift, so the lemma on its lineators applies up to unfolding and not by
  -- `rw`. The inclusion `ι` of the fiber of `χ` has identity lineators.
  refine (ObjectProperty.lift_μₗ_hom _ ((relativeDiscreteCentralCharacterModules χ).ι ⋙
    ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom) _
      c M).trans ?_
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ]
  simp

/-- The oplax lineators of first-order transport are those of restriction of scalars. -/
@[simp]
theorem leftLinearFirstOrderTransport_δₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
    (δₗ (firstOrderTransport.{w} e he hD h).functor c M).hom =
      δₗ (ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom) c
        M.obj := by
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  -- As for the lax lineators, the transport is by definition the lift of `ι ⋙ restrictScalars`.
  refine (ObjectProperty.lift_δₗ_hom _ ((relativeDiscreteCentralCharacterModules χ).ι ⋙
    ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom) _
      c M).trans ?_
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ]
  simp

/-- The lax lineator `T_h (T(D) M) ⟶ T(D) (T_h M)` multiplies the elements of `M` by
`1 - e (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearFirstOrderTransport_μₗ_hom_twistElem (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    (μₗ (firstOrderTransport.{w} e he hD h).functor c M).hom.hom
        (a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).functor.obj M).obj) x) =
      a.twistElem c ((1 - e • (a c.as).symm (b c.as)) • x) := by
  rw [leftLinearFirstOrderTransport_μₗ_hom]
  -- The twists and the transport of `M` in the fibers are by definition those of `M.obj`.
  exact leftLinearRestrictScalarsFirstOrder_μₗ_twistElem he hS hb c M.obj x

/-- The oplax lineator `T(D) (T_h M) ⟶ T_h (T(D) M)` multiplies the elements of `M` by
`1 + e (a h)⁻¹ (b h)`. -/
@[simp↓]
theorem leftLinearFirstOrderTransport_δₗ_hom_twistElem (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    (δₗ (firstOrderTransport.{w} e he hD h).functor c M).hom.hom (a.twistElem c x) =
      a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).functor.obj M).obj)
        ((1 + e • (a c.as).symm (b c.as)) • x) := by
  rw [leftLinearFirstOrderTransport_δₗ_hom]
  -- The twists and the transport of `M` in the fibers are by definition those of `M.obj`.
  exact leftLinearRestrictScalarsFirstOrder_δₗ_twistElem he hS hb c M.obj x

/-- An element of `S ⊗[k] Λ` which `1 - e D` fixes acts on the inverse transport of a module as on
the module. -/
private theorem smul_firstOrderTransport_inverse {r : S ⊗[k] Λ}
    (hr : (firstOrderAlgEquiv e he (baseChange S D)).symm r = r)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) (x : M.obj) :
    r • (show ((firstOrderTransport.{w} e he hD h).inverse.obj M).obj from x) = r • x :=
  -- The module underlying the inverse transport is by definition the restriction of scalars.
  (ModuleCat.restrictScalars.smul_def
    (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom _ _).trans (congrArg (· • x) hr)

/-- The inverse equivalence, restriction along `1 - e D`, with the equivariant structure
`CategoryTheory.Equivalence.inverseLeftLinear`, has the lax lineators given by multiplication by
`1 + e (a g)⁻¹ (b g)`. -/
@[simp↓]
theorem inverseLeftLinear_firstOrderTransport_μₗ_hom_twistElem (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
    (μₗ (firstOrderTransport.{w} e he hD h).inverse c M).hom.hom
        (a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).inverse.obj M).obj) x) =
      a.twistElem c ((1 + e • (a c.as).symm (b c.as)) • x) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let T := firstOrderTransport.{w} e he hD h
  -- The lineator is the composite of the unit, of the oplax lineator `δ` of `T(D)` and of the twist
  -- `κ` of the counit. The inverse transport does not change the underlying maps.
  rw [Equivalence.inverseLeftLinear_μₗ, ObjectProperty.FullSubcategory.comp_hom,
    firstOrderTransport_inverse_map_hom, ObjectProperty.FullSubcategory.comp_hom]
  let δ := (δₗ T.functor c (T.inverse.obj M)).hom
  let κ := (c ⊴ₗ T.counit.app M).hom
  have hη := firstOrderTransport_unitIso_hom_app_hom_hom_apply e he hD h (c ⊙ₗ T.inverse.obj M)
    (a.twistElem c (X := (T.inverse.obj M).obj) x)
  have hδ := leftLinearFirstOrderTransport_δₗ_hom_twistElem.{w} ha hS hz he hD hb h c
    (T.inverse.obj M) x
  have hκ (y : M.obj) : κ.hom (a.twistElem c
      (X := (T.functor.obj (T.inverse.obj M)).obj) y) = a.twistElem c y :=
    (a.actionHomRight_hom_twistElem c (T.counit.app M).hom y).trans <|
      congrArg (a.twistElem c) (firstOrderTransport_counitIso_hom_app_hom_hom_apply e he hD h M y)
  -- The factors are evaluated one after the other. The lemmas are applied as terms, since `rw` does
  -- not identify the underlying types of a module and of its restriction of scalars.
  exact (congrArg (fun y ↦ κ.hom (δ.hom y)) hη).trans <| (congrArg κ.hom hδ).trans <|
    (hκ _).trans <| congrArg (a.twistElem c) <| smul_firstOrderTransport_inverse he hD h
      (by rw [map_add, map_one, firstOrderAlgEquiv_symm_apply_smul]) M x

/-- The lax lineators of the inverse equivalence, with the equivariant structure
`CategoryTheory.Equivalence.inverseLeftLinear`, are those of restriction of scalars along
`1 - e D`. -/
@[simp]
theorem inverseLeftLinear_firstOrderTransport_μₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearInverseRestrictScalarsFirstOrder.{w} he hS hb
    (μₗ (firstOrderTransport.{w} e he hD h).inverse c M).hom =
      μₗ (ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom)
        c M.obj := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := leftLinearInverseRestrictScalarsFirstOrder.{w} he hS hb
  -- Twisting does not change the elements of a module, so the values on `a.twistElem c x` suffice.
  exact ModuleCat.hom_ext <| LinearMap.ext fun (x : M.obj) ↦
    (inverseLeftLinear_firstOrderTransport_μₗ_hom_twistElem ha hS hz he hD hb h c M x).trans
      (leftLinearInverseRestrictScalarsFirstOrder_μₗ_twistElem he hS hb c M.obj x).symm

/-- The oplax lineators of the inverse equivalence, with the equivariant structure
`CategoryTheory.Equivalence.inverseLeftLinear`, are multiplication by `1 - e (a g)⁻¹ (b g)`. -/
@[simp↓]
theorem inverseLeftLinear_firstOrderTransport_δₗ_hom_twistElem (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
    (δₗ (firstOrderTransport.{w} e he hD h).inverse c M).hom.hom (a.twistElem c x) =
      a.twistElem c (X := ((firstOrderTransport.{w} e he hD h).inverse.obj M).obj)
        ((1 - e • (a c.as).symm (b c.as)) • x) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let T := firstOrderTransport.{w} e he hD h
  -- The lineator is the composite of the twist of the inverse counit, of the lax lineator `μ` of
  -- `T(D)` and of the inverse unit `η`. The inverse transport does not change the underlying maps.
  rw [Equivalence.inverseLeftLinear_δₗ, ObjectProperty.FullSubcategory.comp_hom,
    firstOrderTransport_inverse_map_hom, ObjectProperty.FullSubcategory.comp_hom]
  let μ := (μₗ T.functor c (T.inverse.obj M)).hom
  let η := (T.unitInv.app (c ⊙ₗ T.inverse.obj M)).hom
  have hκ : (c ⊴ₗ T.counitInv.app M).hom.hom (a.twistElem c x) =
      a.twistElem c (X := (T.functor.obj (T.inverse.obj M)).obj) x :=
    (a.actionHomRight_hom_twistElem c (T.counitInv.app M).hom x).trans <|
      congrArg (a.twistElem c) (firstOrderTransport_counitIso_inv_app_hom_hom_apply e he hD h M x)
  have hμ := leftLinearFirstOrderTransport_μₗ_hom_twistElem.{w} ha hS hz he hD hb h c
    (T.inverse.obj M) x
  have hη := firstOrderTransport_unitIso_inv_app_hom_hom_apply e he hD h (c ⊙ₗ T.inverse.obj M)
  -- As for the lax lineators, the factors are evaluated one after the other, by terms.
  exact (congrArg (fun y ↦ η.hom (μ.hom y)) hκ).trans <| (congrArg η.hom hμ).trans <|
    (hη _).trans <| congrArg (a.twistElem c) <| smul_firstOrderTransport_inverse he hD h
      (by rw [map_sub, map_one, firstOrderAlgEquiv_symm_apply_smul]) M x

/-- The oplax lineators of the inverse equivalence, with the equivariant structure
`CategoryTheory.Equivalence.inverseLeftLinear`, are those of restriction of scalars along
`1 - e D`. -/
@[simp]
theorem inverseLeftLinear_firstOrderTransport_δₗ_hom (c : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ').FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearInverseRestrictScalarsFirstOrder.{w} he hS hb
    (δₗ (firstOrderTransport.{w} e he hD h).inverse c M).hom =
      δₗ (ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom)
        c M.obj := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let := (firstOrderTransport.{w} e he hD h).inverseLeftLinear (Discrete H)
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := leftLinearInverseRestrictScalarsFirstOrder.{w} he hS hb
  -- As for the lax lineators, the values on `a.twistElem c x` suffice.
  exact ModuleCat.hom_ext <| LinearMap.ext fun (x : M.obj) ↦
    (inverseLeftLinear_firstOrderTransport_δₗ_hom_twistElem ha hS hz he hD hb h c M x).trans
      (leftLinearInverseRestrictScalarsFirstOrder_δₗ_twistElem he hS hb c M.obj x).symm

/-- **Changing the derivation by an inner derivation.** If `E = D + ad c`, multiplication by
`1 + e ⊗ c` is an equivariant isomorphism from the transport along `D`, with the correction `b`, to
the transport along `E`, with the correction `b' g = b g + (a g (1 ⊗ c) - 1 ⊗ c)`. -/
theorem isLeftLinear_firstOrderTransportInnerIso_hom (c : Λ) (hc : E = D + innerDerivation k c)
    (hbb' : ∀ g, b' g = b g + (a g (1 ⊗ₜ[k] c) - 1 ⊗ₜ[k] c)) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb'
      (show (restrictCenter k Λ E).firstOrderCharacter e he χ = χ' by
        rw [hc, restrictCenter_add_innerDerivation, h])
    NatTrans.IsLeftLinear (firstOrderTransportInnerIso.{w} e he hD hE h c hc).hom (Discrete H) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb'
      (show (restrictCenter k Λ E).firstOrderCharacter e he χ = χ' by
        rw [hc, restrictCenter_add_innerDerivation, h])
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb'
  have := isLeftLinear_firstOrderRestrictionInnerIso_hom.{w} he hS hb hb' (1 ⊗ₜ[k] c)
    (baseChange_eq_add_innerDerivation S hc) hbb'
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  -- The transports are by definition the lifts of the restrictions of scalars to the fibers.
  exact ObjectProperty.isLeftLinear_of_hom_app
    (F := ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom)
    (G := ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom)
    (firstOrderRestrictionInnerIso he (1 ⊗ₜ[k] c) (baseChange_eq_add_innerDerivation S hc)).hom
    (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he hD hb h)
    (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he hE hb' _)
    (firstOrderTransportInnerIso_hom_app_hom e he c hc)

include ha hS hz in
/-- If `e x` and `e y` act in the same way on the modules in `C(χ)`, so do `e (a g)⁻¹ x` and
`e (a g)⁻¹ y`: these are the actions of `e x` and `e y` on the twists by `g`. -/
private theorem smul_symm_apply_congr {x y : S ⊗[k] Λ}
    (hxy : ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
      ∀ m : M, (e • x) • m = (e • y) • m) (g : H) {M : ModuleCat.{w} (S ⊗[k] Λ)}
    (hM : relativeDiscreteCentralCharacterModules χ M) (m : M) :
    (e • (a g).symm x) • m = (e • (a g).symm y) • m := by
  have hsymm (z : S ⊗[k] Λ) : (a g).symm (e • z) = e • (a g).symm z := by
    rw [RingEquiv.symm_apply_eq, Algebra.smul_def, Algebra.smul_def, map_mul, hS,
      RingEquiv.apply_symm_apply]
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  have key := hxy _ (ObjectProperty.IsStableUnderLeftAction.prop_actionObj (⟨g⟩ : Discrete H) M hM)
    (a.twistElem ⟨g⟩ m)
  rw [a.smul_twistElem, a.smul_twistElem, hsymm, hsymm] at key
  -- `a.twistElem c x` is `x`, viewed in the twist, so `key` is the goal up to unfolding.
  exact key

/-- **Derivations with the same operators.** If `e ⊗ D l` and `e ⊗ E l` act in the same way on the
modules in `C(χ)`, and so do `e (b g)` and `e (b' g)`, then the identity of the underlying modules
is an equivariant isomorphism from the transport along `D`, with the correction `b`, to the
transport along `E`, with the correction `b'`. -/
theorem isLeftLinear_firstOrderTransportIsoOfSMulEq_hom
    (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ = χ')
    (hDE : ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
      ∀ (l : Λ) (m : M),
        (e ⊗ₜ[k] (D : Module.End k Λ) l) • m = (e ⊗ₜ[k] (E : Module.End k Λ) l) • m)
    (hbb' : ∀ g, ∀ M : ModuleCat.{w} (S ⊗[k] Λ), relativeDiscreteCentralCharacterModules χ M →
      ∀ m : M, (e • b g) • m = (e • b' g) • m) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb' h'
    NatTrans.IsLeftLinear (firstOrderTransportIsoOfSMulEq.{w} e he hD hE h h' hDE).hom
      (Discrete H) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb' h'
  let i := firstOrderTransportIsoOfSMulEq.{w} e he hD hE h h' hDE
  -- Both composites send `x` to `(1 - e (a c)⁻¹ (b c)) x`, by the formulas for the factors. These
  -- are applied as terms, since `rw` does not identify the underlying types of a module and its
  -- twists.
  refine ⟨fun c M ↦ ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_⟩
  have hi (N : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (y : N.obj) :
      (i.hom.app N).hom.hom y = y :=
    firstOrderTransportIsoOfSMulEq_hom_app_hom_hom_apply e he hD hE h h' hDE N y
  have hμ := leftLinearFirstOrderTransport_μₗ_hom_twistElem.{w} ha hS hz he hD hb h c M x
  have hμ' := leftLinearFirstOrderTransport_μₗ_hom_twistElem.{w} ha hS hz he hE hb' h' c M x
  have key : (1 - e • (a c.as).symm (b c.as)) • (show M.obj from x) =
      (1 - e • (a c.as).symm (b' c.as)) • (show M.obj from x) := by
    rw [sub_smul, sub_smul, smul_symm_apply_congr ha hS hz (hbb' c.as) c.as M.property]
  exact (congrArg (i.hom.app (c ⊙ₗ M)).hom.hom hμ).trans <| (hi (c ⊙ₗ M) _).trans <|
    (congrArg (a.twistElem c) key).trans <| hμ'.symm.trans <|
    congrArg (μₗ (firstOrderTransport.{w} e he hE h').functor c M).hom.hom
      ((a.actionHomRight_hom_twistElem c (i.hom.app M).hom x).trans
        (congrArg (a.twistElem c) (hi M x))).symm

/-- **Transport along the zero derivation** with the zero correction is the identity functor of the
fiber, as an equivariant functor. -/
theorem isLeftLinear_firstOrderTransportZero_hom {b₀ : H → S ⊗[k] Λ}
    (hb₀ : IsInnerCorrection a (baseChange S (0 : derivationLieAlgebra k Λ)) b₀)
    (h₀ : ∀ g, b₀ g = 0) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := leftLinearFirstOrderTransport.{w} (χ := χ) (χ' := χ) ha hS hz he continuous_const hb₀
      (by rw [map_zero, Derivation.firstOrderCharacter_zero])
    NatTrans.IsLeftLinear (firstOrderTransportZero.{w} e he χ).hom (Discrete H) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := leftLinearFirstOrderTransport.{w} (χ := χ) (χ' := χ) ha hS hz he continuous_const hb₀
      (by rw [map_zero, Derivation.firstOrderCharacter_zero])
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb₀
  have hid : (firstOrderAlgEquiv e he (baseChange S (0 : derivationLieAlgebra k Λ))).toRingHom =
      RingHom.id _ :=
    RingHom.ext fun x ↦ by simp
  have := isLeftLinear_restrictScalarsId'_firstOrderAlgEquiv_hom.{w} he hS hb₀ h₀ hid
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  -- The transport is by definition the lift of the restriction of scalars to the fiber, and the
  -- identity of the fiber is the lift of the identity. Both identities have identity lineators.
  exact ObjectProperty.isLeftLinear_of_hom_app (ModuleCat.restrictScalarsId' _ hid).hom
    (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he continuous_const hb₀ _) (fun _ _ ↦ rfl)
    (firstOrderTransportZero_hom_app_hom e he hid)

/-- **Transport along a sum of derivations** `D + E`, with the correction `b + b'`, is transport
along `D` followed by transport along `E`, as an equivariant functor. -/
theorem isLeftLinear_firstOrderTransportAdd_hom
    (hDE : Continuous ((D + E : derivationLieAlgebra k Λ) : Module.End k Λ))
    (hb'' : IsInnerCorrection a (baseChange S (D + E)) b'') (hadd : ∀ g, b'' g = b g + b' g)
    (h' : (restrictCenter k Λ E).firstOrderCharacter e he χ' = χ'') :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ'' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb' h'
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hDE hb''
      (show (restrictCenter k Λ (D + E)).firstOrderCharacter e he χ = χ'' by
        rw [map_add, Derivation.firstOrderCharacter_add, h, h'])
    NatTrans.IsLeftLinear (firstOrderTransportAdd.{w} e he hD hE hDE h h').hom (Discrete H) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ'' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hE hb' h'
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hDE hb''
      (show (restrictCenter k Λ (D + E)).firstOrderCharacter e he χ = χ'' by
        rw [map_add, Derivation.firstOrderCharacter_add, h, h'])
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb'
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb''
  have hcomp : (firstOrderAlgEquiv e he (baseChange S (D + E))).toRingHom =
      (firstOrderAlgEquiv e he (baseChange S D)).toRingHom.comp
        (firstOrderAlgEquiv e he (baseChange S E)).toRingHom :=
    RingHom.ext fun x ↦ by simp [firstOrderAlgEquiv_add, AlgEquiv.mul_apply]
  have := isLeftLinear_restrictScalarsComp'_firstOrderAlgEquiv_hom.{w} he hS hb hb' hb'' hadd hcomp
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ'' ha hS hz
  -- The transports are by definition the lifts of the restrictions of scalars to the fibers.
  exact ObjectProperty.isLeftLinear_of_hom_app
    (F := ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S (D + E))).toRingHom)
    (ModuleCat.restrictScalarsComp' _ _ _ hcomp).hom
    (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he hDE hb'' _)
    (ObjectProperty.lift_comp_lift_μₗ_hom
      (F := ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S D)).toRingHom)
      (K := ModuleCat.restrictScalars (firstOrderAlgEquiv e he (baseChange S E)).toRingHom)
      (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he hD hb h)
      (leftLinearFirstOrderTransport_μₗ_hom ha hS hz he hE hb' h'))
    (firstOrderTransportAdd_hom_app_hom e he hD hE hDE h h' · hcomp)

end TauCeti.derivationLieAlgebra
