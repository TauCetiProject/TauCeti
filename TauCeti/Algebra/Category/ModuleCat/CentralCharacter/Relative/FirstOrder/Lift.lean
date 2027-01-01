/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Twist
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Pullback.LeftLinear
import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.Comparison

/-!
# Coherent systems of first-order transports

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra and `e ∈ S` a scalar with `e * e = 0`. For a character `χ : Z → S` let
`C(χ)` be the category of modules over `S ⊗[k] Λ` which are discrete over `Λ` and on which `Z` acts
through `χ`. A continuous derivation `D` of `Λ` gives the equivalence `T(D) : C(χ) ≌ C(χ')`, for
`χ' = χ + e (χ ∘ D)`, by restriction of scalars along `1 + e D`. If a monoid `H` acts on `S ⊗[k] Λ`
by automorphisms `a h` which fix `S` and `Z`, elements `b h` with `[a h, D] = ad (b h) ∘ a h`, up to
base change to `S`, and with the 1-cocycle law `b (g * h) = b g + a g (b h)` make `T(D)` equivariant
for the twists.

This file treats these equivalences in families. Let `χ_p` be characters indexed by the objects of a
category `Γ`. A *first-order cocycle* (`TauCeti.derivationLieAlgebra.FirstOrderCocycle`) consists of
a derivation `D_f` and elements `b_f h`, for each arrow `f : p ⟶ q` of `Γ`, which are additive for
composition and such that `χ_q = χ_p + e (χ_p ∘ D_f)`. The transports `T(D_f)` then form a coherent
equivariant lift of the categories `C(χ_p)` with their actions of `H`: a functor for each arrow,
with associative and unital isomorphisms `T(D_g) ∘ T(D_f) ≅ T(D_{f ≫ g})` which commute with the
twists. All these isomorphisms are the identity on elements.

Additivity on the nose is a strong condition. Derivations which are only prescribed up to inner
derivations satisfy it up to isomorphism, and the resulting transports are compared by
multiplications by `1 + e ⊗ b`, which need not be coherent.

## Main definitions

* `TauCeti.derivationLieAlgebra.FirstOrderCocycle`: additive systems of derivations and corrections.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.lift`: the equivariant lift.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.liftActionTransportIso`: transport in this lift
  along `f` is `T(D_f)`, as an equivariant functor, compatibly with identities and composition.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.homTransportIso`: a morphism from any equivariant
  lift to this one identifies transport along `f` in that lift with `T(D_f)`, in the same way.
* `TauCeti.derivationLieAlgebra.FirstOrderCocycle.pullbackHomTransportIso`: a morphism from the
  pullback of an equivariant lift along a functor `ψ` to this one identifies transport along `ψ f`
  in that lift with `T(D_f)`, in the same way.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006, §7.4, for the self-extensions given by outer derivations of the completed
  enveloping algebra.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped TensorProduct ModuleCat.Algebra

universe w v v₁ u₁ u₂

namespace TauCeti.derivationLieAlgebra

-- The Lie bracket of derivations is the commutator of endomorphisms.
attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H] {k : Type*} [CommRing k]
  {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ] {S : Type*} [CommRing S] [Algebra k S]

/-- **First-order cocycles.** For characters `χ p : Z → S` of the center `Z` of `Λ`, indexed by the
objects of a category `Γ`, and an action `a` of a monoid `H` on `S ⊗[k] Λ`: a continuous derivation
`D_f` of `Λ` for each arrow `f : p ⟶ q`, which carries `χ p` to `χ q` to first order in `e`, and
elements `b_f h` of `S ⊗[k] Λ` which measure how `a h` moves `D_f`. Both are additive for
composition in `Γ`, and each `b_f` is a 1-cocycle of `H` for the action `a`. -/
@[ext]
structure FirstOrderCocycle (a : H →* RingAut (S ⊗[k] Λ)) (e : S) (he : e * e = 0)
    (χ : Γ → (Subalgebra.center k Λ →ₐ[k] S)) where
  /-- The derivation `D_f` of an arrow. -/
  derivation {p q : Γ} (f : p ⟶ q) : derivationLieAlgebra k Λ
  /-- The elements `b_f h` of an arrow. -/
  correction {p q : Γ} (f : p ⟶ q) : H → S ⊗[k] Λ
  /-- The derivations are continuous. -/
  continuous_derivation {p q : Γ} (f : p ⟶ q) : Continuous (derivation f : Module.End k Λ)
  /-- Conjugating `D_f`, extended to `S ⊗[k] Λ`, by `a h` adds the inner derivation of `b_f h`, and
  `b_f (g * h) = b_f g + a g (b_f h)`. -/
  isInnerCorrection {p q : Γ} (f : p ⟶ q) :
    IsInnerCorrection a (baseChange S (derivation f)) (correction f)
  /-- The derivation `D_f` carries `χ p` to `χ q = χ p + e (χ p ∘ D_f)`. -/
  firstOrderCharacter_eq {p q : Γ} (f : p ⟶ q) :
    (restrictCenter k Λ (derivation f)).firstOrderCharacter e he (χ p) = χ q
  /-- The derivations are additive. -/
  derivation_comp {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) :
    derivation (f ≫ g) = derivation f + derivation g
  /-- The corrections are additive. -/
  correction_comp {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) :
    correction (f ≫ g) = correction f + correction g

namespace FirstOrderCocycle

attribute [simp] derivation_comp correction_comp

variable {a : H →* RingAut (S ⊗[k] Λ)} {e : S} {he : e * e = 0}
  {χ : Γ → (Subalgebra.center k Λ →ₐ[k] S)} (D : FirstOrderCocycle a e he χ)

/-- The derivation of an identity is zero. -/
@[simp]
theorem derivation_id (p : Γ) : D.derivation (𝟙 p) = 0 := by
  simpa using D.derivation_comp (𝟙 p) (𝟙 p)

/-- The corrections of an identity are zero. -/
@[simp]
theorem correction_id (p : Γ) : D.correction (𝟙 p) = 0 := by
  simpa using D.correction_comp (𝟙 p) (𝟙 p)

/-- The derivation of an inverse is the negative. -/
@[simp]
theorem derivation_inv {p q : Γ} (f : p ⟶ q) [IsIso f] :
    D.derivation (inv f) = -D.derivation f :=
  eq_neg_of_add_eq_zero_right <| by rw [← derivation_comp, IsIso.hom_inv_id, derivation_id]

/-- The corrections of an inverse are the negatives. -/
@[simp]
theorem correction_inv {p q : Γ} (f : p ⟶ q) [IsIso f] :
    D.correction (inv f) = -D.correction f :=
  eq_neg_of_add_eq_zero_right <| by rw [← correction_comp, IsIso.hom_inv_id, correction_id]

/-- The equivalence `T(D_f) : C(χ p) ≌ C(χ q)` of an arrow `f : p ⟶ q`, restriction of scalars along
`1 + e D_f`. -/
noncomputable abbrev transport {p q : Γ} (f : p ⟶ q) :
    (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory ≌
      (relativeDiscreteCentralCharacterModules.{w} (χ q)).FullSubcategory :=
  firstOrderTransport.{w} e he (D.continuous_derivation f) (D.firstOrderCharacter_eq f)

/-- Transport along an identity is isomorphic to the identity functor, by the identity on
elements. -/
noncomputable def transportId (p : Γ) : (D.transport.{w} (𝟙 p)).functor ≅ 𝟭 _ :=
  firstOrderTransportIsoOfSMulEq.{w} e he _ continuous_const _
    (by rw [map_zero, Derivation.firstOrderCharacter_zero])
    (fun _ _ _ _ ↦ by rw [D.derivation_id]) ≪≫ firstOrderTransportZero e he (χ p)

/-- The sum of the derivations of two composable arrows is continuous. No topology on `Λ` compatible
with addition is needed, as it is the derivation of the composite. -/
private theorem continuous_add {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) :
    Continuous ((D.derivation f + D.derivation g : derivationLieAlgebra k Λ) : Module.End k Λ) := by
  rw [← D.derivation_comp]
  exact D.continuous_derivation _

/-- The composite of the transports along `f` and `g` is isomorphic to the transport along
`f ≫ g = fg`, by the identity on elements. -/
noncomputable def transportComp {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg) :
    (D.transport.{w} f).functor ⋙ (D.transport.{w} g).functor ≅ (D.transport.{w} fg).functor :=
  (firstOrderTransportAdd e he _ _ (D.continuous_add f g)
    (D.firstOrderCharacter_eq f) (D.firstOrderCharacter_eq g)).symm ≪≫
  firstOrderTransportIsoOfSMulEq.{w} e he _ _ _ _
    (fun _ _ _ _ ↦ by rw [← hfg, D.derivation_comp])

-- Transport changes neither the elements of a module nor the maps underlying morphisms, by
-- definition (`firstOrderTransport_functor_obj_obj` and `firstOrderTransport_functor_map_hom`). So
-- the lemmas on elements below apply to goals about transported modules and maps up to unfolding,
-- and are composed as terms, here and in the proofs of associativity and unitality.
--
-- The four lemmas on elements are not simp lemmas: `simp` first rewrites the objects in the types
-- of the left-hand sides, by `firstOrderTransport_functor_obj_obj`.

/-- The isomorphism `transportId` is the identity on elements. -/
theorem transportId_hom_app_hom_hom_apply (p : Γ)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) (m : M.obj) :
    ((D.transportId p).hom.app M).hom.hom m = m := by
  rw [transportId, Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp]
  exact (LinearMap.comp_apply _ _ m).trans <|
    (firstOrderTransportZero_hom_app_hom_hom_apply e he M _).trans
      (firstOrderTransportIsoOfSMulEq_hom_app_hom_hom_apply ..)

/-- The isomorphism `transportComp` is the identity on elements. -/
theorem transportComp_hom_app_hom_hom_apply {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) (m : M.obj) :
    ((D.transportComp f g fg hfg).hom.app M).hom.hom m = m := by
  rw [transportComp, Iso.trans_hom, NatTrans.comp_app, ObjectProperty.FullSubcategory.comp_hom,
    ModuleCat.hom_comp]
  exact (LinearMap.comp_apply _ _ m).trans <|
    (firstOrderTransportIsoOfSMulEq_hom_app_hom_hom_apply e he _ _ _ _ _ M _).trans
      (firstOrderTransportAdd_inv_app_hom_hom_apply ..)

/-- The inverse of `transportId` is the identity on elements. -/
theorem transportId_inv_app_hom_hom_apply (p : Γ)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) (m : M.obj) :
    ((D.transportId p).inv.app M).hom.hom m = m :=
  (congrArg ((D.transportId p).inv.app M).hom.hom
    (D.transportId_hom_app_hom_hom_apply p M m)).symm.trans
      (congrArg (fun φ ↦ φ.hom.hom m) ((D.transportId p).hom_inv_id_app M))

/-- The inverse of `transportComp` is the identity on elements. -/
theorem transportComp_inv_app_hom_hom_apply {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) (m : M.obj) :
    ((D.transportComp f g fg hfg).inv.app M).hom.hom m = m :=
  (congrArg ((D.transportComp f g fg hfg).inv.app M).hom.hom
    (D.transportComp_hom_app_hom_hom_apply f g fg hfg M m)).symm.trans
      (congrArg (fun φ ↦ φ.hom.hom m) ((D.transportComp f g fg hfg).hom_inv_id_app M))

variable
  (ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : S) ⊗ₜ[k] l))
  (hS : ∀ h s, a h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s)
  (hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ))

/-- The transport along an arrow is equivariant for the twists by the automorphisms `a h`, through
the corrections `b_f h`. -/
-- An abbreviation, so that the formulas for the lineators in terms of the corrections apply, as
-- `leftLinearFirstOrderTransport_μₗ_hom_twistElem`.
noncomputable abbrev leftLinearTransport {p q : Γ} (f : p ⟶ q) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ q) ha hS hz
    (D.transport.{w} f).functor.LeftLinear (Discrete H) :=
  leftLinearFirstOrderTransport ha hS hz he _ (D.isInnerCorrection f) _

/-- The isomorphism `transportId` is equivariant. -/
theorem isLeftLinear_transportId_hom (p : Γ) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := D.leftLinearTransport.{w} ha hS hz (𝟙 p)
    NatTrans.IsLeftLinear (D.transportId.{w} p).hom (Discrete H) := by
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let := D.leftLinearTransport.{w} ha hS hz (𝟙 p)
  have hb₀ : IsInnerCorrection a (baseChange S (0 : derivationLieAlgebra k Λ)) 0 := by
    simpa using D.isInnerCorrection (𝟙 p)
  let := leftLinearFirstOrderTransport.{w} (χ := χ p) (χ' := χ p) ha hS hz he continuous_const hb₀
      (by rw [map_zero, Derivation.firstOrderCharacter_zero])
  have := isLeftLinear_firstOrderTransportZero_hom.{w} (χ := χ p) ha hS hz he hb₀ fun _ ↦ rfl
  have := isLeftLinear_firstOrderTransportIsoOfSMulEq_hom.{w} ha hS hz he
    (D.continuous_derivation (𝟙 p)) continuous_const (D.isInnerCorrection (𝟙 p)) hb₀
    (D.firstOrderCharacter_eq (𝟙 p)) (by rw [map_zero, Derivation.firstOrderCharacter_zero])
    (fun _ _ _ _ ↦ by rw [D.derivation_id]) (fun _ _ _ _ ↦ by rw [D.correction_id])
  rw [transportId, Iso.trans_hom]
  exact NatTrans.IsLeftLinear.comp _ _

/-- The isomorphism `transportComp` is equivariant. -/
theorem isLeftLinear_transportComp_hom {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI {p q : Γ} (f : p ⟶ q) := D.leftLinearTransport.{w} ha hS hz f
    NatTrans.IsLeftLinear (D.transportComp.{w} f g fg hfg).hom (Discrete H) := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let {p q : Γ} (f : p ⟶ q) := D.leftLinearTransport.{w} ha hS hz f
  have hc := D.continuous_add f g
  have hb : IsInnerCorrection a (baseChange S (D.derivation f + D.derivation g))
      (D.correction f + D.correction g) := by
    simpa only [D.derivation_comp, D.correction_comp] using D.isInnerCorrection (f ≫ g)
  have hχ : (restrictCenter k Λ (D.derivation f + D.derivation g)).firstOrderCharacter e he (χ p) =
      χ r := by
    rw [← D.derivation_comp, D.firstOrderCharacter_eq]
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hc hb hχ
  have := isLeftLinear_firstOrderTransportAdd_hom.{w} ha hS hz he (D.continuous_derivation f)
    (D.continuous_derivation g) (D.isInnerCorrection f) (D.isInnerCorrection g)
    (D.firstOrderCharacter_eq f) hc hb (fun _ ↦ rfl) (D.firstOrderCharacter_eq g)
  let i := firstOrderTransportAdd.{w} e he (D.continuous_derivation f) (D.continuous_derivation g)
    hc (D.firstOrderCharacter_eq f) (D.firstOrderCharacter_eq g)
  have : NatTrans.IsLeftLinear i.inv (Discrete H) := inferInstance
  have := isLeftLinear_firstOrderTransportIsoOfSMulEq_hom.{w} ha hS hz he hc
    (D.continuous_derivation fg) hb (D.isInnerCorrection fg) hχ (D.firstOrderCharacter_eq fg)
    (fun _ _ _ _ ↦ by rw [← hfg, D.derivation_comp])
    (fun _ _ _ _ ↦ by rw [← hfg, D.correction_comp])
  rw [transportComp, Iso.trans_hom, Iso.symm_hom]
  exact NatTrans.IsLeftLinear.comp i.inv _

/-- The composition isomorphisms are associative. -/
theorem transportComp_associativity {p q r t : Γ} (f : p ⟶ q) (g : q ⟶ r) (h : r ⟶ t)
    (fg : p ⟶ r) (gh : q ⟶ t) (fgh : p ⟶ t) (hfg : f ≫ g = fg) (hgh : g ≫ h = gh)
    (hfgh : fg ≫ h = fgh)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    (D.transport h).functor.map ((D.transportComp f g fg hfg).hom.app M) ≫
        (D.transportComp fg h fgh hfgh).hom.app M =
      (D.transportComp g h gh hgh).hom.app ((D.transport f).functor.obj M) ≫
        (D.transportComp f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app M := by
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_))
  have h₁ := D.transportComp_hom_app_hom_hom_apply fg h fgh hfgh M m
  have h₂ := D.transportComp_hom_app_hom_hom_apply f g fg hfg M m
  have h₃ := D.transportComp_hom_app_hom_hom_apply f gh fgh
    (Category.comp_eq_of_comp_eq hfg hgh hfgh) M m
  have h₄ := D.transportComp_hom_app_hom_hom_apply g h gh hgh ((D.transport f).functor.obj M) m
  exact ((congrArg ((D.transportComp fg h fgh hfgh).hom.app M).hom.hom h₂).trans h₁).trans
    ((congrArg ((D.transportComp f gh fgh _).hom.app M).hom.hom h₄).trans h₃).symm

/-- The composition isomorphisms are left unital. -/
theorem transportComp_left_unitality {p q : Γ} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    (D.transportComp (𝟙 p) f f (Category.id_comp f)).hom.app M =
      (D.transport f).functor.map ((D.transportId p).hom.app M) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    (D.transportComp_hom_app_hom_hom_apply _ _ _ _ M m).trans
      (D.transportId_hom_app_hom_hom_apply p M m).symm

/-- The composition isomorphisms are right unital. -/
theorem transportComp_right_unitality {p q : Γ} (f : p ⟶ q)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    (D.transportComp f (𝟙 q) f (Category.comp_id f)).hom.app M =
      (D.transportId q).hom.app ((D.transport f).functor.obj M) :=
  ObjectProperty.hom_ext _ <| ModuleCat.hom_ext <| LinearMap.ext fun m ↦
    (D.transportComp_hom_app_hom_hom_apply f (𝟙 q) f (Category.comp_id f) M m).trans
      (D.transportId_hom_app_hom_hom_apply q ((D.transport f).functor.obj M) m).symm

/-- The normalized transport data of a first-order cocycle, for the twisting actions on the
categories `C(χ p)`: the equivariant functors `T(D_f)`, with the isomorphisms `transportId` and
`transportComp`. -/
-- Exposed so that its data are definitionally the given ones, as needed to state the lemmas below.
@[expose] noncomputable def normalizedTransport :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    EquivariantGroupoidLift.NormalizedTransport Γ fun p ↦
      pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  letI {p q : Γ} (f : p ⟶ q) := D.leftLinearTransport.{w} ha hS hz f
  haveI (p : Γ) := D.isLeftLinear_transportId_hom.{w} ha hS hz p
  haveI {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r) (hfg : f ≫ g = fg) :=
    D.isLeftLinear_transportComp_hom.{w} ha hS hz f g fg hfg
  .ofLeftLinear (fun f ↦ (D.transport.{w} f).functor) D.transportId D.transportComp
    D.transportComp_associativity D.transportComp_left_unitality D.transportComp_right_unitality

/-- Transport of the normalized transport data of a cocycle is `T(D_f)`. -/
@[simp]
theorem normalizedTransport_transport {p q : Γ} (f : p ⟶ q) :
    (D.normalizedTransport.{w} ha hS hz).transport f = (D.transport.{w} f).functor :=
  rfl

/-- The unit isomorphisms of the normalized transport data of a cocycle are `transportId`. -/
@[simp]
theorem normalizedTransport_transportId (p : Γ) :
    (D.normalizedTransport.{w} ha hS hz).transportId p = D.transportId.{w} p :=
  rfl

/-- The composition isomorphisms of the normalized transport data of a cocycle are
`transportComp`. -/
@[simp]
theorem normalizedTransport_transportComp {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg) :
    (D.normalizedTransport.{w} ha hS hz).transportComp f g fg hfg =
      D.transportComp.{w} f g fg hfg :=
  rfl

/-- The isomorphisms commuting the transport of a cocycle with the twists are the lineators of the
equivariant functors `T(D_f)`. -/
@[simp]
theorem normalizedTransport_transportCommIso {p q : Γ} (f : p ⟶ q) (h : H) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := D.leftLinearTransport.{w} ha hS hz f
    (D.normalizedTransport.{w} ha hS hz).transportCommIso f h =
      (D.transport.{w} f).functor.commActionLeftIso (Discrete.mk h) :=
  rfl

/-- **The equivariant lift of a first-order cocycle**: the coherent system of the equivariant
equivalences `T(D_f) : C(χ p) ≌ C(χ q)`. -/
-- Exposed so that the lemmas on `NormalizedTransport.toLift` can be stated for it.
@[expose] noncomputable def lift :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    EquivariantGroupoidLift Γ fun p ↦
      pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  (D.normalizedTransport.{w} ha hS hz).toLift

/-- The lift of a first-order cocycle is the one of its normalized transport data. -/
theorem lift_eq_toLift :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    D.lift.{w} ha hS hz = (D.normalizedTransport.{w} ha hS hz).toLift :=
  rfl

/-- The lift of a first-order cocycle is linear over `S`. -/
instance isLinear_lift :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    EquivariantGroupoidLift.IsLinear S (D.lift.{w} ha hS hz) :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  (EquivariantGroupoidLift.isLinear_toLift_iff S _).2 fun _ _ f ↦ by
    rw [normalizedTransport_transport]
    -- The fibers of the classifying pseudofunctors are the categories `C(χ p)`, by definition.
    exact inferInstanceAs ((D.transport.{w} f).functor.Linear S)

/-- **Transport in the lift of a cocycle along `f` is `T(D_f)`.** -/
noncomputable def liftActionTransportIso {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    (D.lift.{w} ha hS hz).actionTransport f ≅ (D.transport.{w} f).functor :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  -- `D.lift` is the lift of `D.normalizedTransport`, by `lift_eq_toLift`, with the transport
  -- functors of `normalizedTransport_transport`. Both hold by definition.
  (D.normalizedTransport.{w} ha hS hz).toLiftTransportIso f

/-- The identification of transport in the lift with `T(D_f)` is the one of normalized transport
data. -/
theorem liftActionTransportIso_eq_toLiftTransportIso {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    D.liftActionTransportIso.{w} ha hS hz f =
      (D.normalizedTransport.{w} ha hS hz).toLiftTransportIso f :=
  (rfl)

/-- The identification of transport in the lift with `T(D_f)` is equivariant. -/
theorem isLeftLinear_liftActionTransportIso_hom {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := D.leftLinearTransport.{w} ha hS hz f
    NatTrans.IsLeftLinear (D.liftActionTransportIso.{w} ha hS hz f).hom (Discrete H) := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let {p q : Γ} (f : p ⟶ q) := D.leftLinearTransport.{w} ha hS hz f
  have (p : Γ) := D.isLeftLinear_transportId_hom.{w} ha hS hz p
  have {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r) (hfg : f ≫ g = fg) :=
    D.isLeftLinear_transportComp_hom.{w} ha hS hz f g fg hfg
  rw [liftActionTransportIso_eq_toLiftTransportIso]
  -- `D.normalizedTransport` is by definition `ofLeftLinear` for these data.
  exact EquivariantGroupoidLift.NormalizedTransport.isLeftLinear_ofLeftLinear_toLiftTransportIso_hom
    (fun f ↦ (D.transport.{w} f).functor) D.transportId D.transportComp
    D.transportComp_associativity D.transportComp_left_unitality D.transportComp_right_unitality f

/-- The identification of transport in the lift with `T(D_f)` carries the unit isomorphisms of the
lift to `transportId`. -/
@[reassoc]
theorem liftActionTransportIso_hom_app_comp_transportId (p : Γ)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    (D.liftActionTransportIso.{w} ha hS hz (𝟙 p)).hom.app M ≫ (D.transportId p).hom.app M =
      ((D.lift.{w} ha hS hz).actionTransportId p).hom.app M := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  rw [liftActionTransportIso_eq_toLiftTransportIso,
    EquivariantGroupoidLift.actionTransportId_eq_transportId]
  -- What remains is the lemma for the normalized transport data, whose lift is `D.lift` by
  -- `lift_eq_toLift` and whose unit isomorphisms are given by `normalizedTransport_transportId`.
  exact (D.normalizedTransport.{w} ha hS hz).toLiftTransportIso_hom_app_comp_transportId p M

/-- The identification of transport in the lift with `T(D_f)` carries the composition isomorphisms
of the lift to `transportComp`. -/
@[reassoc]
theorem liftActionTransportIso_transportComp_hom_app {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r)
    (fg : p ⟶ r) (hfg : f ≫ g = fg)
    (M : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    ((D.lift.{w} ha hS hz).actionTransportComp f g fg hfg).hom.app M ≫
        (D.liftActionTransportIso.{w} ha hS hz fg).hom.app M =
      ((D.lift.{w} ha hS hz).actionTransport g).map
          ((D.liftActionTransportIso.{w} ha hS hz f).hom.app M) ≫
        (D.liftActionTransportIso.{w} ha hS hz g).hom.app ((D.transport.{w} f).functor.obj M) ≫
          (D.transportComp f g fg hfg).hom.app M := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  simp only [liftActionTransportIso_eq_toLiftTransportIso]
  rw [EquivariantGroupoidLift.actionTransportComp_eq_transportComp]
  -- As for `liftActionTransportIso_hom_app_comp_transportId`, with
  -- `normalizedTransport_transportComp`.
  exact (D.normalizedTransport.{w} ha hS hz).toLiftTransportIso_transportComp_hom_app f g fg hfg M

/-! ### Morphisms to the lift of a cocycle -/

section Hom

variable {ha hS hz}
  {M : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    EquivariantGroupoidLift Γ fun p ↦
      pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory}
  (φ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    M.Hom (D.lift.{w} ha hS hz))

/-- **A morphism from an equivariant lift `M` to the lift of a cocycle identifies transport in `M`
along `f` with `T(D_f)`.** -/
noncomputable def homTransportIso {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    M.actionTransport f ≅ (D.transport.{w} f).functor :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  φ.actionTransportIso f ≪≫ D.liftActionTransportIso.{w} ha hS hz f

/-- The identification given by a morphism `φ` is the one of the transport functors of the two lifts
by `φ`, followed by the description of transport in the lift of the cocycle. -/
theorem homTransportIso_eq {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    D.homTransportIso φ f = φ.actionTransportIso f ≪≫ D.liftActionTransportIso.{w} ha hS hz f :=
  (rfl)

/-- The identification of transport given by a morphism of lifts is equivariant. -/
theorem isLeftLinear_homTransportIso_hom {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := D.leftLinearTransport.{w} ha hS hz f
    NatTrans.IsLeftLinear (D.homTransportIso φ f).hom (Discrete H) := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let := D.leftLinearTransport.{w} ha hS hz f
  have := D.isLeftLinear_liftActionTransportIso_hom.{w} ha hS hz f
  rw [homTransportIso_eq, Iso.trans_hom]
  infer_instance

/-- The identification of transport given by a morphism of lifts is compatible with identities. -/
@[reassoc]
theorem homTransportIso_hom_app_comp_transportId (p : Γ)
    (N : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    (D.homTransportIso φ (𝟙 p)).hom.app N ≫ (D.transportId p).hom.app N =
      (M.actionTransportId p).hom.app N := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  rw [homTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    D.liftActionTransportIso_hom_app_comp_transportId]
  exact φ.actionTransportIso_hom_app_comp_actionTransportId p N

/-- **The identification of transport given by a morphism of lifts is compatible with
composition.** -/
@[reassoc]
theorem homTransportIso_transportComp_hom_app {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r) (fg : p ⟶ r)
    (hfg : f ≫ g = fg)
    (N : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    (M.actionTransportComp f g fg hfg).hom.app N ≫ (D.homTransportIso φ fg).hom.app N =
      (M.actionTransport g).map ((D.homTransportIso φ f).hom.app N) ≫
        (D.homTransportIso φ g).hom.app ((D.transport.{w} f).functor.obj N) ≫
          (D.transportComp f g fg hfg).hom.app N := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  simp only [homTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [φ.actionTransportIso_actionTransportComp_hom_app_assoc,
    D.liftActionTransportIso_transportComp_hom_app]
  simp only [NatTrans.naturality_assoc]

/-- The identification of transport given by the composite of a morphism of lifts `φ'` with `φ` is
the composite of the isomorphism of transport functors given by `φ'` with the identification given
by `φ`. -/
theorem comp_homTransportIso_hom_app
    {M' : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      EquivariantGroupoidLift Γ fun p ↦
        pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory}
    (φ' : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      M'.Hom M) {p q : Γ} (f : p ⟶ q)
    (N : (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    (D.homTransportIso (φ'.comp φ) f).hom.app N =
      (φ'.actionTransportIso f).hom.app N ≫ (D.homTransportIso φ f).hom.app N := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  simp only [homTransportIso_eq, EquivariantGroupoidLift.Hom.actionTransportIso_eq_transportIso]
  rw [EquivariantGroupoidLift.Hom.comp_transportIso]
  exact Category.assoc _ _ _

end Hom

/-! ### Morphisms from a pullback to the lift of a cocycle -/

section PullbackHom

variable {Γ' : Type*} [Category* Γ'] {ψ : Γ ⥤ Γ'} {χ' : Γ' → (Subalgebra.center k Λ →ₐ[k] S)}
  (D : FirstOrderCocycle a e he fun p ↦ χ' (ψ.obj p)) {ha hS hz}
  {M : letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    EquivariantGroupoidLift Γ' fun p ↦
      pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ' p)).FullSubcategory}
  (φ : letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    (M.pullback ψ).Hom (D.lift.{w} ha hS hz))

/-- **A morphism from the pullback of an equivariant lift `M` along `ψ` to the lift of a cocycle
identifies transport in `M` along `ψ f` with `T(D_f)`.** -/
noncomputable def pullbackHomTransportIso {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    M.actionTransport (ψ.map f) ≅ (D.transport.{w} f).functor :=
  letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
  (M.pullbackActionTransportIso ψ f).symm ≪≫ D.homTransportIso φ f

/-- The identification of transport in `M` along `ψ f` is the one of transport in the pullback
along `f`. -/
theorem pullbackHomTransportIso_eq {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    D.pullbackHomTransportIso φ f =
      (M.pullbackActionTransportIso ψ f).symm ≪≫ D.homTransportIso φ f :=
  (rfl)

/-- The identification of transport in `M` along `ψ f` is equivariant. -/
theorem isLeftLinear_pullbackHomTransportIso_hom {p q : Γ} (f : p ⟶ q) :
    letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    letI := D.leftLinearTransport.{w} ha hS hz f
    NatTrans.IsLeftLinear (D.pullbackHomTransportIso φ f).hom (Discrete H) := by
  let (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
  let := D.leftLinearTransport.{w} ha hS hz f
  have := D.isLeftLinear_homTransportIso_hom φ f
  rw [pullbackHomTransportIso_eq, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The identification of transport in `M` along the arrows `ψ f` is compatible with identities. The
functor `ψ` sends the identity of `p` to an identity by `CategoryTheory.Functor.map_id`, which gives
the map `eqToHom`. -/
@[reassoc]
theorem pullbackHomTransportIso_hom_app_comp_transportId (p : Γ)
    (N : (relativeDiscreteCentralCharacterModules.{w} (χ' (ψ.obj p))).FullSubcategory) :
    letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    (D.pullbackHomTransportIso φ (𝟙 p)).hom.app N ≫ (D.transportId p).hom.app N =
      eqToHom (by rw [ψ.map_id] : (M.actionTransport (ψ.map (𝟙 p))).obj N =
          (M.actionTransport (𝟙 (ψ.obj p))).obj N) ≫
        (M.actionTransportId (ψ.obj p)).hom.app N := by
  let (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
  rw [pullbackHomTransportIso_eq, Iso.trans_hom, NatTrans.comp_app, Category.assoc,
    homTransportIso_hom_app_comp_transportId, Iso.symm_hom,
    ← M.pullbackActionTransportIso_hom_app_comp_actionTransportId, Iso.inv_hom_id_app_assoc]

/-- **The identification of transport in `M` along the arrows `ψ f` is compatible with
composition.** -/
@[reassoc]
theorem pullbackHomTransportIso_transportComp_hom_app {p q r : Γ} (f : p ⟶ q) (g : q ⟶ r)
    (fg : p ⟶ r) (hfg : f ≫ g = fg)
    (N : (relativeDiscreteCentralCharacterModules.{w} (χ' (ψ.obj p))).FullSubcategory) :
    letI (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
    (M.actionTransportComp (ψ.map f) (ψ.map g) (ψ.map fg)
          (by rw [← hfg, ψ.map_comp])).hom.app N ≫ (D.pullbackHomTransportIso φ fg).hom.app N =
      (M.actionTransport (ψ.map g)).map ((D.pullbackHomTransportIso φ f).hom.app N) ≫
        (D.pullbackHomTransportIso φ g).hom.app ((D.transport.{w} f).functor.obj N) ≫
          (D.transportComp f g fg hfg).hom.app N := by
  let (p : Γ') := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ' p) ha hS hz
  simp only [pullbackHomTransportIso_eq, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, Category.assoc]
  rw [NatTrans.naturality_assoc, ← homTransportIso_transportComp_hom_app,
    ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono ((M.pullbackActionTransportIso ψ fg).hom.app N)]
  simp only [Category.assoc, M.pullbackActionTransportIso_actionTransportComp_hom_app,
    Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc, Category.comp_id, ← Functor.map_comp_assoc,
    CategoryTheory.Functor.map_id, Category.id_comp]

end PullbackHom

end FirstOrderCocycle

end TauCeti.derivationLieAlgebra
