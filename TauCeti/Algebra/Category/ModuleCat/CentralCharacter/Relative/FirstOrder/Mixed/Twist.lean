/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed.Basic
public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Twist
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.FirstOrder.Mixed.Twist

/-!
# Equivariance of the mixed second-order transport between strict character fibers

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra with two scalars `e` and `f` of square zero, and let `D` and `E` be
continuous derivations of `Λ`. The mixed transport `T(D, E) : C(χ) ⥤ C(χ + e f (χ ∘ ⁅D, E⁆))`
between the fibers of characters `Z → S` is the composite of the transports along `D` and `E` and
then back along `D` and `E` (`TauCeti.derivationLieAlgebra.mixedTransport`).

Let a monoid `H` act on `S ⊗[k] Λ` by automorphisms `a h` which fix `S` and `Z` and whose inverses
are coefficientwise continuous. Then `H` acts on each fiber, by twisting. Let `b` and `c` be inner
corrections of `D` and `E` (`TauCeti.derivationLieAlgebra.IsInnerCorrection`), which measure the
failure of the derivations to commute with `H`. This file shows that `T(D, E)` is then an
`H`-equivariant functor. Its lineators `T_h (T(D, E) M) ≅ T(D, E) (T_h M)`, for the twists `T_h`,
are multiplication by `1 - e f (a h)⁻¹ (β h)`, where

`β h = D (c h) - E (b h) + ⁅b h, c h⁆`

is the correction of `⁅D, E⁆` given by `b` and `c`. The comparisons of `T(D, E)` with first-order
transport along `⁅D, E⁆`, or along `F` if `⁅D, E⁆ = F + ad w`, and with `T(D + ad u, E + ad w)`, are
equivariant too, for corrections which are related accordingly. Two corrections of the
same derivation can differ by a cocycle with central values, so these relations are hypotheses.

The structure is the restriction to the fibers of the one on all modules over `S ⊗[k] Λ`
(`TauCeti.derivationLieAlgebra.leftLinearMixedRestriction`).

In the statements the commutator `⁅b h, c h⁆` is written out, because `S ⊗[k] Λ` also has the
bracket of the scalar extension of the Lie algebra `Λ` (`LieAlgebra.ExtendScalars`), which Lean
would choose.

## Main definitions

* `TauCeti.derivationLieAlgebra.leftLinearMixedTransport`: the equivariant structure on `T(D, E)`
  given by inner corrections of `D` and `E`.

## Main results

All of them are in the namespace `TauCeti.derivationLieAlgebra`.

* `leftLinearMixedTransport_μₗ_hom_twistElem` and `leftLinearMixedTransport_δₗ_hom_twistElem`: the
  formulas for the lineators.
* `isLeftLinear_mixedTransportCompIso_hom`: the structure is that of the composite of the four
  transports.
* `isLeftLinear_mixedTransportIso_hom`: the mixed compositor is equivariant.
* `isLeftLinear_mixedTransportIsoOfLieEq_hom`: if `⁅D, E⁆ = F + ad w`, the comparison of `T(D, E)`
  with first-order transport along `F` is equivariant.
* `isLeftLinear_mixedTransportInnerIso_hom`: changing `D` and `E` by inner derivations gives an
  isomorphic equivariant functor.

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
  {e f : S} (he : e * e = 0) (hf : f * f = 0) {D E : derivationLieAlgebra k Λ}
  (hD : Continuous (D : Module.End k Λ)) (hE : Continuous (E : Module.End k Λ))
  {b c : H → S ⊗[k] Λ} (hb : IsInnerCorrection a (baseChange S D) b)
  (hc : IsInnerCorrection a (baseChange S E) c) {χ χ' : Subalgebra.center k Λ →ₐ[k] S}
  -- The proof `hef` is a variable, since a tactic proof of it in the type of `h` would become a
  -- private auxiliary lemma in the signatures below.
  {hef : e * f * (e * f) = 0}
  (h : (restrictCenter k Λ ⁅D, E⁆).firstOrderCharacter (e * f) hef χ = χ')

/-- **Mixed transport is equivariant.** For inner corrections `b` of `D` and `c` of `E`, the mixed
transport of `D` and `E`, with parameters `e` and `f`, from the fiber of `χ` to the fiber of
`χ' = χ + e f (χ ∘ ⁅D, E⁆)` commutes coherently with the twists by `H`. -/
@[instance_reducible]
noncomputable def leftLinearMixedTransport :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    (mixedTransport.{w} he hf hD hE h).LeftLinear (Discrete H) :=
  letI := a.restrictScalarsMonoidalLeftAction.{w}
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  letI := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  letI := leftLinearMixedRestriction.{w} he hf hS hb hc
  -- The mixed transport is by definition the lift of the mixed restriction to the fiber of `χ'`.
  ObjectProperty.leftLinearLift _ ((relativeDiscreteCentralCharacterModules.{w} χ).ι ⋙
    mixedRestriction.{w} he hf (baseChange S D) (baseChange S E)) _

/-- The lax lineators of mixed transport are those of the mixed restriction. -/
@[simp]
theorem leftLinearMixedTransport_μₗ_hom (d : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearMixedRestriction.{w} he hf hS hb hc
    (μₗ (mixedTransport.{w} he hf hD hE h) d M).hom =
      μₗ (mixedRestriction.{w} he hf (baseChange S D) (baseChange S E)) d M.obj := by
  -- The transport is by definition the lift of `ι ⋙ mixedRestriction` to the fiber of `χ'`. The
  -- goal is not stated for this lift, so the lemma on its lineators applies up to unfolding and not
  -- by `rw`. The inclusion `ι` of the fiber of `χ` has identity lineators.
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearMixedRestriction.{w} he hf hS hb hc
  refine (ObjectProperty.lift_μₗ_hom _ ((relativeDiscreteCentralCharacterModules χ).ι ⋙
    mixedRestriction.{w} he hf (baseChange S D) (baseChange S E)) _ d M).trans ?_
  rw [Functor.LaxLeftLinear.comp_μₗ, ObjectProperty.ι_μₗ]
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The oplax lineators of mixed transport are those of the mixed restriction. -/
@[simp]
theorem leftLinearMixedTransport_δₗ_hom (d : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    letI := a.restrictScalarsMonoidalLeftAction.{w}
    letI := leftLinearMixedRestriction.{w} he hf hS hb hc
    (δₗ (mixedTransport.{w} he hf hD hE h) d M).hom =
      δₗ (mixedRestriction.{w} he hf (baseChange S D) (baseChange S E)) d M.obj := by
  -- As for the lax lineators, the transport is by definition the lift of `ι ⋙ mixedRestriction`.
  let := a.restrictScalarsMonoidalLeftAction.{w}
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  let := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearMixedRestriction.{w} he hf hS hb hc
  refine (ObjectProperty.lift_δₗ_hom _ ((relativeDiscreteCentralCharacterModules χ).ι ⋙
    mixedRestriction.{w} he hf (baseChange S D) (baseChange S E)) _ d M).trans ?_
  rw [Functor.OplaxLeftLinear.comp_δₗ, ObjectProperty.ι_δₗ]
  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)

/-- The lax lineator `T_h F M ⟶ F T_h M` of the mixed transport `F` multiplies the elements of `M`
by `1 - e f (a h)⁻¹ (β h)`, where `β h = D (c h) - E (b h) + ⁅b h, c h⁆` is the correction of
`⁅D, E⁆`. -/
@[simp↓]
theorem leftLinearMixedTransport_μₗ_hom_twistElem (d : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    (μₗ (mixedTransport.{w} he hf hD hE h) d M).hom.hom
        (a.twistElem d (X := ((mixedTransport.{w} he hf hD hE h).obj M).obj) x) =
      a.twistElem d ((1 - (e * f) • (a d.as).symm ((baseChange S D).val (c d.as) -
        (baseChange S E).val (b d.as) + (b d.as * c d.as - c d.as * b d.as))) • x) := by
  rw [leftLinearMixedTransport_μₗ_hom]
  -- The twists and the mixed transport of `M` in the fibers are by definition those of `M.obj`.
  exact leftLinearMixedRestriction_μₗ_twistElem he hf hS hb hc d M.obj x

/-- The oplax lineator `F T_h M ⟶ T_h F M` of the mixed transport `F` multiplies the elements of `M`
by `1 + e f (a h)⁻¹ (β h)`, where `β h = D (c h) - E (b h) + ⁅b h, c h⁆` is the correction of
`⁅D, E⁆`. -/
@[simp↓]
theorem leftLinearMixedTransport_δₗ_hom_twistElem (d : Discrete H)
    (M : (relativeDiscreteCentralCharacterModules.{w} χ).FullSubcategory) (x : M.obj) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    (δₗ (mixedTransport.{w} he hf hD hE h) d M).hom.hom (a.twistElem d x) =
      a.twistElem d (X := ((mixedTransport.{w} he hf hD hE h).obj M).obj)
        ((1 + (e * f) • (a d.as).symm ((baseChange S D).val (c d.as) -
          (baseChange S E).val (b d.as) + (b d.as * c d.as - c d.as * b d.as))) • x) := by
  rw [leftLinearMixedTransport_δₗ_hom]
  -- The twists and the mixed transport of `M` in the fibers are by definition those of `M.obj`.
  exact leftLinearMixedRestriction_δₗ_twistElem he hf hS hb hc d M.obj x

/-- **The equivariant structure of the mixed transport is the composite one.** Give the transports
along `D` and `E` the equivariant structures of the corrections `b` and `c`, and their inverses the
structures `CategoryTheory.Equivalence.inverseLeftLinear`. Then the isomorphism from the composite
of the four transports to the mixed transport is equivariant. -/
theorem isLeftLinear_mixedTransportCompIso_hom {χ₁ χ₂ χ₃ : Subalgebra.center k Λ →ₐ[k] S}
    (h₁ : (restrictCenter k Λ D).firstOrderCharacter e he χ = χ₁)
    (h₂ : (restrictCenter k Λ E).firstOrderCharacter f hf χ₁ = χ₂)
    (h₃ : (restrictCenter k Λ D).firstOrderCharacter e he χ₃ = χ₂)
    (h₄ : (restrictCenter k Λ E).firstOrderCharacter f hf χ' = χ₃) :
    letI (χ : Subalgebra.center k Λ →ₐ[k] S) :=
      a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₁
    letI := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₂
    letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₃
    letI := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₄
    letI := (firstOrderTransport.{w} e he hD h₃).inverseLeftLinear (Discrete H)
    letI := (firstOrderTransport.{w} f hf hE h₄).inverseLeftLinear (Discrete H)
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    NatTrans.IsLeftLinear (mixedTransportCompIso.{w} he hf (hD := hD) (hE := hE) (h := h)
      h₁ h₂ h₃ h₄).hom (Discrete H) := by
  let (χ : Subalgebra.center k Λ →ₐ[k] S) :=
    a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₁
  let := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₂
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₃
  let := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₄
  let := (firstOrderTransport.{w} e he hD h₃).inverseLeftLinear (Discrete H)
  let := (firstOrderTransport.{w} f hf hE h₄).inverseLeftLinear (Discrete H)
  let := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have (χ : Subalgebra.center k Λ →ₐ[k] S) :=
    a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  let := leftLinearRestrictScalarsFirstOrder.{w} he hS hb
  let := leftLinearRestrictScalarsFirstOrder.{w} hf hS hc
  let := leftLinearInverseRestrictScalarsFirstOrder.{w} he hS hb
  let := leftLinearInverseRestrictScalarsFirstOrder.{w} hf hS hc
  let R₁ := ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).toRingHom
  let R₂ := ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv f hf (baseChange S E)).toRingHom
  let R₃ := ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv e he (baseChange S D)).symm.toRingHom
  let R₄ := ModuleCat.restrictScalars.{w} (firstOrderAlgEquiv f hf (baseChange S E)).symm.toRingHom
  -- The transports are by definition lifts of the restrictions `Rᵢ` to the fibers, and composites
  -- of lifts are lifts of composites.
  have k₃₄ := ObjectProperty.lift_comp_lift_μₗ_hom (F := R₃) (K := R₄)
    (inverseLeftLinear_firstOrderTransport_μₗ_hom.{w} ha hS hz he hD hb h₃)
    (inverseLeftLinear_firstOrderTransport_μₗ_hom.{w} ha hS hz hf hE hc h₄)
  have k₂ := ObjectProperty.lift_comp_lift_μₗ_hom (F := R₂) (K := R₃ ⋙ R₄)
    (leftLinearFirstOrderTransport_μₗ_hom.{w} ha hS hz hf hE hc h₂) k₃₄
  have k₁ := ObjectProperty.lift_comp_lift_μₗ_hom (F := R₁) (K := R₂ ⋙ R₃ ⋙ R₄)
    (leftLinearFirstOrderTransport_μₗ_hom.{w} ha hS hz he hD hb h₁) k₂
  exact ObjectProperty.isLeftLinear_of_hom_app (F := R₁ ⋙ R₂ ⋙ R₃ ⋙ R₄)
    (G := R₁ ⋙ R₂ ⋙ R₃ ⋙ R₄) (𝟙 _) k₁
    (fun d M ↦ (leftLinearMixedTransport_μₗ_hom ha hS hz he hf hD hE hb hc h d M).trans
      (leftLinearMixedRestriction_μₗ he hf hS hb hc d M.obj))
    fun M ↦ ModuleCat.hom_ext <| LinearMap.ext
      (mixedTransportCompIso_hom_app_hom_hom_apply he hf h₁ h₂ h₃ h₄ M)

/-- **Equivariance for a bracket known up to an inner derivation.** Let `⁅D, E⁆ = F + ad w`, and
let `β` be a correction of `F` such that `β h + (a h (1 ⊗ w) - 1 ⊗ w)` is the correction
`D (c h) - E (b h) + ⁅b h, c h⁆` of `⁅D, E⁆`. Then the isomorphism between first-order transport
along `F`, with parameter `e f`, and the mixed transport of `D` and `E` commutes with the twists. -/
theorem isLeftLinear_mixedTransportIsoOfLieEq_hom {F : derivationLieAlgebra k Λ}
    (hF : Continuous (F : Module.End k Λ)) {β : H → S ⊗[k] Λ}
    (hβ : IsInnerCorrection a (baseChange S F) β) (w : Λ) (hw : ⁅D, E⁆ = F + innerDerivation k w)
    (hββ' : ∀ g, (baseChange S D).val (c g) - (baseChange S E).val (b g) +
      (b g * c g - c g * b g) = β g + (a g (1 ⊗ₜ[k] w) - 1 ⊗ₜ[k] w)) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz hef hF hβ
      (show (restrictCenter k Λ F).firstOrderCharacter (e * f) hef χ = χ' by
        rw [← h, hw, restrictCenter_add_innerDerivation])
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    NatTrans.IsLeftLinear (mixedTransportIsoOfLieEq.{w} he hf (hD := hD) (hE := hE) (h := h)
      w hw hF).hom (Discrete H) := by
  have h' : (restrictCenter k Λ F).firstOrderCharacter (e * f) hef χ = χ' := by
    rw [← h, hw, restrictCenter_add_innerDerivation]
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz hef hF hβ h'
  let := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearRestrictScalarsFirstOrder.{w} hef hS hβ
  let := leftLinearMixedRestriction.{w} he hf hS hb hc
  have := isLeftLinear_mixedRestrictionIsoOfLieEq_hom.{w} he hf hS hb hc hβ (1 ⊗ₜ[k] w)
    (lie_baseChange_eq_add_innerDerivation S hw)
    fun g ↦ (congrArg _ (Ring.lie_def _ _)).trans (hββ' g)
  -- The transports are by definition the lifts of the restrictions of scalars to the fibers.
  exact ObjectProperty.isLeftLinear_of_hom_app
    (F := ModuleCat.restrictScalars (firstOrderAlgEquiv (e * f) hef (baseChange S F)).toRingHom)
    (G := mixedRestriction he hf (baseChange S D) (baseChange S E))
    (mixedRestrictionIsoOfLieEq he hf (1 ⊗ₜ[k] w) (lie_baseChange_eq_add_innerDerivation S hw)).hom
    (leftLinearFirstOrderTransport_μₗ_hom ha hS hz hef hF hβ h')
    (leftLinearMixedTransport_μₗ_hom ha hS hz he hf hD hE hb hc h)
    (mixedTransportIsoOfLieEq_hom_app_hom he hf w hw hF)

/-- **The mixed compositor is equivariant.** The isomorphism between transport along `⁅D, E⁆` with
parameter `e f`, for the correction `D (c h) - E (b h) + ⁅b h, c h⁆` of `⁅D, E⁆`, and the mixed
transport of `D` and `E`, for the corrections `b` and `c`, commutes with the twists. -/
theorem isLeftLinear_mixedTransportIso_hom
    (hDE : Continuous ((⁅D, E⁆ : derivationLieAlgebra k Λ) : Module.End k Λ)) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearFirstOrderTransport.{w} ha hS hz hef hDE
      ((baseChange_lie S D E).symm ▸ hb.lie hc) h
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    NatTrans.IsLeftLinear (mixedTransportIso.{w} he hf (hD := hD) (hE := hE) (h := h) hDE).hom
      (Discrete H) := by
  rw [← mixedTransportIsoOfLieEq_zero]
  exact isLeftLinear_mixedTransportIsoOfLieEq_hom ha hS hz he hf hD hE hb hc h hDE _ 0 (by simp)
    fun g ↦ by rw [TensorProduct.tmul_zero, map_zero, sub_self, add_zero, Ring.lie_def]

/-- **Changing both derivations by inner derivations.** If `D' = D + ad u` and `E' = E + ad w`, and
the corrections `b' h = b h + (a h (1 ⊗ u) - 1 ⊗ u)` and `c' h = c h + (a h (1 ⊗ w) - 1 ⊗ w)` are
changed accordingly, the comparison of the mixed transports is equivariant. -/
theorem isLeftLinear_mixedTransportInnerIso_hom {D' E' : derivationLieAlgebra k Λ}
    (hD' : Continuous (D' : Module.End k Λ)) (hE' : Continuous (E' : Module.End k Λ))
    {b' c' : H → S ⊗[k] Λ} (hb' : IsInnerCorrection a (baseChange S D') b')
    (hc' : IsInnerCorrection a (baseChange S E') c') (u w : Λ)
    (hu : D' = D + innerDerivation k u) (hw : E' = E + innerDerivation k w)
    (hbb' : ∀ g, b' g = b g + (a g (1 ⊗ₜ[k] u) - 1 ⊗ₜ[k] u))
    (hcc' : ∀ g, c' g = c g + (a g (1 ⊗ₜ[k] w) - 1 ⊗ₜ[k] w)) :
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
    letI := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    letI := leftLinearMixedTransport.{w} (χ := χ) (χ' := χ') (hef := hef) ha hS hz he hf hD' hE'
      hb' hc' (by rw [hu, hw, add_innerDerivation_lie_add_innerDerivation,
        restrictCenter_add_innerDerivation, h])
    NatTrans.IsLeftLinear (mixedTransportInnerIso.{w} he hf (hD := hD) (hE := hE) (hD' := hD')
      (hE' := hE') (h := h) u w hu hw).hom (Discrete H) := by
  have h' : (restrictCenter k Λ ⁅D', E'⁆).firstOrderCharacter (e * f) hef χ = χ' := by
    rw [hu, hw, add_innerDerivation_lie_add_innerDerivation, restrictCenter_add_innerDerivation, h]
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ ha hS hz
  let := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} χ' ha hS hz
  let := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
  let := leftLinearMixedTransport.{w} ha hS hz he hf hD' hE' hb' hc' h'
  let := a.restrictScalarsMonoidalLeftAction.{w}
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ ha hS hz
  have := a.isStableUnderLeftAction_relativeDiscreteCentralCharacterModules.{w} χ' ha hS hz
  let := leftLinearMixedRestriction.{w} he hf hS hb hc
  let := leftLinearMixedRestriction.{w} he hf hS hb' hc'
  have := isLeftLinear_mixedRestrictionInnerIso_hom.{w} he hf hS hb hc hb' hc' (1 ⊗ₜ[k] u)
    (1 ⊗ₜ[k] w) (baseChange_eq_add_innerDerivation S hu) (baseChange_eq_add_innerDerivation S hw)
    hbb' hcc'
  -- The mixed transports are by definition the lifts of the mixed restrictions to the fibers.
  exact ObjectProperty.isLeftLinear_of_hom_app
    (F := mixedRestriction he hf (baseChange S D) (baseChange S E))
    (G := mixedRestriction he hf (baseChange S D') (baseChange S E'))
    (mixedRestrictionInnerIso he hf (1 ⊗ₜ[k] u) (1 ⊗ₜ[k] w)
      (baseChange_eq_add_innerDerivation S hu) (baseChange_eq_add_innerDerivation S hw)).hom
    (leftLinearMixedTransport_μₗ_hom ha hS hz he hf hD hE hb hc h)
    (leftLinearMixedTransport_μₗ_hom ha hS hz he hf hD' hE' hb' hc' h')
    (mixedTransportInnerIso_hom_app_hom he hf u w hu hw)

end TauCeti.derivationLieAlgebra
