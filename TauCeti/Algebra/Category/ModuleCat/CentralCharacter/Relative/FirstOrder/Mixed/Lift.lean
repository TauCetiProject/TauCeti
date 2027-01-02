/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.FirstOrder.Mixed.Twist
public import TauCeti.CategoryTheory.Bicategory.Functor.EquivariantGroupoidLift.LeftLinear

/-!
# Mixed second-order transport in an equivariant lift

Let `Λ` be a topological algebra over a commutative ring `k`, with center `Z`, let `S` be a
commutative `k`-algebra with two scalars `e` and `f` of square zero, and let a monoid `H` act on
`S ⊗[k] Λ`. Let `χ p : Z → S` be characters indexed by the objects of a category `Γ`, and let `L` be
a coherent equivariant lift over `Γ` for the twisting actions on the strict character fibers
`C(χ p)`, that is, a coherent system of equivariant functors `C(χ p) ⥤ C(χ q)`.

Suppose that along certain arrows of `Γ` the transport of `L` is known: along `g₁ : p ⟶ p₁` and
`g₃ : p₃ ⟶ p₂` it is isomorphic to restriction of scalars along `1 + e D`, and along `g₂ : p₁ ⟶ p₂`
and `g₄ : p₄ ⟶ p₃` to restriction of scalars along `1 + f E`, for continuous derivations `D` and `E`
of `Λ`. Then transport along the path `g₁ ≫ g₂ ≫ g₃⁻¹ ≫ g₄⁻¹` is isomorphic to the mixed transport
of `D` and `E`, hence to restriction of scalars along `1 + e f ⁅D, E⁆`. If the given isomorphisms
are equivariant, so is this one.

## Main definitions

* `TauCeti.derivationLieAlgebra.actionTransportIsoMixedTransport`: the isomorphism of transport
  along the path with the mixed transport.

## Main results

* `TauCeti.derivationLieAlgebra.isLeftLinear_actionTransportIsoMixedTransport_hom`: it is
  equivariant.

## References

* Edward Frenkel and Dennis Gaitsgory, *Local geometric Langlands correspondence and affine
  Kac–Moody algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253,
  Birkhäuser, 2006: categories of modules whose central character varies over a commutative base,
  with the action of the loop group.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction TauCeti.EquivariantGroupoidLift
open scoped TensorProduct ModuleCat.Algebra

universe w v v₁ u₁ u₂

namespace TauCeti.derivationLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Γ : Type u₁} [Category.{v₁} Γ] {H : Type u₂} [Monoid H] {k : Type*} [CommRing k]
  {Λ : Type v} [Ring Λ] [Algebra k Λ] [TopologicalSpace Λ] {S : Type*} [CommRing S] [Algebra k S]
  {a : H →* RingAut (S ⊗[k] Λ)}
  {ha : ∀ h, IsCoefficientwiseContinuous fun l => (a h).symm ((1 : S) ⊗ₜ[k] l)}
  {hS : ∀ h s, a h (algebraMap S (S ⊗[k] Λ) s) = algebraMap S (S ⊗[k] Λ) s}
  {hz : ∀ h (z : Subalgebra.center k Λ), a h ((1 : S) ⊗ₜ[k] (z : Λ)) = 1 ⊗ₜ[k] (z : Λ)}
  {χ : Γ → (Subalgebra.center k Λ →ₐ[k] S)}
  {L : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    EquivariantGroupoidLift Γ fun p ↦
      pseudofunctor H (relativeDiscreteCentralCharacterModules.{w} (χ p)).FullSubcategory}
  {e f : S} (he : e * e = 0) (hf : f * f = 0) {D E : derivationLieAlgebra k Λ}
  {hD : Continuous (D : Module.End k Λ)} {hE : Continuous (E : Module.End k Λ)}
  {p p₁ p₂ p₃ p₄ : Γ} {g₁ : p ⟶ p₁} {g₂ : p₁ ⟶ p₂} {g₃ : p₃ ⟶ p₂} {g₄ : p₄ ⟶ p₃}
  [IsIso g₃] [IsIso g₄]
  {h₁ : (restrictCenter k Λ D).firstOrderCharacter e he (χ p) = χ p₁}
  {h₂ : (restrictCenter k Λ E).firstOrderCharacter f hf (χ p₁) = χ p₂}
  {h₃ : (restrictCenter k Λ D).firstOrderCharacter e he (χ p₃) = χ p₂}
  {h₄ : (restrictCenter k Λ E).firstOrderCharacter f hf (χ p₄) = χ p₃}
  {hef : e * f * (e * f) = 0}
  (h : (restrictCenter k Λ ⁅D, E⁆).firstOrderCharacter (e * f) hef (χ p) = χ p₄)
  (i₁ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    L.actionTransport g₁ ≅ (firstOrderTransport.{w} e he hD h₁).functor)
  (i₂ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    L.actionTransport g₂ ≅ (firstOrderTransport.{w} f hf hE h₂).functor)
  (i₃ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    L.actionTransport g₃ ≅ (firstOrderTransport.{w} e he hD h₃).functor)
  (i₄ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    L.actionTransport g₄ ≅ (firstOrderTransport.{w} f hf hE h₄).functor)
  (g : p ⟶ p₄) (hg : g₁ ≫ g₂ ≫ inv g₃ ≫ inv g₄ = g)

/-- **Transport along a commutator path is mixed transport.** Let `L` be an equivariant lift whose
transport is restriction of scalars along `1 + e D` for the arrows `g₁` and `g₃`, and along
`1 + f E` for the arrows `g₂` and `g₄`. Then transport along `g₁ ≫ g₂ ≫ g₃⁻¹ ≫ g₄⁻¹` is isomorphic
to the mixed transport of `D` and `E`. -/
noncomputable def actionTransportIsoMixedTransport :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    L.actionTransport g ≅ mixedTransport.{w} he hf hD hE h :=
  letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  actionTransportIsoComp i₁ (actionTransportIsoComp i₂
      (actionTransportIsoComp (actionTransportIsoInv i₃) (actionTransportIsoInv i₄) _ rfl)
        _ rfl) g hg ≪≫
    mixedTransportCompIso he hf h₁ h₂ h₃ h₄

/-- The isomorphism between transport along a commutator path and mixed transport is composed of the
given isomorphisms, by `TauCeti.EquivariantGroupoidLift.actionTransportIsoComp` and
`TauCeti.EquivariantGroupoidLift.actionTransportIsoInv`, and of the isomorphism of the composite of
the four transports with the mixed transport. -/
theorem actionTransportIsoMixedTransport_eq :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    actionTransportIsoMixedTransport he hf h i₁ i₂ i₃ i₄ g hg =
      actionTransportIsoComp i₁ (actionTransportIsoComp i₂
        (actionTransportIsoComp (actionTransportIsoInv i₃) (actionTransportIsoInv i₄) _ rfl)
          _ rfl) g hg ≪≫
        mixedTransportCompIso he hf h₁ h₂ h₃ h₄ :=
  (rfl)

/-- The isomorphism between transport along a commutator path and mixed transport is equivariant, if
the given isomorphisms are, for inner corrections `b` of `D` and `c` of `E`. -/
theorem isLeftLinear_actionTransportIsoMixedTransport_hom {b c : H → S ⊗[k] Λ}
    (hb : IsInnerCorrection a (baseChange S D) b) (hc : IsInnerCorrection a (baseChange S E) c)
    (hi₁ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₁
      NatTrans.IsLeftLinear i₁.hom (Discrete H))
    (hi₂ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      letI := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₂
      NatTrans.IsLeftLinear i₂.hom (Discrete H))
    (hi₃ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      letI := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₃
      NatTrans.IsLeftLinear i₃.hom (Discrete H))
    (hi₄ : letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
      letI := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₄
      NatTrans.IsLeftLinear i₄.hom (Discrete H)) :
    letI (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
    letI := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
    NatTrans.IsLeftLinear (actionTransportIsoMixedTransport he hf h i₁ i₂ i₃ i₄ g hg).hom
      (Discrete H) := by
  let (p : Γ) := a.relativeDiscreteCentralCharacterMonoidalLeftAction.{w} (χ p) ha hS hz
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₁
  let := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₂
  let := leftLinearFirstOrderTransport.{w} ha hS hz he hD hb h₃
  let := leftLinearFirstOrderTransport.{w} ha hS hz hf hE hc h₄
  let := (firstOrderTransport.{w} e he hD h₃).inverseLeftLinear (Discrete H)
  let := (firstOrderTransport.{w} f hf hE h₄).inverseLeftLinear (Discrete H)
  let := leftLinearMixedTransport.{w} ha hS hz he hf hD hE hb hc h
  have := isLeftLinear_actionTransportIsoInv_hom i₃
  have := isLeftLinear_actionTransportIsoInv_hom i₄
  have := isLeftLinear_mixedTransportCompIso_hom.{w} ha hS hz he hf hD hE hb hc h h₁ h₂ h₃ h₄
  rw [actionTransportIsoMixedTransport_eq, Iso.trans_hom]
  infer_instance

end TauCeti.derivationLieAlgebra
