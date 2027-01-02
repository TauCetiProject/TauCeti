/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Semidirect
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Intertwining.Conj

/-!
# The adjoint representation of a crossed cocycle

Let a monoid `Γ` act by automorphisms on an affine group `G = Spec H` over a commutative ring `k`
whose cotangent space at the identity is finite projective, by a homomorphism `ρ : Γ → Aut H`. Let
`𝔤` be the Lie algebra of `G`. A crossed cocycle `c : Γ → G(A)` with values in the points over a
`k`-algebra `A` gives a homomorphism `γ ↦ (c γ, ρ γ)` to the semidirect product `G(A) ⋊ Aut H`. So
the adjoint representation of the semidirect product gives a representation of `Γ` on `A ⊗ 𝔤`, by
`z ↦ Ad(c γ) (γ • z)`. If `Γ` is a group, then it is also the restriction of the adjoint
representation of `G(A) ⋊ Γ` along `γ ↦ (c γ, γ)`. For the crossed cocycle of a Langlands parameter
`φ` this is the representation that is written `Ad φ`.

This representation commutes with changes of the coefficients. Crossed cocycles that are gauge
equivalent have isomorphic adjoint representations.

## Main definitions

* `TauCeti.CrossedCocycle.adjointRepresentation`: the adjoint representation of a crossed cocycle.
* `TauCeti.CrossedCocycle.adjointRepresentationBaseChangeEquiv`: change of coefficients.
* `TauCeti.CrossedCocycle.adjointRepresentationSMulEquiv`: the isomorphism `Ad(g)` from the adjoint
  representation of `c` to that of `g • c`.

## Main results

* `TauCeti.CrossedCocycle.dualNumberPoint_adjointRepresentation`: the adjoint representation is
  conjugation of the points `1 + ε z` over the dual numbers.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
-/

public section

noncomputable section

open CategoryTheory TensorProduct TauCeti.CommHopfAlgCat

universe u v

namespace TauCeti.CrossedCocycle

attribute [local instance] Derivation.adjointComodule

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Monoid Γ]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  [Module.Projective k (Bialgebra.CotangentSpace k H)] {ρ : Γ →* Aut H}
  {A : Type*} [CommRing A] [Algebra k A] (c : CrossedCocycle (pointsAction ρ A))

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **The adjoint representation of a crossed cocycle** `c` with values in `G(A)`: an element `γ`
acts on `A ⊗ 𝔤` by `z ↦ Ad(c γ) (γ • z)`. -/
def adjointRepresentation : Representation A Γ (A ⊗[k] 𝔤) :=
  (semidirectAdjoint (.id (Aut H)) A).comp <| toSemidirectHom (η := ρ) <|
    c.map (.id _) (α' := (pointsAction (.id _) A).comp ρ) fun γ x ↦ by
      rw [← pointsAction_comp, MonoidHom.id_comp, MonoidHom.id_apply, MonoidHom.id_apply]

/-- The element `γ` acts as the element `(c γ, ρ γ)` of the semidirect product with `Aut H`. -/
theorem adjointRepresentation_eq_semidirectAdjoint_id (γ : Γ) :
    c.adjointRepresentation γ = semidirectAdjoint (.id (Aut H)) A ⟨c γ, ρ γ⟩ := by
  rw [adjointRepresentation, MonoidHom.comp_apply]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- The element `γ` acts on `A ⊗ 𝔤` by `z ↦ Ad(c γ) (γ • z)`. -/
theorem adjointRepresentation_apply (γ : Γ) (z : A ⊗[k] 𝔤) :
    c.adjointRepresentation γ z =
      Comodule.endOfPoint 𝔤 (c γ).ofConv ((tangentAction ρ γ).baseChange A z) := by
  simp only [adjointRepresentation_eq_semidirectAdjoint_id, semidirectAdjoint_apply,
    tangentAction_apply, MonoidHom.id_apply]

open _root_.TrivSqZeroExt Derivation in
/-- **The adjoint representation is conjugation of dual-number points.** The point
`1 + ε Ad(c γ) (γ • z)` of `G(A[ε])` is `c γ * γ • (1 + ε z) * (c γ)⁻¹`. -/
theorem dualNumberPoint_adjointRepresentation (γ : Γ) (z : A ⊗[k] 𝔤) :
    (tangentScalarExtensionEquiv (c.adjointRepresentation γ z)).dualNumberPoint =
      AlgHom.mapValue (inlAlgHom k A A) (c γ) *
        pointsAction ρ _ γ (tangentScalarExtensionEquiv z).dualNumberPoint *
          (AlgHom.mapValue (inlAlgHom k A A) (c γ))⁻¹ := by
  have h : pointsAction (.id (Aut H)) (TrivSqZeroExt A A) (ρ γ) = pointsAction ρ _ γ := by
    rw [← MonoidHom.comp_apply, ← pointsAction_comp, MonoidHom.id_comp]
  rw [adjointRepresentation_eq_semidirectAdjoint_id, dualNumberPoint_semidirectAdjoint, h]

/-- Let a group `Q` act on `G`, and let `q` be an element of `Q` that acts on the Lie algebra as `γ`
does, for example because it acts on `G` as `γ` does. Then `γ` acts as the element `(c γ, q)` of the
semidirect product with `Q`. If `Γ` is a group, then this applies to `Q = Γ` and `q = γ`. -/
theorem adjointRepresentation_eq_semidirectAdjoint {Q : Type*} [Group Q] {ρ' : Q →* Aut H} {γ : Γ}
    {q : Q} (hρ : tangentAction ρ γ = tangentAction ρ' q) :
    c.adjointRepresentation γ = semidirectAdjoint ρ' A ⟨c γ, q⟩ :=
  LinearMap.ext fun z ↦ by
    simp only [adjointRepresentation_apply, semidirectAdjoint_apply, hρ]

/-- If `Γ` acts on `G` through a homomorphism `η` to a group `Q`, then the adjoint representation of
a crossed cocycle `c` is the restriction of the adjoint representation of `G(A) ⋊ Q` along
`γ ↦ (c γ, η γ)`. The module `TauCeti.CrossedCocycle.twistedCoadjointInvariants` is defined with
this restriction. -/
theorem semidirectAdjoint_comp_toSemidirectHom {Q : Type*} [Group Q] {ρ : Q →* Aut H} {η : Γ →* Q}
    (c : CrossedCocycle ((pointsAction ρ A).comp η)) :
    (semidirectAdjoint ρ A).comp c.toSemidirectHom =
      (c.map (.id _) (α' := pointsAction (ρ.comp η) A) fun γ x ↦ by
        rw [pointsAction_comp, MonoidHom.id_apply, MonoidHom.id_apply]).adjointRepresentation := by
  refine MonoidHom.ext fun γ ↦ ?_
  rw [adjointRepresentation_eq_semidirectAdjoint (ρ' := ρ) (q := η γ) _
    (by simp only [tangentAction_apply, MonoidHom.comp_apply]), MonoidHom.comp_apply]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- The action of `γ` in the adjoint representation of `c` depends only on `c γ` and on the action
of `γ` on the Lie algebra. In particular, inflation of crossed cocycles is inflation of
representations. -/
theorem adjointRepresentation_eq_of_apply_eq {Γ' : Type*} [Monoid Γ'] {ρ' : Γ' →* Aut H}
    {c' : CrossedCocycle (pointsAction ρ' A)} {γ : Γ} {γ' : Γ'}
    (hρ : tangentAction ρ γ = tangentAction ρ' γ') (h : c γ = c' γ') :
    c.adjointRepresentation γ = c'.adjointRepresentation γ' :=
  LinearMap.ext fun z ↦ by simp only [adjointRepresentation_apply, hρ, h]

/-- The adjoint representation of the unit crossed cocycle is the action of `Γ` on the Lie
algebra. -/
@[simp]
theorem adjointRepresentation_one (γ : Γ) :
    (1 : CrossedCocycle (pointsAction ρ A)).adjointRepresentation γ =
      (tangentAction ρ γ).baseChange A := by
  refine LinearMap.ext fun z ↦ ?_
  simp [adjointRepresentation_apply]

/-- **Gauge transformations conjugate the adjoint representation**: `γ` acts in the adjoint
representation of `g • c` as `Ad(g) ∘ Ad(c)(γ) ∘ Ad(g⁻¹)`. -/
theorem adjointRepresentation_smul (g : WithConv (H →ₐ[k] A)) (γ : Γ) :
    (g • c).adjointRepresentation γ =
      Comodule.endOfPoint 𝔤 g.ofConv ∘ₗ c.adjointRepresentation γ ∘ₗ
        Comodule.endOfPoint 𝔤 (g⁻¹).ofConv := by
  simp only [adjointRepresentation, map_smul, MonoidHom.comp_apply, toSemidirectHom_smul, map_mul,
    MonoidHom.id_apply, ← map_inv, semidirectAdjoint_inl, Module.End.mul_eq_comp,
    LinearMap.comp_assoc]

/-- **Gauge equivalent crossed cocycles have isomorphic adjoint representations**: `Ad(g)` is an
isomorphism from the adjoint representation of `c` to that of `g • c`. -/
def adjointRepresentationSMulEquiv (g : WithConv (H →ₐ[k] A)) :
    c.adjointRepresentation.Equiv (g • c).adjointRepresentation :=
  (Representation.Equiv.ofEq (by rw [adjointRepresentation])).trans <|
    (Representation.compConjEquiv (semidirectAdjoint (.id (Aut H)) A) _
      (SemidirectProduct.inl g)).trans <| .ofEq <| MonoidHom.ext fun γ ↦ by
        simp [adjointRepresentation, map_smul, toSemidirectHom_smul]

@[simp]
theorem adjointRepresentationSMulEquiv_apply (g : WithConv (H →ₐ[k] A)) (z : A ⊗[k] 𝔤) :
    c.adjointRepresentationSMulEquiv g z = Comodule.endOfPoint 𝔤 g.ofConv z := by
  simp only [adjointRepresentationSMulEquiv, Representation.Equiv.trans_apply,
    Representation.Equiv.ofEq_apply, Representation.compConjEquiv_apply, semidirectAdjoint_inl]

@[simp]
theorem adjointRepresentationSMulEquiv_symm_apply (g : WithConv (H →ₐ[k] A)) (z : A ⊗[k] 𝔤) :
    (c.adjointRepresentationSMulEquiv g).symm z = Comodule.endOfPoint 𝔤 (g⁻¹).ofConv z := by
  have h : c.adjointRepresentationSMulEquiv g (Comodule.endOfPoint 𝔤 (g⁻¹).ofConv z) = z := by
    rw [adjointRepresentationSMulEquiv_apply, ← LinearMap.comp_apply, Comodule.endOfPoint_comp_inv,
      LinearMap.id_apply]
  rw [← Representation.Equiv.symm_apply_apply (c.adjointRepresentationSMulEquiv g)
    (Comodule.endOfPoint 𝔤 (g⁻¹).ofConv z), h]

/-- The adjoint representation is natural in the coefficients. -/
theorem rTensor_adjointRepresentation {B : Type*} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    (γ : Γ) (z : A ⊗[k] 𝔤) :
    f.toLinearMap.rTensor 𝔤 (c.adjointRepresentation γ z) =
      (c.map _ (mapValue_pointsAction ρ f)).adjointRepresentation γ
        (f.toLinearMap.rTensor 𝔤 z) := by
  rw [adjointRepresentation_eq_semidirectAdjoint_id, AlgHom.rTensor_semidirectAdjoint,
    adjointRepresentation_eq_semidirectAdjoint_id, map_apply]

/-- **Change of coefficients.** The scalar extension to `B` of the adjoint representation of `c` is
the adjoint representation of the image of `c` in `G(B)`. -/
def adjointRepresentationBaseChangeEquiv (B : Type*) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] :
    (Representation.baseChange B c.adjointRepresentation).Equiv (c.map _
      (mapValue_pointsAction ρ (IsScalarTower.toAlgHom k A B))).adjointRepresentation :=
  .mk (AlgebraTensorModule.cancelBaseChange k A B B 𝔤) fun γ ↦ by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b y =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.baseChange_apply,
        LinearMap.baseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul_eq_smul_rTensor,
        _root_.map_smul, rTensor_adjointRepresentation]

/-- The change of coefficients sends `b ⊗ (a ⊗ ξ)` to `(a • b) ⊗ ξ`. -/
@[simp]
theorem adjointRepresentationBaseChangeEquiv_tmul_tmul {B : Type*} [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] (b : B) (a : A) (ξ : 𝔤) :
    c.adjointRepresentationBaseChangeEquiv B (b ⊗ₜ (a ⊗ₜ ξ)) = (a • b) ⊗ₜ ξ := by
  simp [adjointRepresentationBaseChangeEquiv]

/-- The inverse of the change of coefficients sends `b ⊗ ξ` to `b ⊗ (1 ⊗ ξ)`. -/
@[simp]
theorem adjointRepresentationBaseChangeEquiv_symm_tmul {B : Type*} [CommRing B] [Algebra k B]
    [Algebra A B] [IsScalarTower k A B] (b : B) (ξ : 𝔤) :
    (c.adjointRepresentationBaseChangeEquiv B).symm (b ⊗ₜ ξ) = b ⊗ₜ ((1 : A) ⊗ₜ ξ) := by
  simp [adjointRepresentationBaseChangeEquiv, Representation.Equiv.mk_symm]

end TauCeti.CrossedCocycle
