/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Loop
public import TauCeti.Algebra.Lie.Current.AdjointLift.Enveloping
public import TauCeti.Algebra.Lie.Current.CoordinateAction

import TauCeti.RingTheory.LaurentSeries.Substitution.Form

/-!
# Loops and coordinate changes on the affine Lie algebra and its enveloping algebra

Let `G` be an affine group over a field `K`, with finite-dimensional cotangent space and Lie algebra
`𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, and let `ĝ = 𝔤⸨t⸩ ⊕ K K` be the residue central
extension of `Φ`. Two groups act on `ĝ` and on its enveloping algebra `U = U(ĝ) / (ι K - a)`:

* the loops `g ∈ G(K⸨t⸩)` preserving `Φ`, through `TauCeti.CurrentAlgebra.MaurerCartanAction.lift`
  and `TauCeti.CurrentAlgebra.MaurerCartanAction.envelopingAut` for their Maurer–Cartan action
  `TauCeti.CurrentAlgebra.loopMaurerCartanAction`;
* the coordinate changes of `K⟦t⟧`, which substitute in the currents and fix the central element,
  through `TauCeti.CurrentAlgebra.coordinateExtensionLieEquiv` and
  `TauCeti.CurrentAlgebra.coordinateEnvelopingAut`.

A formal coordinate `φ` also acts on loops, by `φ • g = σ ∘ g` where `σ` is the substitution of the
inverse coordinate `φ⁻¹`, `σ(f) = f(φ⁻¹)`. Writing `a_g` and `a_σ` for the actions of `g` and `σ`,
this file proves the semidirect conjugacy

`a_(φ • g) = a_σ a_g a_σ⁻¹`

on `ĝ` (`TauCeti.CurrentAlgebra.lift_loopMaurerCartanAction_smul_coordinateExtensionLieEquiv`) and
on `U` (`TauCeti.CurrentAlgebra.envelopingAut_loopMaurerCartanAction_smul`). The adjoint action is
natural in the coefficients (`TauCeti.CurrentAlgebra.loopAdjoint_smul_substLieEquiv`), while the
logarithmic derivative transforms as a differential form, `dlog (φ • g) = (φ⁻¹)' · σ(dlog g)`
(`TauCeti.CurrentAlgebra.loopLogDeriv_smul`), so the central term `Res Φ(dlog g, Ad g u)` is
unchanged by invariance of the residue. Hence `(g, φ) ↦ a_g a_σ` is an action of the semidirect
product of the loops and the coordinate changes on `U`
(`TauCeti.CurrentAlgebra.loopSemidirectEnvelopingAut`).

The transformation laws of the adjoint action and of the logarithmic derivative, and the action of
formal coordinates on the loops preserving `Φ`, are proved over every commutative ring, for `G` with
finite projective cotangent space. The statements on `ĝ` and its enveloping algebra are over a
field, of any characteristic. The conjugacy on the completion of `U` is in
`TauCeti.Algebra.Lie.Current.AdjointLift.CompletedCoordinate`.

## Main definitions

* `TauCeti.CurrentAlgebra.instMulDistribMulActionAdjointFormStabilizer`: coordinate changes act
  on the loops preserving `Φ`.
* `TauCeti.CurrentAlgebra.loopSemidirectEnvelopingAut`: the action of the semidirect product of
  loops and coordinate changes on the enveloping algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, and §§3.5.2–3.5.3, pp. 89–91, for the actions of the loop group and of the
  group of coordinate changes on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries
open TauCeti.UniversalEnvelopingAlgebra WithConv

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Ring

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)

/-! ### The adjoint action and the logarithmic derivative -/

/-- **The adjoint action commutes with coordinate changes**: `Ad (φ • g) (σ u) = σ (Ad g u)`, where
`σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem loopAdjoint_smul_substLieEquiv (φ : FormalCoordinate R) (g : WithConv (H →ₐ[R] R⸨X⸩))
    (u : currentAlgebra R 𝔤) :
    loopAdjoint R H (φ • g) (substLieEquiv φ⁻¹ u) = substLieEquiv φ⁻¹ (loopAdjoint R H g u) := by
  -- Naturality of the adjoint action in the coefficient algebra, along `σ : R⸨X⸩ → R⸨X⸩`.
  rw [loopAdjoint_apply, loopAdjoint_apply, substLieEquiv_apply, substLieEquiv_apply,
    LaurentSeries.smul_def, Derivation.rTensor_adjointLieAut]

/-- **The logarithmic derivative of a loop transforms as a differential form** under a coordinate
change: `dlog (φ • g) = (φ⁻¹)' · σ(dlog g)`, where `σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem loopLogDeriv_smul (φ : FormalCoordinate R) (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H (φ • g) =
      _root_.LaurentSeries.derivative R (φ⁻¹.toPowerSeries : R⸨X⸩) •
        substLieEquiv φ⁻¹ (loopLogDeriv R H g) := by
  -- `σ_(φ⁻¹)` intertwines `d/dt` with the derivation `D' = ((φ⁻¹)')⁻¹ d/dt`.
  let D := relativeLaurentSeriesDerivation R R
  let D' : Derivation R R⸨X⸩ R⸨X⸩ := ((φ⁻¹.derivativeUnit⁻¹ : R⸨X⸩ˣ) : R⸨X⸩) • D
  have hD : D = _root_.LaurentSeries.derivative R (φ⁻¹.toPowerSeries : R⸨X⸩) • D' := by
    rw [smul_smul, ← FormalCoordinate.val_derivativeUnit, Units.mul_inv, one_smul]
  have hσ (f : R⸨X⸩) : D' ((LaurentSeries.substAlgEquivRestrictScalars R φ⁻¹).toAlgHom f) =
      (LaurentSeries.substAlgEquivRestrictScalars R φ⁻¹).toAlgHom (D f) := by
    simp only [D', D, smul_apply, relativeLaurentSeriesDerivation_apply,
      AlgEquiv.coe_toAlgHom, LaurentSeries.substAlgEquivRestrictScalars_apply,
      LaurentSeries.derivative_substAlgEquiv, ← FormalCoordinate.val_derivativeUnit, smul_eq_mul]
    rw [mul_comm, mul_assoc, Units.mul_inv, mul_one]
  apply (Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)).injective
  rw [tangentScalarExtensionEquiv_loopLogDeriv, map_smul, substLieEquiv_apply,
    ← Derivation.mapValue_tangentScalarExtensionEquiv, tangentScalarExtensionEquiv_loopLogDeriv,
    Derivation.mapValue_pointRightLogDeriv D _ D' hσ, ← LaurentSeries.smul_def,
    ← Derivation.pointRightLogDeriv_smul, ← hD]

/-! ### Coordinate changes on the loops preserving a form -/

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- Coordinate changes carry loops preserving `Φ` to loops preserving `Φ`. -/
theorem smul_mem_adjointFormStabilizer (φ : FormalCoordinate R) {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ) :
    φ • g ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ := by
  rw [LaurentSeries.smul_def]
  exact Derivation.mapValue_mem_adjointFormStabilizer _ hg

/-- A coordinate change of a loop preserves `Φ` exactly when the loop does. -/
theorem smul_mem_adjointFormStabilizer_iff (φ : FormalCoordinate R)
    {g : WithConv (H →ₐ[R] R⸨X⸩)} :
    φ • g ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ ↔ g ∈ Derivation.adjointFormStabilizer R⸨X⸩ Φ :=
  ⟨fun hg ↦ by simpa using smul_mem_adjointFormStabilizer φ⁻¹ hg, smul_mem_adjointFormStabilizer φ⟩

/-- Formal coordinates act by group automorphisms on the loops preserving `Φ`, by the restriction of
their action on all loops. -/
instance instMulDistribMulActionAdjointFormStabilizer :
    MulDistribMulAction (FormalCoordinate R) (Derivation.adjointFormStabilizer R⸨X⸩ Φ) :=
  letI : SMul (FormalCoordinate R) (Derivation.adjointFormStabilizer R⸨X⸩ Φ) :=
    ⟨fun φ g ↦ ⟨φ • (g : WithConv (H →ₐ[R] R⸨X⸩)), smul_mem_adjointFormStabilizer φ g.property⟩⟩
  Subtype.coe_injective.mulDistribMulAction (Derivation.adjointFormStabilizer R⸨X⸩ Φ).subtype
    fun _ _ ↦ rfl

/-- The action on the loops preserving `Φ` is the action on loops. -/
@[simp]
theorem coe_smul_adjointFormStabilizer (φ : FormalCoordinate R)
    (g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) :
    ((φ • g : Derivation.adjointFormStabilizer R⸨X⸩ Φ) : WithConv (H →ₐ[R] R⸨X⸩)) =
      φ • (g : WithConv _) :=
  (rfl)

end Ring

section Field

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))) (hΦs : Φ.IsSymm)
  (a : K)

/-! ### The semidirect conjugacy -/

/-- **The affine action of loops commutes with coordinate changes**: on `ĝ`, acting by `φ • g` after
substituting `φ⁻¹` is substituting `φ⁻¹` after acting by `g`. -/
theorem lift_loopMaurerCartanAction_smul_coordinateExtensionLieEquiv (φ : FormalCoordinate K)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ)
    (v : LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) :
    (loopMaurerCartanAction K H Φ).lift hΦ hΦs (φ • g)
        (coordinateExtensionLieEquiv Φ hΦ hΦs φ⁻¹.substAlgEquiv v) =
      coordinateExtensionLieEquiv Φ hΦ hΦs φ⁻¹.substAlgEquiv
        ((loopMaurerCartanAction K H Φ).lift hΦ hΦs g v) := by
  obtain ⟨⟨u, z⟩, rfl⟩ := (LieAlgebra.ofProd _).surjective v
  simp only [coordinateExtensionLieEquiv_ofProd, MaurerCartanAction.lift_ofProd,
    loopMaurerCartanAction_toMonoidHom_apply, loopMaurerCartanAction_logDeriv,
    FormalCoordinate.ofAlgEquiv_substAlgEquiv, coe_smul_adjointFormStabilizer,
    loopAdjoint_smul_substLieEquiv, loopLogDeriv_smul,
    residueProductPairing_derivative_smul_substLieEquiv]

/-- **The semidirect conjugacy on the enveloping algebra**: `a_(φ • g) = a_σ a_g a_σ⁻¹` on
`U(ĝ) / (ι K - a)`, where `σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem envelopingAut_loopMaurerCartanAction_smul (φ : FormalCoordinate K)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    (loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a (φ • g) =
      coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv *
        (loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a g *
        (coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact AlgEquiv.coe_toAlgHom_injective <| CentralQuotient.algHom_ext fun x ↦ by
    simp [lift_loopMaurerCartanAction_smul_coordinateExtensionLieEquiv]

/-! ### The joint action -/

/-- **Loops and coordinate changes act jointly on the enveloping algebra** `U(ĝ) / (ι K - a)`. The
pair `(g, φ)` acts by `a_g a_σ`, where `σ` substitutes the inverse coordinate `φ⁻¹`; this is a group
homomorphism from the semidirect product, with `(g, φ) (h, ψ) = (g (φ • h), φ ψ)`. -/
def loopSemidirectEnvelopingAut :
    Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
        FormalCoordinate K →*
      (CentralQuotient K (LieAlgebra.ofTwoCocycle.centralElement
          (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) a ≃ₐ[K]
        CentralQuotient K (LieAlgebra.ofTwoCocycle.centralElement
          (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) a) :=
  SemidirectProduct.lift ((loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a)
    ((coordinateEnvelopingAut Φ hΦ hΦs a).comp
      ((MulEquiv.inv' _).symm.toMonoidHom.comp
        (FormalCoordinate.substAlgEquivMulEquiv K).toMonoidHom))
    fun φ ↦ MonoidHom.ext fun g ↦ by
      simp [envelopingAut_loopMaurerCartanAction_smul]

/-- The pair `(g, φ)` acts by the coordinate change of the inverse coordinate `φ⁻¹`, followed by the
loop `g`. -/
theorem loopSemidirectEnvelopingAut_apply
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K) :
    loopSemidirectEnvelopingAut hΦ hΦs a p =
      (loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a p.left *
        coordinateEnvelopingAut Φ hΦ hΦs a p.right⁻¹.substAlgEquiv := by
  simp [loopSemidirectEnvelopingAut, SemidirectProduct.lift]

/-- On loops the joint action is the action of loops. -/
@[simp]
theorem loopSemidirectEnvelopingAut_inl (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    loopSemidirectEnvelopingAut hΦ hΦs a (SemidirectProduct.inl g) =
      (loopMaurerCartanAction K H Φ).envelopingAut hΦ hΦs a g := by
  simp [loopSemidirectEnvelopingAut]

/-- On coordinate changes the joint action substitutes the inverse coordinate. -/
@[simp]
theorem loopSemidirectEnvelopingAut_inr (φ : FormalCoordinate K) :
    loopSemidirectEnvelopingAut hΦ hΦs a (SemidirectProduct.inr φ) =
      coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv := by
  simp [loopSemidirectEnvelopingAut]

end Field

end TauCeti.CurrentAlgebra
