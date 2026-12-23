/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.CoordinateAction.Loop
public import TauCeti.Algebra.Lie.Current.AdjointLift.Completion
public import TauCeti.Algebra.Lie.Current.CompletedCoordinateAction

import TauCeti.RingTheory.LaurentSeries.Substitution.Form

/-!
# Loops and coordinate changes on the completed enveloping algebra

Let `G` be an affine group over a field `K`, with finite-dimensional cotangent space and Lie algebra
`𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, and let `ĝ = 𝔤⸨t⸩ ⊕ K K` be the residue central
extension of `Φ`. Two groups act on `ĝ`, on its enveloping algebra `U(ĝ) / (ι K - a)` and on the
completion `Û` of that algebra:

* the loops `g ∈ G(K⸨t⸩)` preserving `Φ`, through `TauCeti.CurrentAlgebra.loopLift`,
  `TauCeti.CurrentAlgebra.loopEnvelopingAut` and
  `TauCeti.CurrentAlgebra.loopCompletedEnvelopingAut`;
* the coordinate changes of `K⟦t⟧`, which substitute in the currents and fix the central element,
  through `TauCeti.CurrentAlgebra.coordinateExtensionLieEquiv`,
  `TauCeti.CurrentAlgebra.coordinateEnvelopingAut` and
  `TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut`.

A formal coordinate `φ` also acts on loops, by `φ • g = σ ∘ g` where `σ` is the substitution of the
inverse coordinate `φ⁻¹`, `σ(f) = f(φ⁻¹)`. Writing `a_g` and `a_σ` for the actions of `g` and `σ` on
`Û`, this file proves the semidirect conjugacy

`a_(φ • g) = a_σ a_g a_σ⁻¹`

(`TauCeti.CurrentAlgebra.loopCompletedEnvelopingAut_smul`), so that `(g, φ) ↦ a_g a_σ` is an action
of the semidirect product of the loops and the coordinate changes on `Û`
(`TauCeti.CurrentAlgebra.loopSemidirectCompletedEnvelopingAut`). It comes from `ĝ`: the adjoint
action is natural in the coefficients
(`TauCeti.CurrentAlgebra.loopAdjoint_smul_substLieEquiv`), while the logarithmic derivative
transforms as a differential form, `dlog (φ • g) = (φ⁻¹)' · σ(dlog g)`
(`TauCeti.CurrentAlgebra.loopLogDeriv_smul`), so the central term `Res Φ(dlog g, Ad g u)` is
unchanged by invariance of the residue.

The transformation laws of the adjoint action and of the logarithmic derivative, and the action of
formal coordinates on the loops preserving `Φ`, are proved over every commutative ring, for `G` with
finite projective cotangent space. The statements on `ĝ` and its enveloping algebras are over a
field, of any characteristic.

## Main definitions

* `TauCeti.CurrentAlgebra.instMulDistribMulActionLoopFormStabilizer`: coordinate changes act on the
  loops preserving `Φ`.
* `TauCeti.CurrentAlgebra.loopSemidirectCompletedEnvelopingAut`: the action of the semidirect
  product on the completed enveloping algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, and §§3.5.2–3.5.3, pp. 89–91, for the actions of the loop group and of the
  group of coordinate changes on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries
open TauCeti.UniversalEnvelopingAlgebra WithConv
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

section Ring

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "e" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

/-! ### The adjoint action and the logarithmic derivative -/

/-- **The adjoint action commutes with coordinate changes**: `Ad (φ • g) (σ u) = σ (Ad g u)`, where
`σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem loopAdjoint_smul_substLieEquiv (φ : FormalCoordinate R) (g : WithConv (H →ₐ[R] R⸨X⸩))
    (u : currentAlgebra R 𝔤) :
    loopAdjoint R H (φ • g) (substLieEquiv φ⁻¹ u) = substLieEquiv φ⁻¹ (loopAdjoint R H g u) := by
  rw [loopAdjoint_apply, loopAdjoint_apply, Derivation.adjointLieEquiv_apply,
    Derivation.adjointLieEquiv_apply, substLieEquiv_apply, substLieEquiv_apply,
    LaurentSeries.smul_def]
  -- Naturality of the adjoint action in the coefficient algebra, along `σ : R⸨X⸩ → R⸨X⸩`.
  exact (Derivation.rTensor_adjointActionHom (A := CommAlgCat.of R R⸨X⸩)
    (B := CommAlgCat.of R R⸨X⸩) _ g u).symm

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
  apply (e).injective
  rw [tangentScalarExtensionEquiv_loopLogDeriv, map_smul, substLieEquiv_apply,
    ← Derivation.mapValue_tangentScalarExtensionEquiv, tangentScalarExtensionEquiv_loopLogDeriv,
    Derivation.mapValue_pointRightLogDeriv D _ D' hσ, ← LaurentSeries.smul_def,
    ← Derivation.pointRightLogDeriv_smul, ← hD]

/-! ### Coordinate changes on the loops preserving a form -/

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- Coordinate changes carry loops preserving `Φ` to loops preserving `Φ`. -/
theorem smul_mem_loopFormStabilizer (φ : FormalCoordinate R) {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) : φ • g ∈ loopFormStabilizer R H Φ := by
  rw [mem_loopFormStabilizer_iff] at hg ⊢
  intro u v
  obtain ⟨u, rfl⟩ := (substLieEquiv φ⁻¹).surjective u
  obtain ⟨v, rfl⟩ := (substLieEquiv φ⁻¹).surjective v
  rw [LieEquiv.coe_toLieHom, loopAdjoint_smul_substLieEquiv, loopAdjoint_smul_substLieEquiv,
    baseChange_substLieEquiv, baseChange_substLieEquiv, hg u v]

/-- A coordinate change of a loop preserves `Φ` exactly when the loop does. -/
theorem smul_mem_loopFormStabilizer_iff (φ : FormalCoordinate R)
    {g : WithConv (H →ₐ[R] R⸨X⸩)} :
    φ • g ∈ loopFormStabilizer R H Φ ↔ g ∈ loopFormStabilizer R H Φ :=
  ⟨fun hg ↦ by simpa using smul_mem_loopFormStabilizer φ⁻¹ hg, smul_mem_loopFormStabilizer φ⟩

/-- Formal coordinates act by group automorphisms on the loops preserving `Φ`, by the restriction of
their action on all loops. -/
instance instMulDistribMulActionLoopFormStabilizer :
    MulDistribMulAction (FormalCoordinate R) (loopFormStabilizer R H Φ) where
  smul φ g := ⟨φ • (g : WithConv (H →ₐ[R] R⸨X⸩)), smul_mem_loopFormStabilizer φ g.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul φ ψ g := Subtype.ext (mul_smul φ ψ (g : WithConv (H →ₐ[R] R⸨X⸩)))
  smul_mul φ g h := Subtype.ext (smul_mul' φ (g : WithConv (H →ₐ[R] R⸨X⸩)) h)
  smul_one φ := Subtype.ext (smul_one φ)

/-- The action on the loops preserving `Φ` is the action on loops. -/
@[simp]
theorem coe_smul_loopFormStabilizer (φ : FormalCoordinate R) (g : loopFormStabilizer R H Φ) :
    ((φ • g : loopFormStabilizer R H Φ) : WithConv (H →ₐ[R] R⸨X⸩)) = φ • (g : WithConv _) :=
  (rfl)

end Ring

section Field

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]

local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K H)

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))) (hΦs : Φ.IsSymm)

/-! ### The semidirect conjugacy -/

/-- **The affine action of loops commutes with coordinate changes**: on `ĝ`, acting by `φ • g` after
substituting `φ⁻¹` is substituting `φ⁻¹` after acting by `g`. -/
theorem loopLift_smul_coordinateExtensionLieEquiv (φ : FormalCoordinate K)
    (g : loopFormStabilizer K H Φ)
    (v : LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) :
    loopLift hΦ hΦs (φ • g) (coordinateExtensionLieEquiv Φ hΦ hΦs φ⁻¹.substAlgEquiv v) =
      coordinateExtensionLieEquiv Φ hΦ hΦs φ⁻¹.substAlgEquiv (loopLift hΦ hΦs g v) := by
  obtain ⟨⟨u, z⟩, rfl⟩ := (LieAlgebra.ofProd _).surjective v
  simp only [coordinateExtensionLieEquiv_ofProd, loopLift_ofProd,
    FormalCoordinate.ofAlgEquiv_substAlgEquiv, coe_smul_loopFormStabilizer,
    loopAdjoint_smul_substLieEquiv, loopLogDeriv_smul,
    residueProductPairing_derivative_smul_substLieEquiv]

variable (a : K)

local notation "UK" => CentralQuotient K (centralElement (twoCocycleOfBilinear K 𝔤 Φ hΦ hΦs)) a

/-- **The semidirect conjugacy on the enveloping algebra**: `a_(φ • g) = a_σ a_g a_σ⁻¹` on
`U(ĝ) / (ι K - a)`, where `σ` substitutes the inverse coordinate `φ⁻¹`. -/
theorem loopEnvelopingAut_smul (φ : FormalCoordinate K) (g : loopFormStabilizer K H Φ) :
    loopEnvelopingAut hΦ hΦs a (φ • g) =
      coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv * loopEnvelopingAut hΦ hΦs a g *
        (coordinateEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  exact AlgEquiv.coe_toAlgHom_injective <| CentralQuotient.algHom_ext fun x ↦ by
    simp [loopLift_smul_coordinateExtensionLieEquiv]

/-- **The semidirect conjugacy on the completed enveloping algebra**: `a_(φ • g) = a_σ a_g a_σ⁻¹`,
where `σ` substitutes the inverse coordinate `φ⁻¹`. As `φ` runs over the formal coordinates, `σ`
runs over all algebra automorphisms of `K⟦X⟧`, and `φ • g = σ ∘ g`. -/
theorem loopCompletedEnvelopingAut_smul (φ : FormalCoordinate K) (g : loopFormStabilizer K H Φ) :
    loopCompletedEnvelopingAut hΦ hΦs a (φ • g) =
      coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv *
        loopCompletedEnvelopingAut hΦ hΦs a g *
          (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  have h := eq_mul_inv_iff_mul_eq.1 (loopEnvelopingAut_smul hΦ hΦs a φ g)
  -- Both sides are continuous and agree on the dense image of the enveloping algebra.
  refine AlgEquiv.ext <| congrFun <|
    (ModuleTower.denseRange_toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)).equalizer
      ((continuous_loopCompletedEnvelopingAut _).comp
        (continuous_coordinateCompletedEnvelopingAut _))
      ((continuous_coordinateCompletedEnvelopingAut _).comp
        (continuous_loopCompletedEnvelopingAut _)) (funext fun x ↦ ?_)
  simpa using congrArg (ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a))
    (AlgEquiv.congr_fun h x)

/-- **Loops and coordinate changes act jointly on the completed enveloping algebra.** The pair
`(g, φ)` acts by `a_g a_σ`, where `σ` substitutes the inverse coordinate `φ⁻¹`; this is a group
homomorphism from the semidirect product, with `(g, φ) (h, ψ) = (g (φ • h), φ ψ)`. -/
def loopSemidirectCompletedEnvelopingAut :
    loopFormStabilizer K H Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K →*
      (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[K] CompletedEnveloping Φ hΦ hΦs a) :=
  SemidirectProduct.lift (loopCompletedEnvelopingAut hΦ hΦs a)
    ((coordinateCompletedEnvelopingAut Φ hΦ hΦs a).comp
      ((MulEquiv.inv' _).symm.toMonoidHom.comp
        (FormalCoordinate.substAlgEquivMulEquiv K).toMonoidHom))
    fun φ ↦ MonoidHom.ext fun g ↦ by
      simp [loopCompletedEnvelopingAut_smul]

/-- The pair `(g, φ)` acts by the coordinate change of the inverse coordinate `φ⁻¹`, followed by the
loop `g`. -/
theorem loopSemidirectCompletedEnvelopingAut_apply
    (p : loopFormStabilizer K H Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a p =
      loopCompletedEnvelopingAut hΦ hΦs a p.left *
        coordinateCompletedEnvelopingAut Φ hΦ hΦs a p.right⁻¹.substAlgEquiv := by
  simp [loopSemidirectCompletedEnvelopingAut, SemidirectProduct.lift]

/-- On loops the joint action is the action of loops. -/
@[simp]
theorem loopSemidirectCompletedEnvelopingAut_inl (g : loopFormStabilizer K H Φ) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a (SemidirectProduct.inl g) =
      loopCompletedEnvelopingAut hΦ hΦs a g := by
  simp [loopSemidirectCompletedEnvelopingAut]

/-- On coordinate changes the joint action substitutes the inverse coordinate. -/
@[simp]
theorem loopSemidirectCompletedEnvelopingAut_inr (φ : FormalCoordinate K) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a (SemidirectProduct.inr φ) =
      coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv := by
  simp [loopSemidirectCompletedEnvelopingAut]

variable {hΦ hΦs a}

/-- The joint action of loops and coordinate changes is by continuous maps. -/
theorem continuous_loopSemidirectCompletedEnvelopingAut
    (p : loopFormStabilizer K H Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K) :
    Continuous (loopSemidirectCompletedEnvelopingAut hΦ hΦs a p) := by
  rw [loopSemidirectCompletedEnvelopingAut_apply]
  exact (continuous_loopCompletedEnvelopingAut _).comp
    (continuous_coordinateCompletedEnvelopingAut _)

/-- The inverses of the joint action of loops and coordinate changes are continuous. -/
theorem continuous_loopSemidirectCompletedEnvelopingAut_symm
    (p : loopFormStabilizer K H Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K) :
    Continuous (loopSemidirectCompletedEnvelopingAut hΦ hΦs a p).symm := by
  rw [← AlgEquiv.aut_inv, ← map_inv]
  exact continuous_loopSemidirectCompletedEnvelopingAut p⁻¹

end Field

end TauCeti.CurrentAlgebra
