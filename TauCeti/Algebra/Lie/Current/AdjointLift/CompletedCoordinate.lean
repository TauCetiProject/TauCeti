/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.Coordinate
public import TauCeti.Algebra.Lie.Current.CompletedCoordinateAction

/-!
# Loops and coordinate changes on the completed enveloping algebra

Let `G` be an affine group over a field `K`, with finite-dimensional cotangent space and Lie algebra
`𝔤`, let `Φ` be an invariant symmetric form on `𝔤`, and let `Û` be the completion of the enveloping
algebra `U(ĝ) / (ι K - a)` of the residue central extension `ĝ` of `Φ`. The loops `g ∈ G(K⸨t⸩)`
preserving `Φ` act on `Û` by `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut` for
their Maurer–Cartan action `TauCeti.CurrentAlgebra.loopMaurerCartanAction`, and the coordinate
changes `σ` of `K⟦t⟧` by `TauCeti.CurrentAlgebra.coordinateCompletedEnvelopingAut`; write `a_g` and
`a_σ` for these actions. A formal coordinate `φ` acts on loops by `φ • g = σ ∘ g`, where `σ` is the
substitution of the inverse coordinate `φ⁻¹`. The semidirect conjugacy

`a_(φ • g) = a_σ a_g a_σ⁻¹`

(`TauCeti.CurrentAlgebra.completedEnvelopingAut_loopMaurerCartanAction_smul`) follows by continuity
from the one on `U(ĝ) / (ι K - a)`
(`TauCeti.CurrentAlgebra.envelopingAut_loopMaurerCartanAction_smul`). Hence `(g, φ) ↦ a_g a_σ` is an
action of the semidirect product of the loops and the coordinate changes on `Û`
(`TauCeti.CurrentAlgebra.loopSemidirectCompletedEnvelopingAut`), by homeomorphisms. It extends the
action `TauCeti.CurrentAlgebra.loopSemidirectEnvelopingAut` on `U(ĝ) / (ι K - a)`
(`TauCeti.CurrentAlgebra.loopSemidirectCompletedEnvelopingAut_toCompletedEnveloping`).

## Main definitions

* `TauCeti.CurrentAlgebra.loopSemidirectCompletedEnvelopingAut`: the action of the semidirect
  product on the completed enveloping algebra.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, and §§3.5.2–3.5.3, pp. 89–91, for the actions of the loop group and of the
  group of coordinate changes on the affine Kac–Moody algebra, and §2.1.2, p. 34, for the completion
  of its enveloping algebra.
-/

public section

noncomputable section

open scoped LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {K H : Type*} [Field K] [CommRing H] [HopfAlgebra K H]
  [Module.Finite K (Bialgebra.CotangentSpace K H)]

variable {Φ : LinearMap.BilinForm K (Module.Dual K (Bialgebra.CotangentSpace K H))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K H))) (hΦs : Φ.IsSymm) (a : K)

/-- **The semidirect conjugacy on the completed enveloping algebra**: `a_(φ • g) = a_σ a_g a_σ⁻¹`,
where `σ` substitutes the inverse coordinate `φ⁻¹`. As `φ` runs over the formal coordinates, `σ`
runs over all algebra automorphisms of `K⟦X⟧`, and `φ • g = σ ∘ g`. -/
theorem completedEnvelopingAut_loopMaurerCartanAction_smul (φ : FormalCoordinate K)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a (φ • g) =
      coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv *
        (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g *
          (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  have h := eq_mul_inv_iff_mul_eq.1 (envelopingAut_loopMaurerCartanAction_smul hΦ hΦs a φ g)
  have hc := (loopMaurerCartanAction K H Φ).continuous_completedEnvelopingAut hΦ hΦs a
  -- Both sides are continuous and agree on the image of the enveloping algebra.
  exact AlgEquiv.coe_toAlgHom_injective <| algHom_ext_toLimQuotients
    ((hc _).comp (continuous_coordinateCompletedEnvelopingAut _))
    ((continuous_coordinateCompletedEnvelopingAut _).comp (hc _))
    fun x ↦ by
      simpa using congrArg
        (ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a))
        (AlgEquiv.congr_fun h x)

/-- **Loops and coordinate changes act jointly on the completed enveloping algebra.** The pair
`(g, φ)` acts by `a_g a_σ`, where `σ` substitutes the inverse coordinate `φ⁻¹`; this is a group
homomorphism from the semidirect product, with `(g, φ) (h, ψ) = (g (φ • h), φ ψ)`. -/
def loopSemidirectCompletedEnvelopingAut :
    Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
        FormalCoordinate K →*
      (CompletedEnveloping Φ hΦ hΦs a ≃ₐ[K] CompletedEnveloping Φ hΦ hΦs a) :=
  SemidirectProduct.lift ((loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a)
    ((coordinateCompletedEnvelopingAut Φ hΦ hΦs a).comp
      ((MulEquiv.inv' _).symm.toMonoidHom.comp
        (FormalCoordinate.substAlgEquivMulEquiv K).toMonoidHom))
    fun φ ↦ MonoidHom.ext fun g ↦ by
      simp [completedEnvelopingAut_loopMaurerCartanAction_smul]

/-- The pair `(g, φ)` acts by the coordinate change of the inverse coordinate `φ⁻¹`, followed by the
loop `g`. -/
theorem loopSemidirectCompletedEnvelopingAut_apply
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a p =
      (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a p.left *
        coordinateCompletedEnvelopingAut Φ hΦ hΦs a p.right⁻¹.substAlgEquiv := by
  simp [loopSemidirectCompletedEnvelopingAut, SemidirectProduct.lift]

/-- On loops the joint action is the action of loops. -/
@[simp]
theorem loopSemidirectCompletedEnvelopingAut_inl (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a (SemidirectProduct.inl g) =
      (loopMaurerCartanAction K H Φ).completedEnvelopingAut hΦ hΦs a g := by
  simp [loopSemidirectCompletedEnvelopingAut]

/-- On coordinate changes the joint action substitutes the inverse coordinate. -/
@[simp]
theorem loopSemidirectCompletedEnvelopingAut_inr (φ : FormalCoordinate K) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a (SemidirectProduct.inr φ) =
      coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv := by
  simp [loopSemidirectCompletedEnvelopingAut]

/-- The joint action of loops and coordinate changes on the completion extends their joint action on
the enveloping algebra, along the canonical map `U → Û` in the simp normal form
`TauCeti.ModuleTower.toLimQuotients`. -/
@[simp]
theorem loopSemidirectCompletedEnvelopingAut_toLimQuotients
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K)
    (x : UniversalEnvelopingAlgebra.CentralQuotient K (LieAlgebra.ofTwoCocycle.centralElement
      (twoCocycleOfBilinear K _ Φ hΦ hΦs)) a) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a p
        (ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a) x) =
      ModuleTower.toLimQuotients _ (orderLeftIdeal_natCast_antitone Φ hΦ hΦs a)
        (loopSemidirectEnvelopingAut hΦ hΦs a p x) := by
  simp only [loopSemidirectCompletedEnvelopingAut_apply, loopSemidirectEnvelopingAut_apply,
    AlgEquiv.mul_apply, coordinateCompletedEnvelopingAut_toLimQuotients,
    MaurerCartanAction.completedEnvelopingAut_toLimQuotients]

/-- The joint action of loops and coordinate changes on the completion extends their joint action on
the enveloping algebra, along the canonical algebra map
`TauCeti.CurrentAlgebra.toCompletedEnveloping`. -/
theorem loopSemidirectCompletedEnvelopingAut_toCompletedEnveloping
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K)
    (x : UniversalEnvelopingAlgebra.CentralQuotient K (LieAlgebra.ofTwoCocycle.centralElement
      (twoCocycleOfBilinear K _ Φ hΦ hΦs)) a) :
    loopSemidirectCompletedEnvelopingAut hΦ hΦs a p (toCompletedEnveloping Φ hΦ hΦs a x) =
      toCompletedEnveloping Φ hΦ hΦs a (loopSemidirectEnvelopingAut hΦ hΦs a p x) := by
  simp only [coe_toCompletedEnveloping, loopSemidirectCompletedEnvelopingAut_toLimQuotients]

variable {hΦ hΦs a}

/-- The joint action of loops and coordinate changes is by continuous maps. -/
theorem continuous_loopSemidirectCompletedEnvelopingAut
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K) :
    Continuous (loopSemidirectCompletedEnvelopingAut hΦ hΦs a p) := by
  rw [loopSemidirectCompletedEnvelopingAut_apply]
  exact ((loopMaurerCartanAction K H Φ).continuous_completedEnvelopingAut hΦ hΦs a _).comp
    (continuous_coordinateCompletedEnvelopingAut _)

/-- The inverses of the joint action of loops and coordinate changes are continuous. -/
theorem continuous_loopSemidirectCompletedEnvelopingAut_symm
    (p : Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _]
      FormalCoordinate K) :
    Continuous (loopSemidirectCompletedEnvelopingAut hΦ hΦs a p).symm := by
  rw [← AlgEquiv.aut_inv, ← map_inv]
  exact continuous_loopSemidirectCompletedEnvelopingAut p⁻¹

end TauCeti.CurrentAlgebra
