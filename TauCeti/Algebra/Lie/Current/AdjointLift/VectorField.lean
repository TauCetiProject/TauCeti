/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.AdjointLift.FirstOrder
public import TauCeti.Algebra.Lie.Current.MaurerCartan.VectorField

/-!
# Conjugating vector fields by loops

Let `H` be the coordinate Hopf algebra of an affine group over `R` whose cotangent space at the
identity is finite and projective, let `𝔤` be its Lie algebra, and let `Φ` be an invariant symmetric
form on `𝔤`. The loops `g` which preserve `Φ` act on the completed enveloping algebra `Û` of the
residue central extension of `𝔤((t))` at a central value `a`, by `Ad` and the logarithmic derivative
`dlog g` (`TauCeti.CurrentAlgebra.loopMaurerCartanAction`).

The adjoint action is linear over the Laurent series. So for every Laurent series `h` the vector
field `h d/dt` is conjugated by loops into itself plus an inner derivation. If `2 r Φ = a Φ`, the
elements `b g = r Res(h Φ(dlog g, dlog g) dt) - ι(h dlog g)` satisfy
`g ∘ D_h ∘ g⁻¹ = D_h + ad (b g)` and `b (g g') = b g + g · b g'`
(`isInnerCorrection_vectorFieldCompletedEnvelopingDerivation_loopMaurerCartanAction` in the
namespace `TauCeti.CurrentAlgebra`).

On a first-order loop `1 + e x`, with `e` a scalar of square zero, `b (1 + e x) = -e D_h (ι x)`
(`TauCeti.CurrentAlgebra.vectorFieldCorrection_firstOrderLoop`). This is the identity
`⁅ad (ι x), D_h⁆ = -ad (D_h (ι x))` for the derivative of the action of loops.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open scoped LaurentSeries
open LieAlgebra TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R H : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm) {a : R}

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The explicit inner correction of a vector field under loops.** Let `2 r Φ = a Φ`, for instance
`r = a / 2`. For every Laurent series `h`, conjugating the derivation `D_h` of `Û` by a loop `g`
which preserves `Φ` adds the inner derivation of
`b g = r Res(h Φ(dlog g, dlog g) dt) - ι(h dlog g)`, and `b (g g') = b g + g · b g'`. -/
theorem isInnerCorrection_vectorFieldCompletedEnvelopingDerivation_loopMaurerCartanAction {r : R}
    (hr : (2 * r) • Φ = a • Φ) (h : R⸨X⸩) :
    derivationLieAlgebra.IsInnerCorrection ((MulSemiringAction.toRingAut (Û ≃ₐ[R] Û) _).comp
        ((loopMaurerCartanAction R H Φ).completedEnvelopingAut hΦ hΦs a))
      (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h)
      ((loopMaurerCartanAction R H Φ).vectorFieldCorrection hΦ hΦs a r h) := by
  simpa using MaurerCartanAction.isInnerCorrection_vectorFieldCompletedEnvelopingDerivation hr
    (MonoidHom.id _) (ρ := loopMaurerCartanAction R H Φ) (h := h) fun g u ↦ by
      simp [loopAdjoint_smul]

/-- **The correction of a vector field at a first-order loop**: `b (1 + e x) = -e D_h (ι x)`, for a
scalar `e` of square zero. -/
theorem vectorFieldCorrection_firstOrderLoop (e : R) (he : e * e = 0) (r : R) (h : R⸨X⸩)
    (x : currentAlgebra R (Module.Dual R (Bialgebra.CotangentSpace R H))) :
    (loopMaurerCartanAction R H Φ).vectorFieldCorrection hΦ hΦs a r h
        ⟨firstOrderLoop e he x, firstOrderLoop_mem_adjointFormStabilizer e he hΦ x⟩ =
      -(e • (vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a h : Module.End R Û)
        (toCompletedEnveloping Φ hΦ hΦs a
          (envelopingι (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs) a x))) := by
  rw [MaurerCartanAction.vectorFieldCorrection_def, loopMaurerCartanAction_logDeriv,
    loopLogDeriv_firstOrderLoop, smul_comm h e, ← vectorFieldDerivation_mul, mul_one,
    vectorFieldCompletedEnvelopingDerivation_envelopingι]
  simp only [map_smul, LinearMap.smul_apply, smul_smul, he, zero_smul, mul_zero, map_zero, zero_sub]

end TauCeti.CurrentAlgebra
