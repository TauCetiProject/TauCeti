/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.MaurerCartan.Action
public import TauCeti.Algebra.Lie.Derivation.FirstOrder

/-!
# First-order elements of a Maurer–Cartan action

Let `Φ` be an invariant symmetric bilinear form on a Lie algebra `L` over a commutative ring `R`,
let `e ∈ R` have square zero, and let `(φ, θ)` be a Maurer–Cartan action of a group `Γ` on the
currents `L((t))` (`TauCeti.CurrentAlgebra.MaurerCartanAction`). Suppose that `g ∈ Γ` is `1 + e x`
to first order, for a current `x`: it acts on currents by `φ g u = u + e ⁅x, u⁆`, and
`θ g = e x′`. Then `g` acts on the enveloping algebra `U(ĝ) / (ι K - a)` of the residue central
extension, and on its completion, by the first-order automorphism `1 + e [ι(x), -]` of the inner
derivation of `x`. The central term of the commutator `[ι(x), ι(u)]` is the derivative of the
central term `-a B(θ g, φ g u)` of the action.

This applies to the first-order loops of an affine group, over the base ring and with coefficients
in an algebra.

## Main results

* `TauCeti.CurrentAlgebra.MaurerCartanAction.envelopingAut_eq_firstOrderAlgEquiv`: the action of
  `g` on `U(ĝ) / (ι K - a)`.
* `TauCeti.CurrentAlgebra.MaurerCartanAction.completedEnvelopingAut_eq_firstOrderAlgEquiv`: the
  action of `g` on the completion.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
-/

public section

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement envelopingι algHom_ext_envelopingι)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

-- The commutator bracket on an associative algebra, used by inner derivations.
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.CurrentAlgebra.MaurerCartanAction

variable {R L Γ : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [Group Γ]
  {Φ : LinearMap.BilinForm R L} (ρ : MaurerCartanAction Γ Φ)
  (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)
  {e : R} (he : e * e = 0) {g : Γ} {x : currentAlgebra R L}
  (hg : ∀ u, ρ.toMonoidHom g u = u + e • ⁅x, u⁆)
  (hθ : ρ.logDeriv g = e • vectorFieldDerivation R L 1 x)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs

include hg hθ

/-- **A first-order element acts on `U(ĝ) / (ι K - a)` by an inner derivation.** If `g` acts on
currents by `1 + e ⁅x, -⁆` and `θ g = e x′`, then `g` acts by `1 + e [ι(x), -]`. -/
theorem envelopingAut_eq_firstOrderAlgEquiv :
    ρ.envelopingAut hΦ hΦs a g =
      derivationLieAlgebra.firstOrderAlgEquiv e he (innerDerivation R (envelopingι c a x)) := by
  refine AlgEquiv.coe_toAlgHom_injective (algHom_ext_envelopingι _ a fun u ↦ ?_)
  -- The central term is `-Res Φ(x′, u) = Res Φ(x, u′)`, the residue cocycle of `x` and `u`.
  have hres : residueProductPairing R L Φ (vectorFieldDerivation R L 1 x) u =
      -residuePairing R L Φ x u := by
    rw [residuePairing_eq_neg_swap R L hΦs, neg_neg, residuePairing_eq_residueProductPairing,
      ← (isSymm_residueProductPairing R L hΦs).eq u]
  simp only [AlgEquiv.coe_toAlgHom, envelopingAut_envelopingι, hg, hθ,
    derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply,
    Ring.lie_def, envelopingι_mul_sub_mul_residuePairing]
  simp only [map_add, map_smul, LinearMap.smul_apply, smul_add, smul_smul, he, zero_smul, add_zero,
    hres, smul_neg, mul_neg, map_neg, sub_neg_eq_add, add_assoc]
  rw [mul_smul_comm, smul_eq_mul, map_mul, ← Algebra.smul_def]

/-- **A first-order element acts on the completed enveloping algebra by an inner derivation.** If
`g` acts on currents by `1 + e ⁅x, -⁆` and `θ g = e x′`, then `g` acts by `1 + e [ι(x), -]`. -/
theorem completedEnvelopingAut_eq_firstOrderAlgEquiv :
    ρ.completedEnvelopingAut hΦ hΦs a g =
      derivationLieAlgebra.firstOrderAlgEquiv e he
        (innerDerivation R (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x))) := by
  refine AlgEquiv.coe_toAlgHom_injective (eq_completedEnvelopingAut _ _ _ _ ?_ fun u ↦ ?_).symm
  · -- Multiplication in the completion is continuous, and so is `y ↦ y + e [ι(x), y]`.
    refine Continuous.congr (f := fun y ↦ y + algebraMap R (CompletedEnveloping Φ hΦ hΦs a) e *
      (toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x) * y -
        y * toCompletedEnveloping Φ hΦ hΦs a (envelopingι c a x))) (by fun_prop) fun y ↦ ?_
    rw [← Algebra.smul_def, AlgEquiv.coe_toAlgHom,
      derivationLieAlgebra.firstOrderAlgEquiv_apply, coe_innerDerivation, LieAlgebra.ad_apply,
      Ring.lie_def]
  · -- On a current, both sides are the image of the action on `U(ĝ) / (ι K - a)`.
    rw [← envelopingAut_envelopingι, envelopingAut_eq_firstOrderAlgEquiv ρ hΦ hΦs a he hg hθ]
    simp only [AlgEquiv.coe_toAlgHom, derivationLieAlgebra.firstOrderAlgEquiv_apply,
      coe_innerDerivation, LieAlgebra.ad_apply, Ring.lie_def, map_add, map_smul, map_sub, map_mul]

end TauCeti.CurrentAlgebra.MaurerCartanAction
