/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StochasticIntegral.ControlProcess.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Probability.Process.SimpleProcess.OrthogonalIncrements

/-!
# Control processes of processes with orthogonal increments

Let `X` be a process with values in a real inner product space `H`, and suppose that the squared
norms of its increments are the increments of a process `A`: `‖X b - X a‖² = A b - A a` for `a ≤ b`.
Equivalently, the increments of each path of `X` over disjoint intervals are orthogonal. If `A` is
adapted, nonnegative and right-continuous, this file proves that `1 + A` is a control process of `X`
for the real integrands, and more generally for every bilinear map which multiplies inner products.

No martingale property or finite variation is involved: the control comes from the geometry of the
paths alone. It is specific to these integrands. For the integrands with values in the dual of `H`,
paired with `X` by evaluation, there may be no control process at all when `H` has infinite
dimension: `TauCeti.not_isControlProcess_id_harmonicPath` is an example in `ℓ²`.

## Main statements

* `MeasureTheory.Adapted.isControlProcess_one_add_of_norm_sub_sq_eq`: `1 + A` is a control process
  of `X` for a bilinear map which multiplies inner products.
* `MeasureTheory.Adapted.isControlProcess_lsmul_one_add_of_norm_sub_sq_eq`: the case of the real
  integrands.

## References

* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §23.

## Provenance

The control process for real integrands is also formalized in brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne, by Rémy
Degenne: `BrownianMotion/HilbertSemimartingale/Control.lean`, for a deterministic `A`. The proof
here goes through the isometry `TauCeti.SimpleProcess.enorm_integral_sq_eq_setLIntegral`.
-/

public section

open Set TauCeti
open scoped ENNReal InnerProductSpace TauCeti.SimpleProcess

namespace MeasureTheory.Adapted

variable {ι Ω E H G : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [CompactIccSpace ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {B : E →L[ℝ] H →L[ℝ] G} {X : ι → Ω → H} {A : ι → Ω → ℝ}

/-- **Control process of a process with orthogonal increments.** Let `A` be adapted, nonnegative and
right-continuous, with `‖X b - X a‖² = A b - A a` for `a ≤ b`. If the bilinear map `B` multiplies
inner products, then `1 + A` is a control process of `X` for `B`. -/
theorem isControlProcess_one_add_of_norm_sub_sq_eq (hA : Adapted 𝓕 A)
    (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hB : ∀ e e' x x', ⟪B e x, B e' x'⟫_ℝ = ⟪e, e'⟫_ℝ * ⟪x, x'⟫_ℝ)
    (hX : ∀ ω a b, a ≤ b → ‖X b ω - X a ω‖ ^ 2 = A b ω - A a ω) :
    B.IsControlProcess X (fun t ω ↦ 1 + A t ω) 𝓕 P := by
  have hA_mono (ω : Ω) : Monotone (A · ω) := fun a b hab ↦
    sub_nonneg.1 ((sq_nonneg _).trans_eq (hX ω a b hab))
  refine hA.isControlProcess_one_add_of_lintegral_iSup_le hA_nonneg hA_mono hA_rc
    fun V τ _ ↦ lintegral_mono fun ω ↦ iSup₂_le fun t ht ↦ ?_
  have h_meas (a b : ι) (hab : a ≤ b) :
      ‖X b ω - X a ω‖ₑ ^ 2 = stieltjesMeasureOfMono (A · ω) (Ioc a b) := by
    rw [(hA_mono ω).stieltjesMeasureOfMono_Ioc (hA_rc ω), ← hX ω a b hab,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [V.enorm_integral_sq_eq_setLIntegral hB h_meas t]
  exact lintegral_mono_set fun s hs ↦ ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans_lt ht⟩

/-- **Control process of a process with orthogonal increments, for the real integrands.** If `A` is
adapted, nonnegative and right-continuous, with `‖X b - X a‖² = A b - A a` for `a ≤ b`, then `1 + A`
is a control process of `X` for the real integrands. -/
theorem isControlProcess_lsmul_one_add_of_norm_sub_sq_eq (hA : Adapted 𝓕 A)
    (hA_nonneg : ∀ t ω, 0 ≤ A t ω) (hA_rc : ∀ ω, IsRightContinuous (A · ω))
    (hX : ∀ ω a b, a ≤ b → ‖X b ω - X a ω‖ ^ 2 = A b ω - A a ω) :
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).IsControlProcess X
      (fun t ω ↦ 1 + A t ω) 𝓕 P :=
  hA.isControlProcess_one_add_of_norm_sub_sq_eq hA_nonneg hA_rc inner_lsmul_lsmul hX

end MeasureTheory.Adapted
