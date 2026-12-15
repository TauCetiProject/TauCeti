/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Model

/-!
# The composition law of the integrated action on a Banach space

Let `e` be a vacuum for a Heisenberg datum `β` and a measure `μ` on `W`, and `ϱ` a representation
of `β` on a complex Banach space `X`. The reproducing model `M(β, e)` acts on `X` by the integrated
action `(v, f) ↦ ∫ v y • ϱ y f dμ(y)` (`TauCeti.HeisenbergDatum.Representation.integrated`). For a
translation invariant `μ` this action composes as the action of the model on itself does:
`∫ v ϱ (∫ w ϱ f) = w 0 • ∫ v ϱ f`. So the integrated action of the vacuum vector,
`P f = ∫ e y • ϱ y f dμ(y)`, is idempotent and `P ϱ(y) P = e y • P`; and a bounded linear map `T`
from the model to `X` that intertwines the Heisenberg operators with `ϱ` is `v ↦ ∫ v ϱ (T e)`,
with `P (T e) = T e`.

## Main results

* `TauCeti.HeisenbergDatum.Representation.integrated_integrated`: for translation invariant `μ`,
  the composition law `∫ v ϱ (∫ w ϱ f) = w 0 • ∫ v ϱ f`.
* `TauCeti.HeisenbergDatum.Representation.isIdempotentElem_integrated_vacuum`,
  `TauCeti.HeisenbergDatum.Representation.integrated_vacuum_mul_mul_integrated_vacuum`: for
  translation invariant `μ`, `P * P = P` and `P * ϱ y * P = e y • P`.
* `TauCeti.HeisenbergDatum.Representation.eq_flip_integrated_of_intertwines`,
  `TauCeti.HeisenbergDatum.Representation.integrated_vacuum_apply_of_intertwines`: for
  translation invariant `μ`, an intertwiner `T` out of the model is `v ↦ ∫ v ϱ (T e)`, and
  `P (T e) = T e`.

## References

* The reproducing model, its Heisenberg operators, the integrated action and superposition are
  those of `TauCeti.Analysis.HeisenbergModel.Model`.
-/

public noncomputable section

open MeasureTheory ContinuousLinearMap

namespace TauCeti.HeisenbergDatum.Representation

open ReproducingModel (vacuum heisenbergRep integrated_vacuum)

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}

variable [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  {μ : Measure W} {e : W → ℂ} [he : β.IsVacuum μ e]
  [μ.IsAddLeftInvariant] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [CompleteSpace X] (ϱ : β.Representation X)

/-- The *composition law* of the integrated action, for a translation invariant measure `μ`:
`∫ v y • ϱ y (∫ w z • ϱ z f dμ(z)) dμ(y) = w 0 • ∫ v y • ϱ y f dμ(y)`. -/
@[simp]
theorem integrated_integrated (v w : ReproducingModel β μ e) (f : X) :
    ϱ.integrated μ e v (ϱ.integrated μ e w f) = w 0 • ϱ.integrated μ e v f := by
  -- `u ↦ ∫ u ϱ f` intertwines the model with `ϱ`, and the model acts on itself by
  -- `integrated_eq_smul`.
  have h := map_integrated_of_intertwines heisenbergRep ((ϱ.integrated μ e).flip f) v w
    (ϱ' := ϱ) fun y u ↦ by simp
  simpa using h.symm

/-- For a translation invariant measure `μ`, the integrated action `P` of the vacuum vector is
idempotent. -/
theorem isIdempotentElem_integrated_vacuum :
    IsIdempotentElem (ϱ.integrated μ e (vacuum : ReproducingModel β μ e)) := by
  rw [IsIdempotentElem]
  ext f
  simp [he.apply_zero]

/-- For a translation invariant measure `μ`, the integrated action `P` of the vacuum vector
satisfies `P * ϱ y * P = e y • P`. -/
theorem integrated_vacuum_mul_mul_integrated_vacuum (y : W) :
    ϱ.integrated μ e (vacuum : ReproducingModel β μ e) * ϱ y *
      ϱ.integrated μ e (vacuum : ReproducingModel β μ e) =
      e y • ϱ.integrated μ e (vacuum : ReproducingModel β μ e) := by
  ext f
  simp [← integrated_heisenbergRep, he.apply_neg]

/-- For a translation invariant measure `μ`, a bounded linear map `T` from the model to `X` that
intertwines the Heisenberg operators with `ϱ` is the integrated action on `T e`:
`T v = ∫ v y • ϱ y (T e) dμ(y)`. -/
theorem eq_flip_integrated_of_intertwines (T : ReproducingModel β μ e →L[ℂ] X)
    (hT : ∀ y v, T (heisenbergRep y v) = ϱ y (T v)) :
    T = (ϱ.integrated μ e).flip (T vacuum) := by
  ext v
  conv_lhs => rw [← integrated_vacuum v]
  exact map_integrated_of_intertwines _ T v vacuum hT

/-- For a translation invariant measure `μ`, the image `T e` of the vacuum vector under a bounded
linear map that intertwines the Heisenberg operators with `ϱ` is fixed by the integrated action of
the vacuum vector. -/
theorem integrated_vacuum_apply_of_intertwines (T : ReproducingModel β μ e →L[ℂ] X)
    (hT : ∀ y v, T (heisenbergRep y v) = ϱ y (T v)) :
    ϱ.integrated μ e vacuum (T vacuum) = T vacuum :=
  congr($(ϱ.eq_flip_integrated_of_intertwines T hT) vacuum).symm

end TauCeti.HeisenbergDatum.Representation
