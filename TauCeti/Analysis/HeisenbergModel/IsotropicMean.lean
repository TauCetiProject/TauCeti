/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Topology.Algebra.Group.Quotient.Periodic

/-!
# Means of invariant forms over isotropic quotients

Let `β` be a Heisenberg datum on `W` with a representation `ϱ` on a complex normed space `X`, and
let `φ : A → W` be a continuous homomorphism whose image is *isotropic*: `β (φ a) (φ b) = 1` for
all `a, b`. On the image the operators compose without a phase, `ϱ (φ (a + b)) = ϱ (φ a) ϱ (φ b)`.
For a subgroup `Γ` of `A` and a bounded form `ℓ` on `X` with `ℓ (ϱ (φ γ) v) = ℓ v` for `γ ∈ Γ`,
the function `a ↦ ℓ (ϱ (φ a) v)` is therefore continuous and `Γ`-periodic, and its mean over
`A ⧸ Γ` for a finite measure `ν` is again a bounded form, of norm at most `ν(A ⧸ Γ) ‖ℓ‖`. For a
probability measure, `ℓ - ℓ₀` at `v` is the mean of the differences `ℓ v - ℓ (ϱ (φ a) v)`. For a
right-invariant `ν` the mean is invariant under all the operators `ϱ (φ a)`.

## Main definitions

* `TauCeti.HeisenbergDatum.Representation.isotropicMean`: the mean
  `v ↦ ∫ ℓ (ϱ (φ a) v) dν(a)` over `A ⧸ Γ`, as a bounded form.

## Main results

* `TauCeti.HeisenbergDatum.Representation.map_add_apply`: `ϱ (φ (a + b)) = ϱ (φ a) ϱ (φ b)` on
  an isotropic image.
* `TauCeti.HeisenbergDatum.Representation.norm_isotropicMean_le`: the bound
  `‖ℓ₀‖ ≤ ν(A ⧸ Γ) ‖ℓ‖`.
* `TauCeti.HeisenbergDatum.Representation.integral_apply_map_out_apply_map`: for a
  right-invariant `ν`, finite or not, `∫ ℓ (ϱ (φ a) (ϱ (φ b) v)) dν(a) = ∫ ℓ (ϱ (φ a) v) dν(a)`.
* `TauCeti.HeisenbergDatum.Representation.isotropicMean_apply_map`: for a right-invariant `ν`,
  the mean `ℓ₀` satisfies `ℓ₀ (ϱ (φ a) v) = ℓ₀ v` for every `a`.
* `TauCeti.HeisenbergDatum.Representation.norm_sub_isotropicMean_apply_le`: for a probability
  measure, any bound of the differences `‖ℓ v - ℓ (ϱ (φ a) v)‖` bounds `‖(ℓ - ℓ₀) v‖`.

## Provenance

Ported from the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, revision `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean), file
`src/Lib/Weil/DualPair/ShortIsotropicVectors.lean`, lines 355-412
(`New.Space.rho_add_of_mem_adelicPoints`, `New.Space.isContPeriodic_ratPoints`,
`New.Space.exists_eq_subspaceMean`, `New.Space.subspaceMean_rho`) and lines 575-584 (the
mean-of-differences step `h_as_mean`, `h_shifts` in the proof of
`New.Space.exists_norm_sub_subspaceMean_le`, which is `norm_sub_isotropicMean_apply_le` here).
There the subgroup is the adelic points of an isotropic rational subspace of a hermitian space and
the measure is the Haar probability; here the statements are made for any continuous homomorphism
with isotropic image and any finite measure on the quotient.
-/

public section

open MeasureTheory

namespace TauCeti.HeisenbergDatum.Representation

variable {W A X : Type*} [AddCommGroup W] [TopologicalSpace W] {β : HeisenbergDatum W}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (ϱ : β.Representation X)
  [AddCommGroup A] [TopologicalSpace A] {φ : A →ₜ+ W}

/-- On an isotropic image the operators compose without a phase:
`ϱ (φ (a + b)) v = ϱ (φ a) (ϱ (φ b) v)`. -/
theorem map_add_apply (hφ : ∀ a b, β (φ a) (φ b) = 1) (a b : A) (v : X) :
    ϱ (φ (a + b)) v = ϱ (φ a) (ϱ (φ b) v) := by
  rw [map_add, ϱ.apply_add_of_apply_eq_one (hφ a b)]

variable {Γ : AddSubgroup A} {ℓ : X →L[ℂ] ℂ}

/-- A form invariant under `ϱ (φ γ)` for `γ ∈ Γ` gives functions `a ↦ ℓ (ϱ (φ a) v)` that are
`Γ`-periodic, on an isotropic image. -/
theorem apply_map_add_of_mem (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) (a : A) {γ : A} (hγ : γ ∈ Γ) :
    ℓ (ϱ (φ (a + γ)) v) = ℓ (ϱ (φ a) v) := by
  rw [add_comm, ϱ.map_add_apply hφ, hℓ γ hγ]

/-- For a form invariant under `ϱ (φ γ)`, `γ ∈ Γ`, on an isotropic image, the function
`q ↦ ℓ (ϱ (φ a) v)`, `a` the representative of `q`, is continuous on `A ⧸ Γ`. -/
theorem continuous_apply_map_out (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    Continuous fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v) :=
  QuotientAddGroup.continuous_apply_out
    (ℓ.continuous.comp (ϱ.continuous_apply_apply φ.continuous continuous_const))
    fun a _ hγ ↦ ϱ.apply_map_add_of_mem hφ hℓ v a hγ

variable [MeasurableSpace (A ⧸ Γ)] [OpensMeasurableSpace (A ⧸ Γ)] (ν : Measure (A ⧸ Γ))

section IsFiniteMeasure

variable [IsFiniteMeasure ν]

/-- On an isotropic image, the integrand `q ↦ ℓ (ϱ (φ a) v)` of the mean, `a` the representative
of `q`, is integrable for a finite measure on `A ⧸ Γ`. -/
theorem integrable_apply_map_out (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    Integrable (fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v)) ν :=
  Integrable.of_bound (ϱ.continuous_apply_map_out hφ hℓ v).aestronglyMeasurable (‖ℓ‖ * ‖v‖)
    (.of_forall fun q ↦ (ℓ.le_opNorm _).trans_eq (by rw [ϱ.norm_apply]))

/-- The **mean of an invariant form over an isotropic quotient**: for a continuous homomorphism
`φ : A → W` with isotropic image, a subgroup `Γ` of `A`, a bounded form `ℓ` with
`ℓ (ϱ (φ γ) v) = ℓ v` for `γ ∈ Γ` and a finite measure `ν` on `A ⧸ Γ`, the bounded form
`v ↦ ∫ ℓ (ϱ (φ a) v) dν(a)`, the integrand being evaluated at a representative `a` of each class. -/
noncomputable def isotropicMean (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) : X →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun v := ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν
      map_add' v w := by
        simp only [map_add]
        exact integral_add (ϱ.integrable_apply_map_out ν hφ hℓ v)
          (ϱ.integrable_apply_map_out ν hφ hℓ w)
      map_smul' c v := by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply]
        exact integral_const_mul c _ }
    (ν.real Set.univ * ‖ℓ‖) fun v ↦ by
      refine (norm_integral_le_of_norm_le_const (C := ‖ℓ‖ * ‖v‖) (.of_forall fun q ↦
        (ℓ.le_opNorm _).trans_eq (by rw [ϱ.norm_apply]))).trans_eq (by ring)

/-- The mean of an invariant form is the integral `∫ ℓ (ϱ (φ a) v) dν(a)` over `A ⧸ Γ`. -/
@[simp]
theorem isotropicMean_apply (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) :
    ϱ.isotropicMean ν hφ hℓ v = ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν := by
  simp [isotropicMean]

/-- The mean of an invariant form has norm at most `ν(A ⧸ Γ) ‖ℓ‖`. -/
theorem norm_isotropicMean_le (hφ : ∀ a b, β (φ a) (φ b) = 1)
    (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) :
    ‖ϱ.isotropicMean ν hφ hℓ‖ ≤ ν.real Set.univ * ‖ℓ‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

omit [OpensMeasurableSpace (A ⧸ Γ)] [IsFiniteMeasure ν] in
/-- For a right-invariant measure `ν` on `A ⧸ Γ`, finite or not, the integral
`∫ ℓ (ϱ (φ a) v) dν(a)` is unchanged when `v` is replaced by `ϱ (φ b) v`. -/
theorem integral_apply_map_out_apply_map [MeasurableAdd (A ⧸ Γ)] [ν.IsAddRightInvariant]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (b : A) (v : X) :
    ∫ q, ℓ (ϱ (φ (Quotient.out q)) (ϱ (φ b) v)) ∂ν = ∫ q, ℓ (ϱ (φ (Quotient.out q)) v) ∂ν := by
  have h_shift (q : A ⧸ Γ) :
      ℓ (ϱ (φ (Quotient.out q)) (ϱ (φ b) v)) =
        ℓ (ϱ (φ (Quotient.out (q + (b : A ⧸ Γ)))) v) := by
    rw [← ϱ.map_add_apply hφ, QuotientAddGroup.add_mk_eq_mk_out_add,
      QuotientAddGroup.apply_out_mk (f := fun a ↦ ℓ (ϱ (φ a) v))
        fun a _ hγ ↦ ϱ.apply_map_add_of_mem hφ hℓ v a hγ]
  simp only [h_shift]
  exact integral_add_right_eq_self (fun q : A ⧸ Γ ↦ ℓ (ϱ (φ (Quotient.out q)) v)) _

/-- For a right-invariant measure on `A ⧸ Γ`, the mean `ℓ₀` of an invariant form is invariant
under every operator of the isotropic image: `ℓ₀ (ϱ (φ a) v) = ℓ₀ v`. -/
theorem isotropicMean_apply_map [MeasurableAdd (A ⧸ Γ)] [ν.IsAddRightInvariant]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (a : A) (v : X) :
    ϱ.isotropicMean ν hφ hℓ (ϱ (φ a) v) = ϱ.isotropicMean ν hφ hℓ v := by
  simp only [isotropicMean_apply]
  exact ϱ.integral_apply_map_out_apply_map ν hφ hℓ a v

end IsFiniteMeasure

/-- For a probability measure on `A ⧸ Γ`, the difference `ℓ - ℓ₀` between an invariant form and
its mean is bounded at `v` by any bound `B` of the norms `‖ℓ v - ℓ (ϱ (φ a) v)‖`, `a ∈ A`: the
complex number `(ℓ - ℓ₀) v` is the mean of the complex differences `ℓ v - ℓ (ϱ (φ a) v)`, so its
norm is at most the mean of their norms. -/
theorem norm_sub_isotropicMean_apply_le [IsProbabilityMeasure ν]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) {B : ℝ}
    (hB : ∀ a, ‖ℓ v - ℓ (ϱ (φ a) v)‖ ≤ B) :
    ‖(ℓ - ϱ.isotropicMean ν hφ hℓ) v‖ ≤ B := by
  have h_int : (ℓ - ϱ.isotropicMean ν hφ hℓ) v =
      ∫ q, (ℓ v - ℓ (ϱ (φ (Quotient.out q)) v)) ∂ν := by
    rw [integral_sub (integrable_const _) (ϱ.integrable_apply_map_out ν hφ hℓ v), integral_const,
      probReal_univ, one_smul, _root_.sub_apply, isotropicMean_apply]
  rw [h_int]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun q ↦ hB (Quotient.out q))

end IsFiniteMeasure

/-- For a probability measure on `A ⧸ Γ`, the difference `ℓ - ℓ₀` between an invariant form and
its mean is bounded at `v` by any bound `B` of the norms `‖ℓ v - ℓ (ϱ (φ a) v)‖`, `a ∈ A`: the
complex number `(ℓ - ℓ₀) v` is the mean of the complex differences `ℓ v - ℓ (ϱ (φ a) v)`, so its
norm is at most the mean of their norms. -/
theorem norm_sub_isotropicMean_apply_le [IsProbabilityMeasure ν]
    (hφ : ∀ a b, β (φ a) (φ b) = 1) (hℓ : ∀ γ ∈ Γ, ∀ v, ℓ (ϱ (φ γ) v) = ℓ v) (v : X) {B : ℝ}
    (hB : ∀ a, ‖ℓ v - ℓ (ϱ (φ a) v)‖ ≤ B) :
    ‖(ℓ - ϱ.isotropicMean ν hφ hℓ) v‖ ≤ B := by
  have h_int : (ℓ - ϱ.isotropicMean ν hφ hℓ) v =
      ∫ q, (ℓ v - ℓ (ϱ (φ (Quotient.out q)) v)) ∂ν := by
    rw [integral_sub (integrable_const _) (ϱ.integrable_apply_map_out ν hφ hℓ v), integral_const,
      probReal_univ, one_smul, _root_.sub_apply, isotropicMean_apply]
  rw [h_int]
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (.of_forall fun q ↦ hB (Quotient.out q))

end TauCeti.HeisenbergDatum.Representation
