/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Dynamics.Ergodic.Action.Mixing
import TauCeti.MeasureTheory.Group.ErgodicExtreme
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Eigenfunctions of weakly mixing actions

Let `M` act on `X` so that the diagonal action on `(X × X, μ × μ)` is ergodic
(`TauCeti.WeakMixingSMul`). A measurable `f : X → ℂ` with `f (m • x) = χ m * f x` almost everywhere
for every `m`, where `‖χ m‖ = 1`, is almost everywhere constant
(`TauCeti.WeakMixingSMul.exists_ae_eq_const_of_ae_eq_mul`): the function `f x * conj (f y)` is
invariant under the diagonal action, hence almost everywhere constant, and by Fubini so is `f`.
Invariance of `μ` is not needed.

## References

* M. Hochman, *Notes on ergodic theory*, 2012, Chapter 6, which treats actions of `ℤ` by a
  probability-preserving map.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace TauCeti

/-- Stated separately from the theorem below, since `to_additive` would translate the product of
complex numbers in its proof. -/
private theorem aestronglyMeasurable_fst_mul_conj_snd {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun p : X × X ↦ f p.1 * conj (f p.2)) (μ.prod μ) :=
  hf.comp_fst.mul hf.comp_snd.star

variable {M X : Type*} [SMul M X] [MeasurableSpace X] {μ : Measure X}

/-- **Eigenfunctions of a weakly mixing action are constant.** If the diagonal action of `M` on
`X × X` is ergodic, and `f (m • x) = χ m * f x` for almost every `x`, with `‖χ m‖ = 1` for every
`m`, then `f` is almost everywhere constant. -/
@[to_additive exists_ae_eq_const_of_ae_eq_mul /-- **Eigenfunctions of a weakly mixing additive
action are constant.** If the diagonal action of `M` on `X × X` is ergodic, and
`f (m +ᵥ x) = χ m * f x` for almost every `x`, with `‖χ m‖ = 1` for every `m`, then `f` is almost
everywhere constant. -/]
theorem WeakMixingSMul.exists_ae_eq_const_of_ae_eq_mul [SFinite μ] (h : WeakMixingSMul M X μ)
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {χ : M → ℂ} (hχ : ∀ m, ‖χ m‖ = 1)
    (heig : ∀ m : M, (fun x ↦ f (m • x)) =ᵐ[μ] fun x ↦ χ m * f x) :
    ∃ c : ℂ, f =ᵐ[μ] Function.const X c := by
  by_cases h0 : ∀ᵐ x ∂μ, f x = 0
  · exact ⟨0, h0⟩
  have : ErgodicSMul M (X × X) (μ.prod μ) := weakMixingSMul_iff.1 h
  -- `f x * conj (f y)` is invariant under the diagonal action, hence constant.
  obtain ⟨c, hc⟩ := ErgodicSMul.ae_eq_const_of_forall_ae_eq_comp_smul₀ M (μ := μ.prod μ)
    (aestronglyMeasurable_fst_mul_conj_snd hf).aemeasurable.nullMeasurable fun m ↦ by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (heig m),
        Measure.quasiMeasurePreserving_snd.ae (heig m)] with p h₁ h₂
      simp only [Function.comp_apply, Prod.smul_fst, Prod.smul_snd] at h₁ h₂ ⊢
      rw [h₁, h₂, map_mul, mul_mul_mul_comm, Complex.mul_conj', hχ]
      simp
  obtain ⟨d, hd⟩ := exists_ae_eq_const_of_ae_prod_mul_eq (g := fun y ↦ conj (f y)) h0 hc
  exact ⟨conj d, hd.mono fun y hy ↦ by simpa using congrArg conj hy⟩

end TauCeti
