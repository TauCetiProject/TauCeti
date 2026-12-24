/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant

/-!
# Translates of periodic functions over a fundamental domain

Let `Γ` be a countable subgroup of a commutative group `T` with an invariant measure, and `s` a
fundamental domain of `Γ`. Translation by any `b : T`, not only by an element of `Γ`, maps `s` to
another fundamental domain. So if `f` is almost everywhere invariant under `Γ`, then `x ↦ f (x * b)`
and `f` are integrable over `s` together, and have the same integral.

## Main results

* `MeasureTheory.IsFundamentalDomain.integrableOn_comp_mul_right_iff`
* `MeasureTheory.IsFundamentalDomain.setIntegral_comp_mul_right`
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace MeasureTheory

variable {T β : Type*} [CommGroup T] [MeasurableSpace T] [MeasurableMul T] {μ : Measure T}
  [μ.IsMulLeftInvariant]

/-- Right translation by `b` maps the restriction of an invariant measure to `s` to its restriction
to `b • s`. -/
@[to_additive /-- Translation by `b` maps the restriction of an invariant measure to `s` to its
restriction to `b +ᵥ s`. -/]
theorem measurePreserving_mul_right_restrict (b : T) (s : Set T) :
    MeasurePreserving (· * b) (μ.restrict s) (μ.restrict (b • s)) := by
  have h : (· * b) ⁻¹' (b • s) = s := by
    ext x
    simp [mem_smul_set_iff_inv_smul_mem, mul_comm x b]
  simpa only [h] using (measurePreserving_mul_right μ b).restrict_preimage_emb
    (measurableEmbedding_mulRight b) (b • s)

namespace IsFundamentalDomain

variable [NormedAddCommGroup β] {Γ : Subgroup T} [Countable Γ] {s : Set T} {f : T → β}

/-- A translate of an almost everywhere invariant function is integrable over a fundamental domain
exactly when the function is. -/
@[to_additive /-- A translate of an almost everywhere periodic function is integrable over a
fundamental domain exactly when the function is. -/]
theorem integrableOn_comp_mul_right_iff (hs : IsFundamentalDomain Γ s μ)
    (hf : ∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) (b : T) :
    IntegrableOn (fun x ↦ f (x * b)) s μ ↔ IntegrableOn f s μ := by
  obtain ⟨f', hinv, hf'⟩ := hs.exists_invariant_ae_eq hf
  have hcongr (t : Set T) : IntegrableOn f' t μ ↔ IntegrableOn f t μ :=
    integrable_congr (ae_restrict_of_ae hf')
  exact ((measurePreserving_mul_right_restrict b s).integrable_comp_emb
    (measurableEmbedding_mulRight b)).trans <| (hcongr _).symm.trans <|
      ((hs.smul_of_comm b).integrableOn_iff hs hinv).trans (hcongr s)

/-- An almost everywhere invariant function and its translates have the same integral over a
fundamental domain. -/
@[to_additive /-- An almost everywhere periodic function and its translates have the same integral
over a fundamental domain. -/]
theorem setIntegral_comp_mul_right [NormedSpace ℝ β] (hs : IsFundamentalDomain Γ s μ)
    (hf : ∀ g : Γ, (fun x ↦ f (g • x)) =ᵐ[μ] f) (b : T) :
    ∫ x in s, f (x * b) ∂μ = ∫ x in s, f x ∂μ :=
  ((measurePreserving_mul_right_restrict b s).integral_comp
    (measurableEmbedding_mulRight b) f).trans ((hs.smul_of_comm b).setIntegral_eq_of_ae hs hf)

end IsFundamentalDomain

end MeasureTheory
