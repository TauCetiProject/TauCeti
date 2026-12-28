/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units
import TauCeti.Algebra.BigOperators.Perm
import TauCeti.NumberTheory.NumberField.Embeddings

/-!
# The weight of an infinity type from one norm value

An algebraic infinity type with a common conjugate-pair weight has its weight determined by a norm
value on a single element of absolute norm different from one. Triviality on a finite-index
subgroup of global units supplies such a common weight, and the same value works for every complex
conjugation of the algebraic embeddings.

## Main results

* `eq_of_forall_add_apply_conjugate_eq_of_norm_embeddingCharacter_eq`
  identifies an arbitrary common conjugate-pair weight from a single norm value.
* `forall_add_apply_conjugate_eq_of_finiteIndex_of_norm_embeddingCharacter_eq`
  determines the weight for the complex embeddings.
* `eq_of_forall_add_apply_comp_eq_of_forall_add_apply_conjugate_eq`
  identifies common sums transported by an endomorphism and by complex conjugation.
* `forall_add_apply_comp_eq_of_finiteIndex_of_norm_embeddingCharacter_eq`
  gives the conjugation relation for embeddings into an algebraically closed field.
-/

public section

open NumberField NumberField.ComplexEmbedding
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K]

/-- A norm value away from absolute norm one determines an existing common
conjugate-pair weight. -/
theorem eq_of_forall_add_apply_conjugate_eq_of_norm_embeddingCharacter_eq
    (μ : AlgebraicInfinityType K) {v w : ℤ}
    (hv : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = v)
    {x : Kˣ} (hx : |(Algebra.norm ℚ (x : K) : ℝ)| ≠ 1)
    (hxw : ‖(μ.embeddingCharacter x : ℂ)‖ = |(Algebra.norm ℚ (x : K) : ℝ)| ^ ((w : ℝ) / 2)) :
    v = w := by
  have hz : Algebra.norm ℚ (x : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (Units.ne_zero x)
  have hpos : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hr := (Real.rpow_right_inj hpos hx).mp
    ((norm_embeddingCharacter_of_forall_add_apply_conjugate_eq μ hv x).symm.trans hxw)
  have hc : (v : ℝ) = (w : ℝ) := by linarith
  exact_mod_cast hc

/-- A single norm value away from absolute norm one determines the conjugate-pair
weight of an infinity type that is trivial on a finite-index subgroup of units. -/
theorem forall_add_apply_conjugate_eq_of_finiteIndex_of_norm_embeddingCharacter_eq
    (μ : AlgebraicInfinityType K)
    (hμ : (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex)
    {w : ℤ} {x : Kˣ} (hx : |(Algebra.norm ℚ (x : K) : ℝ)| ≠ 1)
    (hxw : ‖(μ.embeddingCharacter x : ℂ)‖ = |(Algebra.norm ℚ (x : K) : ℝ)| ^ ((w : ℝ) / 2)) :
    ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w := by
  obtain ⟨v, hv⟩ := (forall_norm_embeddingCharacter_units_eq_one_iff μ).mp
    (norm_embeddingCharacter_units_eq_one_of_finiteIndex μ hμ)
  exact fun σ ↦ (hv σ).trans
    (μ.eq_of_forall_add_apply_conjugate_eq_of_norm_embeddingCharacter_eq hv hx hxw)

/-- A common embedding weight sum for an endomorphism of an algebraically closed field
agrees with the common complex-conjugate weight sum. -/
theorem eq_of_forall_add_apply_comp_eq_of_forall_add_apply_conjugate_eq
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (μ : AlgebraicInfinityType K) (ι₀ : Ω →+* ℂ) {v w : ℤ}
    (hw : ∀ σ : K →+* ℂ, μ σ + μ (conjugate σ) = w) (c : Ω →+* Ω)
    (hv : ∀ τ : K →+* Ω, μ (ι₀.comp (c.comp τ)) + μ (ι₀.comp τ) = v) : v = w := by
  let e := Equiv.ofBijective _ (ι₀.comp_left_bijective (K := K))
  let p : Equiv.Perm (K →+* Ω) := e.trans ((involutive_conjugate K).toPerm.trans e.symm)
  have he (σ : K →+* ℂ) : ι₀.comp (e.symm σ) = σ :=
    Equiv.ofBijective_apply_symm_apply _ (ι₀.comp_left_bijective (K := K)) σ
  have he' (σ : K →+* Ω) : e σ = ι₀.comp σ := Equiv.ofBijective_apply _ _ _
  have hp (σ : K →+* Ω) : μ (ι₀.comp (p σ)) + μ (ι₀.comp σ) = w := by
    have hs : μ (conjugate (ι₀.comp σ)) + μ (ι₀.comp σ) = w :=
      (add_comm _ _).trans (hw (ι₀.comp σ))
    simpa only [p, Equiv.trans_apply, Function.Involutive.coe_toPerm, he, he'] using hs
  exact Equiv.Perm.eq_of_forall_apply_add_eq (f := fun σ ↦ μ (ι₀.comp σ))
    (σ := Equiv.ofBijective _ (c.comp_left_bijective (K := K))) (τ := p) hv hp

/-- The weight determined by one norm value is the conjugate-pair sum for every
complex conjugation acting on the algebraic embeddings. -/
theorem forall_add_apply_comp_eq_of_finiteIndex_of_norm_embeddingCharacter_eq
    {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (μ : AlgebraicInfinityType K)
    (hμ : (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker.FiniteIndex)
    (ι₀ : Ω →+* ℂ) {w : ℤ} {x : Kˣ} (hx : |(Algebra.norm ℚ (x : K) : ℝ)| ≠ 1)
    (hxw : ‖(μ.embeddingCharacter x : ℂ)‖ = |(Algebra.norm ℚ (x : K) : ℝ)| ^ ((w : ℝ) / 2)) :
    ∀ c ∈ NumberField.complexConjugations Ω, ∀ τ : K →+* Ω,
      μ (ι₀.comp ((c : Ω →+* Ω).comp τ)) + μ (ι₀.comp τ) = w := by
  obtain ⟨v, hv⟩ := μ.exists_forall_add_apply_comp_eq_of_finiteIndex hμ ι₀
  have hw := μ.forall_add_apply_conjugate_eq_of_finiteIndex_of_norm_embeddingCharacter_eq hμ hx hxw
  intro c hc τ
  exact (hv c hc τ).trans
    (μ.eq_of_forall_add_apply_comp_eq_of_forall_add_apply_conjugate_eq ι₀ hw _ (hv c hc))

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
