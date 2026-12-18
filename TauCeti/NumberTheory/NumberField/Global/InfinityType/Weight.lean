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

An algebraic infinity type whose monomial is trivial on a finite-index subgroup of global units
has a common conjugate-pair weight. A norm value on a single element of absolute norm different
from one determines that weight. The same value works for every complex conjugation of the
algebraic embeddings.

## Main results

* `forall_add_apply_conjugate_eq_of_finiteIndex_of_norm_embeddingCharacter_eq`
  determines the weight for the complex embeddings.
* `forall_add_apply_comp_eq_of_finiteIndex_of_norm_embeddingCharacter_eq`
  gives the conjugation relation for embeddings into an algebraically closed field.
-/

public section

open NumberField NumberField.ComplexEmbedding
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K]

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
  have hz : Algebra.norm ℚ (x : K) ≠ 0 := Algebra.norm_ne_zero_iff.mpr (Units.ne_zero x)
  have hpos : 0 < |(Algebra.norm ℚ (x : K) : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
  have hr := (Real.rpow_right_inj hpos hx).mp
    ((norm_embeddingCharacter_of_forall_add_apply_conjugate_eq μ hv x).symm.trans hxw)
  have hw : v = w := by
    have hc : (v : ℝ) = (w : ℝ) := by linarith
    exact_mod_cast hc
  exact fun σ ↦ (hv σ).trans hw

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
  let e := Equiv.ofBijective _ (ι₀.comp_left_bijective (K := K))
  let p : Equiv.Perm (K →+* Ω) := e.trans ((involutive_conjugate K).toPerm.trans e.symm)
  have he (σ : K →+* ℂ) : ι₀.comp (e.symm σ) = σ := e.apply_symm_apply σ
  have he' (σ : K →+* Ω) : e σ = ι₀.comp σ := rfl
  have hp (σ : K →+* Ω) : μ (ι₀.comp (p σ)) + μ (ι₀.comp σ) = w := by
    have hs : μ (conjugate (ι₀.comp σ)) + μ (ι₀.comp σ) = w :=
      (add_comm _ _).trans (hw (ι₀.comp σ))
    simpa only [p, Equiv.trans_apply, Function.Involutive.coe_toPerm, he, he'] using hs
  have : Nonempty (K →+* Ω) := ⟨τ⟩
  have heq : v = w :=
    Equiv.Perm.eq_of_forall_apply_add_eq (f := fun σ ↦ μ (ι₀.comp σ))
      (σ := Equiv.ofBijective _ ((c : Ω →+* Ω).comp_left_bijective (K := K)))
      (τ := p) (hv c hc) hp
  exact (hv c hc τ).trans heq

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
