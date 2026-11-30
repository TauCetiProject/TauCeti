/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.FinitePart
public import Mathlib.NumberTheory.NumberField.CMField
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absolute values of conjugate CM Hecke character values

For an algebraic character of the finite ideles of a CM field, a constant sum of exponents at
conjugate embeddings determines the absolute value of every Galois conjugate of its values.
This follows by pairing conjugate embeddings on principal ideles and using a finite-index
subgroup of the finite ideles. In weight zero the conjugate values all have norm one, as needed
for finite-place multipliers in estimates of conjugate theta kernels.

The normalization is that of Weil's theory of type `A₀` characters and of the CM purity formula
in the algebraic-value theory of [grh-lean](https://github.com/lsernau/grh-lean),
`grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean` at `72fead1`.
-/

open IsDedekindDomain NumberField NumberField.IsCMField
open TauCeti.GlobalNumberFields
open scoped ComplexConjugate

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation "F" => (FiniteAdeleRing (𝓞 K) K)ˣ
local notation "ιf" => FiniteAdeleRing.unitEmbedding (𝓞 K) K
local notation "Nf" => (ideleNorm.comp (IdeleGroup.ofFiniteIdele (𝓞 K) K))

/-- On principal finite ideles, the square of the conjugate norm is the `j`th power of the
finite idele norm, where `j` is the sum of the exponents at each conjugate pair. -/
private theorem sq_norm_map_finiteIdeleCharacter_principal (θ : F →* ℂˣ)
    {n : (K →+* ℂ) → ℤ} {j : ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (hj : ∀ τ, n τ + n (ComplexEmbedding.conjugate τ) = j)
    (σ : ℂ ≃+* ℂ) (a : Kˣ) :
    ‖σ (θ (ιf a) : ℂ)‖ ^ 2 = ((Nf (ιf a) : NNReal) : ℝ) ^ j := by
  classical
  let c : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := ComplexEmbedding.conjugate
      invFun := ComplexEmbedding.conjugate
      left_inv := ComplexEmbedding.involutive_conjugate K
      right_inv := ComplexEmbedding.involutive_conjugate K }
  let σe : (K →+* ℂ) ≃ (K →+* ℂ) :=
    { toFun := fun τ ↦ σ.toRingHom.comp τ
      invFun := fun τ ↦ σ.symm.toRingHom.comp τ
      left_inv := fun τ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  let b (τ : K →+* ℂ) := ‖σ (τ (a : K))‖
  have hc (τ : K →+* ℂ) : b (c τ) = b τ := by
    have he : (ComplexEmbedding.conjugate τ) (a : K) = τ (complexConj K (a : K)) :=
      (complexEmbedding_complexConj K τ _).symm
    have hτ : σ (τ (complexConj K (a : K))) = conj (σ (τ (a : K))) :=
      complexEmbedding_complexConj K (σ.toRingHom.comp τ) _
    exact (congrArg norm ((congrArg σ he).trans hτ)).trans (Complex.norm_conj _)
  have hpair : (∏ τ, b τ ^ (-n τ)) ^ 2 = (∏ τ, b τ) ^ (-j) := by
    calc
      _ = (∏ τ, b τ ^ (-n τ)) * (∏ τ, b (c τ) ^ (-n (c τ))) := by
        rw [c.prod_comp (fun τ ↦ b τ ^ (-n τ)), sq]
      _ = _ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        have hb : b τ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).2 ((map_ne_zero τ).2 a.ne_zero))
        have hsum : n τ + n (c τ) = j := hj τ
        rw [hc, ← zpow_add₀ hb, ← neg_add, hsum]
  have hprod : (∏ τ, b τ) = |((Algebra.norm ℚ (a : K)) : ℝ)| := by
    calc
      _ = ∏ τ : K →+* ℂ, ‖τ (a : K)‖ := σe.prod_comp _
      _ = ∏ τ : K →ₐ[ℚ] ℂ, ‖τ (a : K)‖ :=
        Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) _ _ fun _ ↦ rfl
      _ = _ := by
        rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings, eq_ratCast, Complex.norm_ratCast]
  rw [hθ, map_prod, norm_prod, MonoidHom.comp_apply, coe_ideleNorm_ofFiniteIdele_unitEmbedding,
    inv_zpow, ← zpow_neg, ← hprod, ← hpair]
  congr 1
  exact Finset.prod_congr rfl fun τ _ ↦
    (congrArg norm (map_zpow₀ σ.toRingHom (τ (a : K)) (-n τ))).trans (norm_zpow _ _)

public section

/-- **Absolute values of conjugates of an algebraic CM Hecke character.** Suppose a character of
finite ideles has open kernel and on principal finite ideles is the embedding monomial with
exponents `-n`. If `n τ + n (conjugate τ) = j` at every embedding, all Galois conjugates of its
value at `y` have absolute value the finite idele norm of `y` to the power `j / 2`.
Here the conjugating automorphism of `ℂ` need not be continuous. -/
theorem norm_map_finiteIdeleCharacter_of_cm_weight (θ : F →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set F)) {n : (K →+* ℂ) → ℤ} {j : ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (hj : ∀ τ, n τ + n (ComplexEmbedding.conjugate τ) = j)
    (σ : ℂ ≃+* ℂ) (y : F) :
    ‖σ (θ y : ℂ)‖ = ((Nf y : NNReal) : ℝ) ^ ((j : ℝ) / 2) := by
  let U := FiniteAdeleRing.integralUnits (𝓞 K) K ⊓ θ.ker
  let H := U ⊔ (ιf).range
  have hU : IsOpen (U : Set F) := (TauCeti.isOpen_integralUnits (𝓞 K) K).inter hopen
  have hH : H.FiniteIndex := finiteIndex_of_isOpen_of_totallyPositiveUnits_le
    (Subgroup.isOpen_mono (show U ≤ H from le_sup_left) hU)
    (fun a _ ↦ (le_sup_right : (ιf).range ≤ H) ⟨a, rfl⟩)
  have hsq : ∀ u ∈ H, ‖σ (θ u : ℂ)‖ ^ 2 = ((Nf u : NNReal) : ℝ) ^ j := by
    intro u hu
    obtain ⟨v, hv, _, ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hu
    have hv₁ : θ v = 1 := hv.2
    have hv₂ : Nf v = 1 := ideleNorm_ofFiniteIdele_eq_one hv.1
    rw [map_mul θ, map_mul Nf, hv₁, hv₂, one_mul, one_mul]
    exact sq_norm_map_finiteIdeleCharacter_principal θ hθ hj σ a
  -- Equality on `H` suffices: take an index-th power, then cancel it on nonnegative reals.
  have hp := hsq _ (H.pow_index_mem y)
  simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow, NNReal.coe_pow] at hp
  have hpow (x : ℝ) : (x ^ H.index) ^ j = (x ^ j) ^ H.index := by
    rw [← zpow_natCast x H.index, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [hpow, pow_right_comm ‖σ (θ y : ℂ)‖ H.index 2] at hp
  have hy := (pow_left_inj₀ (sq_nonneg _) (zpow_nonneg (NNReal.coe_nonneg _) _)
    hH.index_ne_zero).mp hp
  apply (pow_left_inj₀ (norm_nonneg _) (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (by decide : 2 ≠ 0)).mp
  rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _)]
  rw [(by push_cast; ring : (j : ℝ) / 2 * (2 : ℕ) = j), Real.rpow_intCast]

end
end MonoidHom
