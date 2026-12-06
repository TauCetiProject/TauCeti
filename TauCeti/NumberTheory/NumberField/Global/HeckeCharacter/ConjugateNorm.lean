/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Norm
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

/-!
# Absolute values of conjugate CM Hecke character values

For an algebraic character of the finite ideles of a CM field, a constant sum of exponents at
conjugate embeddings determines the absolute value of every Galois conjugate of its values.
This follows by pairing conjugate embeddings on principal ideles and using a finite-index
subgroup of the finite ideles. In weight zero the conjugate values all have norm one, as needed
for finite-place multipliers in estimates of conjugate theta kernels.

The conjugate-pair and finite-index arguments follow
`New.AlgHeckeChar.norm_map_eq_sqrt_finIdeleAbs_zpow` and `New.AlgHeckeChar.exists_pow_eq_prod` in
[grh-lean’s algebraic-value theory at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean).
The normalization is that of A. Weil, *On a certain type of characters of the idèle-class group
of an algebraic number-field* (1956), on characters of type `A₀`.
-/

open IsDedekindDomain NumberField
open TauCeti.GlobalNumberFields
open scoped ComplexConjugate

namespace MonoidHom

variable {K : Type*} [Field K] [NumberField K] [IsCMField K]

local notation "F" => (FiniteAdeleRing (𝓞 K) K)ˣ
local notation "ιf" => FiniteAdeleRing.unitEmbedding (𝓞 K) K
local notation "Nf" => (ideleNorm.comp (IdeleGroup.ofFiniteIdele (𝓞 K) K))

/-- On principal finite ideles, the square of the conjugate norm is the `j`th power of the
finite idele norm. Here `j` is the sum of the infinity-type coefficients `n` at each conjugate
pair; the principal-value monomial uses exponents `-n`. -/
private theorem sq_norm_map_finiteIdeleCharacter_principal (θ : F →* ℂˣ)
    {n : (K →+* ℂ) → ℤ} {j : ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (hj : ∀ τ, n τ + n (ComplexEmbedding.conjugate τ) = j)
    (σ : ℂ →+* ℂ) (a : Kˣ) :
    ‖σ (θ (ιf a) : ℂ)‖ ^ 2 = ((Nf (ιf a) : NNReal) : ℝ) ^ j := by
  classical
  let c := (ComplexEmbedding.involutive_conjugate K).toPerm
  have hσ : Function.Injective (fun τ : K →+* ℂ ↦ σ.comp τ) := fun τ τ' h ↦
    RingHom.ext fun x ↦ σ.injective (DFunLike.congr_fun h x)
  let σe := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hσ)
  let b (τ : K →+* ℂ) := ‖σ (τ (a : K))‖
  have hc (τ : K →+* ℂ) : b (c τ) = b τ := by
    have hτ : σ (c τ (a : K)) = conj (σ (τ (a : K))) := by
      simpa only [c, Function.Involutive.toPerm, Equiv.coe_fn_mk, RingHom.star_apply,
        RingHom.comp_apply, Complex.star_def] using
        (DFunLike.congr_fun (RingHom.star_comp σ τ) (a : K)).symm
    simp only [b, hτ, Complex.norm_conj]
  have hpair : (∏ τ, b τ ^ (-n τ)) ^ 2 = (∏ τ, b τ) ^ (-j) := by
    calc
      _ = (∏ τ, b τ ^ (-n τ)) * (∏ τ, b (c τ) ^ (-n (c τ))) := by
        rw [Equiv.prod_comp c (fun τ ↦ b τ ^ (-n τ)), sq]
      _ = _ := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_zpow]
        refine Finset.prod_congr rfl fun τ _ ↦ ?_
        have hb : b τ ≠ 0 := norm_ne_zero_iff.mpr ((map_ne_zero σ).2 ((map_ne_zero τ).2 a.ne_zero))
        have hsum : n τ + n (c τ) = j := hj τ
        rw [hc, ← zpow_add₀ hb, ← neg_add, hsum]
  have hprod : (∏ τ, b τ) = |((Algebra.norm ℚ (a : K)) : ℝ)| := by
    calc
      _ = ∏ τ : K →+* ℂ, ‖τ (a : K)‖ := σe.prod_comp _
      _ = _ := NumberField.prod_norm_embedding_eq_abs_norm (a : K)
  calc
    ‖σ (θ (ιf a) : ℂ)‖ ^ 2 = (∏ τ, b τ ^ (-n τ)) ^ 2 := by
      simp only [hθ, map_prod, map_zpow₀, norm_prod, norm_zpow, b]
    _ = |((Algebra.norm ℚ (a : K)) : ℝ)| ^ (-j) := by rw [hpair, hprod]
    _ = _ := by
      rw [MonoidHom.comp_apply, coe_ideleNorm_ofFiniteIdele,
        FiniteAdeleRing.unitEmbedding_norm_eq_inv_abs_norm, Rat.cast_inv, Rat.cast_abs, inv_zpow']

public section

/-- **Absolute values of conjugates of an algebraic CM Hecke character.** Suppose a character of
finite ideles has open kernel and on principal finite ideles is the embedding monomial with
exponents `-n`. If `n τ + n (conjugate τ) = j` at every embedding, then after applying any ring
endomorphism of `ℂ` to its value at `y`, the absolute value is the finite idele norm of `y` to
the power `j / 2`. The endomorphism need not be surjective or continuous. -/
theorem norm_map_eq_ideleNorm_rpow (θ : F →* ℂˣ)
    (hopen : IsOpen (θ.ker : Set F)) {n : (K →+* ℂ) → ℤ} {j : ℤ}
    (hθ : ∀ a : Kˣ, (θ (ιf a) : ℂ) = ∏ τ : K →+* ℂ, τ (a : K) ^ (-n τ))
    (hj : ∀ τ, n τ + n (ComplexEmbedding.conjugate τ) = j)
    (σ : ℂ →+* ℂ) (y : F) :
    ‖σ (θ y : ℂ)‖ = ((Nf y : NNReal) : ℝ) ^ ((j : ℝ) / 2) := by
  let U := FiniteAdeleRing.integralUnits (𝓞 K) K ⊓ θ.ker
  let H := U ⊔ (ιf).range
  have hU : IsOpen (U : Set F) := by
    simpa only [U, Subgroup.coe_inf] using
      (TauCeti.isOpen_integralUnits (𝓞 K) K).inter hopen
  have hH : H.FiniteIndex := finiteIndex_of_isOpen_of_totallyPositiveUnits_le
    (Subgroup.isOpen_mono le_sup_left hU)
    (fun a _ ↦ Subgroup.mem_comap.mpr
      ((le_sup_right : (ιf).range ≤ H) (MonoidHom.mem_range.mpr ⟨a, rfl⟩)))
  have hsq : ∀ u ∈ H, ‖σ (θ u : ℂ)‖ ^ 2 = ((Nf u : NNReal) : ℝ) ^ j := by
    intro u hu
    obtain ⟨v, hv, w, hw, rfl⟩ := Subgroup.mem_sup.mp hu
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hw
    obtain ⟨hvU, hvker⟩ := Subgroup.mem_inf.mp hv
    have hv₁ := MonoidHom.mem_ker.mp hvker
    have hv₂ : Nf v = 1 := ideleNorm_ofFiniteIdele_eq_one_of_mem_integralUnits hvU
    simpa only [map_mul, hv₁, hv₂, one_mul] using
      sq_norm_map_finiteIdeleCharacter_principal θ hθ hj σ a
  -- Equality on `H` suffices: take an index-th power, then cancel it on nonnegative reals.
  have hp := hsq _ (H.pow_index_mem y)
  simp only [map_pow, Units.val_pow_eq_pow_val, norm_pow, NNReal.coe_pow] at hp
  have hpow (x : ℝ) : (x ^ H.index) ^ j = (x ^ j) ^ H.index := by
    simpa only [zpow_natCast] using zpow_comm x (H.index : ℤ) j
  rw [hpow, pow_right_comm ‖σ (θ y : ℂ)‖ H.index 2] at hp
  have hy := (pow_left_inj₀ (sq_nonneg _) (zpow_nonneg (NNReal.coe_nonneg _) _)
    hH.index_ne_zero).mp hp
  rw [div_eq_mul_inv, Real.rpow_mul (NNReal.coe_nonneg _), Real.rpow_intCast, ← hy]
  exact (Real.pow_rpow_inv_natCast (norm_nonneg _) (by decide : 2 ≠ 0)).symm

end
end MonoidHom
