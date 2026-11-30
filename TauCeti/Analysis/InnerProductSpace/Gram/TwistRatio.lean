/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import TauCeti.Analysis.Normed.Field.PowerModulus
import TauCeti.Analysis.InnerProductSpace.Gram.ChainRatio

/-!
# Gram determinant ratios with a common twist factor

Suppose the Gram operator of a chain factors as an ordered product of operators on its source.
Each factor has the same determinant as a corresponding operator on a single-lift source of the
same dimension. A scalar normalization of the single lifts, depending on the twist, cancels
against its power in the Gram operator of the chain. The remaining scalar contributes its modulus
raised to the common dimension. Taking ratios with respect to the trivial twist also cancels the
normalizations that depend only on the lift index. The codomains of the lifts may depend on the
twist, for instance when the level of the lifted forms depends on its conductor.

The comparison is the one in `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq`
in [`New/Determinant/Chain/NormOfChain.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean
-/

public section

open Module

variable {𝕜 U : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  {m : ℕ} {W : Fin m → Type*}
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace 𝕜 (W j)]
  [∀ j, FiniteDimensional 𝕜 (W j)]

namespace LinearMap

/-- Compare the squared norm determinant of a chain with those of its single lifts, whose
sources can be different spaces. A scalar `q` occurring in every single-lift Gram operator
contributes `q ^ m` to the chain Gram operator. The cross-multiplied identity holds even when
some Gram operators or scalars vanish. -/
theorem normDet_sq_mul_prod_norm_pow_eq_of_inner_map_map_eq
    {V : Type*} {X : Fin m → Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace 𝕜 (X j)]
    (f : U →ₗ[𝕜] V) (g : ∀ j, W j →ₗ[𝕜] X j)
    {A : Fin m → Module.End 𝕜 U} {B : ∀ j, Module.End 𝕜 (W j)}
    {a : Fin m → 𝕜} {c q : 𝕜}
    (hdim : ∀ j, finrank 𝕜 (W j) = finrank 𝕜 U)
    (hdet : ∀ j, ‖(B j).det‖ = ‖(A j).det‖)
    (hf : ∀ x y, inner 𝕜 (f x) (f y) =
      (c * q ^ m) * inner 𝕜 x (((List.finRange m).map A).prod y))
    (hg : ∀ j x y, inner 𝕜 (g j x) (g j y) = (a j * q) * inner 𝕜 x (B j y)) :
    f.normDet ^ 2 * (∏ j, ‖a j‖ ^ finrank 𝕜 U) =
      ‖c‖ ^ finrank 𝕜 U * ∏ j, (g j).normDet ^ 2 := by
  have hsingle (j : Fin m) : (g j).normDet ^ 2 =
      ‖a j‖ ^ finrank 𝕜 U * (‖q‖ ^ finrank 𝕜 U * ‖(A j).det‖) := by
    simpa [hdim j, hdet j, norm_mul, mul_pow, mul_assoc] using
      (g j).normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq
        (A := [B j]) (c := a j * q) (by simpa using hg j)
  have hprod : (∏ j, (g j).normDet ^ 2) =
      (∏ j, ‖a j‖ ^ finrank 𝕜 U) *
        ((‖q‖ ^ finrank 𝕜 U) ^ m * ∏ j, ‖(A j).det‖) := by
    simp only [hsingle, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hprod, f.normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq hf]
  simp only [norm_mul, norm_pow, mul_pow, List.map_map, Function.comp_def, ← Fin.prod_univ_def]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm m]
  ring

end LinearMap

namespace TauCeti

/-- The ratio of the squared norm determinants of two twists of a chain is the product of the
single-lift ratios times a scalar power. If the chain scalar has modulus `R` up to a norm power,
the scalar in the ratio is `N(i)^(e/2) * |R(i)|` for one integer `e` independent of the twist `i`.
Only the reference chain needs to be injective; there is no nonvanishing assumption on `q`. -/
theorem exists_normDet_sq_div_eq_pow_mul_prod_of_hasNormUpToPower
    {I : Type*} {N : I → ℕ+} {R : I → ℝ} {i₀ : I}
    {V : I → Type*} {X : I → Fin m → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace 𝕜 (V i)]
    [∀ i j, NormedAddCommGroup (X i j)] [∀ i j, InnerProductSpace 𝕜 (X i j)]
    (f : ∀ i, U →ₗ[𝕜] V i) (g : ∀ i j, W j →ₗ[𝕜] X i j)
    {A : I → Fin m → Module.End 𝕜 U} {B : I → ∀ j, Module.End 𝕜 (W j)}
    {a : Fin m → 𝕜} {c q : I → 𝕜}
    (hdim : ∀ j, finrank 𝕜 (W j) = finrank 𝕜 U)
    (hdet : ∀ i j, ‖(B i j).det‖ = ‖(A i j).det‖)
    (hf : ∀ i x y, inner 𝕜 (f i x) (f i y) =
      (c i * q i ^ m) * inner 𝕜 x (((List.finRange m).map (A i)).prod y))
    (hg : ∀ i j x y, inner 𝕜 (g i j x) (g i j y) = (a j * q i) * inner 𝕜 x (B i j y))
    (ha : ∀ j, a j ≠ 0) (hinj : Function.Injective (f i₀))
    (hmod : HasNormUpToPower N c R) (hN : N i₀ = 1) (hR₀ : R i₀ = 1) :
    ∃ e : ℤ, ∀ i, (f i).normDet ^ 2 / (f i₀).normDet ^ 2 =
      (((N i : ℕ) : ℝ) ^ ((e : ℝ) / 2) * |R i|) ^ finrank 𝕜 U *
        ∏ j, ((g i j).normDet ^ 2 / (g i₀ j).normDet ^ 2) := by
  let d := finrank 𝕜 U
  let C := ∏ j, ‖a j‖ ^ d
  have hC : C ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr (ha j))
  have hmul (i : I) : (f i).normDet ^ 2 * C = ‖c i‖ ^ d * ∏ j, (g i j).normDet ^ 2 :=
    (f i).normDet_sq_mul_prod_norm_pow_eq_of_inner_map_map_eq (g i) hdim (hdet i) (hf i) (hg i)
  have hratio (i : I) : (f i).normDet ^ 2 / (f i₀).normDet ^ 2 =
      ‖c i‖ ^ d / ‖c i₀‖ ^ d * ∏ j, ((g i j).normDet ^ 2 / (g i₀ j).normDet ^ 2) := by
    rw [← mul_div_mul_right _ _ hC, hmul i, hmul i₀, mul_div_mul_comm, Finset.prod_div_distrib]
  -- There is no need to divide by the reference scalar in rank zero.
  by_cases hd : d = 0
  · exact ⟨0, fun i ↦ by simpa only [d, hd, pow_zero, div_one] using hratio i⟩
  have href : (f i₀).normDet ≠ 0 := ((f i₀).normDet_ne_zero_tfae.out 1 5).mpr hinj
  have hc : c i₀ ≠ 0 := by
    intro h
    have hz : (f i₀).normDet ^ 2 * C = 0 := by
      simpa only [h, norm_zero, zero_pow hd, zero_mul] using hmul i₀
    exact (mul_ne_zero (pow_ne_zero _ href) hC) hz
  obtain ⟨e, he⟩ := hmod.exists_norm_div_eq hN hR₀ hc
  refine ⟨e, fun i ↦ ?_⟩
  rw [hratio, ← div_pow, ← norm_div, he i]

end TauCeti
