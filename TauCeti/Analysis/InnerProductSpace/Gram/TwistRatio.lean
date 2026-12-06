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

Suppose the Gram operator of a chain factors as a scalar times an ordered product of operators
on its source. Each factor has a determinant of equal norm to that of a corresponding operator
on a single-lift source of the same dimension. The common twist factor cancels between the
chain and the single lifts. Taking ratios with respect to the trivial twist also cancels the
normalizations that depend only on the lift index. The codomains of the lifts may depend on the
twist, for instance when the level of the lifted forms depends on its conductor.

The comparison is the one in `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq`
in [`New/Determinant/Chain/NormOfChain.lean` of lsernau/grh-lean][short-proof]. The reciprocal
formula corresponds to `New.Data.exists_chainDeterminant_one_div_eq` in
[`New/Determinant/Twist/LongForms.lean`][short-proof-inverse].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Chain/NormOfChain.lean
[short-proof-inverse]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/Twist/LongForms.lean
-/

public section

open Module

namespace TauCeti

variable {𝕜 U : Type*} [RCLike 𝕜]
  [NormedAddCommGroup U] [InnerProductSpace 𝕜 U] [FiniteDimensional 𝕜 U]
  {m : ℕ} {W : Fin m → Type*}
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace 𝕜 (W j)]
  [∀ j, FiniteDimensional 𝕜 (W j)]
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
  (hmod : HasNormUpToPower N c R) (hN : N i₀ = 1) (hR₀ : |R i₀| = 1)

include hdim hdet hf hg ha hinj hmod hN hR₀

/-- The ratio of the squared norm determinant of twist `i` to that of the reference twist `i₀`
is the product of the single-lift ratios times `(N(i)^(e/2) * |R(i)|)^finrank 𝕜 U`, for one
integer `e` independent of `i`. The modulus is normalized by `N i₀ = 1` and `|R i₀| = 1`.
Only the reference chain needs to be injective; there is no nonvanishing assumption on `q`. -/
theorem exists_normDet_sq_div_eq_pow_mul_prod_of_hasNormUpToPower :
    ∃ e : ℤ, ∀ i, (f i).normDet ^ 2 / (f i₀).normDet ^ 2 =
      (((N i : ℕ) : ℝ) ^ ((e : ℝ) / 2) * |R i|) ^ finrank 𝕜 U *
        ∏ j, ((g i j).normDet ^ 2 / (g i₀ j).normDet ^ 2) := by
  have hratio := normDet_sq_div_eq_pow_mul_prod_of_inner_map_map_eq f g hdim hdet hf hg ha
  -- There is no need to divide by the reference scalar in rank zero.
  by_cases hd : finrank 𝕜 U = 0
  · exact ⟨0, fun i ↦ by simpa only [hd, pow_zero] using hratio i i₀⟩
  have href : (f i₀).normDet ≠ 0 := fun h ↦
    LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h (LinearMap.ker_eq_bot.mpr hinj)
  have hprod := pow_ne_zero 2 href
  rw [(f i₀).normDet_sq_eq_norm_pow_mul_prod_of_inner_map_map_eq (hf i₀)] at hprod
  simp only [norm_mul, mul_pow] at hprod
  have hc : c i₀ ≠ 0 :=
    norm_ne_zero_iff.mp (ne_zero_pow hd (left_ne_zero_of_mul (left_ne_zero_of_mul hprod)))
  have hmodAbs : HasNormUpToPower N c (fun i ↦ |R i|) := by
    obtain ⟨C, k, hk⟩ := hasNormUpToPower_iff.mp hmod
    exact hasNormUpToPower_iff.mpr ⟨C, k, by simpa only [sq_abs] using hk⟩
  obtain ⟨e, he⟩ := hmodAbs.exists_norm_div_eq hN hR₀ hc
  exact ⟨e, fun i ↦ by rw [hratio i i₀, he i, abs_abs]⟩

/-- The reciprocal normalized chain ratio has the reference determinant in the numerator,
as needed for height bounds. The same exponent as in the forward ratio works, with the scalar
multiplier and the individual lift ratios inverted. The identity uses totalized division. -/
theorem exists_normDet_sq_ref_div_eq_pow_mul_prod_of_hasNormUpToPower :
    ∃ e : ℤ, ∀ i, (f i₀).normDet ^ 2 / (f i).normDet ^ 2 =
      (((N i : ℕ) : ℝ) ^ ((e : ℝ) / 2) * |R i|)⁻¹ ^ finrank 𝕜 U *
        ∏ j, ((g i₀ j).normDet ^ 2 / (g i j).normDet ^ 2) := by
  obtain ⟨e, he⟩ := exists_normDet_sq_div_eq_pow_mul_prod_of_hasNormUpToPower f g
    hdim hdet hf hg ha hinj hmod hN hR₀
  exact ⟨e, fun i ↦ by
    simpa only [mul_inv, ← inv_pow, ← Finset.prod_inv_distrib, inv_div] using
      congrArg Inv.inv (he i)⟩

end TauCeti
