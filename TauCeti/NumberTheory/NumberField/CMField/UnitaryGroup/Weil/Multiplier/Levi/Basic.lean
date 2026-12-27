/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Multiplier.OrthogonalSum

/-!
# The multiplier of a conjugated adelic Levi element

Let `D` be an isotropic splitting of a framed hermitian space `V` of signs `s` over `V₀` of signs
`s₀` along `p`, with adelic frames `F = (x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)`, on which the adelic Levi element
`m(a, g₀)` acts by `diag((a⁻¹)*, a, g₀)`
(`TauCeti.IsotropicSplitting.adelicLevi_fst_mul_adelicFrames_fst`). If `γ ∈ G(s)` has the columns
`F diag(X, 1)`, reindexed along `e : (p ⊕ p) ⊕ n₀ ≃ n`, then `γ⁻¹ m(a, g₀) γ` is block diagonal
with blocks `g₁` and `g₀`, for any `g₁` with `X g₁ = diag((a⁻¹)*, a) X`, so its Weil multiplier is
`Δ(g₁) Δ(g₀)`. For `X` the frame `x_H` of the hyperbolic space `H_p`, such a `g₁` is the adelic
Levi element `m(a, 1)` of the hyperbolic splitting of `H_p`
(`TauCeti.IsotropicSplitting.frame_fst_hyperbolic_mul_adelicLevi_fst`).

## Main results

* `TauCeti.IsotropicSplitting.weilMultiplier_inv_mul_adelicLevi_mul`:
  `Δ(γ⁻¹ m(a, g₀) γ) = Δ(g₁) Δ(g₀)`.
* `TauCeti.IsotropicSplitting.weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic`: for `γ` with
  the columns `F diag(x_H, 1)`, the same with `g₁` the Levi element `m(a, 1)` of the hyperbolic
  splitting of `H_p`.

## References

Ported from `New.Space.Splitting.weilMultiplier_conj_levi` in
`src/Lib/Weil/MixedModel/ThetaInvariance.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where `g₁` is any element with the matrix
`x_H⁻¹ diag((a⁻¹)*, a) x_H`; here it is also given as a Levi element of the hyperbolic splitting.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} (D : IsotropicSplitting V.gram V₀.gram p)

variable {Φ : CMType E} (W : WeilData Φ)

/-- **The multiplier of a conjugated Levi element.** Let `e : (p ⊕ p) ⊕ n₀ ≃ n` carry the signs
`s` to `σ ⊔ s₀`, and let `γ ∈ G(s)` have the columns `F diag(X, 1)` reindexed along `e`, where `F`
are the adelic frames of `D`. For `g₁ ∈ G(σ)` with `X g₁ = diag((a⁻¹)*, a) X` in both
components, `Δ(γ⁻¹ m(a, g₀) γ) = Δ(g₁) Δ(g₀)`. -/
theorem weilMultiplier_inv_mul_adelicLevi_mul {γ : adelicUnitaryGroup E s}
    {e : (p ⊕ p) ⊕ n₀ ≃ n} {σ : p ⊕ p → ℤˣ} (hs : s ∘ e = Sum.elim σ s₀)
    {X : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E) × Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]}
    (hγ₁ : (adelicFrames V V₀ D).1 * fromBlocks X.1 0 0 1 =
      (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hγ₂ : (adelicFrames V V₀ D).2 * fromBlocks X.2 0 0 1 =
      (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀)
    {g₁ : adelicUnitaryGroup E σ}
    (hg₁₁ : X.1 * (g₁.val.1 : Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      fromBlocks (↑x.1.1⁻¹ : Matrix p p _)ᴴ 0 0 (x.1.1 : Matrix p p _) * X.1)
    (hg₁₂ : X.2 * (g₁.val.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks (↑x.1.2⁻¹ : Matrix p p _)ᴴ 0 0 (x.1.2 : Matrix p p _) * X.2) :
    W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ) = W.weilMultiplier g₁ * W.weilMultiplier x.2 := by
  -- In each component, `γ⁻¹ m(a, g₀) γ` reordered by `e` is `diag(g₁, g₀)`.
  refine W.weilMultiplier_eq_mul_of_blocks hs (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · have h := submatrix_mul_mul_eq_fromBlocks (Γ' := ((γ⁻¹).val.1 : Matrix n n _)) (by simp) hγ₁
      (D.adelicLevi_fst_mul_adelicFrames_fst x) hg₁₁
    simp [adelicUnitaryGroup.coe_reindexEquiv, adelicUnitaryGroup.coe_sumHom, ← h,
      submatrix_submatrix]
  · have h := submatrix_mul_mul_eq_fromBlocks (Γ' := ((γ⁻¹).val.2 : Matrix n n _)) (by simp) hγ₂
      (D.adelicLevi_snd_mul_adelicFrames_snd x) hg₁₂
    simp [adelicUnitaryGroup.coe_reindexEquiv, adelicUnitaryGroup.coe_sumHom, ← h,
      submatrix_submatrix]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) {m₀ : Type*} [Fintype m₀]
  [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ} (U₀ : FramedHermitianSpace E t₀)

/-- **The multiplier of a Levi element conjugated by a hyperbolic frame.** Let `e` carry the signs
`s` to those of `H_p ⊕ V₀`, and let `γ ∈ G(s)` have the columns `F diag(x_H, 1)` reindexed along
`e`, where `F` are the adelic frames of `D` and `x_H` is the frame of the hyperbolic space `H_p`.
Then `Δ(γ⁻¹ m(a, g₀) γ) = Δ(m_H(a, 1)) Δ(g₀)`, where `m_H` is the adelic Levi homomorphism of the
hyperbolic splitting of `H_p` over an empty core `U₀`. -/
theorem weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic {γ : adelicUnitaryGroup E s}
    {e : (p ⊕ p) ⊕ n₀ ≃ n} (hs : s ∘ e = Sum.elim (Sum.elim (1 : p → ℤˣ) (-1)) s₀)
    (hγ₁ : (adelicFrames V V₀ D).1 *
        fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.1 0 0 1 =
      (γ.val.1 : Matrix n n (InfiniteAdeleRing E)).submatrix id e)
    (hγ₂ : (adelicFrames V V₀ D).2 *
        fromBlocks (FramedHermitianSpace.hyperbolic p hc hε).frame.2 0 0 1 =
      (γ.val.2 : Matrix n n 𝔸ᶠ[E]).submatrix id e)
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    W.weilMultiplier (γ⁻¹ * D.adelicLevi x * γ) =
      W.weilMultiplier (((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (x.1, 1)) *
        W.weilMultiplier x.2 :=
  D.weilMultiplier_inv_mul_adelicLevi_mul W hs (X := (_, _)) hγ₁ hγ₂ x
    (frame_fst_hyperbolic_mul_adelicLevi_fst hc hε U₀ x.1)
    (frame_snd_hyperbolic_mul_adelicLevi_snd hc hε U₀ x.1)

end TauCeti.IsotropicSplitting
