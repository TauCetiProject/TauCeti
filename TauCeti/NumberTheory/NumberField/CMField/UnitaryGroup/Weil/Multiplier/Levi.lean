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
`s₀` along `p`, with adelic frames `F = (x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)`. The adelic Levi element
`m(a, g₀)` acts on `F` by `diag((a⁻¹)*, a, g₀)`. If `γ ∈ G(s)` has the columns `F diag(X, 1)`,
reindexed along `e : (p ⊕ p) ⊕ n₀ ≃ n`, then `γ⁻¹ m(a, g₀) γ` is block diagonal with blocks `g₁`
and `g₀`, for any `g₁` with `X g₁ = diag((a⁻¹)*, a) X`, so its Weil multiplier is
`Δ(g₁) Δ(g₀)`. For the frame `X` of the hyperbolic space `H_p`, such a `g₁` is the adelic Levi
element `m(a, 1)` of the hyperbolic splitting of `H_p`; the adapted points of
`TauCeti.IsotropicSplitting.exists_isAdapted` have such columns.

## Main results

* `TauCeti.IsotropicSplitting.adelicLevi_fst_mul_adelicFrames_fst`,
  `TauCeti.IsotropicSplitting.adelicLevi_snd_mul_adelicFrames_snd`: `m(a, g₀)` acts on the adelic
  frames by `diag((a⁻¹)*, a, g₀)`.
* `TauCeti.IsotropicSplitting.frame_fst_hyperbolic_mul_adelicLevi_fst`,
  `TauCeti.IsotropicSplitting.frame_snd_hyperbolic_mul_adelicLevi_snd`: for the hyperbolic
  splitting of `H_p`, `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
* `TauCeti.IsotropicSplitting.weilMultiplier_inv_mul_adelicLevi_mul`:
  `Δ(γ⁻¹ m(a, g₀) γ) = Δ(g₁) Δ(g₀)`.
* `TauCeti.IsotropicSplitting.weilMultiplier_inv_mul_adelicLevi_mul_hyperbolic`: the same with
  `g₁` the Levi element `m(a, 1)` of the hyperbolic splitting of `H_p`.
* `Matrix.submatrix_mul_mul_eq_fromBlocks`, `Matrix.mul_eq_of_mul_submatrix_sumEmpty`: the
  matrix identities behind these.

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

/-- The archimedean component of the adelic Levi element `m(a, g₀)` acts on the archimedean
adelic frames `(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` by `diag((a_∞⁻¹)*, a_∞, g₀_∞)`. -/
theorem adelicLevi_fst_mul_adelicFrames_fst
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ((D.adelicLevi x).val.1 : Matrix n n (InfiniteAdeleRing E)) * (adelicFrames V V₀ D).1 =
      (adelicFrames V V₀ D).1 * fromBlocks (fromBlocks (↑x.1.1⁻¹ : Matrix p p _)ᴴ 0 0
        (x.1.1 : Matrix p p _)) 0 0
        ((x.2.val.1 : GL n₀ (InfiniteAdeleRing E)) : Matrix n₀ n₀ _) := by
  simp only [adelicFrames_fst_eq_fromCols_infiniteSplitting, adelicLevi_fst, mul_fromCols,
    levi_mul_l, levi_mul_k, levi_mul_ι, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
    zero_add, adelicUnitaryGroup.coe_infinitePart, Matrix.coe_units_inv]

/-- The finite component of the adelic Levi element `m(a, g₀)` acts on the finite adelic frames
`(x⁻¹ l, x⁻¹ k, x⁻¹ ι x₀)` by `diag((a_f⁻¹)*, a_f, g₀_f)`. -/
theorem adelicLevi_snd_mul_adelicFrames_snd
    (x : (GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) × adelicUnitaryGroup E s₀) :
    ((D.adelicLevi x).val.2 : Matrix n n 𝔸ᶠ[E]) * (adelicFrames V V₀ D).2 =
      (adelicFrames V V₀ D).2 * fromBlocks (fromBlocks (↑x.1.2⁻¹ : Matrix p p _)ᴴ 0 0
        (x.1.2 : Matrix p p _)) 0 0 ((x.2.val.2 : GL n₀ 𝔸ᶠ[E]) : Matrix n₀ n₀ _) := by
  simp only [adelicFrames_snd_eq_fromCols_finiteSplitting, adelicLevi_snd, mul_fromCols,
    levi_mul_l, levi_mul_k, levi_mul_ι, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero,
    zero_add, adelicUnitaryGroup.coe_finitePart, MulEquiv.subgroupCongr_apply,
    Matrix.coe_units_inv]

omit [DecidableEq p] in
/-- If `F diag(X, 1) = Γ` up to reindexing columns along `e`, `M F = F diag(L, G₀)` and
`X g₁ = L X`, then `Γ⁻¹ M Γ` is `diag(g₁, G₀)` up to reindexing along `e`. -/
theorem _root_.Matrix.submatrix_mul_mul_eq_fromBlocks {R : Type*} [CommRing R]
    {e : (p ⊕ p) ⊕ n₀ ≃ n} {Γ Γ' M : Matrix n n R} (hΓ : Γ' * Γ = 1)
    {F : Matrix n ((p ⊕ p) ⊕ n₀) R} {X L g₁ : Matrix (p ⊕ p) (p ⊕ p) R} {G₀ : Matrix n₀ n₀ R}
    (hF : F * fromBlocks X 0 0 1 = Γ.submatrix id e) (hM : M * F = F * fromBlocks L 0 0 G₀)
    (hX : X * g₁ = L * X) :
    (Γ' * M * Γ).submatrix e e = fromBlocks g₁ 0 0 G₀ := by
  classical
  have h : M * Γ.submatrix id e = Γ.submatrix id e * fromBlocks g₁ 0 0 G₀ := by
    rw [← hF, ← Matrix.mul_assoc, hM, Matrix.mul_assoc, Matrix.mul_assoc, fromBlocks_multiply,
      fromBlocks_multiply]
    simp [hX]
  rw [Matrix.mul_assoc, submatrix_mul _ _ _ id _ Function.bijective_id,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, h, ← Matrix.mul_assoc,
    ← submatrix_mul _ _ _ id _ Function.bijective_id, hΓ, submatrix_one_equiv, Matrix.one_mul]

/-! ### The hyperbolic splitting -/

section Hyperbolic

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) {m₀ : Type*} [Fintype m₀]
  [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ} (U₀ : FramedHermitianSpace E t₀)

omit [DecidableEq m₀] in
/-- If `G X⁻¹ = X⁻¹ diag(L, Z)` with the columns of `X⁻¹` padded by an empty block, then
`X G = L X`. -/
theorem _root_.Matrix.mul_eq_of_mul_submatrix_sumEmpty {R : Type*} [CommRing R]
    {X : GL (p ⊕ p) R} {G L : Matrix (p ⊕ p) (p ⊕ p) R} {Z : Matrix m₀ m₀ R}
    (h : G * (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R).submatrix id (Equiv.sumEmpty (p ⊕ p) m₀) =
      (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R).submatrix id (Equiv.sumEmpty (p ⊕ p) m₀) *
        fromBlocks L 0 0 Z) :
    (X : Matrix (p ⊕ p) (p ⊕ p) R) * G = L * X := by
  -- Dropping the empty block, `G X⁻¹ = X⁻¹ L`.
  have h' : G * (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R) = (↑X⁻¹ : Matrix (p ⊕ p) (p ⊕ p) R) * L := by
    refine Matrix.ext fun i j ↦ ?_
    have := congrFun (congrFun h i) (Sum.inl j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type] using this
  calc (X : Matrix (p ⊕ p) (p ⊕ p) R) * G = X * (G * ↑X⁻¹) * X := by
        rw [Matrix.mul_assoc _ (G * _), Matrix.mul_assoc G, Units.inv_mul, Matrix.mul_one]
    _ = L * X := by rw [h', ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

/-- For the hyperbolic splitting of `H_p` over an empty core, the archimedean frame `x_H` of `H_p`
intertwines the Levi element `m(a, 1)` with `diag((a⁻¹)*, a)`: `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
-/
theorem frame_fst_hyperbolic_mul_adelicLevi_fst
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ((FramedHermitianSpace.hyperbolic p hc hε).frame.1 :
        Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) *
      ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.1 :
        Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) =
      fromBlocks (↑a.1⁻¹ : Matrix p p (InfiniteAdeleRing E))ᴴ 0 0
        (a.1 : Matrix p p (InfiniteAdeleRing E)) *
        ((FramedHermitianSpace.hyperbolic p hc hε).frame.1 :
          Matrix (p ⊕ p) (p ⊕ p) (InfiniteAdeleRing E)) := by
  have h := adelicLevi_fst_mul_adelicFrames_fst
    ((IsotropicSplitting.hyperbolic p U₀.gram).copy
      (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) (a, 1)
  rw [adelicFrames_hyperbolic] at h
  exact mul_eq_of_mul_submatrix_sumEmpty h

/-- For the hyperbolic splitting of `H_p` over an empty core, the finite frame `x_H` of `H_p`
intertwines the Levi element `m(a, 1)` with `diag((a⁻¹)*, a)`: `x_H m(a, 1) = diag((a⁻¹)*, a) x_H`.
-/
theorem frame_snd_hyperbolic_mul_adelicLevi_snd
    (a : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]) :
    ((FramedHermitianSpace.hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) *
      ((((IsotropicSplitting.hyperbolic p U₀.gram).copy
        (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl).adelicLevi (a, 1)).val.2 :
        Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) =
      fromBlocks (↑a.2⁻¹ : Matrix p p 𝔸ᶠ[E])ᴴ 0 0 (a.2 : Matrix p p 𝔸ᶠ[E]) *
        ((FramedHermitianSpace.hyperbolic p hc hε).frame.2 : Matrix (p ⊕ p) (p ⊕ p) 𝔸ᶠ[E]) := by
  have h := adelicLevi_snd_mul_adelicFrames_snd
    ((IsotropicSplitting.hyperbolic p U₀.gram).copy
      (FramedHermitianSpace.gram_hyperbolic p hc hε) rfl) (a, 1)
  rw [adelicFrames_hyperbolic] at h
  exact mul_eq_of_mul_submatrix_sumEmpty h

end Hyperbolic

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
  refine W.weilMultiplier_eq_mul_of_blocks hs (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · have h := submatrix_mul_mul_eq_fromBlocks (Γ := (γ.val.1 : Matrix n n (InfiniteAdeleRing E)))
      (Γ' := ((γ⁻¹).val.1 : Matrix n n (InfiniteAdeleRing E)))
      (M := ((D.adelicLevi x).val.1 : Matrix n n (InfiniteAdeleRing E)))
      (by rw [← Units.val_mul, ← Prod.fst_mul, ← Subgroup.coe_mul, inv_mul_cancel,
        Subgroup.coe_one, Prod.fst_one, Units.val_one]) hγ₁
      (D.adelicLevi_fst_mul_adelicFrames_fst x) hg₁₁
    rw [adelicUnitaryGroup.coe_reindexEquiv, adelicUnitaryGroup.coe_sumHom, Equiv.coe_reindexGL,
      coe_fromBlocksGL, ← h, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
      Subgroup.coe_mul, Subgroup.coe_mul, Prod.fst_mul, Prod.fst_mul,
      Units.val_mul, Units.val_mul]
  · have h := submatrix_mul_mul_eq_fromBlocks (Γ := (γ.val.2 : Matrix n n 𝔸ᶠ[E]))
      (Γ' := ((γ⁻¹).val.2 : Matrix n n 𝔸ᶠ[E]))
      (M := ((D.adelicLevi x).val.2 : Matrix n n 𝔸ᶠ[E]))
      (by rw [← Units.val_mul, ← Prod.snd_mul, ← Subgroup.coe_mul, inv_mul_cancel,
        Subgroup.coe_one, Prod.snd_one, Units.val_one]) hγ₂
      (D.adelicLevi_snd_mul_adelicFrames_snd x) hg₁₂
    rw [adelicUnitaryGroup.coe_reindexEquiv, adelicUnitaryGroup.coe_sumHom, Equiv.coe_reindexGL,
      coe_fromBlocksGL, ← h, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
      Subgroup.coe_mul, Subgroup.coe_mul, Prod.snd_mul, Prod.snd_mul, Units.val_mul,
      Units.val_mul]

variable {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) {m₀ : Type*} [Fintype m₀]
  [DecidableEq m₀] [IsEmpty m₀] {t₀ : m₀ → ℤˣ} (U₀ : FramedHermitianSpace E t₀)

/-- **The multiplier of a Levi element conjugated by an adapted point.** Let `e` carry the signs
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
