/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.HookNumber
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep

/-!
# The invariant pairing of dual weights with full columns

Let `κ₀` be a family of Young diagrams with at most `N` rows, obtained from `κ₁` by prepending `d`
full columns of height `N`, and let `μ'` be dual to `κ₁`: their column heights are complementary in
`N`. Deleting the full columns identifies the Weyl module of `(κ₀, e)` with that of
`(κ₁, e + d)` (`TauCeti.DualWeylModule.coe_prodSchurRep_eq_submatrix`), so the invariant pairing of
`κ₁` with `μ'` (`TauCeti.DualWeylModule.exists_int_dualPairing`), reindexed by
`TauCeti.BoundedSSYT.fullColumnsEquiv`, is an invariant pairing of `κ₀` with `μ'`.

## Main results

* `TauCeti.DualWeylModule.exists_int_dualPairing_of_fullColumns`: the invariant pairing of a
  weight with full columns and the dual of the weight without them.

## Attribution

Part of the dual pairing `New.Exchange.IsDualPairing` used in
`New.Exchange.exists_isBranchingPairing` in `src/New/Determinant/AuxiliaryForms/LastPath.lean` of
<https://github.com/leanprover-community/riemann-hypothesis> at commit `bc0e48a9c6`
(Apache 2.0), which descends from grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0,
Copyright 2026 Anthropic, PBC). There the weights are given by doubled Harish-Chandra parameters,
so full columns need no separate treatment.
-/

public section

open Matrix

namespace TauCeti.DualWeylModule

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {κ₀ μ' : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ' τ))] [∀ τ, DecidableEq (BoundedSSYT (N τ) (κ₀ τ))]

/-- **The invariant pairing of dual weights, with full columns.** Suppose that at every place `τ`
the diagram `κ₀ τ` has at most `N τ` rows and is `κ₁ τ` with `d τ` full columns prepended, that the
column heights of `κ₁ τ` and `μ' τ` are complementary in `N τ`, and that
`e τ + d τ + e' τ = -(κ₁ τ).rowLen 0`. There is an integer matrix `A` such that

* the pairing `v' ⬝ᵥ A *ᵥ v` of the Weyl modules of `(μ', e')` and `(κ₀, e)` is invariant over every
  commutative ring;
* `A` has an integral left inverse up to a nonzero integer;
* over `ℂ`, pairing with `v` is the Hermitian product, for the Gram matrix of `μ'`, with a vector of
  the same norm as `v`.

This is `exists_int_dualPairing` for `κ₁`, reindexed by deleting the full columns. -/
theorem exists_int_dualPairing_of_fullColumns.{u} {κ₁ : Φ → YoungDiagram} {d : Φ → ℕ}
    {e e' : Φ → ℤ} (hκ₀N : ∀ τ, (κ₀ τ).colLen 0 ≤ N τ)
    (hd : ∀ τ, ∀ i < N τ, (κ₀ τ).rowLen i = (κ₁ τ).rowLen i + d τ)
    (hrow : ∀ τ, (μ' τ).rowLen 0 = (κ₁ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((κ₁ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (κ₁ τ).colLen j = N τ)
    (he : ∀ τ, e τ + d τ + e' τ = -((κ₁ τ).rowLen 0 : ℤ)) :
    ∃ A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) ℤ,
      (∀ (R : Type u) [CommRing R] (g : ∀ τ, GL (Fin (N τ)) R)
        (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) (v : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → R),
        ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
            A.map (Int.castRingHom R) *ᵥ (prodSchurRep κ₀ e g).val *ᵥ v =
          v' ⬝ᵥ A.map (Int.castRingHom R) *ᵥ v) ∧
      (∃ (c : ℤ) (C : Matrix (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) (∀ τ, BoundedSSYT (N τ) (μ' τ)) ℤ),
        c ≠ 0 ∧ C * A = c • 1) ∧
      ∀ v : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → ℂ, ∃ v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
        star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v' = star v ⬝ᵥ prodGramMatrix ℂ N κ₀ *ᵥ v ∧
        ∀ u, u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ v = star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ u := by
  classical
  have hκ₁N (τ : Φ) : (κ₁ τ).colLen 0 ≤ N τ := colLen_zero_le_of_compl (hrow τ) (hcol τ)
  -- `fc` deletes the full columns of a family of tableaux of the shapes `κ₀ τ`.
  set fc := Equiv.piCongrRight fun τ ↦ BoundedSSYT.fullColumnsEquiv (hκ₁N τ) (hκ₀N τ) (hd τ)
  obtain ⟨A, hA, ⟨C, hCA⟩, hA_gram⟩ := exists_int_dualPairing (n := N) (e := fun τ ↦ e τ + d τ)
    hrow hcol
    (fun τ ↦ colLen_zero_le_of_compl (hrow τ).symm (compl_colLen_symm (hrow τ) (hcol τ))) he
  obtain ⟨c, hc, hCA⟩ : ∃ c : ℤ, c ≠ 0 ∧ C * A = c • 1 :=
    ⟨_, by exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ hookNumber_ne_zero _ _, hCA⟩
  refine ⟨A.submatrix id fc, fun R _ g v' v ↦ ?_, ⟨c, C.submatrix fc id, hc, ?_⟩, fun v ↦ ?_⟩
  · have h1 : (prodSchurRep κ₀ e g).val *ᵥ v =
        ((prodSchurRep κ₁ (fun τ ↦ e τ + d τ) g).val *ᵥ (v ∘ fc.symm)) ∘ fc := by
      rw [coe_prodSchurRep_eq_submatrix hκ₁N hκ₀N hd, submatrix_mulVec_equiv]
    have h2 (w : (∀ τ, BoundedSSYT (N τ) (κ₀ τ)) → R) :
        (A.map (Int.castRingHom R)).submatrix id fc *ᵥ w = A.map (Int.castRingHom R) *ᵥ
          (w ∘ fc.symm) := by
      rw [submatrix_mulVec_equiv, Function.comp_id]
    rw [← submatrix_map, h2, h2, h1, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact hA R g v' _
  · rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, hCA, submatrix_smul, Pi.smul_apply,
      Pi.smul_apply, submatrix_one_equiv]
  · obtain ⟨v', hv'_norm, hv'⟩ := hA_gram (v ∘ fc.symm)
    refine ⟨v', ?_, fun u ↦ ?_⟩
    · rw [hv'_norm, prodGramMatrix_eq_submatrix hκ₁N hκ₀N hd, submatrix_mulVec_equiv,
        ← comp_equiv_symm_dotProduct]
      rfl
    · rw [← submatrix_map, submatrix_mulVec_equiv, Function.comp_id, hv']

end TauCeti.DualWeylModule
