/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeA.Associativity

/-!
# Boundedness of box tensor products with a left bounded bimodule

Let `P = ^B P_A` be a left bounded type `DA` bimodule (`TauCeti.TypeDAStructure.IsLeftBounded`).
This file proves that the box tensor product of `P` with a bounded type `D` structure `N` over `A`
is bounded, both over `R` on all the pairs of generators and over the idempotents. So these box
tensor products can be paired in turn with every type `A` module and every type `DA` bimodule, with
no bound on their operations.

The reason is a count. A term of the iterate `δᵏ` of `P ⊠ N` feeds the coefficients of `N` along a
path to `k` operations of `P` in turn. If `δᴸ` of `N` vanishes, only paths of length less than `L`
contribute, so fewer than `L` of the `k` operations have an input. If the iterate `δ^K` of the
operation `δ¹₁` of `P` with no input vanishes and `k ≥ L * K`, then some `K` consecutive operations
have none, and the term vanishes. This is
`TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_sum_pathCoeff`, for any matrix over `A`
that is nilpotent over the tensor algebra of `A`, in
`TauCeti.LowDimTopology.Bordered.TypeA.Associativity`.

If the operations `δ¹₁` of `P` and the coefficients of `N` strictly increase heights on the
generators, then `P` is left bounded and `N` is bounded
(`TauCeti.TypeDAStructure.isLeftBounded_of_lt`, `TauCeti.TypeDStructure.isBounded_of_lt`), so the
statements apply.

Associativity of box tensor products asks each pair of factors to satisfy a one-sided condition: the
right factor of the pair is bounded, or the operations of the left one vanish from some arity on.
When the conditions of `P` and of `N` have the same alternative `p`, so does that of `P ⊠ N`
(`TauCeti.TypeDAStructure.isBounded_boxTypeD_or`).

## Main results

* `TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTypeD` and
  `TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTensorTypeD`: `P ⊠ N` and `P ⊠_I N` are
  bounded.
* `TauCeti.TypeDAStructure.isBounded_boxTypeD_or` and
  `TauCeti.TypeDAStructure.isBounded_boxTensorTypeD_or`: the forms for one-sided boundedness
  conditions.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (boundedness of bimodules) and §2.3 (boundedness of box tensor products).
-/

public section

open Finset

namespace TauCeti

namespace TypeDAStructure

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {S T : Type*} {ιB : S → B} {ιA : T → A} {Y : Type*} [Fintype Y]
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y} [CharP R 2]
  {X : Type*} [Fintype X] [DecidableEq X] {N : TypeDStructure dA ιA X}

/-- **`P ⊠ N` is bounded** when `P` is left bounded and `N` is bounded, so that it can be paired
with every type `A` module. -/
theorem IsLeftBounded.isBounded_boxTypeD (hP : P.IsLeftBounded) (hN : N.IsBounded)
    (hdB : IsUngradedDGAlgebra dB) : (P.boxTypeD N hdB (Or.inl hN)).IsBounded := by
  have hΓ := N.isBounded_iff_isNilpotent.mp hN
  obtain ⟨J, hJ⟩ := P.exists_forall_ge_pathCoeff_eq_zero N.coeff (.inl hΓ)
  have hC : (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff N.coeff len p.2 q.2 p.1 q.1) = P.boxCoeff N := by
    ext p q
    rw [Matrix.of_apply, P.boxCoeff_eq_sum_pathCoeff N hJ]
  rw [TypeDStructure.isBounded_iff_isNilpotent, boxTypeD_coeff, ← hC]
  exact hP.isNilpotent_map_ι_sum_pathCoeff N.coeff hΓ J

/-- **`P ⊠_I N` is bounded** when `P` is left bounded and `N` is bounded. -/
theorem IsLeftBounded.isBounded_boxTensorTypeD [DecidableEq T] {idemA : Y → T}
    (hP : P.IsLeftBounded) (hN : N.IsBounded) (hPi : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB) :
    (P.boxTensorTypeD N hPi hιA hdB (Or.inl hN)).IsBounded := by
  rw [boxTensorTypeD_eq_restrict]
  exact (hP.isBounded_boxTypeD hN hdB).restrict _

/-- **One-sided boundedness passes to `P ⊠ N`.** If `P` is left bounded unless a condition `p`
holds, and `N` is bounded unless `p` holds, then `P ⊠ N` is bounded unless `p` holds. When `P ⊠ N`
is the second factor of a box tensor product, `p` says that the operations of the first factor
vanish from some arity on. -/
theorem isBounded_boxTypeD_or {p : Prop} (hP : P.IsLeftBounded ∨ p) (hN : N.IsBounded ∨ p)
    (hdB : IsUngradedDGAlgebra dB) (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeD N hdB h).IsBounded ∨ p :=
  (and_or_right.mpr ⟨hP, hN⟩).imp_left fun hb => hb.1.isBounded_boxTypeD hb.2 hdB

/-- **One-sided boundedness passes to `P ⊠_I N`**: if `P` is left bounded unless a condition `p`
holds, and `N` is bounded unless `p` holds, then `P ⊠_I N` is bounded unless `p` holds. -/
theorem isBounded_boxTensorTypeD_or [DecidableEq T] {idemA : Y → T} {p : Prop}
    (hP : P.IsLeftBounded ∨ p) (hN : N.IsBounded ∨ p) (hPi : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (h : N.IsBounded ∨ ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTensorTypeD N hPi hιA hdB h).IsBounded ∨ p :=
  (and_or_right.mpr ⟨hP, hN⟩).imp_left fun hb => hb.1.isBounded_boxTensorTypeD hb.2 hPi hιA hdB

end TypeDAStructure

end TauCeti
