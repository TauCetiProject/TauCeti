/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.TypeDA.Box.Tensor

/-!
# Boundedness of box tensor products with a left bounded bimodule

Let `P = ^B P_A` be a left bounded type `DA` bimodule (`TauCeti.TypeDAStructure.IsLeftBounded`).
This file proves that the box tensor product of `P` with a bounded type `D` structure is bounded,
and that its box tensor product with a left bounded type `DA` bimodule is left bounded, both over
`R` on all the pairs of generators and over the idempotents. So these box tensor products can be
paired in turn with every type `A` module, with no bound on its operations.

The reason is a count. A term of the iterate `δᵏ` of `P ⊠ N` feeds the coefficients of `N` along a
path to `k` operations of `P` in turn. If `δᴸ` of `N` vanishes, only paths of length less than `L`
contribute, so fewer than `L` of the `k` operations have an input. If the iterate `δ^K` of the
operation `δ¹₁` of `P` with no input vanishes and `k ≥ L * K`, then some `K` consecutive operations
have none, and the term vanishes. This is
`TauCeti.TypeDAStructure.IsLeftBounded.isNilpotent_map_ι_sum_pathCoeff`, for any matrix over `A`
that is nilpotent over the tensor algebra of `A`, in
`TauCeti.LowDimTopology.Bordered.TypeA.Associativity`.

The type `D` structure underlying `P ⊠ Q`, for a type `DA` bimodule `Q = ^A Q_C`, is the box tensor
product of `P` with the one underlying `Q`
(`TauCeti.TypeDAStructure.toTypeD_boxTypeDA`), so the statement for bimodules is that for type `D`
structures.

If the operations `δ¹₁` of `P` and the coefficients of `N` strictly increase heights on the
generators, then `P` is left bounded (`TauCeti.TypeDAStructure.isLeftBounded_of_lt`) and `N` is
bounded (`TauCeti.TypeDStructure.isBounded_of_lt`), so the results of this file apply.

## Main results

* `TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTypeD` and
  `TauCeti.TypeDAStructure.IsLeftBounded.isBounded_boxTensorTypeD`: `P ⊠ N` and `P ⊠_I N` are
  bounded.
* `TauCeti.TypeDAStructure.IsLeftBounded.boxTypeDA` and
  `TauCeti.TypeDAStructure.IsLeftBounded.boxTensorTypeDA`: `P ⊠ Q` and `P ⊠_I Q` are left bounded.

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
  [DecidableEq Y] {P : TypeDAStructure dA dB ιB Y}

variable [CharP R 2]

section TypeD

variable {X : Type*} [Fintype X] [DecidableEq X] {N : TypeDStructure dA ιA X}

/-- **`P ⊠ N` is bounded** when `P` is left bounded and `N` is bounded, so that it can be paired
with every type `A` module. -/
theorem IsLeftBounded.isBounded_boxTypeD (hP : P.IsLeftBounded) (hN : N.IsBounded)
    (hdB : IsUngradedDGAlgebra dB) : (P.boxTypeD N hdB (Or.inl hN)).IsBounded := by
  obtain ⟨J, hJ⟩ := N.isBounded_iff.mp hN
  have hC : (Matrix.of fun (p q : Y × X) =>
      ∑ len ∈ range J, P.pathCoeff N.coeff len p.2 q.2 p.1 q.1) = P.boxCoeff N := by
    ext p q
    rw [Matrix.of_apply, P.boxCoeff_eq_sum_pathCoeff N fun len hlen => Matrix.ext fun x x' => by
      simp [pathCoeff_coeff_apply, hJ len hlen]]
  rw [TypeDStructure.isBounded_iff_isNilpotent, boxTypeD_coeff, ← hC]
  exact hP.isNilpotent_map_ι_sum_pathCoeff N.coeff (N.isBounded_iff_isNilpotent.mp hN) J

/-- **`P ⊠_I N` is bounded** when `P` is left bounded and `N` is bounded. -/
theorem IsLeftBounded.isBounded_boxTensorTypeD [DecidableEq T] {idemA : Y → T}
    (hP : P.IsLeftBounded) (hN : N.IsBounded) (hPi : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB) :
    (P.boxTensorTypeD N hPi hιA hdB (Or.inl hN)).IsBounded := by
  rw [boxTensorTypeD_eq_restrict]
  exact (hP.isBounded_boxTypeD hN hdB).restrict _

end TypeD

section TypeDA

variable {C : Type*} [Ring C] [Algebra R C] {dC : C →ₗ[R] C} {Z : Type*} [Fintype Z]
  [DecidableEq Z] {Q : TypeDAStructure dC dA ιA Z}

/-- **`P ⊠ Q` is left bounded** when `P` and `Q` are. -/
theorem IsLeftBounded.boxTypeDA (hP : P.IsLeftBounded) (hQ : Q.IsLeftBounded)
    (hdB : IsUngradedDGAlgebra dB) (hK : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTypeDA Q hdB hK).IsLeftBounded := by
  rw [isLeftBounded_iff, toTypeD_boxTypeDA]
  exact hP.isBounded_boxTypeD (Q.isLeftBounded_iff.mp hQ) hdB

/-- **`P ⊠_I Q` is left bounded** when `P` and `Q` are. -/
theorem IsLeftBounded.boxTensorTypeDA [DecidableEq T] {idemA : Y → T} (hP : P.IsLeftBounded)
    (hQ : Q.IsLeftBounded) (hPi : P.IsRightIdemCompatible ιA idemA)
    (hιA : ∀ s t, s ≠ t → ιA s * ιA t = 0) (hdB : IsUngradedDGAlgebra dB)
    (hK : ∃ K, ∀ k, K ≤ k → P.coeff k = 0) :
    (P.boxTensorTypeDA Q hPi hιA hdB hK).IsLeftBounded := by
  rw [boxTensorTypeDA_eq_restrict]
  exact (hP.boxTypeDA hQ hdB hK).restrict _

end TypeDA

end TypeDAStructure

end TauCeti
