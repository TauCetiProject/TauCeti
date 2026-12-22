/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Staircase
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Highest.Cyclic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.CoefficientPoly

/-!
# The Schur coefficient polynomial of two highest vectors

Let `ν` be a family of Young diagrams indexed by a finite type `Φ`, with at most `N` and at most
`N'` rows, and let `X_τ` be the generic `N' × N` matrices. For keys `l' τ : Fin N' → ℤ` and
`l τ : Fin N → ℤ` with distinct entries, let `v⁺_{l'}`, `v⁺_l` be the highest vectors
(`TauCeti.DualWeylModule.highestVector`) in the ranks `N'` and `N`, and let `G` be the Gram matrix
in rank `N'`. This file computes the Schur coefficient polynomial of `v⁺_{l'} G` and `v⁺_l`: it is
the product, over the places `τ` and the columns of `ν τ`, of the staircase minors of `X_τ`
(`TauCeti.staircaseMinor`), a column of height `p` giving the minor on the first `p` rows in the
decreasing order of `l' τ` and the first `p` columns in the decreasing order of `l τ`.

The polynomial is the Weyl kernel of the highest array of `l'` and of `X` times the highest array
of `l`, and the Weyl kernel is a product of leading minors.

## Main results

* `TauCeti.DualWeylModule.aeval_staircaseMinor`: the value of a staircase minor as a leading minor.
* `TauCeti.DualWeylModule.prod_staircaseMinor_colLen_eq_staircaseProd`: a product of staircase
  minors over the columns of a diagram as a staircase product (`TauCeti.staircaseProd`).
* `TauCeti.DualWeylModule.prodSchurCoeffPoly_highestVector`: the product formula.

## Attribution

Adapted from `New.eval_detPow_mul_eval_schurCoeffPoly` in
`src/Lib/Weil/CompactLift/DefiniteThetaLift.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0), which
descends from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
PBC). There the ring is `ℂ`, the rank grows, and the full columns of the smaller rank are split off
as a power of a determinant; here the ring is arbitrary, no condition relates the two ranks, and no
factor is split off.
-/

public section

open Finset Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section Minor

variable {N N' : ℕ} {l' : Fin N' → ℤ} {l : Fin N → ℤ}

/-- For injective keys, the pairs of the staircase minor `M_p` are numbered by the common position
of the row and the column. -/
private noncomputable def finEquivStaircasePairs (hl' : l'.Injective) (hl : l.Injective) {p : ℕ}
    (hp' : p ≤ N') (hp : p ≤ N) : Fin p ≃ staircasePairs (fun _ ↦ true) l' l p where
  toFun a := ⟨((highestPerm l' hl').symm (a.castLE hp'), (highestPerm l hl).symm (a.castLE hp)), by
    simp [← coe_highestPerm_apply l hl, ← coe_highestPerm_apply l' hl']⟩
  invFun x := ⟨#{d | l x.val.2 < l d}, by simpa using ((mem_staircasePairs _ _ _).1 x.property).2.1⟩
  left_inv a := by simp [← coe_highestPerm_apply l hl]
  right_inv x := by
    have hx := ((mem_staircasePairs _ _ _).1 x.property).2.2
    simp only [true_and] at hx
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp [hx]))
    · exact (Equiv.symm_apply_eq _).2 (Fin.ext (by simp))

/-- **Staircase minors as leading minors.** Let `l'`, `l` have distinct entries, with highest
arrays `W'`, `W`, and let `p ≤ N'` and `p ≤ N`. The value at an `N' × N` matrix `z` of the staircase
minor `M_p`, for columns of one sign, is the leading `p × p` minor of `(z * W)ᵀ * W'`. -/
theorem aeval_staircaseMinor {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hl' : l'.Injective) (hl : l.Injective) {p : ℕ} (hp' : p ≤ N') (hp : p ≤ N)
    (z : Matrix (Fin N') (Fin N) S) :
    aeval (fun x : Fin N' × Fin N ↦ z x.1 x.2) (staircaseMinor (fun _ ↦ true) l' l R p) =
      (((z * highestArray S l)ᵀ * highestArray S l').submatrix (Fin.castLE hp)
        (Fin.castLE hp')).det := by
  rw [staircaseMinor_def, aeval_mvPolynomialMinor,
    ← det_submatrix_equiv_self (finEquivStaircasePairs hl' hl hp' hp), ← det_transpose]
  congr 1
  ext a b
  rw [highestArray_eq_permMatrix S hl, highestArray_eq_permMatrix S hl']
  simp [finEquivStaircasePairs, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    @eq_comm _ (Fin.castLE _ _), ← Equiv.eq_symm_apply]

/-- **Columns and exponents.** If the diagram `μ` has fewer than `N'` rows, the product of the
staircase minors `M_p` over the columns of `μ`, with `p` the height of the column, is the staircase
product for columns of one sign whose exponent at `p` is the number of columns of height `p`. -/
theorem prod_staircaseMinor_colLen_eq_staircaseProd (R : Type*) [CommRing R] (l' : Fin N' → ℤ)
    (l : Fin N → ℤ) {μ : YoungDiagram} (hμ : μ.colLen 0 < N') :
    ∏ j : Fin (μ.rowLen 0), staircaseMinor (fun _ ↦ true) l' l R (μ.colLen j) =
      staircaseProd (fun _ ↦ true) l' l R fun η p ↦
        if η then #{j : Fin (μ.rowLen 0) | μ.colLen j = p} else 0 := by
  rw [staircaseProd_def, ← prod_fiberwise_of_maps_to (t := range (Fintype.card (Fin N')))
    (g := fun j : Fin (μ.rowLen 0) ↦ μ.colLen j) fun j _ ↦ by
      simpa using (μ.colLen_anti 0 j (Nat.zero_le _)).trans_lt hμ]
  simp only [↓reduceIte, Bool.false_eq_true, pow_zero, prod_const_one, mul_one]
  refine prod_congr rfl fun p _ ↦ ?_
  rw [prod_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2], prod_const]

end Minor

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] {N N' : ℕ} {ν : Φ → YoungDiagram}

/-- A highest vector, over a larger ring, as an evaluation vector at the columns that it sees. -/
private theorem comp_highestVector_eq_prodEvalVector {S : Type*} [CommRing S] (φ : R →+* S)
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N) (l : Φ → Fin N → ℤ) :
    φ ∘ highestVector (N := fun _ ↦ N) R hν l =
      prodEvalVector ν (fun _ ↦ le_rfl) fun τ ↦
        (highestArray S (l τ)).submatrix id (Fin.castLE (hν τ)) := by
  rw [highestVector_def, ← prodEvalVector_map]
  ext T
  simp only [prodEvalVector_apply, highestArray_map]
  exact prod_congr rfl fun τ _ ↦ by
    rw [evalVector_submatrix_castLE (μ := ν τ) le_rfl (hν τ)]

variable [DecidableEq Φ]

/-- **The Schur coefficient polynomial of two highest vectors.** Let the diagrams `ν τ` have at
most `N'` and at most `N` rows, and let `l' τ`, `l τ` have distinct entries. The Schur coefficient
polynomial of the covector `v⁺_{l'} G`, with `G` the Gram matrix in rank `N'`, and of the vector
`v⁺_l` is the product over the places `τ` and the columns of `ν τ` of the staircase minors in the
variables of `τ`, a column of height `p` giving the minor `M_p`. -/
theorem prodSchurCoeffPoly_highestVector (hν' : ∀ τ, (ν τ).colLen 0 ≤ N')
    (hν : ∀ τ, (ν τ).colLen 0 ≤ N) {l' : Φ → Fin N' → ℤ} {l : Φ → Fin N → ℤ}
    (hl' : ∀ τ, (l' τ).Injective) (hl : ∀ τ, (l τ).Injective) :
    prodSchurCoeffPoly ν
        (highestVector (N := fun _ ↦ N') R hν' l' ᵥ* prodGramMatrix R (fun _ ↦ N') ν)
        (highestVector (N := fun _ ↦ N) R hν l) =
      ∏ τ, ∏ j : Fin ((ν τ).rowLen 0), rename (Prod.mk τ)
        (staircaseMinor (fun _ ↦ true) (l' τ) (l τ) R ((ν τ).colLen j)) := by
  -- Over the polynomial ring, the left side is the Weyl kernel of `W'` and `X * W`.
  have hA : C (σ := Φ × Fin N' × Fin N) ∘
      (highestVector (N := fun _ ↦ N') R hν' l' ᵥ* prodGramMatrix R (fun _ ↦ N') ν) =
        (C ∘ highestVector (N := fun _ ↦ N') R hν' l') ᵥ* prodGramMatrix _ (fun _ ↦ N') ν := by
    rw [← prodGramMatrix_map C]
    exact funext fun T ↦ RingHom.map_vecMul C _ _ T
  rw [prodSchurCoeffPoly_apply, hA, comp_highestVector_eq_prodEvalVector C hν',
    comp_highestVector_eq_prodEvalVector C hν, genericProdSchurMatrix_def,
    prodSchurMatrix_def, prodEvalVector_def ν _ (fun τ ↦ (highestArray _ (l τ)).submatrix id _),
    kroneckerPi_schurMatrix_mulVec_prod_evalVector, ← prodEvalVector_def, ← dotProduct_mulVec,
    ← prodWeylKernel_eq_dotProduct_prodGramMatrix_mulVec, prodWeylKernel_def]
  -- Compare the factors of a place and a column.
  refine prod_congr rfl fun τ _ ↦ ?_
  rw [weylKernel_def]
  refine prod_congr rfl fun j _ ↦ ?_
  have hj := (ν τ).colLen_anti 0 j (Nat.zero_le _)
  have h := aeval_staircaseMinor (R := R) (hl' τ) (hl τ) (hj.trans (hν' τ)) (hj.trans (hν τ))
    (Matrix.of fun b c ↦ (X (τ, b, c) : MvPolynomial (Φ × Fin N' × Fin N) R))
  rw [rename_eq_aeval]
  refine Eq.trans ?_ (h.symm.trans ?_)
  · -- The first columns of the highest arrays are chosen in one step or in two.
    refine congrArg det (Matrix.ext fun a b ↦ ?_)
    simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, id_eq, Fin.castLE_castLE]
  · simp only [Function.comp_def, of_apply]

end TauCeti.DualWeylModule
