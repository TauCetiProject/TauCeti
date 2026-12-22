/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Dual.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.JetInverse
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator

/-!
# The hook number of the dual weight and the invariant pairing of dual weights

Let `μ` and `μ'` be Young diagrams with the same number `D` of columns, whose column heights are
complementary in `N`. Up to a twist by a power of the determinant, the Weyl modules of `GL_N` of
highest weights `μ` and `μ'` are dual to each other, and `Dual/Basic.lean` realises this duality by
a unimodular integer matrix `J` that is an isometry for the Gram matrices. This file draws two
consequences.

First, the hook number of `μ'` can be used in place of that of `μ` as a denominator between the Weyl
lattice and the dual Weyl lattice of `μ`: the jet-pairing matrix of `μ'`, which inverts the Gram
matrix of `μ'` up to this number, is carried by `J` to a matrix that does the same for `μ`.

Second, for a finite family of places, the integer matrix `A = prodGramMatrix ℤ N μ' * J` pairs the
representations attached to `(μ, e)` and to `(μ', e')` invariantly when `e τ + e' τ = -D τ` at every
place `τ`. It has a left inverse up to the product of the hook numbers of the `μ' τ`, and over `ℂ`
the pairing with a vector is the Hermitian product with a vector of the same norm.

## Main results

* `TauCeti.DualWeylModule.exists_gramMatrix_mul_eq_hookNumber_compl_smul_one` and
  `TauCeti.DualWeylModule.exists_prodGramMatrix_mul_eq_prod_hookNumber_compl_smul_one`: integer
  inverses of the Gram matrices up to the hook numbers of the dual diagrams, at one place and at
  finitely many places.
* `TauCeti.DualWeylModule.exists_gramPoly_eq_hookNumber_compl_smul`: over every commutative ring the
  hook number of `μ'` times any element of the dual Weyl module of `μ` is a Gram polynomial.
* `TauCeti.DualWeylModule.exists_int_dualPairing`: the invariant integer pairing of dual weights.

## Provenance

Adapted from `New.GL.exists_weylGram_mul_eq_hookNumber_dual_smul`,
`New.GL.exists_toPoly_eq_hookNumber_dual_smul`, `New.IsDualPairing` and
`New.exists_isDualPairing_of_isHCParam` in `src/Lib/GLn/Dual.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0).
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section SinglePlace

variable {N n : ℕ} {μ μ' : YoungDiagram}

/-- **The hook number of the dual diagram inverts the Gram matrix.** If the column heights of `μ`
and `μ'` are complementary in `N`, there is an integer matrix `C` such that `gramMatrix ℤ N μ * C`
is the hook number of `μ'` times the identity. -/
theorem exists_gramMatrix_mul_eq_hookNumber_compl_smul_one [DecidableEq (BoundedSSYT N μ)]
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (hN : μ'.colLen 0 ≤ N) (hn : μ'.colLen 0 ≤ n) :
    ∃ C : Matrix (BoundedSSYT N μ) (BoundedSSYT N μ) ℤ,
      gramMatrix ℤ N μ * C = hookNumber ℤ μ' hN hn • 1 := by
  classical
  -- The duality `J` is unimodular and carries the Gram matrix of `μ` to that of `μ'`, which the
  -- matrix `F` of jet pairings inverts up to the hook number of `μ'`.
  obtain ⟨K, hJK, -⟩ := exists_dualIsometryMatrix_mul_eq_one hrow hcol
  set J := dualIsometryMatrix hrow hcol
  set F := jetPairingMatrix ℤ N μ' hn
  have hG : Jᵀ * gramMatrix ℤ N μ * J = gramMatrix ℤ N μ' :=
    dualIsometryMatrix_transpose_mul_gramMatrix_mul hrow hcol
  have hF : gramMatrix ℤ N μ' * F = hookNumber ℤ μ' hN hn • 1 :=
    gramMatrix_mul_jetPairingMatrix hN hn
  have hK : Kᵀ * Jᵀ = 1 := by rw [← transpose_mul, hJK, transpose_one]
  refine ⟨J * F * Jᵀ, ?_⟩
  calc gramMatrix ℤ N μ * (J * F * Jᵀ)
      = Kᵀ * Jᵀ * gramMatrix ℤ N μ * (J * F * Jᵀ) := by rw [hK, Matrix.one_mul]
    _ = Kᵀ * (Jᵀ * gramMatrix ℤ N μ * J * F) * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = hookNumber ℤ μ' hN hn • 1 := by
      rw [hG, hF, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hK]

/-- **The hook number of the dual diagram clears the denominators of the dual Weyl module.** If the
column heights of `μ` and `μ'` are complementary in `N`, then over every commutative ring `R` the
hook number of `μ'` times any element of `dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)` is the
Gram polynomial of some vector. -/
theorem exists_gramPoly_eq_hookNumber_compl_smul {R : Type*} [CommRing R] {m : ℕ}
    (hrow : μ'.rowLen 0 = μ.rowLen 0)
    (hcol : ∀ j : Fin (μ.rowLen 0), μ'.colLen (j.rev.cast hrow.symm) + μ.colLen j = N)
    (hN : μ'.colLen 0 ≤ N) (hm : μ'.colLen 0 ≤ m) (hn : μ.colLen 0 ≤ n)
    {f : MvPolynomial (Fin N × Fin n) R}
    (hf : f ∈ dualWeylModule R N (fun s : Fin n ↦ μ.rowLen s)) :
    ∃ ζ : BoundedSSYT N μ → R, gramPoly R N μ hn ζ = hookNumber R μ' hN hm • f := by
  classical
  obtain ⟨C, hC⟩ := exists_gramMatrix_mul_eq_hookNumber_compl_smul_one hrow hcol hN hm
  have hCR := gramMatrix_mul_map_eq_smul (Int.castRingHom R) hC
  rw [hookNumber_map] at hCR
  simpa only [gramPoly_apply] using
    exists_sum_gramMatrix_mulVec_smul_bideterminant_eq_smul hCR hn hf

end SinglePlace

section MultiPlace

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ μ' : Φ → YoungDiagram}
  [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]

/-- **The hook numbers of the dual diagrams invert the multi-place Gram matrix.** If at every place
the column heights of `μ τ` and `μ' τ` are complementary in `N τ`, there is an integer matrix `C`
such that `prodGramMatrix ℤ N μ * C` is the product of the hook numbers of the `μ' τ` times the
identity. -/
theorem exists_prodGramMatrix_mul_eq_prod_hookNumber_compl_smul_one
    (hrow : ∀ τ, (μ' τ).rowLen 0 = (μ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((μ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (μ τ).colLen j = N τ)
    (hN : ∀ τ, (μ' τ).colLen 0 ≤ N τ) (hn : ∀ τ, (μ' τ).colLen 0 ≤ n τ) :
    ∃ C : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℤ,
      prodGramMatrix ℤ N μ * C = (∏ τ, hookNumber ℤ (μ' τ) (hN τ) (hn τ)) • 1 := by
  choose C hC using fun τ ↦
    exists_gramMatrix_mul_eq_hookNumber_compl_smul_one (hrow τ) (hcol τ) (hN τ) (hn τ)
  refine ⟨kroneckerPi C, ?_⟩
  rw [prodGramMatrix_def, ← kroneckerPi_mul]
  simp only [hC, kroneckerPi_smul, kroneckerPi_one]

variable [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ' τ))]

/-- A matrix `J` that intertwines `g ↦ S_{μ'}(g⁻¹ᵀ)` with the representation of highest weights `μ`
twisted by `det ^ (-D)` gives a pairing `prodGramMatrix R N μ' * J` that is invariant under the
representations twisted by `det ^ e'` and `det ^ e`, if `e + e' = -D`. -/
private theorem transpose_prodSchurRep_mul_prodGramMatrix_mul_mul_prodSchurRep
    {R : Type*} [CommRing R] {D e e' : Φ → ℤ} (he : ∀ τ, e τ + e' τ = -D τ)
    {J : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) R}
    (hJ : ∀ g : ∀ τ, GL (Fin (N τ)) R,
      kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ)⁻¹.valᵀ) * J =
        J * (prodSchurRep μ (fun τ ↦ -D τ) g).val)
    (g : ∀ τ, GL (Fin (N τ)) R) :
    (prodSchurRep μ' e' g).valᵀ * (prodGramMatrix R N μ' * J) * (prodSchurRep μ e g).val =
      prodGramMatrix R N μ' * J := by
  let d (k : Φ → ℤ) : R := ∏ τ, ((GeneralLinearGroup.det (g τ) ^ k τ : Rˣ) : R)
  have hd (k l : Φ → ℤ) : d k * d l = d (k + l) := by
    simp only [d, ← Finset.prod_mul_distrib, ← Units.val_mul, ← _root_.zpow_add, Pi.add_apply]
  have hG : (kroneckerPi fun τ ↦ schurMatrix (μ' τ) (g τ).val)ᵀ * prodGramMatrix R N μ' =
      prodGramMatrix R N μ' * kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ).valᵀ) := by
    simpa only [transpose_transpose] using
      (prodGramMatrix_mul_kroneckerPi_schurMatrix μ' fun τ ↦ (g τ).valᵀ).symm
  have hJg : kroneckerPi (fun τ ↦ schurMatrix (μ' τ) (g τ).valᵀ) * J =
      J * (prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val := by
    simpa only [Pi.inv_apply, inv_inv] using hJ g⁻¹
  have he' : (prodSchurRep μ e g).val =
      d (e + D) • (prodSchurRep μ (fun τ ↦ -D τ) g).val := by
    rw [coe_prodSchurRep_apply, coe_prodSchurRep_apply, smul_smul]
    congr 1
    exact (congrArg d (funext fun τ ↦ by simp)).trans (hd (e + D) fun τ ↦ -D τ).symm
  have h1 : d e' * d (e + D) = 1 := by
    rw [hd]
    have : e' + (e + D) = 0 := funext fun τ ↦ by simp only [Pi.add_apply, Pi.zero_apply]; grind
    simp [this, d]
  calc (prodSchurRep μ' e' g).valᵀ * (prodGramMatrix R N μ' * J) * (prodSchurRep μ e g).val
      = d e' • (prodGramMatrix R N μ' * (J * (prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val) *
          (prodSchurRep μ e g).val) := by
        rw [coe_prodSchurRep_apply μ', prodSchurMatrix_def, transpose_smul, Matrix.smul_mul,
          Matrix.smul_mul, ← Matrix.mul_assoc _ _ J, hG, Matrix.mul_assoc _ _ J, hJg]
    _ = (d e' * d (e + D)) • (prodGramMatrix R N μ' * J *
          ((prodSchurRep μ (fun τ ↦ -D τ) g⁻¹).val * (prodSchurRep μ (fun τ ↦ -D τ) g).val)) := by
        rw [he', Matrix.mul_smul, smul_smul]; simp only [Matrix.mul_assoc]
    _ = prodGramMatrix R N μ' * J := by
        rw [h1, one_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
          Matrix.mul_one]

/-- **The invariant pairing of dual weights.** Suppose that at every place `τ` the column heights of
`μ τ` and `μ' τ` are complementary in `N τ`, and that `e τ + e' τ = -(μ τ).rowLen 0`, so that the
representations of `∏ τ, GL (Fin (N τ))` attached to `(μ, e)` and `(μ', e')` are dual to each other.
There is an integer matrix `A` such that

* the pairing `v' ⬝ᵥ A *ᵥ v` is invariant under these representations over every commutative ring;
* `A` has an integral left inverse up to the product of the hook numbers of the `μ' τ`;
* over `ℂ`, pairing with `v` is the Hermitian product, for the Gram matrix of `μ'`, with a vector of
  the same norm as `v`. -/
theorem exists_int_dualPairing (hrow : ∀ τ, (μ' τ).rowLen 0 = (μ τ).rowLen 0)
    (hcol : ∀ τ (j : Fin ((μ τ).rowLen 0)),
      (μ' τ).colLen (j.rev.cast (hrow τ).symm) + (μ τ).colLen j = N τ)
    (hN : ∀ τ, (μ' τ).colLen 0 ≤ N τ) (hn : ∀ τ, (μ' τ).colLen 0 ≤ n τ)
    {e e' : Φ → ℤ} (he : ∀ τ, e τ + e' τ = -((μ τ).rowLen 0 : ℤ)) :
    ∃ A : Matrix (∀ τ, BoundedSSYT (N τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℤ,
      (∀ (R : Type*) [CommRing R] (g : ∀ τ, GL (Fin (N τ)) R)
        (v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → R) (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → R),
        ((prodSchurRep μ' e' g).val *ᵥ v') ⬝ᵥ
            A.map (Int.castRingHom R) *ᵥ (prodSchurRep μ e g).val *ᵥ v =
          v' ⬝ᵥ A.map (Int.castRingHom R) *ᵥ v) ∧
      (∃ C : Matrix (∀ τ, BoundedSSYT (N τ) (μ τ)) (∀ τ, BoundedSSYT (N τ) (μ' τ)) ℤ,
        C * A = (∏ τ, hookNumber ℤ (μ' τ) (hN τ) (hn τ)) • 1) ∧
      ∀ v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ, ∃ v' : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ,
        star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ v' = star v ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ v ∧
        ∀ u, u ⬝ᵥ A.map (Int.castRingHom ℂ) *ᵥ v = star v' ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ u := by
  obtain ⟨J, ⟨K, -, hKJ⟩, hG, -, hJ⟩ :=
    exists_dualIsometry_pi.{_, 0, _} (fun τ ↦ (hrow τ).symm)
      (fun τ ↦ compl_colLen_symm (hrow τ) (hcol τ)) fun _ ↦ 1
  refine ⟨prodGramMatrix ℤ N μ' * J, fun R _ g v' v ↦ ?_, ?_, fun v ↦ ?_⟩
  · have h := transpose_prodSchurRep_mul_prodGramMatrix_mul_mul_prodSchurRep
      (D := fun τ ↦ ((μ' τ).rowLen 0 : ℤ)) (fun τ ↦ by rw [he τ, hrow τ])
      (fun g ↦ by rw [coe_prodSchurRep_eq_kroneckerPi]; exact hJ R g) g
    rw [Matrix.map_mul, prodGramMatrix_map, ← vecMul_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, h]
  · have hF := congrArg transpose (prodGramMatrix_mul_kroneckerPi_jetPairingMatrix (R := ℤ) hN hn)
    rw [transpose_mul, transpose_prodGramMatrix, transpose_smul, transpose_one] at hF
    refine ⟨K * (kroneckerPi fun τ ↦ jetPairingMatrix ℤ (N τ) (μ' τ) (hn τ))ᵀ, ?_⟩
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ J, hF, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, hKJ]
  · have hJstar : (J.map (Int.castRingHom ℂ)).map star = J.map (Int.castRingHom ℂ) := by
      ext i j; simp
    have hGC : (J.map (Int.castRingHom ℂ))ᵀ * prodGramMatrix ℂ N μ' * J.map (Int.castRingHom ℂ) =
        prodGramMatrix ℂ N μ := by
      simpa only [Matrix.map_mul, ← transpose_map, prodGramMatrix_map] using
        congrArg (Matrix.map · (Int.castRingHom ℂ)) hG
    refine ⟨star (J.map (Int.castRingHom ℂ) *ᵥ v), ?_, fun u ↦ ?_⟩
    · rw [star_star]
      exact dotProduct_mulVec_star_mulVec hJstar hGC (isSymm_prodGramMatrix μ) v
    · rw [star_star, Matrix.map_mul, prodGramMatrix_map, ← mulVec_mulVec]
      exact (isSymm_prodGramMatrix (R := ℂ) (N := N) μ').dotProduct_mulVec_comm ..

end MultiPlace

end TauCeti.DualWeylModule
