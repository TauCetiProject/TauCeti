/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.Algebra.BigOperators.Finset.ProductWeight
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Order bounds for finite Kronecker products

The Kronecker product preserves positive semidefiniteness and is monotone in a family of
positive semidefinite factors. In particular, bounds for the pullbacks of Gram matrices by
individual linear maps give a bound for the pullback by their tensor product. The bound applies
to arbitrary vectors in the tensor product, not just pure tensors.

For two factors, the form of `A ⊗ₖ B` at a pure tensor `ξ ⊗ η` is the product of the forms of `A`
at `ξ` and of `B` at `η`, so projecting `ξ ⊗ η` onto the column space of a matrix gives a vector
whose form is at most that product
(`Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_conjTranspose_mul_kronecker_mul_eq`).
-/

public section

open scoped ComplexOrder Kronecker MatrixOrder

namespace Matrix

variable {𝕜 S : Type*} [RCLike 𝕜] [Fintype S] {a b : S → Type*}

/-- The Kronecker product of a finite family of positive semidefinite matrices is positive
semidefinite. -/
theorem PosSemidef.kroneckerPi {A : ∀ s, Matrix (a s) (a s) 𝕜}
    (hA : ∀ s, (A s).PosSemidef) : (kroneckerPi A).PosSemidef := by
  -- The tensor entries are the Schur product of the pullbacks along the projections.
  have heq : Matrix.kroneckerPi A = fun i j ↦ ∏ s, A s (i s) (j s) := by
    ext i j
    simp
  rw [heq]
  exact TauCeti.posSemidef_schur_finset_prod fun s _ ↦
    (hA s).submatrix fun x : ∀ s, a s ↦ x s

/-- The finite Kronecker product is monotone on positive semidefinite factors in the Löwner
order. -/
theorem kroneckerPi_le_kroneckerPi {A B : ∀ s, Matrix (a s) (a s) 𝕜}
    (hA : ∀ s, 0 ≤ A s) (hAB : ∀ s, A s ≤ B s) :
    kroneckerPi A ≤ kroneckerPi B := by
  classical
  -- Expand the product of `A s + (B s - A s)`; the term at `univ` is the lower bound.
  let C (t : Finset S) := kroneckerPi fun s ↦ if s ∈ t then A s else B s - A s
  have hC (t : Finset S) : 0 ≤ C t := (PosSemidef.kroneckerPi fun s ↦ by
    split
    · exact nonneg_iff_posSemidef.mp (hA s)
    · exact Matrix.le_iff.mp (hAB s)).nonneg
  have hsum : ∑ t : Finset S, C t = kroneckerPi B := by
    ext i j
    simp only [C, Matrix.sum_apply, kroneckerPi_apply]
    calc
      _ = ∑ t : Finset S, (∏ s ∈ t, A s (i s) (j s)) *
          ∏ s ∈ tᶜ, (B s (i s) (j s) - A s (i s) (j s)) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have heval (s : S) : (if s ∈ t then A s else B s - A s) (i s) (j s) =
            if s ∈ t then A s (i s) (j s) else B s (i s) (j s) - A s (i s) (j s) := by
          by_cases hs : s ∈ t <;> simp [hs]
        simp only [heval, Finset.prod_mul_prod_compl_eq_prod_ite]
      _ = _ := by rw [← Fintype.prod_add]; simp
  have hUniv : C Finset.univ = kroneckerPi A := by simp [C]
  rw [← hsum, ← hUniv]
  exact Finset.single_le_sum (fun t _ ↦ hC t) (Finset.mem_univ Finset.univ)

/-- Bounds for the individual pullbacks of positive semidefinite Gram matrices give a bound for
the pullback by the Kronecker product, with the product of the individual constants. -/
theorem conjTranspose_kroneckerPi_mul_mul_le [DecidableEq S] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (b s) (a s) 𝕜) (G : ∀ s, Matrix (a s) (a s) 𝕜)
    {H : ∀ s, Matrix (b s) (b s) 𝕜} (hH : ∀ s, 0 ≤ H s) (c : S → ℝ)
    (h : ∀ s, (A s)ᴴ * H s * A s ≤ c s • G s) :
    (kroneckerPi A)ᴴ * kroneckerPi H * kroneckerPi A ≤ (∏ s, c s) • kroneckerPi G := by
  rw [conjTranspose_kroneckerPi_mul_mul, ← kroneckerPi_smul]
  exact kroneckerPi_le_kroneckerPi
    (fun s ↦ ((nonneg_iff_posSemidef.mp (hH s)).conjTranspose_mul_mul_same (A s)).nonneg) h

/-- The pullback bound for a Kronecker product controls the quadratic form on every vector,
including vectors that are not pure tensors. -/
theorem star_dotProduct_kroneckerPi_mulVec_le [DecidableEq S]
    [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (b s) (a s) 𝕜) (G : ∀ s, Matrix (a s) (a s) 𝕜)
    {H : ∀ s, Matrix (b s) (b s) 𝕜} (hH : ∀ s, 0 ≤ H s) (c : S → ℝ)
    (h : ∀ s, (A s)ᴴ * H s * A s ≤ c s • G s) (x : (∀ s, a s) → 𝕜) :
    star (kroneckerPi A *ᵥ x) ⬝ᵥ (kroneckerPi H *ᵥ (kroneckerPi A *ᵥ x)) ≤
      (∏ s, c s) • (star x ⬝ᵥ (kroneckerPi G *ᵥ x)) := by
  have hp := Matrix.le_iff.mp (conjTranspose_kroneckerPi_mul_mul_le A G hH c h)
  simpa only [star_dotProduct_sub_conjTranspose_mul_mul_mulVec, smul_mulVec, dotProduct_smul,
    sub_nonneg] using hp.dotProduct_mulVec_nonneg x

/-- **The projection inequality at a pure tensor.** Let `A` and `B` be positive semidefinite over
`ℝ` or `ℂ`, and let `G = Cᴴ * (A ⊗ₖ B) * C` be the form of `A ⊗ₖ B` pulled back along `C`. If
`Cᴴ *ᵥ (A ξ ⊗ B η) = G *ᵥ ζ`, i.e. `C ζ` is an `A ⊗ₖ B`-orthogonal projection of `ξ ⊗ η` onto the
column space of `C`, then `ζ* G ζ` is at most the product of the forms `ξ* A ξ` and `η* B η`. -/
theorem PosSemidef.re_star_dotProduct_mulVec_le_mul_of_conjTranspose_mul_kronecker_mul_eq
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {A : Matrix m m 𝕜}
    {B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {C : Matrix (m × n) l 𝕜}
    {G : Matrix l l 𝕜} (hG : Cᴴ * (A ⊗ₖ B) * C = G) {ξ : m → 𝕜} {η : n → 𝕜} {ζ : l → 𝕜}
    (h : Cᴴ *ᵥ (fun p ↦ (A *ᵥ ξ) p.1 * (B *ᵥ η) p.2) = G *ᵥ ζ) :
    RCLike.re (star ζ ⬝ᵥ G *ᵥ ζ) ≤
      RCLike.re (star ξ ⬝ᵥ A *ᵥ ξ) * RCLike.re (star η ⬝ᵥ B *ᵥ η) := by
  subst hG
  have hle := (hA.kronecker hB).star_dotProduct_conjTranspose_mul_mul_mulVec_le C
    (v := fun p ↦ ξ p.1 * η p.2) (by rw [kronecker_mulVec_mul, h])
  have hstar : star (fun p : m × n ↦ ξ p.1 * η p.2) = fun p ↦ star ξ p.1 * star η p.2 :=
    funext fun _ ↦ star_mul' _ _
  rw [hstar, mul_dotProduct_kronecker_mulVec_mul] at hle
  -- The form of `ξ` is real, so the real part of the product is the product of the real parts.
  have him := (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg ξ)).2
  refine (RCLike.le_iff_re_im.mp hle).1.trans_eq ?_
  rw [RCLike.mul_re, him, zero_mul, sub_zero]

end Matrix
