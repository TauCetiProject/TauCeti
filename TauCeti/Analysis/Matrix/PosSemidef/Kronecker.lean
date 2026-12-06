/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Order bounds for finite Kronecker products

The Kronecker product preserves positive semidefiniteness and is monotone in a family of
positive semidefinite factors. In particular, bounds for the pullbacks of Gram matrices by
individual linear maps give a bound for the pullback by their tensor product. The bound applies
to arbitrary vectors in the tensor product, not just pure tensors.
-/

public section

open scoped ComplexOrder MatrixOrder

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
        simp [heval, Finset.prod_ite, Finset.compl_eq_univ_sdiff, Finset.sdiff_eq_filter]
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
  rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul, ← kroneckerPi_smul]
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
  simpa only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_nonneg,
    star_mulVec, mulVec_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc] using
      hp.dotProduct_mulVec_nonneg x

end Matrix
