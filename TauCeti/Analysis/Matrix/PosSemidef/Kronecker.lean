/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi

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
  classical
  -- Every finite support in the product is contained in the product of its projections.
  rw [posSemidef_iff_submatrix_of_forall_finset
    (fun t : ∀ s, Finset (a s) ↦ fun x : ∀ s, t s ↦ fun s ↦ (x s : a s))]
  · intro t
    let B (s : S) := (A s).submatrix ((↑) : t s → a s) ((↑) : t s → a s)
    have hB (s : S) : ∃ C : Matrix (t s) (t s) 𝕜, B s = Cᴴ * C :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ((hA s).submatrix _).nonneg
    choose C hC using hB
    have hrestrict : (Matrix.kroneckerPi A).submatrix (fun x : ∀ s, t s ↦ fun s ↦ (x s : a s))
        (fun x : ∀ s, t s ↦ fun s ↦ (x s : a s)) = Matrix.kroneckerPi B := by
      ext i j
      simp [B]
    rw [hrestrict, funext hC, kroneckerPi_mul, ← conjTranspose_kroneckerPi]
    exact posSemidef_conjTranspose_mul_self _
  · intro u
    refine ⟨fun s ↦ u.image fun x ↦ x s, fun x hx ↦ ?_⟩
    exact ⟨fun s ↦ ⟨x s, Finset.mem_image_of_mem _ hx⟩, rfl⟩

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

open scoped Classical in
/-- Bounds for the individual pullbacks of positive semidefinite Gram matrices give a bound for
the pullback by the Kronecker product, with the product of the individual constants. -/
theorem conjTranspose_kroneckerPi_mul_mul_le [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (b s) (a s) 𝕜) (G : ∀ s, Matrix (a s) (a s) 𝕜)
    {H : ∀ s, Matrix (b s) (b s) 𝕜} (hH : ∀ s, 0 ≤ H s) (c : S → ℝ)
    (h : ∀ s, (A s)ᴴ * H s * A s ≤ c s • G s) :
    (kroneckerPi A)ᴴ * kroneckerPi H * kroneckerPi A ≤ (∏ s, c s) • kroneckerPi G := by
  classical
  have hscale : kroneckerPi (fun s ↦ c s • G s) = (∏ s, c s) • kroneckerPi G := by
    ext i j
    simp [RCLike.real_smul_eq_coe_mul, Finset.prod_mul_distrib]
  rw [conjTranspose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul, ← hscale]
  exact kroneckerPi_le_kroneckerPi
    (fun s ↦ ((nonneg_iff_posSemidef.mp (hH s)).conjTranspose_mul_mul_same (A s)).nonneg) h

open scoped Classical in
/-- The pullback bound for a Kronecker product controls the quadratic form on every vector,
including vectors that are not pure tensors. -/
theorem star_dotProduct_kroneckerPi_mulVec_le [∀ s, Fintype (a s)] [∀ s, Fintype (b s)]
    (A : ∀ s, Matrix (b s) (a s) 𝕜) (G : ∀ s, Matrix (a s) (a s) 𝕜)
    {H : ∀ s, Matrix (b s) (b s) 𝕜} (hH : ∀ s, 0 ≤ H s) (c : S → ℝ)
    (h : ∀ s, (A s)ᴴ * H s * A s ≤ c s • G s) (x : (∀ s, a s) → 𝕜) :
    star (kroneckerPi A *ᵥ x) ⬝ᵥ (kroneckerPi H *ᵥ (kroneckerPi A *ᵥ x)) ≤
      (∏ s, c s) • (star x ⬝ᵥ (kroneckerPi G *ᵥ x)) := by
  have hp := Matrix.le_iff.mp (conjTranspose_kroneckerPi_mul_mul_le A G hH c h)
  have hpos := hp.dotProduct_mulVec_nonneg x
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, sub_nonneg,
    Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec] at hpos
  rwa [star_mulVec, mulVec_mulVec]

end Matrix
