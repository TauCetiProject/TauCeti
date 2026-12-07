/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic

/-!
# Highest-weight Gram normalization

At the identity matrix `1`, the Weyl Gram self-pairing of the evaluation vector
`v = evalVector μ hμ 1` is `⟨v, v⟩_G = 1`
(`TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_evalVector_one`), reflecting that the
highest-weight diagonal entry of `gramMatrix R N μ` is `1`
(`TauCeti.DualWeylModule.gramMatrix_highestWeight_self`). Taking products over a finite family of
places `Φ` gives the multi-place normalization via `Matrix.kroneckerPi`
(`TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one`).

## Main results

* `TauCeti.DualWeylModule.gramMatrix_highestWeight_self`: the highest-weight diagonal entry of
  `gramMatrix R N μ` is `1`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_evalVector_one` and
  `TauCeti.DualWeylModule.star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one`:
  `⟨ev₁, ev₁⟩_G = 1` in one and several places.

## References

* R. Goodman and N. R. Wallach, *Symmetry, representations, and invariants*, Grad. Texts in Math.
  **255**, Springer (2009), ch. 5.
* J. C. Jantzen, *Representations of algebraic groups*, 2nd ed., Math. Surveys Monogr. **107**,
  Amer. Math. Soc. (2003), II.8.17.
-/

public section

open Matrix Finset

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N : ℕ} {μ : YoungDiagram}

/-- The highest-weight diagonal entry of `gramMatrix R N μ` is `1`. -/
@[simp]
theorem gramMatrix_highestWeight_self (hμ : μ.colLen 0 ≤ N) :
    gramMatrix R N μ (BoundedSSYT.highestWeight μ hμ) (BoundedSSYT.highestWeight μ hμ) = 1 := by
  classical
  have hk := weylKernel_eq_dotProduct_gramMatrix_mulVec (R := R) (N := N) (μ := μ) hμ 1 1
  have h1 : weylKernel μ hμ (1 : Matrix (Fin N) (Fin N) R) 1 = 1 := by
    rw [weylKernel_def]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hsub : ((1 : Matrix (Fin N) (Fin N) R)ᵀ * 1).submatrix
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ))
        (Fin.castLE ((μ.colLen_anti 0 j (Nat.zero_le j)).trans hμ)) = 1 := by
      ext a b
      simp [Matrix.one_apply, Fin.ext_iff]
    rw [hsub, Matrix.det_one]
  rw [h1, evalVector_one hμ] at hk
  simpa [Matrix.mulVec_single, dotProduct_single] using hk.symm

/-- **Highest-weight normalization in one place:** the identity evaluation vector
`v = evalVector μ hμ 1` satisfies `⟨v, v⟩_G = 1`. -/
theorem star_dotProduct_gramMatrix_mulVec_evalVector_one [StarRing R] (hμ : μ.colLen 0 ≤ N) :
    star (evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) ⬝ᵥ
      (gramMatrix R N μ *ᵥ evalVector μ hμ (1 : Matrix (Fin N) (Fin N) R)) = 1 := by
  classical
  rw [evalVector_one hμ, ← Pi.single_star, star_one]
  simp [Matrix.mulVec_single, single_dotProduct]

/-- **Highest-weight normalization in several places:** the multi-place identity evaluation vector
`v_Φ(T) = ∏ τ, evalVector (μ τ) (hμ τ) 1 (T τ)` satisfies `⟨v_Φ, v_Φ⟩_G = 1`. -/
theorem star_dotProduct_kroneckerPi_gramMatrix_mulVec_evalVector_one [StarRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (hμ : ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    star (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
        ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) ⬝ᵥ
      (kroneckerPi (fun τ ↦ gramMatrix R (N τ) (μ τ)) *ᵥ
        fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
          ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) = 1 := by
  have hstar : star (fun T : ∀ τ, BoundedSSYT (N τ) (μ τ) ↦
      ∏ τ, evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R) (T τ)) =
      fun T ↦ ∏ τ, star (evalVector (μ τ) (hμ τ) (1 : Matrix (Fin (N τ)) (Fin (N τ)) R)) (T τ) := by
    ext T
    simp [Pi.star_apply, star_prod]
  rw [hstar, prod_dotProduct_kroneckerPi_mulVec_prod]
  exact Finset.prod_eq_one fun τ _ ↦ star_dotProduct_gramMatrix_mulVec_evalVector_one (hμ τ)

end TauCeti.DualWeylModule
