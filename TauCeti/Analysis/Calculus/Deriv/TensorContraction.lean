/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Diagonal
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.LinearAlgebra.Matrix.Kronecker.Power

/-!
# Differentiation of finite tensor contractions

For scalar coefficient functions indexed by finitely many tensor slots, the derivative of a
quadratic contraction at an identity matrix has one term from each coefficient derivative
and one term from each slot's contraction factor.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 A : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing A] [NormedAlgebra 𝕜 A]
  {s : Set 𝕜} {t : 𝕜}

/-- Given the within-set derivatives of the coefficients `C` and contraction entries `G`,
at a time when the matrix of `G` is the identity the quadratic contraction derivative
is twice the coefficient pairing plus one contribution from each contraction slot. -/
theorem hasDerivWithinAt_sum_sum_mul_mul_prod_of_eq_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (C : 𝕜 → (κ → ι) → A) (G : 𝕜 → ι → ι → A)
    (P : (κ → ι) → A) (D : ι → ι → A)
    (hC : ∀ a, HasDerivWithinAt (fun s ↦ C s a) (P a) s t)
    (hG : ∀ i j, HasDerivWithinAt (fun s ↦ G s i j) (D i j) s t)
    (hGt : Matrix.of (G t) = 1) :
    HasDerivWithinAt (fun s ↦ ∑ a : κ → ι, ∑ b : κ → ι,
      C s a * C s b * ∏ j, G s (a j) (b j))
      (2 * (∑ a, C t a * P a) + ∑ j : κ, ∑ a : κ → ι, ∑ l : ι,
        D (a j) l * C t a * C t (Function.update a j l)) s t := by
  classical
  let M (r : 𝕜) := (Matrix.of (G r)).kroneckerPower κ
  let K (j : κ) : Matrix (κ → ι) (κ → ι) A :=
    Matrix.kroneckerPi (Function.update (fun _ ↦ 1) j (Matrix.of D))
  let M' := ∑ j, K j
  have hentry (i j : ι) : G t i j = if i = j then 1 else 0 := by
    simpa only [Matrix.of_apply, Matrix.one_apply] using congrFun (congrFun hGt i) j
  have hK (j : κ) (a b : κ → ι) : K j a b =
      (∏ k ∈ Finset.univ.erase j, if a k = b k then (1 : A) else 0) * D (a j) (b j) := by
    simp only [K, Matrix.kroneckerPi_apply,
      Function.apply_update (fun k (A : Matrix ι ι _) ↦ A (a k) (b k)),
      Finset.prod_update_of_mem (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase,
      Matrix.one_apply, Matrix.of_apply, mul_comm]
  have hM (a b : κ → ι) : HasDerivWithinAt (fun r ↦ M r a b) (M' a b) s t := by
    simpa only [M, M', Matrix.sum_apply, Matrix.kroneckerPower_apply, Matrix.of_apply,
      hK, hentry, smul_eq_mul]
      using HasDerivWithinAt.fun_finsetProd (u := Finset.univ) (fun j _ ↦ hG (a j) (b j))
  have hMt : M t = 1 := by
    simp only [M, hGt, Matrix.kroneckerPower_one]
  have hslot (j : κ) (a : κ → ι) : (K j *ᵥ C t) a =
      ∑ l : ι, D (a j) l * C t (Function.update a j l) := by
    simpa only [← Matrix.replicateCol_mulVec, Matrix.replicateCol_apply, Matrix.of_apply] using
      Matrix.kroneckerPi_update_one_mul_apply (Matrix.replicateCol (κ → Unit) (C t))
        j (Matrix.of D) a (fun _ ↦ ())
  have hmid : C t ⬝ᵥ (M' *ᵥ C t) = ∑ j : κ, ∑ a : κ → ι, ∑ l : ι,
      D (a j) l * C t a * C t (Function.update a j l) := by
    dsimp only [M']
    rw [Matrix.sum_mulVec, dotProduct_sum]
    simp only [dotProduct, hslot, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ac_rfl
  have hfun (r : 𝕜) : C r ⬝ᵥ (M r *ᵥ C r) =
      ∑ a : κ → ι, ∑ b : κ → ι, C r a * C r b * ∏ j, G r (a j) (b j) := by
    rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
    simp only [M, Matrix.kroneckerPower_apply, Matrix.of_apply, mul_right_comm]
  have hd := Matrix.hasDerivWithinAt_dotProduct_mulVec_self_of_entries hM
    (hasDerivWithinAt_pi.2 hC)
  rw [← funext hfun]
  apply hd.congr_deriv
  simp only [hMt, Matrix.one_mulVec]
  rw [dotProduct_comm P (C t), hmid, two_mul]
  simp only [dotProduct]
  ac_rfl

end TauCeti
