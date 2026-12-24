/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.IterativeMethods.PreconditionedConjugateGradient.Convergence
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Data.Matrix.DotProduct

/-!
# Additive Schwarz preconditioners

Given maps `Iⱼ : ℝ^{mⱼ} → ℝⁿ` from finitely many auxiliary spaces and positive definite local
matrices `Bⱼ`, the additive Schwarz preconditioner is `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ`. When the ranges of the
`Iⱼ` span `ℝⁿ`, `B` is positive definite and `vᵀ B⁻¹ v` is the least energy `∑ⱼ vⱼᵀ Bⱼ vⱼ` of a
decomposition `v = ∑ⱼ Iⱼ vⱼ`, attained at `vⱼ = Bⱼ⁻¹ Iⱼᵀ B⁻¹ v`. For a positive definite `A`, the
eigenvalues of the preconditioned matrix `B A` are positive, and stable decompositions with
constants `K₀`, `K₁` give `K₀⁻¹ B⁻¹ ≤ A ≤ K₁ B⁻¹` and confine the spectrum of `B A` to
`[K₀⁻¹, K₁]`. The conjugate gradient method preconditioned by `B` therefore converges at a rate that
depends only on `K₀ K₁`.

## Main definitions

* `TauCeti.additiveSchwarz I B`: the preconditioner `∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ`.
* `TauCeti.SpansSpace I`: every vector is a sum `∑ⱼ Iⱼ vⱼ`; unfolded by `TauCeti.spansSpace_iff`.

## Main results

* `TauCeti.additiveSchwarz_posDef`: the preconditioner is positive definite.
* `TauCeti.isLeast_inv_additiveSchwarz`: the minimum-energy characterisation of `vᵀ B⁻¹ v`.
* `TauCeti.spectrum_additiveSchwarz_mul_pos`: the spectrum of `B A` is positive.
* `TauCeti.additiveSchwarz_spectral_bounds`: the spectral bounds of `B A` from stable
  decompositions.
* `Matrix.IsPCGIterate.energyNorm_sub_le_additiveSchwarz`: the convergence bound for conjugate
  gradients with the additive Schwarz preconditioner.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 7.1, (7.1.7)–(7.1.22), pp. 176–178.
* J. Xu and L. Zikatanov, *Algebraic multigrid methods*, Acta Numerica 26 (2017), 591–721,
  Theorem 4.4, p. 613.
* The minimum-energy argument follows the operator form in the project `lean-NASC`
  (https://github.com/bjbraams/lean-NASC), file `NASC/Multilevel/SchwarzAndMultigrid.lean`,
  theorems `NASC.exists_additiveInverse_isLeast_energy` and `NASC.schwarz_rayleigh_bounds`.
-/

public section

open Matrix
open scoped Matrix

namespace TauCeti

variable {n : ℕ} {κ : Type*} [Fintype κ] {m : κ → ℕ}

/-- The additive Schwarz preconditioner `B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` (Brenner–Scott (7.1.7), in matrix
form, Remark 7.1.10). -/
noncomputable def additiveSchwarz (I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ j, I j * (B j)⁻¹ * (I j)ᵀ

/-- The spaces `Iⱼ Vⱼ` span `V`: every vector is a sum `∑ⱼ Iⱼ vⱼ` (Brenner–Scott (7.1.9)). -/
def SpansSpace (I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ) : Prop :=
  ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j

/-- Unfolding `additiveSchwarz`: the preconditioner is the matrix sum `∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ`. -/
theorem additiveSchwarz_def (I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) :
    additiveSchwarz I B = ∑ j, I j * (B j)⁻¹ * (I j)ᵀ :=
  (rfl)

/-- Unfolding `SpansSpace`: the family `I` spans the space iff every vector is a sum
`∑ⱼ Iⱼ wⱼ`. -/
theorem spansSpace_iff {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} :
    SpansSpace I ↔ ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j :=
  (Iff.rfl)

/-- The additive Schwarz preconditioner applied to a vector: `B u = ∑ⱼ Iⱼ (Bⱼ⁻¹ (Iⱼᵀ u))`. -/
theorem additiveSchwarz_mulVec (I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) (u : Fin n → ℝ) :
    additiveSchwarz I B *ᵥ u = ∑ j, I j *ᵥ ((B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ u)) := by
  simp only [additiveSchwarz, sum_mulVec, mulVec_mulVec, Matrix.mul_assoc]

/-- The quadratic form of the additive Schwarz preconditioner is the sum of the local forms
`(Iⱼᵀ u) ⬝ᵥ Bⱼ⁻¹ (Iⱼᵀ u)`. -/
theorem dotProduct_additiveSchwarz_mulVec (I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ)
    (B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ) (u : Fin n → ℝ) :
    u ⬝ᵥ (additiveSchwarz I B *ᵥ u) = ∑ j, ((I j)ᵀ *ᵥ u) ⬝ᵥ ((B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ u)) := by
  rw [additiveSchwarz_mulVec, dotProduct_comm, sum_mulVec_dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ dotProduct_comm _ _

/-- If the sum of the local forms `wⱼᵀ Cⱼ wⱼ` of positive definite matrices vanishes, then every
local vector `wⱼ` vanishes. -/
private theorem eq_zero_of_sum_dotProduct_mulVec_eq_zero
    {C : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ} (hC : ∀ j, (C j).PosDef)
    {w : ∀ j, Fin (m j) → ℝ} (h : ∑ j, w j ⬝ᵥ (C j *ᵥ w j) = 0) (j : κ) : w j = 0 := by
  by_contra hj
  have hpos := (hC j).dotProduct_mulVec_pos hj
  rw [star_trivial] at hpos
  refine hpos.ne' ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ ?_).1 h j (Finset.mem_univ j))
  simpa only [star_trivial] using (hC i).posSemidef.dotProduct_mulVec_nonneg (w i)

/-- **The preconditioner is positive definite** (Brenner–Scott, Lemma 7.1.11). -/
theorem additiveSchwarz_posDef {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ} (hB : ∀ j, (B j).PosDef) (hI : SpansSpace I) :
    (additiveSchwarz I B).PosDef := by
  have hpsd : (additiveSchwarz I B).PosSemidef := posSemidef_sum _ fun j _ ↦ by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (hB j).inv.posSemidef.mul_mul_conjTranspose_same (I j)
  refine PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun x hx ↦ ?_
  rw [star_trivial]
  refine (hpsd.dotProduct_mulVec_nonneg x).lt_of_ne' fun h0 ↦ hx ?_
  rw [star_trivial, dotProduct_additiveSchwarz_mulVec] at h0
  have hloc (j : κ) : (I j)ᵀ *ᵥ x = 0 :=
    eq_zero_of_sum_dotProduct_mulVec_eq_zero (fun j ↦ (hB j).inv) h0 j
  obtain ⟨w, hw⟩ := hI x
  have hxx : x ⬝ᵥ x = 0 := by
    rw [show x ⬝ᵥ x = (∑ j, I j *ᵥ w j) ⬝ᵥ x by rw [← hw]]
    simp only [sum_mulVec_dotProduct, hloc, dotProduct_zero, Finset.sum_const_zero]
  exact dotProduct_self_eq_zero.mp hxx

/-- **The minimum-energy characterisation** (Brenner–Scott, Lemma 7.1.14 with (7.1.18)).
`vᵀ B⁻¹ v` is the least value of `∑ⱼ vⱼᵀ Bⱼ vⱼ` over decompositions `v = ∑ⱼ Iⱼ vⱼ`, attained at
`vⱼ = Bⱼ⁻¹ Iⱼᵀ B⁻¹ v`. -/
theorem isLeast_inv_additiveSchwarz {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ}
    {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ} (hB : ∀ j, (B j).PosDef) (hI : SpansSpace I)
    (v : Fin n → ℝ) :
    IsLeast {t : ℝ | ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
        t = ∑ j, w j ⬝ᵥ (B j *ᵥ w j)} (v ⬝ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ v)) ∧
      (v = ∑ j, I j *ᵥ ((B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ v))) ∧
        ∑ j, ((B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ v))) ⬝ᵥ
          (B j *ᵥ ((B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ v)))) =
          v ⬝ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ v)) := by
  set S := additiveSchwarz I B
  set u := S⁻¹ *ᵥ v
  set w' : ∀ j, Fin (m j) → ℝ := fun j ↦ (B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ u)
  have hBw (j : κ) : B j *ᵥ w' j = (I j)ᵀ *ᵥ u := by
    simp only [w', mulVec_mulVec, ← Matrix.mul_assoc,
      mul_nonsing_inv _ ((hB j).isUnit.map detMonoidHom), Matrix.one_mul]
  have hdecomp : v = ∑ j, I j *ᵥ w' j := by
    rw [← additiveSchwarz_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ ((additiveSchwarz_posDef hB hI).isUnit.map detMonoidHom), one_mulVec]
  have henergy : ∑ j, w' j ⬝ᵥ (B j *ᵥ w' j) = v ⬝ᵥ u := by
    simp only [hBw]
    rw [← sum_mulVec_dotProduct, ← hdecomp]
  refine ⟨⟨⟨w', hdecomp, henergy.symm⟩, ?_⟩, hdecomp, henergy⟩
  rintro t ⟨w, hw, rfl⟩
  have hcross : ∑ j, (w j - w' j) ⬝ᵥ (B j *ᵥ w' j) = 0 := by
    simp only [hBw, sub_dotProduct, Finset.sum_sub_distrib, ← sum_mulVec_dotProduct, ← hw,
      ← hdecomp, sub_self]
  have hterm (j : κ) : w j ⬝ᵥ (B j *ᵥ w j) = w' j ⬝ᵥ (B j *ᵥ w' j) +
      2 * ((w j - w' j) ⬝ᵥ (B j *ᵥ w' j)) + (w j - w' j) ⬝ᵥ (B j *ᵥ (w j - w' j)) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct,
      (hB j).isHermitian.isSymm.dotProduct_mulVec_comm (x := w' j)]
    ring
  have hnonneg (j : κ) : 0 ≤ (w j - w' j) ⬝ᵥ (B j *ᵥ (w j - w' j)) := by
    simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg (w j - w' j)
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hcross, henergy, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hnonneg j)

/-- An eigenvalue `μ` of the preconditioned matrix `B A` has an eigenvector `x ≠ 0` with
`A x = μ B⁻¹ x`, and `xᵀ B⁻¹ x > 0`. -/
private theorem exists_mulVec_eq_smul_inv_additiveSchwarz {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hB : ∀ j, (B j).PosDef) (hI : SpansSpace I) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (additiveSchwarz I B * A)) :
    ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = μ • ((additiveSchwarz I B)⁻¹ *ᵥ x) ∧
      0 < x ⬝ᵥ ((additiveSchwarz I B)⁻¹ *ᵥ x) := by
  have hS := additiveSchwarz_posDef hB hI
  obtain ⟨x, hx, hSAx⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  refine ⟨x, hx, ?_, by simpa only [star_trivial] using hS.inv.dotProduct_mulVec_pos hx⟩
  calc A *ᵥ x = ((additiveSchwarz I B)⁻¹ * (additiveSchwarz I B * A)) *ᵥ x := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ (hS.isUnit.map detMonoidHom), Matrix.one_mul]
    _ = _ := by rw [← mulVec_mulVec, hSAx, mulVec_smul]

/-- **The preconditioned spectrum is positive** (Brenner–Scott, Theorem 7.1.20, first
assertion). -/
theorem spectrum_additiveSchwarz_mul_pos {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.PosDef) (hB : ∀ j, (B j).PosDef) (hI : SpansSpace I) :
    ∀ μ ∈ spectrum ℝ (additiveSchwarz I B * A), 0 < μ := by
  intro μ hμ
  obtain ⟨x, hx, hAx, hq⟩ := exists_mulVec_eq_smul_inv_additiveSchwarz hB hI hμ
  have hAq := hA.dotProduct_mulVec_pos hx
  rw [star_trivial, hAx, dotProduct_smul, smul_eq_mul] at hAq
  exact (mul_pos_iff_of_pos_right hq).mp hAq

/-- **The spectral bounds** (Brenner–Scott, Theorem 7.1.20, (7.1.21)–(7.1.22)). If every
`v` has a decomposition with `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every decomposition satisfies
`vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, then `K₀⁻¹ B⁻¹ ≤ A ≤ K₁ B⁻¹` and the spectrum of `B A` lies in
`[K₀⁻¹, K₁]`. Positive semidefiniteness of `A` suffices: together with the first hypothesis it
forces `A` to be positive definite. -/
theorem additiveSchwarz_spectral_bounds {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.PosSemidef) (hB : ∀ j, (B j).PosDef) {K₀ K₁ : ℝ}
    (h₀ : ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
      ∑ j, w j ⬝ᵥ (B j *ᵥ w j) ≤ K₀ * (v ⬝ᵥ (A *ᵥ v)))
    (h₁ : ∀ w : ∀ j, Fin (m j) → ℝ, (∑ j, I j *ᵥ w j) ⬝ᵥ (A *ᵥ ∑ j, I j *ᵥ w j) ≤
      K₁ * ∑ j, w j ⬝ᵥ (B j *ᵥ w j)) :
    (A - K₀⁻¹ • (additiveSchwarz I B)⁻¹).PosSemidef ∧
      (K₁ • (additiveSchwarz I B)⁻¹ - A).PosSemidef ∧
      ∀ μ ∈ spectrum ℝ (additiveSchwarz I B * A), K₀⁻¹ ≤ μ ∧ μ ≤ K₁ := by
  have hI : SpansSpace I := fun v ↦ (h₀ v).imp fun _ h ↦ h.1
  set S := additiveSchwarz I B
  have hSinv := (additiveSchwarz_posDef hB hI).inv
  have hq (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (S⁻¹ *ᵥ x) := by
    simpa only [star_trivial] using hSinv.posSemidef.dotProduct_mulVec_nonneg x
  have hAq (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
  have hform (M N : Matrix (Fin n) (Fin n) ℝ) (c d : ℝ) (x : Fin n → ℝ) :
      x ⬝ᵥ ((c • M - d • N) *ᵥ x) = c * (x ⬝ᵥ (M *ᵥ x)) - d * (x ⬝ᵥ (N *ᵥ x)) := by
    simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hherm (c d : ℝ) : (c • A - d • S⁻¹).IsHermitian :=
    (hA.isHermitian.smul (IsSelfAdjoint.all c)).sub (hSinv.isHermitian.smul (IsSelfAdjoint.all d))
  have hlow : (A - K₀⁻¹ • S⁻¹).PosSemidef := by
    rw [← one_smul ℝ A]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hherm 1 K₀⁻¹) fun x ↦ ?_
    rw [star_trivial, hform, one_mul, sub_nonneg]
    rcases le_or_gt K₀ 0 with hK | hK
    · exact (mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hK) (hq x)).trans (hAq x)
    obtain ⟨w, hw, hE⟩ := h₀ x
    have hmin := (isLeast_inv_additiveSchwarz hB hI x).1.2 ⟨w, hw, rfl⟩
    rw [inv_mul_le_iff₀ hK]
    exact hmin.trans hE
  have hup : (K₁ • S⁻¹ - A).PosSemidef := by
    rw [← one_smul ℝ A]
    refine PosSemidef.of_dotProduct_mulVec_nonneg ((hSinv.isHermitian.smul
      (IsSelfAdjoint.all K₁)).sub (hA.isHermitian.smul (IsSelfAdjoint.all 1))) fun x ↦ ?_
    rw [star_trivial, hform, one_mul, sub_nonneg]
    obtain ⟨_, hdec, hE⟩ := isLeast_inv_additiveSchwarz hB hI x
    have := h₁ fun j ↦ (B j)⁻¹ *ᵥ ((I j)ᵀ *ᵥ (S⁻¹ *ᵥ x))
    rwa [← hdec, hE] at this
  refine ⟨hlow, hup, fun μ hμ ↦ ?_⟩
  obtain ⟨x, -, hAx, hpos⟩ := exists_mulVec_eq_smul_inv_additiveSchwarz hB hI hμ
  have h1 := hlow.dotProduct_mulVec_nonneg x
  have h2 := hup.dotProduct_mulVec_nonneg x
  rw [star_trivial, ← one_smul ℝ A, hform, hAx, dotProduct_smul, smul_eq_mul] at h1 h2
  constructor <;> nlinarith

end TauCeti

namespace Matrix

open TauCeti

variable {n : ℕ} {κ : Type*} [Fintype κ] {m : κ → ℕ}

/-- **Schwarz-preconditioned conjugate gradients** (Brenner–Scott, §7.1 with Theorem 7.1.20). Let
`B = ∑ⱼ Iⱼ Bⱼ⁻¹ Iⱼᵀ` be the additive Schwarz preconditioner of the symmetric matrix `A`. If every
`v` has a decomposition with `∑ⱼ vⱼᵀ Bⱼ vⱼ ≤ K₀ vᵀ A v` and every decomposition satisfies
`vᵀ A v ≤ K₁ ∑ⱼ vⱼᵀ Bⱼ vⱼ`, then the energy norm of the error after `k` steps of the conjugate
gradient method with preconditioner matrix `M = B⁻¹` is at most `2 ((√κ − 1)/(√κ + 1))ᵏ` times the
initial energy error, where `κ = K₀ K₁`. -/
theorem IsPCGIterate.energyNorm_sub_le_additiveSchwarz {A : Matrix (Fin n) (Fin n) ℝ}
    {I : ∀ j, Matrix (Fin n) (Fin (m j)) ℝ} {B : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℝ}
    (hA : A.IsHermitian) (hB : ∀ j, (B j).PosDef) {K₀ K₁ : ℝ}
    (h₀ : ∀ v : Fin n → ℝ, ∃ w : ∀ j, Fin (m j) → ℝ, v = ∑ j, I j *ᵥ w j ∧
      ∑ j, w j ⬝ᵥ (B j *ᵥ w j) ≤ K₀ * (v ⬝ᵥ (A *ᵥ v)))
    (h₁ : ∀ w : ∀ j, Fin (m j) → ℝ, (∑ j, I j *ᵥ w j) ⬝ᵥ (A *ᵥ ∑ j, I j *ᵥ w j) ≤
      K₁ * ∑ j, w j ⬝ᵥ (B j *ᵥ w j))
    {b x₀ x : Fin n → ℝ} {k : ℕ} (hx : IsPCGIterate A (additiveSchwarz I B)⁻¹ b x₀ k x) :
    energyNorm A (x - A⁻¹ *ᵥ b) ≤
      2 * ((√(K₀ * K₁) - 1) / (√(K₀ * K₁) + 1)) ^ k * energyNorm A (x₀ - A⁻¹ *ᵥ b) := by
  have hterm (j : κ) (w : Fin (m j) → ℝ) : 0 ≤ w ⬝ᵥ (B j *ᵥ w) := by
    simpa only [star_trivial] using (hB j).posSemidef.dotProduct_mulVec_nonneg w
  rcases lt_or_ge 0 K₀ with hK | hK
  · have hApsd : A.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hA fun v ↦ by
      obtain ⟨w, -, hw⟩ := h₀ v
      rw [star_trivial]
      exact nonneg_of_mul_nonneg_right ((Finset.sum_nonneg fun j _ ↦ hterm j (w j)).trans hw) hK
    obtain ⟨hlo, hhi, -⟩ := additiveSchwarz_spectral_bounds hApsd hB h₀ h₁
    have hS := (additiveSchwarz_posDef hB fun v ↦ (h₀ v).imp fun _ h ↦ h.1).inv
    simpa only [div_inv_eq_mul, mul_comm K₁] using
      hx.energyNorm_sub_le hS (inv_pos.2 hK) hlo hhi
  · -- if `K₀ ≤ 0`, the form of `A` is nowhere positive, and all energy norms are zero
    have hzero (v : Fin n → ℝ) : energyNorm A v = 0 := by
      rw [energyNorm_def, star_trivial]
      refine Real.sqrt_eq_zero_of_nonpos (not_lt.1 fun hv ↦ hv.ne' ?_)
      obtain ⟨w, rfl, hw⟩ := h₀ v
      have hsum := (hw.trans (mul_nonpos_of_nonpos_of_nonneg hK hv.le)).antisymm
        (Finset.sum_nonneg fun j _ ↦ hterm j (w j))
      simp [eq_zero_of_sum_dotProduct_mulVec_eq_zero hB hsum]
    rw [hzero, hzero, mul_zero]

end Matrix
