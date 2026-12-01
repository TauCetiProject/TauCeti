/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Abel
import TauCeti.LinearAlgebra.Matrix.IdealEntries

/-!
# Lifting unitary frame transport across a square-zero extension

A unitary matrix carrying one split frame to another modulo a square-zero kernel can be
corrected to carry the frames exactly, provided their Gram matrices agree. First correct the
unitarity error using a scalar of trace one. Then solve the frame equation by a skew-adjoint
correction, using a left inverse of the frame. The Gram equality is the compatibility condition
for this second correction; the Gram matrix itself need not be invertible.

This is the infinitesimal lifting step for integral Witt extension: over a complete discrete
valuation ring it permits lifting transport one residue precision at a time. For context on
Witt extension over rings, see U. A. First, *Witt's extension theorem for quadratic spaces over
semiperfect rings*, J. Pure Appl. Algebra 219 (2015).
-/

public section

namespace Matrix

variable {R S n k : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]

/-- If a square-zero extension has a trace-one scalar, a matrix that is unitary after reduction
can be made unitary without changing its reduction. -/
theorem exists_mem_unitaryGroup_map_eq_of_ker_sq_eq_bot [CommRing S] [StarRing S]
    (f : R →+* S) (hf : ∀ a : R, f (star a) = star (f a)) (hker : RingHom.ker f ^ 2 = ⊥)
    (c : R) (hc : c + star c = 1) (g : Matrix n n R) (hg : g.map f ∈ unitaryGroup n S) :
    ∃ u ∈ unitaryGroup n R, u.map f = g.map f := by
  let E := gᴴ * g - 1
  let C := c • E
  have hE : E.map f = 0 := by
    simp only [E, Matrix.map_sub f (map_sub f), Matrix.map_mul,
      Matrix.map_one f (map_zero f) (map_one f), conjTranspose_map f hf]
    exact sub_eq_zero.mpr (mem_unitaryGroup_iff'.mp hg)
  have hEh : Eᴴ = E := by simp [E]
  have hC : C.map f = 0 := by
    ext i j
    have hij := congr_fun₂ hE i j
    simp only [C, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.zero_apply]
      at hij ⊢
    rw [hij, mul_zero]
  have hCh : Cᴴ.map f = 0 := by rw [conjTranspose_map f hf, hC, conjTranspose_zero]
  have hsum : C + Cᴴ = E := by
    rw [conjTranspose_smul, hEh, ← add_smul, hc, one_smul]
  have hmul {A B : Matrix n n R} (ha : A.map f = 0) (hb : B.map f = 0) : A * B = 0 :=
    mul_eq_zero_of_mul_eq_bot (by rwa [← pow_two])
      (forall_mem_ker_iff_map_eq_zero.mpr ha) (forall_mem_ker_iff_map_eq_zero.mpr hb)
  -- Every product of two error terms vanishes, so this cancels precisely the linear error.
  let u := g * (1 - C)
  have hu : uᴴ * u = 1 := calc
    _ = (1 - Cᴴ) * (1 + E) * (1 - C) := by
      simp only [u, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc gᴴ g]
      congr 2
      simp [E]
    _ = (1 + E - Cᴴ) * (1 - C) := by rw [sub_mul, one_mul, mul_add, mul_one, hmul hCh hE, add_zero]
    _ = 1 := by
      rw [mul_sub, mul_one, sub_mul, add_mul, one_mul, hmul hE hC, hmul hCh hC, add_zero, sub_zero,
        sub_sub, add_comm Cᴴ, hsum, add_sub_cancel_right]
  refine ⟨u, mem_unitaryGroup_iff'.mpr hu, ?_⟩
  simp only [u, Matrix.map_mul, Matrix.map_sub f (map_sub f),
    Matrix.map_one f (map_zero f) (map_one f), hC, sub_zero, mul_one]

variable [Finite k] [DecidableEq k]

/-- Congruent left-invertible frames with equal Gram matrices are carried to one another by a
unitary matrix reducing to the identity across a square-zero kernel. No trace-one element is
needed when the desired transport already reduces to the identity. -/
theorem exists_unitary_mul_eq_of_map_eq_of_ker_sq_eq_bot [Ring S]
    (f : R →+* S) (hstar : ∀ a : R, f a = 0 → f (star a) = 0) (hker : RingHom.ker f ^ 2 = ⊥)
    {X Y : Matrix n k R} (hXY : X.map f = Y.map f) (hGram : Xᴴ * X = Yᴴ * Y)
    {L : Matrix k n R} (hL : L * X = 1) :
    ∃ u ∈ unitaryGroup n R, u.map f = 1 ∧ u * X = Y := by
  let _ := Fintype.ofFinite k
  let D := Y - X
  have hD : D.map f = 0 := by
    simp only [D, Matrix.map_sub f (map_sub f), hXY, sub_self]
  have hDh : Dᴴ.map f = 0 := Matrix.ext fun i j ↦ hstar _ (congr_fun₂ hD j i)
  have hnil : RingHom.ker f * RingHom.ker f = ⊥ := by simpa only [pow_two] using hker
  have hDD : Dᴴ * D = 0 := mul_eq_zero_of_mul_eq_bot hnil
    (forall_mem_ker_iff_map_eq_zero.mpr hDh) (forall_mem_ker_iff_map_eq_zero.mpr hD)
  have hskew : Xᴴ * D + Dᴴ * X = 0 := by
    have heq : X + D = Y := by simp [D]
    rw [← heq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hDD, add_zero]
      at hGram
    exact add_left_cancel (a := Xᴴ * X) (by rw [← add_assoc, add_zero, ← hGram])
  have hskew' : Xᴴ * D = -(Dᴴ * X) := eq_neg_of_add_eq_zero_left hskew
  -- Start with the map `D * L` on the source frame, then add the terms that make it skew.
  let B := D * L - (D * L)ᴴ + Lᴴ * (Dᴴ * X) * L
  have hB : B.map f = 0 := by
    simp only [B, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f),
      conjTranspose_mul, Matrix.map_mul, hD, hDh, Matrix.mul_zero, Matrix.zero_mul,
      sub_zero, add_zero]
  have hBh : Bᴴ = -B := by
    simp only [B, conjTranspose_add, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose, hskew', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    abel
  have hBX : B * X = D := by
    simp only [B, Matrix.add_mul, Matrix.sub_mul, conjTranspose_mul, Matrix.mul_assoc, hL,
      Matrix.mul_one]
    abel
  have hBB : Bᴴ * B = 0 := mul_eq_zero_of_mul_eq_bot hnil
    (forall_mem_ker_iff_map_eq_zero.mpr (Matrix.ext fun i j ↦ hstar _ (congr_fun₂ hB j i)))
    (forall_mem_ker_iff_map_eq_zero.mpr hB)
  have hu : (1 + B)ᴴ * (1 + B) = 1 := by
    simp only [conjTranspose_add, conjTranspose_one, add_mul, mul_add, one_mul, mul_one, hBB,
      add_zero]
    rw [hBh]
    abel
  refine ⟨1 + B, mem_unitaryGroup_iff'.mpr hu, ?_, ?_⟩
  · rw [Matrix.map_add f (map_add f), Matrix.map_one f (map_zero f) (map_one f), hB, add_zero]
  · rw [Matrix.add_mul, Matrix.one_mul, hBX]
    simp [D]

/-- Lift a unitary transport of frames through a square-zero kernel. The input matrix `g` is
any lift of the desired transport, and need not be invertible a priori. The source frame has a
left inverse, and the two Gram matrices must agree over the original ring. -/
theorem exists_unitary_lift_mul_eq_of_square_zero [CommRing S] [StarRing S]
    (f : R →+* S) (hf : ∀ a : R, f (star a) = star (f a)) (hker : RingHom.ker f ^ 2 = ⊥)
    (g : Matrix n n R) (hg : g.map f ∈ unitaryGroup n S)
    (c : R) (hc : c + star c = 1) {X Y : Matrix n k R}
    (hXY : g.map f * X.map f = Y.map f) (hGram : Xᴴ * X = Yᴴ * Y)
    {L : Matrix k n R} (hL : L * X = 1) :
    ∃ u ∈ unitaryGroup n R, u.map f = g.map f ∧ u * X = Y := by
  obtain ⟨v, hv, hvg⟩ := exists_mem_unitaryGroup_map_eq_of_ker_sq_eq_bot f hf hker c hc g hg
  have hvX : (v * X).map f = Y.map f := by rwa [Matrix.map_mul, hvg]
  have hvv : vᴴ * v = 1 := mem_unitaryGroup_iff'.mp hv
  have hG : (v * X)ᴴ * (v * X) = Yᴴ * Y := by
    rw [conjTranspose_mul, Matrix.mul_assoc Xᴴ vᴴ, ← Matrix.mul_assoc vᴴ v, hvv,
      Matrix.one_mul, hGram]
  have hLv : (L * vᴴ) * (v * X) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc vᴴ v, hvv, Matrix.one_mul, hL]
  have hstar (a : R) (ha : f a = 0) : f (star a) = 0 := by rw [hf, ha, star_zero]
  obtain ⟨w, hw, hw₁, hwX⟩ :=
    exists_unitary_mul_eq_of_map_eq_of_ker_sq_eq_bot f hstar hker hvX hG hLv
  refine ⟨w * v, (unitaryGroup n R).mul_mem hw hv, ?_, ?_⟩
  · rw [Matrix.map_mul, hw₁, hvg, one_mul]
  · rwa [Matrix.mul_assoc]

end Matrix
