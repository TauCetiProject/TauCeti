/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.UnitaryGroup.Trace
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Freeness on nonzero scalar real ADHM levels

We define ADHM data, the unitary action and the real moment map, following Carron (2011),
§2, and Nakajima–Yoshioka, *Lectures on instanton counting*, §3.3, proof of Theorem 3.7.
Freeness at nonzero scalar real levels implies freeness on the ADHM and centred levels.

For a stabilizer element `g`, weight the moment equation by `g - 1`.
This removes the framing terms and makes each commutator traceless, without
choosing a basis for the moving subspace.
-/

public section

open Matrix

namespace TauCeti

/-- ADHM data with internal index type `n` and framing index type `r`. -/
@[ext]
structure ADHMData (n r : Type*) where
  /-- The first endomorphism of `ℂⁿ`. -/
  B₁ : Matrix n n ℂ
  /-- The second endomorphism of `ℂⁿ`. -/
  B₂ : Matrix n n ℂ
  /-- The map `ℂ^r → ℂⁿ`. -/
  i : Matrix n r ℂ
  /-- The map `ℂⁿ → ℂ^r`. -/
  j : Matrix r n ℂ

namespace ADHMData

/-- The action of the unitary group `U(n)` on the ADHM data space:
`g·(B₁, B₂, i, j) = (gB₁g⁻¹, gB₂g⁻¹, gi, jg⁻¹)`, where `g⁻¹ = g*`. -/
def unitaryAction {n r : Type*} [Fintype n] [DecidableEq n]
    (x : ADHMData n r) (g : Matrix.unitaryGroup n ℂ) : ADHMData n r where
  B₁ := (g : Matrix n n ℂ) * x.B₁ * star (g : Matrix n n ℂ)
  B₂ := (g : Matrix n n ℂ) * x.B₂ * star (g : Matrix n n ℂ)
  i := (g : Matrix n n ℂ) * x.i
  j := x.j * star (g : Matrix n n ℂ)

/-- The real moment map of the `U(n)` action,
`μ_ℝ = (1/2i)([B₁, B₁*] + [B₂, B₂*] + ii* − j*j)`, a skew-Hermitian matrix, that is an element
of `𝔲(n)`. -/
noncomputable def realMoment {n r : Type*} [Fintype n] [Fintype r]
    (x : ADHMData n r) : Matrix n n ℂ :=
  (2 * Complex.I)⁻¹ • (x.B₁ * x.B₁ᴴ - x.B₁ᴴ * x.B₁ + (x.B₂ * x.B₂ᴴ - x.B₂ᴴ * x.B₂) +
    x.i * x.iᴴ - x.jᴴ * x.j)

variable {n r : Type*} [Fintype n]

/-- The matrix formula for the real moment map. -/
theorem realMoment_def [Fintype r] (x : ADHMData n r) :
    x.realMoment = (2 * Complex.I)⁻¹ •
      (x.B₁ * x.B₁ᴴ - x.B₁ᴴ * x.B₁ + (x.B₂ * x.B₂ᴴ - x.B₂ᴴ * x.B₂) +
        x.i * x.iᴴ - x.jᴴ * x.j) := by rw [realMoment]

/-- The real moment map takes values in the skew-Hermitian matrices. -/
@[simp] theorem conjTranspose_realMoment [Fintype r] (x : ADHMData n r) :
    x.realMomentᴴ = -x.realMoment := by
  simp [realMoment_def, Matrix.conjTranspose_smul]

variable [DecidableEq n]

instance : MulAction (unitaryGroup n ℂ) (ADHMData n r) where
  smul g x := x.unitaryAction g
  one_smul x := by
    -- Unfold the action being defined to compute its four coordinates.
    change x.unitaryAction 1 = x
    apply ADHMData.ext <;> simp [unitaryAction]
  mul_smul g h x := by
    -- Expand both scalar multiplications before checking the coordinates.
    change x.unitaryAction (g * h) = (x.unitaryAction h).unitaryAction g
    apply ADHMData.ext <;>
      simp only [unitaryAction, UnitaryGroup.mul_val, star_mul, Matrix.mul_assoc]

/-- The explicit unitary action agrees with scalar multiplication. -/
theorem unitaryAction_eq_smul (x : ADHMData n r) (g : unitaryGroup n ℂ) :
    x.unitaryAction g = g • x := rfl

@[simp] theorem smul_B₁ (g : unitaryGroup n ℂ) (x : ADHMData n r) :
    (g • x).B₁ = g.val * x.B₁ * g.valᴴ := by
  simp only [← unitaryAction_eq_smul, unitaryAction, Matrix.star_eq_conjTranspose]

@[simp] theorem smul_B₂ (g : unitaryGroup n ℂ) (x : ADHMData n r) :
    (g • x).B₂ = g.val * x.B₂ * g.valᴴ := by
  simp only [← unitaryAction_eq_smul, unitaryAction, Matrix.star_eq_conjTranspose]

@[simp] theorem smul_i (g : unitaryGroup n ℂ) (x : ADHMData n r) :
    (g • x).i = g.val * x.i := by
  simp only [← unitaryAction_eq_smul, unitaryAction]

@[simp] theorem smul_j (g : unitaryGroup n ℂ) (x : ADHMData n r) :
    (g • x).j = x.j * g.valᴴ := by
  simp only [← unitaryAction_eq_smul, unitaryAction, Matrix.star_eq_conjTranspose]

/-- The scalar level `μ_ℝ = (t / (2i)) • 1` for real `t ≠ 0` has trivial stabilizers,
even without imposing the complex moment equation or trace conditions on the endomorphisms. -/
theorem eq_one_of_unitaryAction_eq [Fintype r] {t : ℝ} (ht : t ≠ 0) {x : ADHMData n r}
    (hx : x.realMoment = ((t : ℂ) / (2 * Complex.I)) • (1 : Matrix n n ℂ))
    {g : unitaryGroup n ℂ} (hg : x.unitaryAction g = x) : g = 1 := by
  let W := g.val - 1
  have hi : W * x.i = 0 := by
    have h : g.val * x.i = x.i := congrArg ADHMData.i hg
    unfold W
    rw [Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  have hj : x.j * W = 0 := by
    have h : x.j * g.valᴴ = x.j := congrArg ADHMData.j hg
    have hu : g.valᴴ * g.val = 1 := g.property.1
    have h' : x.j * g.val = x.j := by
      simpa only [Matrix.mul_assoc, hu, Matrix.mul_one] using (congrArg (· * g.val) h).symm
    unfold W
    rw [Matrix.mul_sub, Matrix.mul_one, h', sub_self]
  have hcomm (B : Matrix n n ℂ) (h : g.val * B * star g.val = B) :
      trace (W * (B * Bᴴ - Bᴴ * B)) = 0 := by
    have hc : Commute W B :=
      ((commute_unitary_iff_star_right_conjugate g.property).mpr h).sub_left (Commute.one_left B)
    rw [← Matrix.trace_commutator_mul, hc.eq, sub_self, Matrix.zero_mul, trace_zero]
  have h₁ := hcomm x.B₁ (congrArg ADHMData.B₁ hg)
  have h₂ := hcomm x.B₂ (congrArg ADHMData.B₂ hg)
  have hti : trace (W * (x.i * x.iᴴ)) = 0 := by
    rw [← Matrix.mul_assoc, hi, Matrix.zero_mul, trace_zero]
  have htj : trace (W * (x.jᴴ * x.j)) = 0 := by
    rw [trace_mul_comm, Matrix.mul_assoc, hj, Matrix.mul_zero, trace_zero]
  have hz : trace (W * x.realMoment) = 0 := by
    rw [realMoment_def, Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub]
    simp only [Matrix.mul_add, trace_add, h₁, h₂, hti, htj, add_zero, sub_zero, smul_zero]
  rw [hx, Matrix.mul_smul, Matrix.mul_one, trace_smul, smul_eq_mul] at hz
  have hW : trace W = 0 := (mul_eq_zero.mp hz).resolve_left (by simp [ht])
  have htr : trace g.val = trace (1 : Matrix n n ℂ) := by
    rw [← sub_eq_zero, ← trace_sub]
    exact hW
  apply Subtype.ext
  apply Matrix.eq_one_of_re_trace_eq_card g.property
  simp [htr]

end ADHMData

end TauCeti
