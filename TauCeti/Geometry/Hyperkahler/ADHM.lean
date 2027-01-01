/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.Matrix.UnitaryGroup.Trace

/-!
# Freeness on real ADHM levels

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
@[expose] def unitaryAction {n r : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.unitaryGroup n ℂ) (x : ADHMData n r) : ADHMData n r where
  B₁ := (g : Matrix n n ℂ) * x.B₁ * star (g : Matrix n n ℂ)
  B₂ := (g : Matrix n n ℂ) * x.B₂ * star (g : Matrix n n ℂ)
  i := (g : Matrix n n ℂ) * x.i
  j := x.j * star (g : Matrix n n ℂ)

/-- The real moment map of the `U(n)` action,
`μ_ℝ = (1/2i)([B₁, B₁*] + [B₂, B₂*] + ii* − j*j)`, a skew-Hermitian matrix, that is an element
of `𝔲(n)`. -/
@[expose] noncomputable def realMoment {n r : Type*} [Fintype n] [Fintype r]
    (x : ADHMData n r) : Matrix n n ℂ :=
  (2 * Complex.I)⁻¹ • (x.B₁ * x.B₁ᴴ - x.B₁ᴴ * x.B₁ + (x.B₂ * x.B₂ᴴ - x.B₂ᴴ * x.B₂) +
    x.i * x.iᴴ - x.jᴴ * x.j)

variable {n r : Type*} [Fintype n] [DecidableEq n]

instance : MulAction (unitaryGroup n ℂ) (ADHMData n r) where
  smul := unitaryAction
  one_smul x := by
    change unitaryAction 1 x = x
    apply ADHMData.ext <;> simp [unitaryAction]
  mul_smul g h x := by
    change unitaryAction (g * h) x = unitaryAction g (unitaryAction h x)
    apply ADHMData.ext <;>
      simp only [unitaryAction, UnitaryGroup.mul_val, star_mul, Matrix.mul_assoc]

private theorem weight_commutes {g : unitaryGroup n ℂ} {B : Matrix n n ℂ}
    (h : g.val * B * g.valᴴ = B) :
    Commute (g.val - 1) B := by
  have hu : g.valᴴ * g.val = 1 := g.property.1
  have hc : g.val * B = B * g.val := by
    simpa only [Matrix.mul_assoc, hu, Matrix.mul_one] using congrArg (· * g.val) h
  exact (show Commute g.val B from hc).sub_left (Commute.one_left B)

omit [DecidableEq n] in
private theorem trace_weight_commutator {W B : Matrix n n ℂ} (h : Commute W B) :
    trace (W * (B * Bᴴ - Bᴴ * B)) = 0 := by
  rw [Matrix.mul_sub, trace_sub, ← Matrix.mul_assoc, h.eq, Matrix.mul_assoc,
    trace_mul_comm B, Matrix.mul_assoc, sub_self]

/-- A nonzero real level has trivial stabilizers, even without imposing the complex
moment equation or trace conditions on the endomorphisms. -/
theorem eq_one_of_unitaryAction_eq [Fintype r] {t : ℝ} (ht : t ≠ 0) {x : ADHMData n r}
    (hx : x.realMoment = ((t : ℂ) / (2 * Complex.I)) • (1 : Matrix n n ℂ))
    {g : unitaryGroup n ℂ} (hg : unitaryAction g x = x) : g = 1 := by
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
  have h₁ : Commute W x.B₁ := weight_commutes (g := g) (congrArg ADHMData.B₁ hg)
  have h₂ : Commute W x.B₂ := weight_commutes (g := g) (congrArg ADHMData.B₂ hg)
  have hz : trace (W * x.realMoment) = 0 := by
    unfold realMoment
    rw [Matrix.mul_smul, trace_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_add,
      trace_sub, trace_add, trace_add, trace_weight_commutator h₁, trace_weight_commutator h₂,
      ← Matrix.mul_assoc W x.i, hi, Matrix.zero_mul, trace_mul_comm W,
      Matrix.mul_assoc, hj, Matrix.mul_zero, trace_zero, add_zero, add_zero, sub_zero, smul_zero]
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
