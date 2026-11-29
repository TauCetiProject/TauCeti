/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.BruhatTits.AffineRoot

/-!
# Reflections in affine root walls

For a valued `AffineRoot`, `AffineRoot.reflection` is the apartment reflection with
linear part given by the gradient's `RootPairing.coreflection`.
`AffineRoot.reflection_apply` gives its translation formula.
`AffineRoot.eval_reflection` gives negation of the root value, and
`AffineRoot.reflection_reflection` and `AffineRoot.reflection_symm` express involutivity.
`AffineRoot.reflection_eq_self_iff` identifies the fixed wall.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  6.2.10(ii).
-/

public section

namespace TauCeti.BruhatTits.AffineRoot

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {G : Type*} [Group G] {P : RootPairing ι ℝ M N} {D : RootDatum P G} {φ : Valuation D}

/-- Reflection in the wall of a valued affine root: the affine equivalence with the
gradient's `RootPairing.coreflection` as linear part, sending `Apartment.base φ` to
its translate by `-α.constant • P.coroot α.gradient`. The inverse is the same reflection
by `reflection_reflection`. See Bruhat–Tits I, 6.2.10(ii). -/
noncomputable def reflection (α : AffineRoot φ) : Apartment φ ≃ᵃ[ℝ] Apartment φ :=
  AffineEquiv.ofLinearEquiv (P.coreflection α.gradient) (Apartment.base φ)
    ((-α.constant • P.coroot α.gradient) +ᵥ Apartment.base φ)

/-- The reflection translates `x` by the gradient coroot scaled by `-α.eval x`.
This is not a simp lemma so that simp can recognize nested reflections and evaluations
at reflected points before expanding the translation. -/
theorem reflection_apply (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection x = (-α.eval x • P.coroot α.gradient) +ᵥ x := by
  have hx : x.displacement +ᵥ Apartment.base φ = x := by
    rw [← Apartment.vsub_base, vsub_vadd]
  rw [reflection, AffineEquiv.ofLinearEquiv_apply, Apartment.vsub_base, P.coreflection_apply]
  calc
    _ = (-α.eval x • P.coroot α.gradient) +ᵥ (x.displacement +ᵥ Apartment.base φ) := by
      simp only [eval_def, vadd_vadd, neg_add, add_smul, neg_smul]
      congr 1
      abel
    _ = _ := by rw [hx]

/-- Evaluating `α` at a reflected point negates its value. -/
@[simp]
theorem eval_reflection (α : AffineRoot φ) (x : Apartment φ) :
    α.eval (α.reflection x) = -α.eval x := by
  rw [reflection_apply, eval_vadd, map_smul, P.root_coroot_two, smul_eq_mul]
  ring

/-- Reflecting twice in the same affine root wall gives back `x`. -/
@[simp]
theorem reflection_reflection (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection (α.reflection x) = x := by
  have hcancel :
      α.eval x • P.coroot α.gradient + (-α.eval x) • P.coroot α.gradient = 0 := by
    rw [← add_smul, add_neg_cancel, zero_smul]
  rw [α.reflection_apply (α.reflection x), eval_reflection, neg_neg]
  simp only [reflection_apply, vadd_vadd, hcancel, zero_vadd]

/-- The inverse of `α.reflection` is the same reflection. -/
@[simp]
theorem reflection_symm (α : AffineRoot φ) : α.reflection.symm = α.reflection := by
  apply AffineEquiv.ext
  intro x
  exact (α.reflection.symm_apply_eq).2 (α.reflection_reflection x).symm

/-- The reflection fixes `x` exactly when `x` belongs to `α.wall`. -/
@[simp]
theorem reflection_eq_self_iff (α : AffineRoot φ) (x : Apartment φ) :
    α.reflection x = x ↔ x ∈ α.wall := by
  rw [mem_wall_iff]
  constructor
  · intro h
    have hneg : -α.eval x = α.eval x := (α.eval_reflection x).symm.trans (congrArg α.eval h)
    exact CharZero.neg_eq_self_iff.mp hneg
  · intro h
    rw [reflection_apply, h, neg_zero, zero_smul, zero_vadd]

end TauCeti.BruhatTits.AffineRoot
