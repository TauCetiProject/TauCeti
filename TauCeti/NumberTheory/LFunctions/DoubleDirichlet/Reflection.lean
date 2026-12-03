/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic reflection of double Dirichlet series variables

The variable change `quadraticReflectionVars` sends `(s, w)` to `(1 - s, s + w - 1 / 2)`.
It is a continuous involution by `continuous_quadraticReflectionVars` and
`quadraticReflectionVars_involutive`, and `quadraticReflectionVarsEquiv` packages it
as a complex affine equivalence.
The theorem `quadraticReflectionVars_eq_self_iff` identifies its fixed locus as the line
`s = 1 / 2`.

See V. Blomer, *Subconvexity for a double Dirichlet series*, Compos. Math. 147 (2011),
Lemma 2 and equations (31)–(35).
-/

public section

namespace TauCeti.LFunctions.DoubleDirichlet

/-- The change of variables `(s, w) ↦ (1 - s, s + w - 1 / 2)` in the quadratic
double Dirichlet series functional equation. -/
noncomputable def quadraticReflectionVars (z : ℂ × ℂ) : ℂ × ℂ :=
  (1 - z.1, z.1 + z.2 - 1 / 2)

/-- The first coordinate of `quadraticReflectionVars`. -/
@[simp]
theorem quadraticReflectionVars_fst (z : ℂ × ℂ) : (quadraticReflectionVars z).1 = 1 - z.1 := by
  rw [quadraticReflectionVars]

/-- The second coordinate of `quadraticReflectionVars`. -/
@[simp]
theorem quadraticReflectionVars_snd (z : ℂ × ℂ) :
    (quadraticReflectionVars z).2 = z.1 + z.2 - 1 / 2 := by
  rw [quadraticReflectionVars]

/-- The value of `quadraticReflectionVars` on a pair. -/
@[simp]
theorem quadraticReflectionVars_mk (s w : ℂ) :
    quadraticReflectionVars (s, w) = (1 - s, s + w - 1 / 2) := by
  rw [quadraticReflectionVars]

/-- The involution property of the variable reflection. -/
theorem quadraticReflectionVars_involutive : Function.Involutive quadraticReflectionVars := by
  intro z
  apply Prod.ext <;> simp only [quadraticReflectionVars_fst, quadraticReflectionVars_snd] <;> ring

/-- Two applications of the variable reflection cancel, before expanding a literal pair. -/
@[simp↓]
theorem quadraticReflectionVars_quadraticReflectionVars (z : ℂ × ℂ) :
    quadraticReflectionVars (quadraticReflectionVars z) = z := quadraticReflectionVars_involutive z

/-- The complex affine equivalence induced by the involution `quadraticReflectionVars`. -/
noncomputable def quadraticReflectionVarsEquiv : ℂ × ℂ ≃ᵃ[ℂ] ℂ × ℂ :=
  let reflection : ℂ × ℂ →ᵃ[ℂ] ℂ × ℂ :=
    { toFun := quadraticReflectionVars
      linear := (-LinearMap.fst ℂ ℂ ℂ).prod (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)
      map_vadd' := by
        intro p v
        apply Prod.ext <;>
          simp only [vadd_eq_add, quadraticReflectionVars_fst, quadraticReflectionVars_snd,
            LinearMap.prod_apply, Function.prod_apply, LinearMap.neg_apply, LinearMap.add_apply,
            LinearMap.fst_apply, LinearMap.snd_apply, Prod.fst_add, Prod.snd_add] <;> ring }
  AffineEquiv.ofBijective (φ := reflection) quadraticReflectionVars_involutive.bijective

/-- The reflection equivalence acts by the variable reflection. -/
@[simp]
theorem coe_quadraticReflectionVarsEquiv :
    ⇑quadraticReflectionVarsEquiv = quadraticReflectionVars := by
  funext z
  rw [quadraticReflectionVarsEquiv, AffineEquiv.ofBijective_apply, AffineMap.coe_mk]

/-- The reflection equivalence is its own inverse. -/
@[simp]
theorem quadraticReflectionVarsEquiv_symm :
    quadraticReflectionVarsEquiv.symm = quadraticReflectionVarsEquiv := by
  ext z : 1
  apply quadraticReflectionVarsEquiv.injective
  rw [AffineEquiv.apply_symm_apply]
  simpa only [coe_quadraticReflectionVarsEquiv] using (quadraticReflectionVars_involutive z).symm

/-- The reflection of variables is continuous. -/
@[fun_prop]
theorem continuous_quadraticReflectionVars : Continuous quadraticReflectionVars := by
  fun_prop [quadraticReflectionVars]

/-- A pair is fixed by `quadraticReflectionVars` exactly when its first coordinate is `1 / 2`;
the second coordinate is unrestricted. -/
@[simp]
theorem quadraticReflectionVars_eq_self_iff (z : ℂ × ℂ) :
    quadraticReflectionVars z = z ↔ z.1 = 1 / 2 := by
  constructor
  · intro h
    have hfst : 1 - z.1 = z.1 := by
      simpa only [quadraticReflectionVars_fst] using congrArg Prod.fst h
    linear_combination -hfst / 2
  · intro hs
    apply Prod.ext <;>
      simp only [quadraticReflectionVars_fst, quadraticReflectionVars_snd, hs] <;> ring

end TauCeti.LFunctions.DoubleDirichlet
