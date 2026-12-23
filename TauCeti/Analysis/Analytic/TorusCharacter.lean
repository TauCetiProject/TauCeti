/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic

/-!
# Analyticity of Laurent polynomials along the split torus

Let `b` be a `ℤ`-basis of a lattice `Y`, indexed by `κ`, and let `f w : κ → 𝕝ˣ` be a point of the
split torus that depends on `w`. If every coordinate of `f` is analytic at `z`, then so is the
value `w ↦ b.addMonoidAlgebraLift (f w) P` of every element `P` of the group algebra of `Y`: it is
a finite sum of constant multiples of products of integer powers of the coordinates, which do not
vanish. For `b = Pi.basisFun ℤ ι` this is the evaluation of a Laurent polynomial in the variables
indexed by `ι`.

## Main results

* `Module.Basis.analyticAt_addMonoidAlgebraLift`: the value of an element of the group algebra
  along a map to the torus with analytic coordinates is analytic.

## Provenance

The special case of the points `ε a * exp (w * t a)` is part of the proof of
`New.Orbital.eq_mul_offOrbitIntegral_of_pos` in
`src/Lib/DiscreteSeries/Character/OpenOrbitIntegral.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean).
-/

public section

namespace Module.Basis

variable {Y κ 𝕜 𝕝 E : Type*} [AddCommGroup Y] [NontriviallyNormedField 𝕜] [NormedField 𝕝]
  [NormedAlgebra 𝕜 𝕝] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The value of `b.addMonoidAlgebraLift t` at `e_y` is the product of the powers `t_j ^ y_j`,
where `y_j` are the coordinates of `y` in the basis `b`. -/
theorem addMonoidAlgebraLift_single_one_eq_prod {R : Type*} [CommSemiring R]
    (b : Module.Basis κ ℤ Y) (t : κ → Rˣ) (y : Y) :
    b.addMonoidAlgebraLift t (AddMonoidAlgebra.single y 1) =
      ∏ j ∈ (b.repr y).support, ((t j ^ b.repr y j : Rˣ) : R) := by
  rw [addMonoidAlgebraLift_single, Module.Basis.constr_apply, Finsupp.sum, toMul_sum,
    Units.coe_prod]
  simp only [toMul_zsmul, toMul_ofMul]

/-- **Laurent polynomials are analytic along analytic maps to the torus.** Let `b` be a `ℤ`-basis
of `Y`. If every coordinate of `f : E → κ → 𝕝ˣ` is analytic at `z`, then for every element `P` of
the group algebra of `Y` the value `w ↦ b.addMonoidAlgebraLift (f w) P` is analytic at `z`. -/
theorem analyticAt_addMonoidAlgebraLift (b : Module.Basis κ ℤ Y) {f : E → κ → 𝕝ˣ} {z : E}
    (hf : ∀ j, AnalyticAt 𝕜 (fun w ↦ (f w j : 𝕝)) z) (P : AddMonoidAlgebra 𝕝 Y) :
    AnalyticAt 𝕜 (fun w ↦ b.addMonoidAlgebraLift (f w) P) z := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simpa using analyticAt_const
  | add P Q hP hQ => simpa only [map_add] using hP.fun_add hQ
  | single y c =>
    have h (w : E) : b.addMonoidAlgebraLift (f w) (AddMonoidAlgebra.single y c) =
        c * ∏ j ∈ (b.repr y).support, (f w j : 𝕝) ^ b.repr y j := by
      simp only [← Units.val_zpow_eq_zpow_val]
      rw [← addMonoidAlgebraLift_single_one_eq_prod, ← smul_eq_mul, ← map_smul,
        AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    simp only [h]
    exact analyticAt_const.mul <|
      Finset.analyticAt_fun_prod _ fun j _ ↦ (hf j).fun_zpow (Units.ne_zero _)

end Module.Basis
