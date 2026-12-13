/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Trace
public import TauCeti.Examples.LinearAlgebra.Trace.Projective

/-!
# Categorical traces of finite projective modules: examples

These examples evaluate the categorical trace and quantum dimension of the rigid symmetric
category of finite projective modules, at `1` in the unit, through
`TauCeti.FiniteProjectiveModules.trace_hom_hom_one`.

* On the ideal `ℚ × 0` of `ℚ × ℚ`, which is projective but not free, the quantum dimension is
  `(1, 0)`: the rank of the module at the two points of `Spec (ℚ × ℚ)`. Mathlib's
  `LinearMap.trace` of the identity is `0` there (`LinearMap.projectiveTrace_nonfree`), so the
  comparison could not be stated with it.
* On `R²`, the endomorphism with matrix `!![a, b; c, d]` has trace `a + d`.
* On `R` itself the trace of `f` is `f 1`, and the zero module has quantum dimension `0`.
-/

open CategoryTheory TauCeti TauCeti.FiniteProjectiveModules

/-- The quantum dimension of the projective, nonfree ideal `ℚ × 0` of `ℚ × ℚ` is `(1, 0)`. -/
example : (quantumDim (of (ℚ × ℚ) ProjectiveIdealCheck.M)).hom.hom (1 : ℚ × ℚ) = (1, 0) := by
  rw [← trace_id, trace_hom_hom_one]
  exact LinearMap.projectiveTrace_nonfree.1

/-- On `R²`, the categorical trace of the endomorphism with matrix `!![a, b; c, d]` is `a + d`. -/
example {R : Type} [CommRing R] (a b c d : R) :
    (trace (ObjectProperty.homMk (ModuleCat.ofHom (Matrix.toLin' !![a, b; c, d])) :
      of R (Fin 2 → R) ⟶ of R (Fin 2 → R))).hom.hom 1 = a + d := by
  rw [trace_hom_hom_one, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom,
    LinearMap.projectiveTrace_eq_trace, Matrix.toLin'_apply', Matrix.trace_mulVecLin_eq,
    Matrix.trace_fin_two_of]

/-- On the regular module `R`, the categorical trace of `f` is `f 1`. -/
example {R : Type} [CommRing R]
    (f : finiteProjectiveModulesRegular R ⟶ finiteProjectiveModulesRegular R) :
    (trace f).hom.hom 1 = f.hom.hom (1 : R) := by
  rw [trace_hom_hom_one]
  exact LinearMap.projectiveTrace_self_apply _

/-- The zero module has quantum dimension `0`. -/
example {R : Type} [CommRing R] : (quantumDim (of R PUnit)).hom.hom 1 = 0 := by
  rw [← trace_id, trace_hom_hom_one]
  exact LinearMap.projectiveTrace_eq_zero_of_subsingleton _
