/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.Line
public import TauCeti.Geometry.Symplectic.Manifold.LiouvilleMeasure

/-!
# The Liouville measure of the area form of the complex line

The standard symplectic form `d(Re z) ∧ d(Im z)` of `ℂ` takes the value `1` on the basis `(1, i)`,
so the Liouville measure of the constant area form it defines on `ℂ` is Lebesgue measure
(`TauCeti.liouvilleMeasure_constSmooth_stdComplexSymplecticForm`).

## References

* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Chapter 1 (the symplectic volume and orientation).
-/

public section

open MeasureTheory

namespace TauCeti

/-- The complex line has real dimension `2 = 2 * 1`, in the form the Liouville measure takes.
Enable it with `attribute [local instance]` where needed. -/
theorem fact_finrank_real_complex_two_mul_one : Fact (Module.finrank ℝ ℂ = 2 * 1) :=
  ⟨Complex.finrank_real_complex⟩

attribute [local instance] fact_finrank_real_complex_two_mul_one

/-- **The Liouville measure of the area form** `d(Re z) ∧ d(Im z)` of `ℂ` is Lebesgue measure. -/
theorem liouvilleMeasure_constSmooth_stdComplexSymplecticForm :
    stdComplexSymplecticForm.constSmooth.liouvilleMeasure 1 = (volume : Measure ℂ) := by
  let e : Fin 2 ≃ Fin 1 × Fin 2 := (Equiv.uniqueProd (Fin 2) (Fin 1)).symm
  have hb : stdComplexSymplecticForm.IsDarbouxBasis (Complex.basisOneI.reindex e) :=
    ⟨fun i j ↦ by simp [e], fun i j ↦ by simp [e], fun i j ↦ by
      simp [e, Subsingleton.elim i j]⟩
  rw [SymplecticForm.liouvilleMeasure_constSmooth _ hb, Module.Basis.addHaar_reindex,
    Complex.addHaar_basisOneI]

end TauCeti
