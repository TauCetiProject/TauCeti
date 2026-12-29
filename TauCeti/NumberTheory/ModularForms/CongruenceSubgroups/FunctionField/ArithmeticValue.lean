/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.ArithmeticValue
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Generators
import TauCeti.NumberTheory.ModularForms.LevelOne.SingularModuli
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Algebraicity of finite modular-function values

For every subfield `k ⊆ ℂ`, a meromorphic function of level `N` with Fourier coefficients in `k`
takes algebraic values over `k` wherever it is finite and `j` takes an algebraic value over `k`.
This follows from the finiteness of the arithmetic function field over `k(j)`, by primitive
polynomial specialization, including at zeros of coefficient denominators.

In particular every finite value of a function of `F_N` is algebraic over `ℚ` at any point
where `j` is algebraic over `ℚ`. The coefficient field here is cyclotomic and hence algebraic.
This applies at every imaginary quadratic point, since its `j`-value is an algebraic integer.
The Fricke division values are algebraic as complex numbers, including at
the exceptional points where they vanish.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.1.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient OnePoint Polynomial
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped UpperHalfPlane IntermediateField Polynomial.Bivariate

namespace TauCeti

variable {N : ℕ} [NeZero N]

/-- A modular function with Fourier coefficients in `k` has algebraic finite values over `k`
at every point where `j` is algebraic over `k`. -/
theorem isAlgebraic_of_mem_coeffSubfield_of_isAlgebraic_j
    {k : Subfield ℂ} {F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (hF : F ∈ coeffSubfield (cuspDatumInftyGamma N) k) (τ : ℍ)
    (hτ : IsAlgebraic k (ModularForm.j τ))
    {z : ℂ} (hvalue : F (ofQuotient (Quotient.mk _ τ)) = z) : IsAlgebraic k z := by
  let L := coeffIntermediateField (cuspDatumInftyGamma N) k
  let f : L := ⟨F, mem_coeffIntermediateField.mpr hF⟩
  have : FiniteDimensional k⟮modularFunctionJ N k⟯ L :=
    finiteDimensional_adjoin_modularFunctionJ N k
  obtain ⟨P, hP, hrel⟩ :=
    (IsAlgebraic.of_finite k⟮modularFunctionJ N k⟯ f).exists_isPrimitive_aevalAeval_eq_zero
  have hrelM : aevalAeval (modularFunctionJ N k : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) F P = 0 := by
    exact (aevalAeval_algHom_apply L.val (modularFunctionJ N k) f P).trans
      ((congrArg L.val hrel).trans (map_zero _))
  have hj : (modularFunctionJ N k : MeromorphicFunction
      ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = (ModularForm.j τ : OnePoint ℂ) := by
    simp [coe_modularFunctionJ, Subgroup.compactifiedQuotientComap_apply,
      Subgroup.compactifiedQuotientMap_ofQuotient]
  exact isAlgebraic_of_isPrimitive_aevalAeval_eq_zero hP hrelM hvalue hj hτ

/-- Every finite value of `F ∈ F_N` is algebraic over a field `K` wherever `j` is algebraic
over `K`. -/
theorem isAlgebraic_of_mem_modularFunctionField_of_isAlgebraic_j
    {K : Type*} [Field K] [Algebra K ℂ]
    {F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (hF : F ∈ modularFunctionField N) (τ : ℍ) (hτ : IsAlgebraic K (ModularForm.j τ))
    {z : ℂ} (hvalue : F (ofQuotient (Quotient.mk _ τ)) = z) : IsAlgebraic K z := by
  let k := (algebraicClosure K ℂ).toSubfield
  -- Passing to the underlying subfield forgets the base-field algebra instances.
  let : Algebra K k := inferInstanceAs (Algebra K (algebraicClosure K ℂ))
  let : IsScalarTower K k ℂ := inferInstanceAs (IsScalarTower K (algebraicClosure K ℂ) ℂ)
  have hk : Subfield.closure {z : ℂ | z ^ N = 1} ≤ k := by
    refine Subfield.closure_le.mpr fun z hz ↦ ?_
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (NeZero.pos N)
      (hz.symm ▸ isAlgebraic_one))
  have hcoeff : F ∈ coeffSubfield (cuspDatumInftyGamma N) k :=
    coeffSubfield_mono _ hk (modularFunctionField_def (N := N) ▸ hF)
  have : Algebra.IsAlgebraic K k := algebraicClosure.isAlgebraic K ℂ
  have h := isAlgebraic_of_mem_coeffSubfield_of_isAlgebraic_j hcoeff τ
    (hτ.extendScalars (algebraMap K k).injective) hvalue
  exact h.restrictScalars K

/-- Finite values of arithmetic modular functions at imaginary quadratic points are algebraic
numbers. The quadratic equation need not be monic or define a maximal order. -/
theorem isAlgebraic_of_mem_modularFunctionField_of_quadratic
    {F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (hF : F ∈ modularFunctionField N) {τ : ℍ} {a b c : ℤ} (ha : a ≠ 0)
    (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0)
    {z : ℂ} (hvalue : F (ofQuotient (Quotient.mk _ τ)) = z) : IsAlgebraic ℚ z :=
  isAlgebraic_of_mem_modularFunctionField_of_isAlgebraic_j hF τ
    ((ModularForm.isIntegral_j_of_quadratic ha hτ).tower_top (A := ℚ)).isAlgebraic hvalue

/-- Fricke division values at every imaginary quadratic point are algebraic numbers. This also
includes the zero residue and the exceptional `j`-values `0` and `1728`. -/
theorem isAlgebraic_frickeFunction_of_quadratic (r : Fin 2 → ZMod N) {τ : ℍ}
    {a b c : ℤ} (ha : a ≠ 0) (hτ : (a : ℂ) * τ ^ 2 + b * τ + c = 0) :
    IsAlgebraic ℚ (frickeFunction r τ) :=
  isAlgebraic_of_mem_modularFunctionField_of_quadratic
    (frickeMeromorphicFunction_mem_modularFunctionField r) ha hτ
    (frickeMeromorphicFunction_ofQuotient_mk r τ)

end TauCeti
