/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ComplexMultiplication.RingClassField.CMPoint
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.QuadraticConjugate

/-!
# Products of conjugate values at `τ_D` when the class number is one

Let `K` be an imaginary quadratic field of discriminant `D` with class number one, and let
`τ_D = TauCeti.BinaryQuadraticForm.cmPoint D` be its CM point, a root of `X² + B X + C`. Then
`j(τ_D)` is a rational integer (`exists_intCast_eq_j_cmPoint_of_classNumber_eq_one`), so the field
`K(j(τ_D))` is `K`. Hence an algebraic integer lying in every subfield of `ℂ` containing `τ_D` and
`j(τ_D)` is the image of an algebraic integer of `K`
(`TauCeti.NumberField.exists_map_eq_of_classNumber_eq_one`).

By `finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`, the product
`∏_M F^M(τ_D)` over the multiplication matrices `M ∈ periodMatrixGroup (-C) (-B)` modulo `N`, of the
values at `τ_D` of the conjugates of a function `F` of level `N` without poles on the upper
half-plane, lies in every such subfield. So, when the factors are algebraic integers, it is the
image of an algebraic integer of `K`
(`TauCeti.NumberField.exists_map_eq_finprod_of_classNumber_eq_one`).
The argument needs neither the ray class field nor the identification of the multiplication
matrices with Artin symbols.

## References

* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, Theorem 4.6.
-/

public section

open CongruenceSubgroup Module MulOpposite NumberField OnePoint QuadraticAlgebra
open Subgroup.CompactifiedQuotient TauCeti.BinaryQuadraticForm TauCeti.RiemannSurface

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] (hK : finrank ℚ K = 2)
include hK

/-- **Descent to `𝓞 K` when the class number is one.** Let `K` be an imaginary quadratic field of
class number one, with CM point `τ_D`, and let `φ` be a complex embedding of `K`. An algebraic
integer `z ∈ ℂ` lying in every subfield of `ℂ` containing `τ_D` and `j(τ_D)` is the image under `φ`
of an algebraic integer of `K`, since `j(τ_D)` is a rational integer and `τ_D ∈ φ(K)`. -/
theorem exists_map_eq_of_classNumber_eq_one (h : classNumber K = 1) (φ : K →+* ℂ) {z : ℂ}
    (hz : ∀ k : Subfield ℂ,
      (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK) : ℂ) ∈ k →
        ModularForm.j (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)) ∈ k → z ∈ k)
    (hint : IsIntegral ℤ z) : ∃ x : 𝓞 K, φ x = z := by
  obtain ⟨n, hn⟩ := exists_intCast_eq_j_cmPoint_of_classNumber_eq_one hK h
  obtain ⟨y₀, hy₀⟩ := (exists_map_ringOfIntegers_eq_iff hK (IsTotallyComplex.discr_lt_zero hK) φ
    (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK))).mpr ⟨1, 0, by simp⟩
  obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.mp
    (hz φ.fieldRange ⟨(y₀ : K), hy₀⟩ (by rw [hn]; exact intCast_mem _ n))
  exact ⟨⟨y, (isIntegral_algHom_iff φ.toIntAlgHom φ.injective).mp hint⟩, rfl⟩

/-- **Products of conjugate values at `τ_D` lie in `K` when the class number is one.** Let `K` be
an imaginary quadratic field of discriminant `D` and class number one, with CM point `τ_D`, a root
of `X² + B X + C`, and let `φ` be a complex embedding of `K`. Let `F ∈ F_N` be such that each
conjugate `F^M` by a multiplication matrix `M ∈ periodMatrixGroup (-C) (-B)` has no poles on the
upper half-plane, with algebraic integer values `v M = F^M(τ_D)`. Then `∏_M v M` is the image under
`φ` of an algebraic integer of `K`. -/
theorem exists_map_eq_finprod_of_classNumber_eq_one (h : classNumber K = 1) (φ : K →+* ℂ)
    {N : ℕ} [NeZero N] {F : modularFunctionField N}
    (hF : ∀ M ∈ periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N), ∀ τ : UpperHalfPlane,
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    {v : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N) → ℂ}
    (hv : ∀ M : periodMatrixGroup ((-cmNormCoeff (discr K) : ℤ) : ZMod N)
        ((-cmTraceCoeff (discr K) : ℤ) : ZMod N),
      (unop (modularFunctionFieldGLAction N M) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ (cmPoint (discr K) (IsTotallyComplex.discr_lt_zero hK)))) =
          v M)
    (hint : ∀ M, IsIntegral ℤ (v M)) :
    ∃ x : 𝓞 K, φ x = ∏ᶠ M, v M :=
  exists_map_eq_of_classNumber_eq_one hK h φ
    (fun _ hτk hjk ↦ finprod_mem_of_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq
      (cmPoint_quadratic _ (discr_emod_four_eq_zero_or_one K)) hτk hjk hF hv)
    (finprod_induction _ isIntegral_one (fun _ _ ↦ IsIntegral.mul) hint)

end TauCeti.NumberField
