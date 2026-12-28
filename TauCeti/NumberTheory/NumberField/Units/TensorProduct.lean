/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The units of a number field after extending scalars

Let `L` be a number field and `A` a ring. This file describes `A ⊗[ℤ] (𝓞 L)ˣ` by means of a
fundamental system of units. The vectors `1 ⊗ ε` for a fundamental system `ε` are linearly
independent over every ring `A`, because the `ε` are a basis of the free abelian group of units
modulo torsion. When the number of roots of unity of `L` is a unit in `A`, for instance when `A` is
a `ℚ`-vector space, the roots of unity die after extending scalars, so these vectors also span, and
form a basis. Over a commutative ring `A` of characteristic zero without zero divisors,
`A ⊗[ℤ] (𝓞 L)ˣ` has rank the rank `r₁ + r₂ - 1` of the units.

## Main results

* `TauCeti.NumberField.Units.span_range_one_tmul_fundSystem`: a fundamental system of units spans
  `A ⊗[ℤ] (𝓞 L)ˣ` over a ring `A` in which the number of roots of unity of `L` is a unit.
* `TauCeti.NumberField.Units.linearIndependent_one_tmul_fundSystem`: a fundamental system of units
  is linearly independent in `A ⊗[ℤ] (𝓞 L)ˣ` over every ring `A`.
* `TauCeti.NumberField.Units.free_tensorProduct`: `A ⊗[ℤ] (𝓞 L)ˣ` is then free over `A`.
* `TauCeti.NumberField.Units.finrank_tensorProduct_eq_rank`: `A ⊗[ℤ] (𝓞 L)ˣ` has rank `rank L`
  over a commutative ring `A` of characteristic zero without zero divisors.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §7 (Dirichlet's unit theorem).
-/

public section

open Module NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem TensorProduct

namespace TauCeti.NumberField.Units

variable (L : Type*) [Field L] [NumberField L] (A : Type*)

/-- The vectors `1 ⊗ ε` for a fundamental system of units `ε` span `A ⊗[ℤ] (𝓞 L)ˣ` for a ring `A`
in which the number of roots of unity of `L` is a unit, for instance a `ℚ`-vector space, or `ℤ_p`
for `p` odd and `L` with a real place: the roots of unity die after extending scalars. -/
theorem span_range_one_tmul_fundSystem [Ring A] (h : IsUnit (torsionOrder L : A)) :
    Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[ℤ] Additive.ofMul (fundSystem L i)) = ⊤ := by
  set S := Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[ℤ] Additive.ofMul (fundSystem L i))
  -- the units `x` with `1 ⊗ x ∈ S` form a subgroup, which contains the fundamental system and the
  -- roots of unity, hence every unit
  let H : Subgroup (𝓞 L)ˣ := Subgroup.toAddSubgroup.symm ((S.restrictScalars ℤ).toAddSubgroup.comap
    (TensorProduct.mk ℤ A (Additive (𝓞 L)ˣ) 1).toAddMonoidHom)
  have hH : ∀ x, x ∈ H ↔ (1 : A) ⊗ₜ[ℤ] Additive.ofMul x ∈ S := fun _ ↦ Iff.rfl
  have htors : torsion L ≤ H := fun ζ hζ ↦ by
    have hζn : torsionOrder L • Additive.ofMul ζ = 0 := by
      rw [← ofMul_pow, ← ofMul_one, torsionOrder]
      exact congrArg Additive.ofMul
        (Subtype.ext_iff.1 (pow_card_eq_one' (G := torsion L) (x := ⟨ζ, hζ⟩)))
    -- `1 ⊗ ζ = n⁻¹ • (n ⊗ ζ) = n⁻¹ • (1 ⊗ n • ζ) = 0` for `n` the number of roots of unity
    have h1 : (1 : A) = (↑h.unit⁻¹ : A) • ((torsionOrder L : ℤ) • (1 : A)) := by
      rw [natCast_zsmul, nsmul_eq_mul, mul_one, smul_eq_mul, h.val_inv_mul]
    have hζ0 : (1 : A) ⊗ₜ[ℤ] Additive.ofMul ζ = 0 := by
      rw [h1, ← TensorProduct.smul_tmul', TensorProduct.smul_tmul, natCast_zsmul, hζn,
        TensorProduct.tmul_zero, smul_zero]
    exact (hH ζ).2 (hζ0 ▸ S.zero_mem)
  have hfund : Subgroup.closure (Set.range (fundSystem L)) ≤ H :=
    (Subgroup.closure_le H).2 fun _ ⟨i, hi⟩ ↦ hi ▸ (hH _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have htop : H = ⊤ := top_le_iff.1 <|
    (closure_fundSystem_sup_torsion_eq_top L).ge.trans (sup_le hfund htors)
  refine Submodule.eq_top_iff'.2 fun z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | add z z' hz hz' => exact S.add_mem hz hz'
  | tmul a x =>
    have hx : (1 : A) ⊗ₜ[ℤ] x ∈ S := (hH x.toMul).1 (htop ▸ Subgroup.mem_top _)
    simpa [TensorProduct.smul_tmul'] using S.smul_mem a hx

/-- The vectors `1 ⊗ ε` for a fundamental system of units `ε` are linearly independent over every
ring `A`: modulo torsion they are the base change to `A` of a `ℤ`-basis. -/
theorem linearIndependent_one_tmul_fundSystem [Ring A] :
    LinearIndependent A fun i ↦ (1 : A) ⊗ₜ[ℤ] Additive.ofMul (fundSystem L i) := by
  refine LinearIndependent.of_comp ((AddMonoidHom.toIntLinearMap
    (M₂ := Additive ((𝓞 L)ˣ ⧸ torsion L)) (QuotientGroup.mk' (torsion L)).toAdditive).baseChange A)
    ?_
  convert ((basisModTorsion L).baseChange A).linearIndependent
  ext i
  simp [← fundSystem_mk]

/-- **The units become free after extending scalars** to a ring `A` in which the number of roots of
unity of `L` is a unit: the vectors `1 ⊗ ε` for a fundamental system of units `ε` are a basis of
`A ⊗[ℤ] (𝓞 L)ˣ`. -/
theorem free_tensorProduct [Ring A] (h : IsUnit (torsionOrder L : A)) :
    Module.Free A (A ⊗[ℤ] Additive (𝓞 L)ˣ) :=
  .of_basis <| .mk (linearIndependent_one_tmul_fundSystem L A)
    (span_range_one_tmul_fundSystem L A h).ge

/-- **Dirichlet's unit theorem after extending scalars**: for a commutative ring `A` of
characteristic zero without zero divisors, `A ⊗[ℤ] (𝓞 L)ˣ` has rank the rank `r₁ + r₂ - 1` of the
units of `L`. -/
theorem finrank_tensorProduct_eq_rank [CommRing A] [NoZeroDivisors A] [CharZero A] :
    finrank A (A ⊗[ℤ] Additive (𝓞 L)ˣ) = rank L :=
  (isBaseChange ℤ (Additive (𝓞 L)ˣ) A).finrank_eq.trans (finrank_eq L)

end TauCeti.NumberField.Units
