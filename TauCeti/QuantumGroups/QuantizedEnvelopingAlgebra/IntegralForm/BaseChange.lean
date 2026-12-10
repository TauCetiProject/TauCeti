/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm

/-!
# Base change of Lusztig's integral form to the field of fractions

Let `A = ℤ[v, v⁻¹]` and let `K` be a field with an `A`-algebra structure, and write
`U_v = QuantizedEnvelopingAlgebra D v` for the image `v ∈ K` of the variable. Lusztig's integral
form `U_A = integralForm D K` is an `A`-subalgebra of `U_v`. This file proves that when `K` is the
field of fractions of `A`, for instance `ℚ(v)`, multiplication `K ⊗_A U_A → U_v`, `c ⊗ x ↦ c • x`,
is an isomorphism of `K`-algebras. So `U_A` is an `A`-form of `U_v`: every element of `U_v` is a
`K`-multiple of an element of `U_A`, and an element of `K ⊗_A U_A` that vanishes in `U_v` is zero.

The spanning half holds more generally. As soon as `vᵢ ≠ vᵢ⁻¹` for every `i`, the divided powers
`Eᵢ^(1)`, `Fᵢ^(1)` are the generators `Eᵢ`, `Fᵢ`, so `U_A` contains all the generators of `U_v`
and spans it over `K`. Over the field of fractions, a spanning `A`-submodule of a `K`-vector space
is a base change (`Submodule.isBaseChange_subtype_of_span_eq_top`), which gives the isomorphism.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.adjoin_integralForm_eq_top`,
  `TauCeti.QuantizedEnvelopingAlgebra.span_integralForm_eq_top`: when `vᵢ ≠ vᵢ⁻¹` for all `i`,
  `U_A` generates `U_v` as a `K`-algebra and spans it as a `K`-vector space.
* `TauCeti.QuantizedEnvelopingAlgebra.isBaseChange_integralForm`: over the field of fractions, the
  inclusion `U_A → U_v` exhibits `U_v` as the base change of `U_A` to `K`.
* `TauCeti.QuantizedEnvelopingAlgebra.integralFormBaseChangeEquiv`: the resulting isomorphism of
  `K`-algebras `K ⊗_A U_A ≃ U_v`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial TensorProduct

open scoped nonZeroDivisors

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum ι X Y)
  (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- When `vᵢ ≠ vᵢ⁻¹` for every `i`, Lusztig's integral form `U_A` generates `U_v` as a
`K`-algebra. -/
theorem adjoin_integralForm_eq_top
    (hv : ∀ i,
      laurentParameter K ^ D.symmetrizer i - (laurentParameter K ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Algebra.adjoin K
      (integralForm D K : Set (QuantizedEnvelopingAlgebra D (laurentParameter K))) = ⊤ := by
  refine eq_top_iff.mpr ((adjoin_range_generator D _).symm.le.trans (Algebra.adjoin_mono ?_))
  rintro _ ⟨i | i | y, rfl⟩ <;> simp only [generator_e, generator_f, generator_k, SetLike.mem_coe]
  exacts [e_mem_integralForm (hv i), f_mem_integralForm (hv i), k_mem_integralForm y]

/-- When `vᵢ ≠ vᵢ⁻¹` for every `i`, Lusztig's integral form `U_A` spans `U_v` as a `K`-vector
space. -/
theorem span_integralForm_eq_top
    (hv : ∀ i,
      laurentParameter K ^ D.symmetrizer i - (laurentParameter K ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Submodule.span K
      (integralForm D K : Set (QuantizedEnvelopingAlgebra D (laurentParameter K))) = ⊤ := by
  -- `U_A` is closed under multiplication, so the subalgebra it generates is its `K`-span.
  rw [← Algebra.adjoin_eq_span_of_subset, adjoin_integralForm_eq_top D K hv,
    Algebra.top_toSubmodule]
  exact fun x hx => Submodule.subset_span
    ((Submonoid.closure_le (S := (integralForm D K).toSubmonoid)).mpr (fun _ h => h) hx)

variable [IsFractionRing ℤ[T;T⁻¹] K]

/-- Over the field of fractions `K` of `ℤ[v, v⁻¹]`, the inclusion of Lusztig's integral form
`U_A → U_v` exhibits `U_v` as the base change of `U_A` to `K`. -/
theorem isBaseChange_integralForm :
    IsBaseChange K (integralForm D K).val.toLinearMap :=
  Submodule.isBaseChange_subtype_of_span_eq_top (Subalgebra.toSubmodule (integralForm D K))
    ℤ[T;T⁻¹]⁰ <| span_integralForm_eq_top D K fun i =>
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)).sub_inv_ne_zero

/-- The isomorphism of `K`-algebras `K ⊗_A U_A ≃ U_v`, `c ⊗ x ↦ c • x`, from the base change of
Lusztig's integral form to the field of fractions `K` of `A = ℤ[v, v⁻¹]`. -/
noncomputable def integralFormBaseChangeEquiv :
    K ⊗[ℤ[T;T⁻¹]] integralForm D K ≃ₐ[K] QuantizedEnvelopingAlgebra D (laurentParameter K) :=
  AlgEquiv.ofLinearEquiv (isBaseChange_integralForm D K).equiv fun x y => by
    induction x with
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
    | tmul c u =>
      induction y with
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
      | tmul c' u' => simp [IsBaseChange.equiv_tmul, mul_comm c c', mul_smul]

/-- The base-change isomorphism sends `c ⊗ x` to `c • x`. -/
@[simp]
theorem integralFormBaseChangeEquiv_tmul (c : K) (x : integralForm D K) :
    integralFormBaseChangeEquiv D K (c ⊗ₜ x) = c • (x : QuantizedEnvelopingAlgebra D _) := by
  simp [integralFormBaseChangeEquiv, IsBaseChange.equiv_tmul]

/-- The inverse of the base-change isomorphism sends an element `x` of `U_A` to `1 ⊗ x`. -/
@[simp]
theorem integralFormBaseChangeEquiv_symm_coe (x : integralForm D K) :
    (integralFormBaseChangeEquiv D K).symm (x : QuantizedEnvelopingAlgebra D _) = 1 ⊗ₜ x := by
  rw [AlgEquiv.symm_apply_eq, integralFormBaseChangeEquiv_tmul, one_smul]

end TauCeti.QuantizedEnvelopingAlgebra
