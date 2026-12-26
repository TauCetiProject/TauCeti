/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.DividedPowerIndependence

/-!
# The halves of the integral form in rank one

Let `A = ℤ[v, v⁻¹]`, let `K` be a field in which `A` embeds, for instance `ℚ(v)`, and let `D` be a
Cartan datum with at most one simple root. Lusztig's integral form is an `A`-subalgebra of the
quantized enveloping algebra of `D` over `K`. If there is a simple root `i`, then the divided powers
`Eᵢ^(n)`, `n ≥ 0`, are a basis over `A` of the positive half `U_A⁺` of the integral form: they are
independent by `IntegralForm/DividedPowerIndependence.lean`, and
`Eᵢ^(a) Eᵢ^(b) = [a + b choose a] Eᵢ^(a + b)`. Without simple roots `U_A⁺ = A`. So `U_A⁺` is free
over `A`. The Chevalley involution carries this to the negative half `U_A⁻` and the `Fᵢ^(n)`.

The hypothesis that `A` embeds in `K` is needed: for `K = ℚ` with `v = 1`, the halves are not zero
and are killed by `v - 1`, so they are not free over `A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveBasis`,
  `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeBasis`: the bases of the `Eᵢ^(n)` and of
  the `Fᵢ^(n)`.

## Main results

* The instances `Module.Free ℤ[T;T⁻¹] (integralFormPositive D K)` and
  `Module.Free ℤ[T;T⁻¹] (integralFormNegative D K)` for a datum with at most one simple root.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.4.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K]

/-! ### The positive half -/

/-- If `i` is the only simple root and `A` embeds in `K`, `U_A⁺` is spanned over `A` by the
`Eᵢ^(n)`. -/
private theorem mem_span_quantumDividedPower_e [Subsingleton ι] (i : ι)
    {x : QuantizedEnvelopingAlgebra D (laurentParameter K)} (hx : x ∈ integralFormPositive D K) :
    x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range fun n : ℕ => quantumDividedPower
      (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i) n) := by
  have hi := (isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)
  refine integralFormPositive_induction (fun j n => ?_) (fun a => ?_) (fun x y => add_mem)
    (fun x y hx hy => ?_) hx
  · obtain rfl := Subsingleton.elim i j
    exact Submodule.subset_span ⟨n, rfl⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, by simp⟩)
  · have hxy := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at hxy
    refine Submodule.span_le.2 ?_ hxy
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine Set.mem_of_eq_of_mem (?_ : _ = laurentQuantumBinomialAt D i (a + b) a •
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i) (e D (laurentParameter K) i)
        (a + b)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, rfl⟩))
    rw [← algebraMap_smul K, algebraMap_laurentQuantumBinomialAt]
    exact quantumDividedPower_mul_quantumDividedPower _ (quantumFactorial_ne_zero hi _)

variable (D K) in
/-- The basis `Eᵢ^(n)`, `n ≥ 0`, of `U_A⁺` over `A`, if `i` is the only simple root and `A` embeds
in `K`. -/
noncomputable def integralFormPositiveBasis [Subsingleton ι] (i : ι) :
    Module.Basis ℕ ℤ[T;T⁻¹] (integralFormPositive D K) :=
  .mk (linearIndependent_quantumDividedPower_e D K i) fun x _ => by
    have hx := mem_span_quantumDividedPower_e i x.property
    have hmap := Submodule.map_span (integralFormPositive D K).val.toLinearMap (Set.range
      fun n : ℕ => ⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩)
    rw [← Set.range_comp] at hmap
    obtain ⟨y, hy, hyx⟩ := hmap.ge hx
    exact Subtype.ext hyx ▸ hy

@[simp]
theorem integralFormPositiveBasis_apply [Subsingleton ι] (i : ι) (n : ℕ) :
    integralFormPositiveBasis D K i n = ⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩ :=
  Module.Basis.mk_apply ..

/-- `U_A⁺` is free over `A` for a datum with at most one simple root, if `A` embeds in `K`. -/
instance free_integralFormPositive_of_subsingleton [Subsingleton ι] :
    Module.Free ℤ[T;T⁻¹] (integralFormPositive D K) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · have h : integralFormPositive D K = ⊥ := by
      rw [integralFormPositive_def, Set.range_eq_empty, Algebra.adjoin_empty]
    have hinj : Function.Injective
        (algebraMap ℤ[T;T⁻¹] (QuantizedEnvelopingAlgebra D (laurentParameter K))) := by
      rw [IsScalarTower.algebraMap_eq ℤ[T;T⁻¹] K]
      exact (algebraMap K _).injective.comp (FaithfulSMul.algebraMap_injective _ _)
    exact .of_equiv ((Algebra.botEquivOfInjective hinj).symm.trans
      (Subalgebra.equivOfEq _ _ h.symm)).toLinearEquiv
  · exact .of_basis (integralFormPositiveBasis D K i)

/-! ### The negative half -/

variable (D K) in
/-- The basis `Fᵢ^(n)`, `n ≥ 0`, of `U_A⁻` over `A`, if `i` is the only simple root and `A` embeds
in `K`. -/
noncomputable def integralFormNegativeBasis [Subsingleton ι] (i : ι) :
    Module.Basis ℕ ℤ[T;T⁻¹] (integralFormNegative D K) :=
  (integralFormPositiveBasis D K i).map (integralFormPositiveEquivNegative D K).toLinearEquiv

@[simp]
theorem integralFormNegativeBasis_apply [Subsingleton ι] (i : ι) (n : ℕ) :
    integralFormNegativeBasis D K i n =
      ⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩ := by
  rw [integralFormNegativeBasis, Module.Basis.map_apply, integralFormPositiveBasis_apply,
    AlgEquiv.toLinearEquiv_apply, integralFormPositiveEquivNegative_quantumDividedPower]

/-- `U_A⁻` is free over `A` for a datum with at most one simple root, if `A` embeds in `K`. -/
instance free_integralFormNegative_of_subsingleton [Subsingleton ι] :
    Module.Free ℤ[T;T⁻¹] (integralFormNegative D K) :=
  .of_equiv (integralFormPositiveEquivNegative D K).toLinearEquiv

end TauCeti.QuantizedEnvelopingAlgebra
