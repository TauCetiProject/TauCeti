/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm
import TauCeti.QuantumGroups.HalfAlgebra.RankOne
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Decomposition

/-!
# The halves of the integral form in rank one

Let `A = ℤ[v, v⁻¹]`, let `K` be a field in which `A` embeds, for instance `ℚ(v)`, and let `D` be a
Cartan datum with at most one simple root. Lusztig's integral form is an `A`-subalgebra of the
quantized enveloping algebra of `D` over `K`. If there is a simple root `i`, then the divided powers
`Eᵢ^(n)`, `n ≥ 0`, are a basis over `A` of the positive half `U_A⁺` of the integral form: they are
independent, and `Eᵢ^(a) Eᵢ^(b) = [a + b choose a] Eᵢ^(a + b)`. Without simple roots `U_A⁺ = A`. So
`U_A⁺` is free over `A`. The Chevalley involution carries this to the negative half `U_A⁻` and the
`Fᵢ^(n)`.

The hypothesis that `A` embeds in `K` is needed: for `K = ℚ` with `v = 1`, the halves are not zero
and are killed by `v - 1`, so they are not free over `A`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.integralFormPositiveBasis`,
  `TauCeti.QuantizedEnvelopingAlgebra.integralFormNegativeBasis`: the bases of the `Eᵢ^(n)` and of
  the `Fᵢ^(n)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_quantumDividedPower_e`,
  `TauCeti.QuantizedEnvelopingAlgebra.linearIndependent_quantumDividedPower_f`: for every Cartan
  datum and every `i`, the `Eᵢ^(n)` are linearly independent over `A`, and so are the `Fᵢ^(n)`.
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

variable (D K) in
/-- The divided powers `Eᵢ^(n)`, `n ≥ 0`, are linearly independent over `A` in `U_A⁺`, if `A` embeds
in `K`. -/
theorem linearIndependent_quantumDividedPower_e (i : ι) :
    LinearIndependent ℤ[T;T⁻¹] fun n : ℕ => (⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩
      : integralFormPositive D K) := by
  have hv := isGenericQuantumParameter_laurentParameter K
  have hi := hv.pow (D.symmetrizer_pos i)
  have hpow : LinearIndependent K fun n : ℕ => e D (laurentParameter K) i ^ n := by
    have := (linearIndependent_halfGenerator_pow _ (cartanBraiding_symm D (laurentParameter K)) i
      fun n => (IsRegular.of_ne_zero (freePairing_ι_pow_ι_pow_ne_zero D hi n)).left).map'
        (positiveHalf D _).toLinearMap (LinearMap.ker_eq_bot.2 (positiveHalf_injective hv.ne_zero))
    simpa [Function.comp_def] using this
  have hdiv : LinearIndependent K fun n : ℕ =>
      quantumDividedPower (laurentParameter K ^ D.symmetrizer i)
        (e D (laurentParameter K) i) n := by
    convert hpow.units_smul fun n => (Units.mk0 _ (quantumFactorial_ne_zero hi n))⁻¹ using 2 with n
    rw [quantumDividedPower_def, Pi.smul_apply', Units.smul_def, Units.val_inv_eq_inv_val,
      Units.val_mk0]
  refine LinearIndependent.of_comp (integralFormPositive D K).val.toLinearMap ?_
  exact hdiv.restrict_scalars' ℤ[T;T⁻¹]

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
/-- The Chevalley involution, from `U_A⁺` to `U_A⁻`. -/
private noncomputable def chevalleyHalfEquiv :
    integralFormPositive D K ≃ₐ[ℤ[T;T⁻¹]] integralFormNegative D K :=
  ((integralFormPositive D K).equivMapOfInjective
    ((chevalleyInvolution D (laurentParameter K)).toAlgHom.restrictScalars ℤ[T;T⁻¹])
    (chevalleyInvolution D _).injective).trans
      (Subalgebra.equivOfEq _ _ (map_chevalleyInvolution_integralFormPositive D K))

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem coe_chevalleyHalfEquiv (x : integralFormPositive D K) :
    (chevalleyHalfEquiv D K x : QuantizedEnvelopingAlgebra D (laurentParameter K)) =
      chevalleyInvolution D (laurentParameter K) x :=
  -- `Subalgebra.equivOfEq` does not change the underlying element.
  Subalgebra.coe_equivMapOfInjective_apply _ _ (chevalleyInvolution D _).injective x

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem chevalleyHalfEquiv_quantumDividedPower (i : ι) (n : ℕ) :
    chevalleyHalfEquiv D K ⟨_, quantumDividedPower_e_mem_integralFormPositive i n⟩ =
      ⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩ :=
  Subtype.ext ((coe_chevalleyHalfEquiv _).trans (by simp))

variable (D K) in
/-- The divided powers `Fᵢ^(n)`, `n ≥ 0`, are linearly independent over `A` in `U_A⁻`, if `A` embeds
in `K`. -/
theorem linearIndependent_quantumDividedPower_f (i : ι) :
    LinearIndependent ℤ[T;T⁻¹] fun n : ℕ => (⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩
      : integralFormNegative D K) := by
  simpa only [Function.comp_def, AlgEquiv.toLinearMap_apply,
    chevalleyHalfEquiv_quantumDividedPower] using
      (linearIndependent_quantumDividedPower_e D K i).map' (chevalleyHalfEquiv D K).toLinearMap
        (LinearMap.ker_eq_bot.2 (chevalleyHalfEquiv D K).injective)

variable (D K) in
/-- The basis `Fᵢ^(n)`, `n ≥ 0`, of `U_A⁻` over `A`, if `i` is the only simple root and `A` embeds
in `K`. -/
noncomputable def integralFormNegativeBasis [Subsingleton ι] (i : ι) :
    Module.Basis ℕ ℤ[T;T⁻¹] (integralFormNegative D K) :=
  (integralFormPositiveBasis D K i).map (chevalleyHalfEquiv D K).toLinearEquiv

@[simp]
theorem integralFormNegativeBasis_apply [Subsingleton ι] (i : ι) (n : ℕ) :
    integralFormNegativeBasis D K i n =
      ⟨_, quantumDividedPower_f_mem_integralFormNegative i n⟩ := by
  rw [integralFormNegativeBasis, Module.Basis.map_apply, integralFormPositiveBasis_apply,
    AlgEquiv.toLinearEquiv_apply, chevalleyHalfEquiv_quantumDividedPower]

/-- `U_A⁻` is free over `A` for a datum with at most one simple root, if `A` embeds in `K`. -/
instance free_integralFormNegative_of_subsingleton [Subsingleton ι] :
    Module.Free ℤ[T;T⁻¹] (integralFormNegative D K) :=
  .of_equiv (chevalleyHalfEquiv D K).toLinearEquiv

end TauCeti.QuantizedEnvelopingAlgebra
