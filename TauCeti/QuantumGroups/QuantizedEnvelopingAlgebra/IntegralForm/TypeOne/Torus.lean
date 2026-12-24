/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Character
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Specialization
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

/-!
# The torus of the integral form on type-1 weight spaces

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, and let `M` be a
`U_k`-module with a family of subspaces `M_μ` satisfying the type-1 weight laws. These laws give the
action on `M_μ` of the generators of the torus of `U_A`. This file shows that the whole torus,
mapped to `U_k` by `specializedTorusHom`, acts on `M_μ` through the character `e_y ↦ v^⟨μ, y⟩` with
values in `A = ℤ[v, v⁻¹]`, which is `AddMonoidHom.integralToralCharacter`.

## Main results

* `SatisfiesWeightLaws.torus_smul`: the action of the torus of `U_A` on `M_μ`.
* `SatisfiesWeightLaws.toralBinomial_pow_smul`: for `d > 0`, the toral binomial
  `[K_(d y); c choose t]` in the parameter `v^d` acts on `M_μ` by the Gaussian binomial
  `[⟨μ, y⟩ + c choose t]` at `q^d`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113.
-/

public section

open LaurentPolynomial

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

/-- The torus of `U_A` acts on vectors of weight `μ` through the character `e_y ↦ v^⟨μ, y⟩`. -/
theorem SatisfiesWeightLaws.torus_smul (h : SatisfiesWeightLaws D M w) {μ : X} {m : M}
    (hm : m ∈ w μ) (z : integralToralSubalgebra K₀ Y) :
    specializedTorusHom D k z • m =
      algebraMap ℤ[T;T⁻¹] k ((D.pairing μ).toAddMonoidHom.integralToralCharacter z) • m := by
  obtain ⟨z, hz⟩ := z
  have hz' := hz
  rw [integralToralSubalgebra_def] at hz'
  induction hz' using Algebra.adjoin_induction with
  -- The generators `K_y` and `[K_y; c choose n]`: the weight laws.
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩
    · simp only [specializedTorusHom_single, AddMonoidHom.integralToralCharacter_single,
        LinearMap.toAddMonoidHom_coe, algebraMap_T_eq_laurentParameter_zpow, h.k_smul hm y]
    · simp only [specializedTorusHom_toralBinomial,
        AddMonoidHom.integralToralCharacter_toralBinomial, LinearMap.toAddMonoidHom_coe,
        h.toralBinomial_smul hm y c n]
  -- Scalars act through `A → k`.
  | algebraMap r =>
    have hr : (⟨_, hz⟩ : integralToralSubalgebra K₀ Y) = algebraMap ℤ[T;T⁻¹] _ r := rfl
    rw [hr, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
      IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] k (IntegralFormBaseChange D k), algebraMap_smul]
  -- Sums and products: the values of the character add and multiply.
  | add x y hx hy ihx ihy =>
    rw [← integralToralSubalgebra_def] at hx hy
    rw [← AddMemClass.mk_add_mk _ x y hx hy, map_add, add_smul, ihx hx, ihy hy, ← add_smul,
      ← map_add, ← map_add]
  | mul x y hx hy ihx ihy =>
    rw [← integralToralSubalgebra_def] at hx hy
    rw [← MulMemClass.mk_mul_mk _ x y hx hy, map_mul, mul_smul, ihy hy, smul_algebra_smul_comm,
      ihx hx, smul_smul, ← map_mul, ← map_mul, mul_comm]

/-- For `d > 0`, the toral factor `[K_(d y); c choose t]` in `v^d` acts on vectors of weight `μ` by
`[⟨μ, y⟩ + c choose t]` at `q^d`. For `d = 0` the toral factor is `0` when `t > 0`, since `v^0 = 1`
makes its denominator vanish. -/
theorem SatisfiesWeightLaws.toralBinomial_pow_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {m : M} (hm : m ∈ w μ) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (t : ℕ) :
    specializedToralBinomialPow D k d y c t • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) t) • m := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  have hval : (D.pairing μ).toAddMonoidHom.integralToralCharacter ⟨_,
      groupAlgebraEval_toralBinomialPolynomial_pow_mem_integralToralSubalgebra hv d y c t⟩ =
      laurentEval (R := ℤ) (genericUnit ℤ ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) t) := by
    refine FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K₀ ?_
    have hu : Units.map ((laurentEval (laurentParameterUnit K₀) : K₀[T;T⁻¹] →ₐ[K₀] K₀) :
        AddMonoidAlgebra K₀ ℤ →* K₀) (groupAlgebraUnit K₀ (D.pairing μ (d • y))) =
          laurentParameterUnit K₀ ^ D.pairing μ (d • y) :=
      Units.ext (by simp)
    rw [AddMonoidHom.algebraMap_integralToralCharacter, ← groupAlgebraEval_map,
      LinearMap.toAddMonoidHom_coe, algebraMap_laurentEval_genericUnit_pow, ← AlgHom.comp_apply,
      comp_laurentEval, hu]
    have h1 := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K₀ ^ d)
      (D.pairing μ y) c (m := t) (by
        rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit]
        exact quantumFactorial_ne_zero (hv.pow hd) t)
    rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit] at h1
    rw [← h1, map_nsmul, nsmul_eq_mul, zpow_mul, zpow_natCast]
  rw [← specializedTorusHom_toralBinomial_pow, h.torus_smul hm, hval,
    algebraMap_laurentEval_genericUnit_pow]

end QuantizedEnvelopingAlgebra

end TauCeti
