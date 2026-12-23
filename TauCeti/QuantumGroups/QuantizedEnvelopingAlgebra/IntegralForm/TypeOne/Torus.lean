/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Character
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne

/-!
# The torus of the integral form on type-1 weight spaces

Let `U_k = k ⊗_A U_A` be the specialized integral form over a field `k`, and let `M` be a
`U_k`-module with a family of subspaces `M_μ` satisfying the type-1 weight laws. These laws give the
action on `M_μ` of the generators of the torus of `U_A`. This file shows that the whole torus acts
on `M_μ` through the character `e_y ↦ v^⟨μ, y⟩` with values in `A = ℤ[v, v⁻¹]`, which is
`AddMonoidHom.integralToralCharacter`.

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
open scoped TensorProduct

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v₀" => laurentParameter (FractionRing ℤ[T;T⁻¹])

variable {M : Type*} [AddCommGroup M] [Module k M] [Module (IntegralFormBaseChange D k) M]
  [IsScalarTower k (IntegralFormBaseChange D k) M] {w : X → Submodule k M}

omit [Module k M] [IsScalarTower k (IntegralFormBaseChange D k) M] in
/-- Elements of `U_A` that are equal in `U` act in the same way on a `U_k`-module. -/
private theorem one_tmul_smul_congr {x y : integralForm D K₀}
    (h : (x : QuantizedEnvelopingAlgebra D v₀) = y) (m : M) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] x : IntegralFormBaseChange D k) • m =
      ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] y : IntegralFormBaseChange D k) • m := by
  rw [Subtype.ext h]

/-- The image in `U` of the integral toral subalgebra lies in `U_A`. -/
private theorem torusAlgHom_mem_integralForm {x : AddMonoidAlgebra K₀ Y}
    (hx : x ∈ integralToralSubalgebra K₀ Y) : torusAlgHom D v₀ x ∈ integralForm D K₀ :=
  integralFormTorus_le_integralForm D (by
    rw [integralFormTorus_eq_map]; exact ⟨x, hx, rfl⟩)

/-- Scalars `r ∈ A`, seen in the torus of `U_A`, act on a `U_k`-module through `A → k`. -/
private theorem one_tmul_torusAlgHom_algebraMap_smul (r : ℤ[T;T⁻¹])
    (hU : torusAlgHom D v₀ (algebraMap ℤ[T;T⁻¹] (AddMonoidAlgebra K₀ Y) r) ∈ integralForm D K₀)
    (m : M) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, hU⟩ : integralForm D K₀) : IntegralFormBaseChange D k) • m =
      algebraMap ℤ[T;T⁻¹] k r • m := by
  have hr : torusAlgHom D v₀ (algebraMap ℤ[T;T⁻¹] (AddMonoidAlgebra K₀ Y) r) = r • 1 := by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K₀ (AddMonoidAlgebra K₀ Y), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply, Algebra.algebraMap_eq_smul_one]
  have h : (⟨_, hU⟩ : integralForm D K₀) = r • 1 :=
    Subtype.ext (hr.trans (by rw [Subalgebra.coe_smul, Subalgebra.coe_one]))
  rw [h, TensorProduct.tmul_smul, ← algebraMap_smul k, ← Algebra.TensorProduct.one_def,
    smul_assoc, one_smul]

/-- The torus of `U_A` acts on vectors of weight `μ` through the character `e_y ↦ v^⟨μ, y⟩`. -/
theorem SatisfiesWeightLaws.torus_smul (h : SatisfiesWeightLaws D M w) {μ : X} {m : M}
    (hm : m ∈ w μ) (z : integralToralSubalgebra K₀ Y)
    (hU : torusAlgHom D v₀ (z : AddMonoidAlgebra K₀ Y) ∈ integralForm D K₀) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, hU⟩ : integralForm D K₀) : IntegralFormBaseChange D k) • m =
      algebraMap ℤ[T;T⁻¹] k ((D.pairing μ).toAddMonoidHom.integralToralCharacter z) • m := by
  obtain ⟨z, hz⟩ := z
  have hz' := hz
  rw [integralToralSubalgebra_def] at hz'
  induction hz' using Algebra.adjoin_induction with
  -- The generators `K_y` and `[K_y; c choose n]`: the weight laws.
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩
    · refine .trans ?_ (congrArg (fun a => algebraMap ℤ[T;T⁻¹] k a • m)
        (AddMonoidHom.integralToralCharacter_single (K := K₀) _ y).symm)
      rw [LinearMap.toAddMonoidHom_coe, algebraMap_T_eq_laurentParameter_zpow, ← h.k_smul hm y,
        specializedK_def]
      exact one_tmul_smul_congr (by simp) m
    · refine .trans ?_ (congrArg (fun a => algebraMap ℤ[T;T⁻¹] k a • m)
        (AddMonoidHom.integralToralCharacter_toralBinomial (K := K₀) _ y c n).symm)
      rw [LinearMap.toAddMonoidHom_coe, ← h.toralBinomial_smul hm y c n,
        specializedToralBinomial_def]
      exact one_tmul_smul_congr
        ((torusAlgHom_groupAlgebraEval D y _).trans (toralBinomial_def ..).symm) m
  -- Scalars act through `A → k`.
  | algebraMap r =>
    refine (one_tmul_torusAlgHom_algebraMap_smul r hU m).trans ?_
    exact congrArg (fun a => algebraMap ℤ[T;T⁻¹] k a • m)
      (AlgHom.commutes (D.pairing μ).toAddMonoidHom.integralToralCharacter r).symm
  -- Sums and products: the values of the character add and multiply.
  | add x y hx hy ihx ihy =>
    rw [← integralToralSubalgebra_def] at hx hy
    have hxU := torusAlgHom_mem_integralForm (D := D) hx
    have hyU := torusAlgHom_mem_integralForm (D := D) hy
    have : (⟨_, hU⟩ : integralForm D K₀) = ⟨_, hxU⟩ + ⟨_, hyU⟩ := Subtype.ext (map_add _ _ _)
    rw [this, TensorProduct.tmul_add, add_smul, ihx hx hxU, ihy hy hyU, ← add_smul, ← map_add,
      ← map_add, AddMemClass.mk_add_mk]
  | mul x y hx hy ihx ihy =>
    rw [← integralToralSubalgebra_def] at hx hy
    have hxU := torusAlgHom_mem_integralForm (D := D) hx
    have hyU := torusAlgHom_mem_integralForm (D := D) hy
    have : ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, hU⟩ : integralForm D K₀) : IntegralFormBaseChange D k) =
        (1 ⊗ₜ ⟨_, hxU⟩) * (1 ⊗ₜ ⟨_, hyU⟩) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg _ (Subtype.ext (map_mul _ _ _))
    rw [this, mul_smul, ihy hy hyU, smul_algebra_smul_comm, ihx hx hxU, smul_smul, ← map_mul,
      ← map_mul, mul_comm, MulMemClass.mk_mul_mk]

/-- For `d > 0`, the toral factor `[K_(d y); c choose t]` in `v^d` acts on vectors of weight `μ` by
`[⟨μ, y⟩ + c choose t]` at `q^d`. For `d = 0` the toral factor is `0` when `t > 0`, since `v^0 = 1`
makes its denominator vanish. -/
theorem SatisfiesWeightLaws.toralBinomial_pow_smul (h : SatisfiesWeightLaws D M w) {μ : X}
    {m : M} (hm : m ∈ w μ) {d : ℕ} (hd : 0 < d) (y : Y) (c : ℤ) (t : ℕ) :
    ((1 : k) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_pow_mem_integralForm D
      (isGenericQuantumParameter_laurentParameter K₀) d y c t⟩ : integralForm D K₀) :
        IntegralFormBaseChange D k) • m =
      laurentEval (R := ℤ) (laurentParameterUnit k ^ d)
        (signedLaurentQuantumBinomial (D.pairing μ y + c) t) • m := by
  have hv := isGenericQuantumParameter_laurentParameter K₀
  have hz' : torusAlgHom D v₀ (groupAlgebraEval K₀ (d • y) (toralBinomialPolynomial (v₀ ^ d) c t)) =
      toralBinomial D v₀ (v₀ ^ d) (d • y) c t := by
    rw [torusAlgHom_groupAlgebraEval, toralBinomial_def]
  have hz : groupAlgebraEval K₀ (d • y) (toralBinomialPolynomial (v₀ ^ d) c t) ∈
      integralToralSubalgebra K₀ Y := by
    have := toralBinomial_pow_mem_integralFormTorus D hv d y c t
    rw [integralFormTorus_eq_map, ← hz'] at this
    obtain ⟨x, hx, hxz⟩ := this
    rwa [← torusAlgHom_injective D v₀ hxz]
  have hval : (D.pairing μ).toAddMonoidHom.integralToralCharacter ⟨_, hz⟩ =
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
  rw [← algebraMap_laurentEval_genericUnit_pow, ← hval,
    ← h.torus_smul hm ⟨_, hz⟩ (hz' ▸ toralBinomial_pow_mem_integralForm D
      (isGenericQuantumParameter_laurentParameter K₀) d y c t)]
  exact one_tmul_smul_congr hz'.symm m

end QuantizedEnvelopingAlgebra

end TauCeti
