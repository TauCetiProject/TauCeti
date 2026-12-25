/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Torus.Basic

/-!
# The integral form on weight vectors

Let `M` be a module over `U = QuantizedEnvelopingAlgebra D q` with weight spaces `M_μ`. For
`q = v` the image of `T` in a field `K` over `A = ℤ[v, v⁻¹]`, and Lusztig's integral form `U_A`:

* `[K_y; c choose m]` acts on a vector of weight `μ` by the Laurent Gaussian
  `[⟨μ, y⟩ + c choose m]_v`, when `[m]_v! ≠ 0` (`toralBinomial_smul_of_mem_weightSpace`);
* the toral part `U_A^0` acts on a weight vector by scalars from `A`
  (`exists_smul_eq_of_mem_integralFormTorus`);
* the positive part `U_A^+` acts by scalars from `A` on a vector killed by every `Eᵢ`
  (`exists_smul_eq_of_mem_integralFormPositive`);
* the `A`-span of a set of weight vectors is stable under the generators of `U_A` if the divided
  powers `Eᵢ^(m)` and `Fᵢ^(m)` map the set into the span
  (`integralFormGenerators_subset_smul_mem_span`).

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}
  {K : Type*} [Field K]

/-! ### The integral form on highest-weight vectors -/

section IntegralForm

variable [Algebra ℤ[T;T⁻¹] K] {M : Type*} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D (laurentParameter K)) M]

local notation "v" => laurentParameter K
local notation "U" => QuantizedEnvelopingAlgebra D (laurentParameter K)

/-- The elements of `U_v` acting on `m` by a scalar from `ℤ[v, v⁻¹]`, an `ℤ[v, v⁻¹]`-subalgebra. -/
private def scalarSubalgebra (m : M) : Subalgebra ℤ[T;T⁻¹] U where
  carrier := {x | ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m}
  mul_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [mul_smul, hb, smul_comm, ha, smul_smul, map_mul, mul_comm]⟩
  add_mem' := by
    rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [add_smul, ha, hb, map_add, add_smul]⟩
  algebraMap_mem' a := ⟨a, by
    rw [IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K U, algebraMap_smul]⟩

/-- The toral binomial `[K_y; c choose m]` acts on a vector of weight `μ` by the Laurent Gaussian
`[⟨μ, y⟩ + c choose m]_v`, when `[m]_v! ≠ 0`. -/
theorem toralBinomial_smul_of_mem_weightSpace {mu : X} {w : M} (hw : w ∈ weightSpace D v M mu)
    (y : Y) (c : ℤ) {m : ℕ} (hm : quantumFactorial v m ≠ 0) :
    toralBinomial D v v y c m • w =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial (D.pairing mu y + c) m) • w :=
  toralBinomial_smul_of_k_smul_zpow (D := D) (mem_weightSpace.mp hw y) c hm

/-- On a weight vector, the toral part `U_A^0` of the integral form acts by scalars from
`ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormTorus {mu : X} {m : M}
    (hm : m ∈ weightSpace D v M mu) {x : U} (hx : x ∈ integralFormTorus D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  suffices integralFormTorus D K ≤ scalarSubalgebra m from this hx
  rw [integralFormTorus_def, Algebra.adjoin_le_iff]
  rintro _ (⟨y, rfl⟩ | ⟨⟨y, c, n⟩, rfl⟩)
  · exact ⟨T (D.pairing mu y), by
    rw [algebraMap_T_eq_laurentParameter_zpow]; exact mem_weightSpace.mp hm y⟩
  · by_cases hn : quantumFactorial v n = 0
    · exact ⟨0, by simp [toralBinomial_eq_zero_of_quantumFactorial_eq_zero D v hn]⟩
    · exact ⟨_, toralBinomial_smul_of_mem_weightSpace hm y c hn⟩

/-- On a vector killed by every `Eᵢ`, the positive part `U_A^+` of the integral form acts by
scalars from `ℤ[v, v⁻¹]`. -/
theorem exists_smul_eq_of_mem_integralFormPositive {m : M} (hm : ∀ i, e D v i • m = 0) {x : U}
    (hx : x ∈ integralFormPositive D K) :
    ∃ a : ℤ[T;T⁻¹], x • m = algebraMap ℤ[T;T⁻¹] K a • m := by
  refine integralFormPositive_le_iff (S := scalarSubalgebra m) |>.mpr (fun i n => ?_) hx
  rcases n with _ | n
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simpa using quantumDividedPower_e_succ_smul_eq_zero (hm i) n _⟩

/-- The `ℤ[v, v⁻¹]`-span of a set `s` of weight vectors is stable under the generators of `U_A` if
the divided powers `Eᵢ^(m)` and `Fᵢ^(m)` map `s` into the span. -/
theorem integralFormGenerators_subset_smul_mem_span [Module ℤ[T;T⁻¹] M]
    [IsScalarTower ℤ[T;T⁻¹] K M] {s : Set M} (hs : ∀ w ∈ s, ∃ mu, w ∈ weightSpace D v M mu)
    (he : ∀ i m, ∀ w ∈ s, quantumDividedPower (v ^ D.symmetrizer i) (e D v i) m • w ∈
      Submodule.span ℤ[T;T⁻¹] s)
    (hf : ∀ i m, ∀ w ∈ s, quantumDividedPower (v ^ D.symmetrizer i) (f D v i) m • w ∈
      Submodule.span ℤ[T;T⁻¹] s) :
    integralFormGenerators D K ⊆
      {x | ∀ w ∈ Submodule.span ℤ[T;T⁻¹] s, x • w ∈ Submodule.span ℤ[T;T⁻¹] s} := by
  have _ : IsScalarTower ℤ[T;T⁻¹] U M := .to₁₃₄ _ K _ _
  have key (x : U) (hx : ∀ w ∈ s, x • w ∈ Submodule.span ℤ[T;T⁻¹] s) :
      ∀ w ∈ Submodule.span ℤ[T;T⁻¹] s, x • w ∈ Submodule.span ℤ[T;T⁻¹] s := fun w hw => by
    rw [← Algebra.lsmul_apply ℤ[T;T⁻¹] ℤ[T;T⁻¹] M]
    exact (Submodule.map_span_le _ s _).mpr (by simpa only [Algebra.lsmul_apply] using hx)
      (Submodule.mem_map_of_mem hw)
  have htorus (x : U) (hx : x ∈ integralFormTorus D K) :
      ∀ w ∈ s, x • w ∈ Submodule.span ℤ[T;T⁻¹] s := fun w hw => by
    obtain ⟨mu, hmu⟩ := hs w hw
    obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_integralFormTorus hmu hx
    rw [ha, algebraMap_smul]
    exact Submodule.smul_mem _ a (Submodule.subset_span hw)
  refine (integralFormGenerators_subset_iff D K).mpr ⟨fun i m => key _ (he i m),
    fun i m => key _ (hf i m), fun y => key _ (htorus _ (k_mem_integralFormTorus D y)),
    fun i m => key _ fun w hw => ?_,
    fun y c m => key _ (htorus _ (toralBinomial_mem_integralFormTorus D y c m))⟩
  -- For general `v` the simple-coroot binomials need not lie in the toral part.
  by_cases hm : quantumFactorial (v ^ D.symmetrizer i) m = 0
  · rw [simpleToralBinomial_def, toralBinomial_eq_zero_of_quantumFactorial_eq_zero D v hm,
      zero_smul]
    exact Submodule.zero_mem _
  · obtain ⟨mu, hmu⟩ := hs w hw
    have hk : k D v (D.simpleTorus i) • w = (((laurentParameterUnit K ^ D.symmetrizer i) ^
        D.pairing mu (D.coroot i) : Kˣ) : K) • w := by
      simpa [simpleK_def] using simpleK_smul_of_mem_weightSpace hmu i
    have h := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K ^ D.symmetrizer i)
      (D.pairing mu (D.coroot i)) 0 (m := m) (by simpa using hm)
    rw [Units.val_pow_eq_pow_val, val_laurentParameterUnit] at h
    rw [simpleToralBinomial_def, toralBinomial_smul_of_k_smul D _ hk, h, ← zpow_natCast,
      ← laurentEval_comp_mapDomainAlgHom_mulRight, AlgHom.comp_apply,
      ← algebraMap_eq_laurentEval_laurentParameter, algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hw)

end IntegralForm

end TauCeti.QuantizedEnvelopingAlgebra
