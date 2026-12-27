/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.PresentedWeylModule

/-!
# Comparison of the presented Weyl module with the Weyl lattice

Let `A = ℤ[v, v⁻¹]`, let `U_A` be Lusztig's integral form of a quantized enveloping algebra over a
field `K` with a ring map `A → K`, and let `λ` be a weight. There are two highest-weight modules
over `U_A`: the module `W_K(λ)` with one generator `v_λ` and the relations of a highest-weight
vector, and the lattice `V_A(λ) = U_A v_λ` in the module `V(λ)` over `K`. When the image of `v` in
`K` is not a root of unity, this file constructs the surjection `W_K(λ) → V_A(λ)` that carries the
generator to `v_λ`, for every Cartan datum and every `λ`.

For `K = ℚ(v)` scalar extension gives a surjection `k ⊗_A W_A(λ) → Δ(λ)` onto the Weyl module over
every field `k` over `A`, roots of unity included.

The first map is an isomorphism if `⟨λ, hᵢ⟩ = 0` for every `i`, and for a datum with at most one
simple root. The second is an isomorphism whenever the first one is for `K = ℚ(v)`. That both are
isomorphisms for every datum of finite type is not proved here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylLattice`: the map `W_K(λ) → V_A(λ)`.
* `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylModule`: the map `k ⊗_A W_A(λ) → Δ(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylLattice_surjective` and
  `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylModule_surjective`.
* `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylLattice_bijective_of_coweight_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylLattice_bijective_of_subsingleton`: the
  two cases in which the first map is shown to be an isomorphism.
* `TauCeti.QuantizedEnvelopingAlgebra.presentedWeylToWeylModule_bijective`: the second map is an
  isomorphism if the first one is.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89–113.
* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, §1.20.
-/

public section

open LaurentPolynomial _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι]
  {D : CartanDatum ι X Y} {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] {lam : X}

local notation "v" => laurentParameter K
local notation "𝒰" => integralForm D K

/-! ### The map to the lattice -/

/-- The `U_A`-linear map `W_K(λ) → V_A(λ)`, `x v_λ ↦ x v_λ`, when the image of `v` in `K` is not a
root of unity. For `λ` not dominant both modules are zero. -/
noncomputable def presentedWeylToWeylLattice (hv : IsGenericQuantumParameter v) :
    PresentedWeylModule D K lam →ₗ[𝒰] weylLattice D K lam :=
  PresentedWeylModule.lift (weylLatticeHighestVector D K lam)
    (by
      classical
      exact k_smul_of_mem_weylLatticeGrading_piece
        (weylLatticeHighestVector_mem_weylLatticeGrading_piece hv))
    (by
      classical
      exact toralBinomial_smul_of_mem_weylLatticeGrading_piece
        (weylLatticeHighestVector_mem_weylLatticeGrading_piece hv))
    (by
      classical
      intro i n
      rw [simpleToralBinomial_smul_of_mem_weylLatticeGrading_piece
        (weylLatticeHighestVector_mem_weylLatticeGrading_piece hv), D.coweight_def]
      congr 1
      -- Both sides are the substitution `T ↦ T ^ dᵢ`.
      exact DFunLike.congr_fun (laurentEval_unique _
        (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer i : ℤ)))
        (by rw [mapDomainAlgHom_mulRight_T, one_mul, IsUnit.unit_spec])) _)
    quantumDividedPower_e_succ_smul_weylLatticeHighestVector_eq_zero
    (fun i n hn => by
      by_cases hlam : D.IsDominant lam
      · have := D.isDominant_iff.mp hlam i
        exact quantumDividedPower_f_smul_weylLatticeHighestVector_eq_zero (by omega)
      · have := subsingleton_irreducibleIntegrable_of_not_isDominant hv hlam
        exact Subsingleton.elim _ _)

@[simp]
theorem presentedWeylToWeylLattice_presentedWeylHighestVector (hv : IsGenericQuantumParameter v) :
    presentedWeylToWeylLattice hv (presentedWeylHighestVector D K lam) =
      weylLatticeHighestVector D K lam := by
  rw [presentedWeylToWeylLattice, PresentedWeylModule.lift_presentedWeylHighestVector]

/-- **`V_A(λ)` is a quotient of `W_K(λ)`** when the image of `v` in `K` is not a root of unity. -/
theorem presentedWeylToWeylLattice_surjective (hv : IsGenericQuantumParameter v) :
    Function.Surjective (presentedWeylToWeylLattice (D := D) (lam := lam) hv) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_weylLatticeHighestVector,
    Submodule.span_singleton_le_iff_mem]
  exact ⟨_, presentedWeylToWeylLattice_presentedWeylHighestVector hv⟩

/-! ### Cases in which the map is an isomorphism -/

/-- An element of `A` which is zero in `K` is zero in `U_A ⊆ U`, so it kills `W_K(λ)`. -/
private theorem smul_eq_zero_of_algebraMap_eq_zero {a : ℤ[T;T⁻¹]}
    (ha : algebraMap ℤ[T;T⁻¹] K a = 0) (w : PresentedWeylModule D K lam) : a • w = 0 := by
  have h : algebraMap ℤ[T;T⁻¹] 𝒰 a = 0 := Subtype.ext <| by
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply ℤ[T;T⁻¹] K, ha, map_zero,
      ZeroMemClass.coe_zero]
  rw [← algebraMap_smul 𝒰 a w, h, zero_smul]

/-- `W_K(λ) → V_A(λ)` is injective if it carries a spanning family over `A` to a family in `V(λ)`
which is independent over `K`. For `A → K` injective this is
`LinearMap.injective_of_linearIndependent`; in general the family is not independent over `A`. -/
private theorem presentedWeylToWeylLattice_injective_of_linearIndependent
    (hv : IsGenericQuantumParameter v) {κ : Type*} {s : κ → PresentedWeylModule D K lam}
    (hs : Submodule.span ℤ[T;T⁻¹] (Set.range s) = ⊤)
    (h : LinearIndependent K fun j =>
      (presentedWeylToWeylLattice hv (s j) : IrreducibleIntegrable D v lam)) :
    Function.Injective (presentedWeylToWeylLattice (D := D) (lam := lam) hv) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hs.ge (Submodule.mem_top (x := w)))
  have hc : ∑ j ∈ c.support, algebraMap ℤ[T;T⁻¹] K (c j) •
      (presentedWeylToWeylLattice hv (s j) : IrreducibleIntegrable D v lam) = 0 := by
    simpa only [Finsupp.sum, map_sum, LinearMap.map_smul_of_tower, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, algebraMap_smul, ZeroMemClass.coe_zero] using
        congrArg Subtype.val hw
  exact Finset.sum_eq_zero fun j hj =>
    smul_eq_zero_of_algebraMap_eq_zero (linearIndependent_iff'.mp h _ _ hc j hj) _

/-- **`W_K(λ) ≃ V_A(λ)` if `⟨λ, hᵢ⟩ = 0` for every `i`** and the image of `v` in `K` is not a root
of unity. -/
theorem presentedWeylToWeylLattice_bijective_of_coweight_eq_zero
    (hv : IsGenericQuantumParameter v) (h : ∀ i, D.coweight lam i = 0) :
    Function.Bijective (presentedWeylToWeylLattice (D := D) (lam := lam) hv) := by
  refine ⟨presentedWeylToWeylLattice_injective_of_linearIndependent hv
    (s := fun _ : Unit => presentedWeylHighestVector D K lam) ?_ ?_,
    presentedWeylToWeylLattice_surjective hv⟩
  · rw [Set.range_const, span_presentedWeylHighestVector_of_coweight_eq_zero h]
  · refine LinearIndependent.of_subsingleton () ?_
    rw [presentedWeylToWeylLattice_presentedWeylHighestVector, coe_weylLatticeHighestVector]
    exact highestVector_ne_zero hv.ne_zero (D.isDominant_iff.mpr fun i => (h i).ge)

/-- **`W_K(λ) ≃ V_A(λ)` for a datum with at most one simple root**, when the image of `v` in `K` is
not a root of unity. -/
theorem presentedWeylToWeylLattice_bijective_of_subsingleton [Subsingleton ι]
    (hv : IsGenericQuantumParameter v) :
    Function.Bijective (presentedWeylToWeylLattice (D := D) (lam := lam) hv) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact presentedWeylToWeylLattice_bijective_of_coweight_eq_zero hv isEmptyElim
  refine ⟨?_, presentedWeylToWeylLattice_surjective hv⟩
  by_cases hlam : D.IsDominant lam
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (D.isDominant_iff.mp hlam i)
    refine presentedWeylToWeylLattice_injective_of_linearIndependent hv
      (span_fin_quantumDividedPower_f_smul_presentedWeylHighestVector i hn) ?_
    simpa only [map_smul, presentedWeylToWeylLattice_presentedWeylHighestVector,
      Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def] using
        linearIndependent_quantumDividedPower_f_smul_highestVector_of_isGenericQuantumParameter
          hv hlam hn
  · have := subsingleton_presentedWeylModule_of_not_isDominant (K := K) hlam
    exact Function.injective_of_subsingleton _

/-! ### Scalar extension -/

section WeylModule

variable (k : Type*) [Field k] [Algebra ℤ[T;T⁻¹] k]

attribute [local instance low] CentralBaseChange.module

variable (D lam) in
/-- The `U_k`-linear map `k ⊗_A W_A(λ) → Δ(λ)`, `1 ⊗ v_λ ↦ 1 ⊗ v_λ`. -/
noncomputable def presentedWeylToWeylModule :
    k ⊗[ℤ[T;T⁻¹]] IntegralWeylModule D lam →ₗ[IntegralFormBaseChange D k] weylModule D k lam :=
  CentralBaseChange.map k (presentedWeylToWeylLattice
    (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])))

@[simp]
theorem presentedWeylToWeylModule_tmul (r : k) (w : IntegralWeylModule D lam) :
    presentedWeylToWeylModule D lam k (r ⊗ₜ w) =
      r ⊗ₜ presentedWeylToWeylLattice (isGenericQuantumParameter_laurentParameter _) w :=
  CentralBaseChange.map_tmul _ r w

theorem presentedWeylToWeylModule_one_tmul_presentedWeylHighestVector :
    presentedWeylToWeylModule D lam k
      (1 ⊗ₜ presentedWeylHighestVector D (FractionRing ℤ[T;T⁻¹]) lam) =
        weylModuleHighestVector D k lam := by
  rw [presentedWeylToWeylModule_tmul, presentedWeylToWeylLattice_presentedWeylHighestVector,
    weylModuleHighestVector_def]

/-- **`Δ(λ)` is a quotient of `k ⊗_A W_A(λ)`**, for every field `k` over `A`. -/
theorem presentedWeylToWeylModule_surjective :
    Function.Surjective (presentedWeylToWeylModule D lam k) :=
  CentralBaseChange.map_surjective k (presentedWeylToWeylLattice_surjective _)

/-- If `W_A(λ) → V_A(λ)` is an isomorphism, then so is `k ⊗_A W_A(λ) → Δ(λ)`, for every field `k`
over `A`. The hypothesis holds in the cases of
`presentedWeylToWeylLattice_bijective_of_coweight_eq_zero` and
`presentedWeylToWeylLattice_bijective_of_subsingleton`. -/
theorem presentedWeylToWeylModule_bijective
    (h : Function.Bijective (presentedWeylToWeylLattice (D := D) (lam := lam)
      (isGenericQuantumParameter_laurentParameter (FractionRing ℤ[T;T⁻¹])))) :
    Function.Bijective (presentedWeylToWeylModule D lam k) := by
  have hinv : CentralBaseChange.map k (LinearEquiv.ofBijective _ h).symm.toLinearMap ∘ₗ
      presentedWeylToWeylModule D lam k = LinearMap.id := by
    rw [presentedWeylToWeylModule, ← CentralBaseChange.map_comp, ← CentralBaseChange.map_id]
    exact congrArg (CentralBaseChange.map k) (LinearEquiv.ofBijective _ h).symm_comp
  exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun hinv),
    presentedWeylToWeylModule_surjective k⟩

end WeylModule

end TauCeti.QuantizedEnvelopingAlgebra
