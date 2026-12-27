/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.PresentedWeylModule
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.RankOne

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
simple root, when `A → K` is injective. The second is an isomorphism whenever the first one is for
`K = ℚ(v)`. That both are isomorphisms for every datum of finite type is not proved here.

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
local notation "dF[" i ", " n "]" => quantumDividedPower (v ^ D.symmetrizer i) (f D v i) n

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

/-! ### Weights orthogonal to the simple coroots -/

/-- If `⟨λ, hᵢ⟩ = 0` for every `i`, then `W_K(λ) = A v_λ`. -/
theorem span_presentedWeylHighestVector_of_coweight_eq_zero (h : ∀ i, D.coweight lam i = 0) :
    ℤ[T;T⁻¹] ∙ presentedWeylHighestVector D K lam = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_integralFormNegative_smul_presentedWeylHighestVector_eq w
  -- Every `x ∈ U_A⁻` acts on `v_λ` by a scalar.
  have key : ∃ (hx' : x ∈ 𝒰) (a : ℤ[T;T⁻¹]), (⟨x, hx'⟩ : 𝒰) • presentedWeylHighestVector D K lam =
      a • presentedWeylHighestVector D K lam := by
    refine integralFormNegative_induction (P := fun x => ∃ (hx' : x ∈ 𝒰) (a : ℤ[T;T⁻¹]),
      (⟨x, hx'⟩ : 𝒰) • presentedWeylHighestVector D K lam =
        a • presentedWeylHighestVector D K lam) (fun i n => ?_) (fun a => ?_) ?_ ?_ hx
    · refine ⟨quantumDividedPower_f_mem_integralForm i n, ?_⟩
      rcases n with _ | n
      · exact ⟨1, by
          rw [one_smul, show (⟨_, quantumDividedPower_f_mem_integralForm i 0⟩ : 𝒰) = 1 from
            Subtype.ext (by simp), one_smul]⟩
      · exact ⟨0, by
          rw [zero_smul, quantumDividedPower_f_smul_presentedWeylHighestVector (by
            rw [h i]; exact_mod_cast n.succ_pos)]⟩
    · exact ⟨Subalgebra.algebraMap_mem _ a, a, algebraMap_smul 𝒰 a _⟩
    · rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
      exact ⟨add_mem hx hy, a + b, by rw [add_smul, ← ha, ← hb, ← add_smul, AddMemClass.mk_add_mk]⟩
    · rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
      exact ⟨mul_mem hx hy, b * a, by
        rw [← MulMemClass.mk_mul_mk 𝒰 x y hx hy, mul_smul, hb, smul_comm, ha, mul_smul]⟩
  obtain ⟨_, a, ha⟩ := key
  exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩

/-- **`W_K(λ) ≃ V_A(λ)` if `⟨λ, hᵢ⟩ = 0` for every `i`** and `A → K` is injective. -/
theorem presentedWeylToWeylLattice_bijective_of_coweight_eq_zero [FaithfulSMul ℤ[T;T⁻¹] K]
    (h : ∀ i, D.coweight lam i = 0) :
    Function.Bijective (presentedWeylToWeylLattice (D := D) (lam := lam)
      (isGenericQuantumParameter_laurentParameter K)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun w hw => ?_, presentedWeylToWeylLattice_surjective _⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp
    ((span_presentedWeylHighestVector_of_coweight_eq_zero h).ge (Submodule.mem_top (x := w)))
  have ha : weylLatticeEquivOfCoweightEqZero D K h a = 0 := Subtype.ext (by
    simpa using congrArg Subtype.val hw)
  rw [(LinearEquiv.map_eq_zero_iff _).mp ha, zero_smul]

/-! ### Rank one -/

section RankOne

variable [Subsingleton ι] [FaithfulSMul ℤ[T;T⁻¹] K]

/-- In rank one, `W_K(λ)` is spanned over `A` by the vectors `Fᵢ^(n) v_λ`, when `A → K` is
injective. -/
theorem span_quantumDividedPower_f_smul_presentedWeylHighestVector (i : ι) :
    Submodule.span ℤ[T;T⁻¹] (Set.range fun n =>
      (⟨dF[i, n], quantumDividedPower_f_mem_integralForm i n⟩ : 𝒰) •
        presentedWeylHighestVector D K lam) = ⊤ := by
  refine eq_top_iff.mpr fun w _ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_integralFormNegative_smul_presentedWeylHighestVector_eq w
  let φ : integralFormNegative D K →ₗ[ℤ[T;T⁻¹]] PresentedWeylModule D K lam :=
    (LinearMap.toSpanSingleton 𝒰 _ (presentedWeylHighestVector D K lam)).restrictScalars _ ∘ₗ
      (Subalgebra.inclusion (integralFormNegative_le_integralForm D K)).toLinearMap
  have hφ (y : integralFormNegative D K) :
      φ y = (⟨y, integralFormNegative_le_integralForm D K y.property⟩ : 𝒰) •
        presentedWeylHighestVector D K lam := by
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply,
      AlgHom.toLinearMap_apply, Subalgebra.inclusion_mk]
  have h := Submodule.mem_map_of_mem (f := φ)
    ((integralFormNegativeBasis D K i).mem_span ⟨x, hx⟩)
  rw [Submodule.map_span, ← Set.range_comp] at h
  simpa only [Function.comp_def, integralFormNegativeBasis_apply, hφ] using h

/-- In rank one, with `⟨λ, hᵢ⟩ = n ≥ 0`, `W_K(λ)` is spanned over `A` by the vectors `Fᵢ^(j) v_λ`
with `0 ≤ j ≤ n`, when `A → K` is injective. -/
theorem span_fin_quantumDividedPower_f_smul_presentedWeylHighestVector (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    Submodule.span ℤ[T;T⁻¹] (Set.range fun j : Fin (n + 1) =>
      (⟨dF[i, j], quantumDividedPower_f_mem_integralForm i j⟩ : 𝒰) •
        presentedWeylHighestVector D K lam) = ⊤ := by
  rw [eq_top_iff, ← span_quantumDividedPower_f_smul_presentedWeylHighestVector i,
    Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  rcases lt_or_ge m (n + 1) with hm | hm
  · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
  · rw [SetLike.mem_coe]
    beta_reduce
    rw [quantumDividedPower_f_smul_presentedWeylHighestVector (by omega)]
    exact zero_mem _

/-- In rank one, with `⟨λ, hᵢ⟩ = n ≥ 0`, the map `W_K(λ) → V_A(λ)` carries `Fᵢ^(j) v_λ` with
`0 ≤ j ≤ n` to the basis vector `Fᵢ^(j) v_λ` of `V_A(λ)`. -/
theorem presentedWeylToWeylLattice_quantumDividedPower_f_smul (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) (j : Fin (n + 1)) :
    presentedWeylToWeylLattice (isGenericQuantumParameter_laurentParameter K)
      ((⟨dF[i, j], quantumDividedPower_f_mem_integralForm i j⟩ : 𝒰) •
        presentedWeylHighestVector D K lam) = weylLatticeModuleBasisOfSubsingleton i hn j := by
  rw [map_smul, presentedWeylToWeylLattice_presentedWeylHighestVector,
    weylLatticeModuleBasisOfSubsingleton_apply]

private theorem presentedWeylToWeylLattice_injective_of_coweight_eq_natCast (i : ι) {n : ℕ}
    (hn : D.coweight lam i = n) :
    Function.Injective (presentedWeylToWeylLattice (D := D) (lam := lam)
      (isGenericQuantumParameter_laurentParameter K)) := by
  -- The inverse sends the basis vector `Fᵢ^(j) v_λ` of `V_A(λ)` to `Fᵢ^(j) v_λ`.
  let g : weylLattice D K lam →ₗ[ℤ[T;T⁻¹]] PresentedWeylModule D K lam :=
    (weylLatticeModuleBasisOfSubsingleton i hn).constr ℕ fun j =>
      (⟨dF[i, j], quantumDividedPower_f_mem_integralForm i j⟩ : 𝒰) •
        presentedWeylHighestVector D K lam
  refine Function.LeftInverse.injective (g := g) fun w => ?_
  have hw := (span_fin_quantumDividedPower_f_smul_presentedWeylHighestVector i hn).ge
    (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    exact (congrArg g (presentedWeylToWeylLattice_quantumDividedPower_f_smul i hn j)).trans
      (Basis.constr_basis ..)
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [LinearMap.map_smul_of_tower, map_smul, hx]

/-- **`W_K(λ) ≃ V_A(λ)` for a datum with at most one simple root**, when `A → K` is injective. -/
theorem presentedWeylToWeylLattice_bijective_of_subsingleton :
    Function.Bijective (presentedWeylToWeylLattice (D := D) (lam := lam)
      (isGenericQuantumParameter_laurentParameter K)) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact presentedWeylToWeylLattice_bijective_of_coweight_eq_zero isEmptyElim
  refine ⟨?_, presentedWeylToWeylLattice_surjective _⟩
  by_cases hlam : D.IsDominant lam
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (D.isDominant_iff.mp hlam i)
    exact presentedWeylToWeylLattice_injective_of_coweight_eq_natCast i hn
  · have := subsingleton_presentedWeylModule_of_not_isDominant (K := K) hlam
    exact Function.injective_of_subsingleton _

end RankOne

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
  have hc : presentedWeylToWeylModule D lam k =
      (CentralBaseChange.congr k (LinearEquiv.ofBijective _ h)).toLinearMap := by
    refine LinearMap.ext fun w => ?_
    induction w using TensorProduct.inductionOn with
    | tmul r w => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [hc]
  exact LinearEquiv.bijective _

end WeylModule

end TauCeti.QuantizedEnvelopingAlgebra
