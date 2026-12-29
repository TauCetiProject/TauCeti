/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.NegativeBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
import TauCeti.LinearAlgebra.LinearMap.Factorization
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# Weyl modules separate the negative half of the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `k` be a field with an `A`-algebra structure, and let `U_A⁻` be the
negative half of the integral form of a quantized enveloping algebra. If there are finitely many
simple roots, an element of `k ⊗_A U_A⁻` that kills the highest vectors of all Weyl modules `Δ(λ)`,
`λ` dominant, is zero. The image `q ∈ kˣ` of `v` is arbitrary, for instance a root of unity, and the
Cartan datum need not be of finite type.

This is the specialized form of the statement for the modules `V(λ)` over `ℚ(v)`, in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation`. It does not follow from that
statement by extension of scalars, as injectivity of `U_A⁻ → ∏ V_A(λ)` need not survive it. Instead,
the component of degree `-ν` of `x ∈ U_A⁻` depends only on `x v_λ` when `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`.
So the projection of `U_A⁻` to its part of degree `-ν` factors through the surjection
`U_A⁻ → V_A(λ)`, `x ↦ x v_λ`, and this factorization survives every extension of scalars.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero`: the
  Weyl modules separate the elements of `k ⊗_A U_A⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_smul_weylModuleHighestVector_ne_zero`: a nonzero
  element acts nontrivially on the highest vector of some `Δ(λ)`, `λ` dominant.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3, for the modules `V(λ)`.
-/

public section

open DirectSum LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

local notation "A" => ℤ[T;T⁻¹]
local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter (FractionRing ℤ[T;T⁻¹])
local notation "H" => Half (cartanBraiding D v) (cartanBraiding_symm D v)
local notation "ℋ" => halfGradedPiece (cartanBraiding D v) (cartanBraiding_symm D v)

/-! ### The projections of `U_A⁻` to its parts of given degree -/

private theorem exists_negativeHalf_eq (x : integralFormNegative D K₀) :
    ∃ z : H, negativeHalf D v z = x := by
  have h := integralFormNegative_le_adjoin_f D K₀ x.property
  rw [Subalgebra.mem_restrictScalars, ← range_negativeHalf] at h
  exact h

/-- The degree `-ν`, for `ν ∈ Q⁺`. -/
private noncomputable def negDegree (ν : ι →₀ ℕ) : ι →₀ ℤ :=
  -Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν

omit [DecidableEq ι] in
private theorem negDegree_injective : Function.Injective (negDegree (ι := ι)) := fun _ _ h =>
  Finsupp.mapRange_injective _ (map_zero _) Nat.cast_injective (neg_injective h)

private theorem decompose_negativeHalf (z : H) (ν : ι →₀ ℕ) :
    (decompose (gradedPiece D v) (negativeHalf D v z) (negDegree ν) :
      QuantizedEnvelopingAlgebra D v) = negativeHalf D v (decompose ℋ z ν) :=
  (DirectSum.map_decompose_shift ℋ (gradedPiece D v) (negativeHalf D v).toAddMonoidHom
    negDegree negDegree_injective (fun _ _ hy => negativeHalf_mem_gradedPiece hy) ν z).symm

variable (D) in
/-- The projection of `U_A⁻` to its part of degree `-ν`. -/
private noncomputable def negativeProj (ν : ι →₀ ℕ) :
    integralFormNegative D K₀ →ₗ[A] integralFormNegative D K₀ :=
  (((GradedAlgebra.proj (gradedPiece D v) (negDegree ν)).restrictScalars A).comp
    (integralFormNegative D K₀).val.toLinearMap).codRestrict
      (Subalgebra.toSubmodule (integralFormNegative D K₀)) fun x =>
        (mem_integralFormNegativePiece.1
          (decompose_mem_integralFormNegativePiece D K₀ x.property (negDegree ν))).1

private theorem coe_negativeProj {x : integralFormNegative D K₀} {z : H}
    (hz : negativeHalf D v z = x) (ν : ι →₀ ℕ) :
    (negativeProj D ν x : QuantizedEnvelopingAlgebra D v) = negativeHalf D v (decompose ℋ z ν) := by
  rw [← decompose_negativeHalf, hz]
  rfl

/-- An element of `U_A⁻` is the sum of its projections. -/
private theorem exists_sum_negativeProj (x : integralFormNegative D K₀) :
    ∃ S : Finset (ι →₀ ℕ), ∀ T, S ⊆ T → ∑ ν ∈ T, negativeProj D ν x = x := by
  classical
  obtain ⟨z, hz⟩ := exists_negativeHalf_eq x
  refine ⟨(decompose ℋ z).support, fun T hT => Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl fun ν _ => coe_negativeProj hz ν,
    ← map_sum, ← hz, ← Finset.sum_subset hT fun ν _ hν => ?_, sum_support_decompose]
  rw [DFinsupp.notMem_support_iff.1 hν, Submodule.coe_zero]

/-! ### Factorization through the Weyl lattices -/

variable (D) in
/-- The map `U_A⁻ → V_A(λ)`, `x ↦ x v_λ`. -/
private noncomputable def negativeOrbit (lam : X) :
    integralFormNegative D K₀ →ₗ[A] weylLattice D K₀ lam :=
  ((LinearMap.toSpanSingleton (integralForm D K₀) (weylLattice D K₀ lam)
    (weylLatticeHighestVector D K₀ lam)).restrictScalars A).comp
      (Subalgebra.inclusion (integralFormNegative_le_integralForm D K₀)).toLinearMap

private theorem coe_negativeOrbit (lam : X) (x : integralFormNegative D K₀) :
    (negativeOrbit D lam x : IrreducibleIntegrable D v lam) =
      (x : QuantizedEnvelopingAlgebra D v) • highestVector D v lam := by
  rw [negativeOrbit, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, Submodule.coe_smul, coe_weylLatticeHighestVector,
    Subalgebra.smul_def, AlgHom.toLinearMap_apply, Subalgebra.coe_inclusion]

private theorem negativeOrbit_surjective (lam : X) : Function.Surjective (negativeOrbit D lam) := by
  intro w
  obtain ⟨x, hx, h⟩ := mem_weylLattice_iff_negative.1 w.property
  exact ⟨⟨x, hx⟩, Subtype.ext ((coe_negativeOrbit lam _).trans h)⟩

private theorem negativeProj_eq_zero {lam : X} (hlam : D.IsDominant lam) {ν : ι →₀ ℕ}
    (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) {x : integralFormNegative D K₀}
    (hx : negativeOrbit D lam x = 0) : negativeProj D ν x = 0 := by
  obtain ⟨z, hz⟩ := exists_negativeHalf_eq x
  have h1 : negativeHalf D v z • highestVector D v lam = 0 := by
    rw [hz, ← coe_negativeOrbit, hx, ZeroMemClass.coe_zero]
  rw [negativeHalf_smul_highestVector_eq_zero_iff (laurentParameter_ne_zero K₀) hlam] at h1
  have h2 : (decompose ℋ z ν : H) = 0 :=
    decompose_eq_zero_of_mem_integrableKernel h1 fun i => by have := hν i; omega
  refine Subtype.ext ?_
  rw [coe_negativeProj hz, h2, map_zero, ZeroMemClass.coe_zero]

/-- The projection to degree `-ν` factors through `V_A(λ)`, when `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`. -/
private theorem exists_comp_negativeOrbit {lam : X} (hlam : D.IsDominant lam) {ν : ι →₀ ℕ}
    (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) :
    ∃ r : weylLattice D K₀ lam →ₗ[A] integralFormNegative D K₀,
      r ∘ₗ negativeOrbit D lam = negativeProj D ν := by
  refine (LinearMap.exists_comp_eq_iff_factorsThrough (negativeOrbit_surjective lam)).2
    fun x y hxy => ?_
  have h : negativeProj D ν (x - y) = 0 :=
    negativeProj_eq_zero hlam hν (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at h

/-! ### Weyl modules -/

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

private theorem baseChange_negativeOrbit (lam : X) (u : NegativeBaseChange D k) :
    (negativeOrbit D lam).baseChange k u =
      negativeToForm D k k u • weylModuleHighestVector D k lam := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, negativeToForm_tmul, weylModuleHighestVector_def,
      CentralBaseChange.tmul_smul_tmul, mul_one]
    rfl

/-- An element of `k ⊗_A U_A⁻` is the sum of its projections. -/
private theorem exists_sum_baseChange_negativeProj (u : NegativeBaseChange D k) :
    ∃ S : Finset (ι →₀ ℕ), ∀ T, S ⊆ T → ∑ ν ∈ T, (negativeProj D ν).baseChange k u = u := by
  classical
  induction u using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨S, hS⟩ := hx
    obtain ⟨S', hS'⟩ := hy
    refine ⟨S ∪ S', fun T hT => ?_⟩
    simp_rw [map_add]
    rw [Finset.sum_add_distrib, hS T (Finset.union_subset_left hT),
      hS' T (Finset.union_subset_right hT)]
  | tmul r x =>
    obtain ⟨S, hS⟩ := exists_sum_negativeProj x
    refine ⟨S, fun T hT => ?_⟩
    simp_rw [LinearMap.baseChange_tmul]
    rw [← TensorProduct.tmul_sum, hS T hT]

/-- **Weyl modules separate the negative half**: for finitely many simple roots, an element of
`k ⊗_A U_A⁻` that kills the highest vectors of all Weyl modules `Δ(λ)`, `λ` dominant, is zero. The
field `k` and the image `q ∈ kˣ` of `v` are arbitrary. -/
theorem eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero [Finite ι]
    {u : NegativeBaseChange D k} (hu : ∀ lam, D.IsDominant lam →
      negativeToForm D k k u • weylModuleHighestVector D k lam = 0) : u = 0 := by
  obtain ⟨S, hS⟩ := exists_sum_baseChange_negativeProj u
  rw [← hS S subset_rfl]
  refine Finset.sum_eq_zero fun ν _ => ?_
  obtain ⟨lam, hlam⟩ := D.exists_forall_le_coweight ν.degree
  have hdom : D.IsDominant lam := D.isDominant_iff.2 fun i => (Int.natCast_nonneg _).trans (hlam i)
  obtain ⟨r, hr⟩ := exists_comp_negativeOrbit hdom (ν := ν) fun i =>
    le_trans (by exact_mod_cast Finsupp.le_degree i ν) (hlam i)
  rw [← hr, LinearMap.baseChange_comp, LinearMap.comp_apply, baseChange_negativeOrbit,
    hu lam hdom, map_zero]

/-- For finitely many simple roots, a nonzero element of `k ⊗_A U_A⁻` acts nontrivially on the
highest vector of the Weyl module `Δ(λ)` for some dominant `λ`. -/
theorem exists_smul_weylModuleHighestVector_ne_zero [Finite ι] {u : NegativeBaseChange D k}
    (hu : u ≠ 0) : ∃ lam, D.IsDominant lam ∧
      negativeToForm D k k u • weylModuleHighestVector D k lam ≠ 0 := by
  by_contra! h
  exact hu (eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero h)

end TauCeti.QuantizedEnvelopingAlgebra
