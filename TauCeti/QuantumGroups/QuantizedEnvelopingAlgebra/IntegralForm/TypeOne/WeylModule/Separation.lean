/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.NegativeBaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.TypeOne.WeylModule.Basic
import TauCeti.Algebra.Module.GradedModule.BaseChange
import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation

/-!
# Weyl modules separate the negative half of the specialized integral form

Let `A = ℤ[v, v⁻¹]`, let `R` be a commutative `A`-algebra, and let `U_A⁻` be the negative half of
the integral form of a quantized enveloping algebra. Let `V_A(λ) = U_A v_λ` be the Weyl lattices. If
there are finitely many simple roots, an element of `R ⊗_A U_A⁻` that kills the highest vectors
`1 ⊗ v_λ` of all `R ⊗_A V_A(λ)`, `λ` dominant, is zero. For a field `k` in place of `R` this says
that the Weyl modules `Δ(λ) = k ⊗_A V_A(λ)` separate the elements of `k ⊗_A U_A⁻`. The image of `v`
in `R` is an arbitrary unit, for instance a root of unity, and the Cartan datum need not be of
finite type.

This is the specialized form of the statement for the modules `V(λ)` over `ℚ(v)`, in
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Separation`. That statement gives the
injectivity of `U_A⁻ → ∏ V_A(λ)`, `x ↦ (x v_λ)`. Scalar extension does not preserve injections in
general, so this alone does not give the specialized statement. Instead, the component of degree
`-ν` of `x ∈ U_A⁻` depends only on `x v_λ` when `νᵢ ≤ ⟨λ, hᵢ⟩` for all `i`. So the projection of
`U_A⁻` to its part of degree `-ν` factors through the surjection `U_A⁻ → V_A(λ)`, `x ↦ x v_λ`, and
this factorization survives every extension of scalars.

## Main results

The following are in the namespace `TauCeti.QuantizedEnvelopingAlgebra`.

* `eq_zero_of_forall_smul_one_tmul_weylLatticeHighestVector_eq_zero`: over a commutative
  `A`-algebra `R`, the modules `R ⊗_A V_A(λ)` separate the elements of `R ⊗_A U_A⁻`.
* `exists_smul_one_tmul_weylLatticeHighestVector_ne_zero`: a nonzero element acts nontrivially on
  `1 ⊗ v_λ` for some dominant `λ`.
* `eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero`,
  `exists_smul_weylModuleHighestVector_ne_zero`: the same for the Weyl modules over a field.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 3, for the modules `V(λ)`.
-/

public section

open DirectSum LaurentPolynomial TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] {D : CartanDatum ι X Y}

local notation "K₀" => FractionRing ℤ[T;T⁻¹]
local notation "v" => laurentParameter (FractionRing ℤ[T;T⁻¹])

variable (D) in
/-- The part of `U_A⁻` of degree `β`, as a submodule of `U_A⁻`. -/
private noncomputable abbrev negativePiece (β : ι →₀ ℤ) :
    Submodule ℤ[T;T⁻¹] (integralFormNegative D K₀) :=
  (integralFormNegative D K₀).grading (fun β => (gradedPiece D v β).restrictScalars ℤ[T;T⁻¹]) β

/-! ### Factorization through the Weyl lattices -/

/-- If `x v_λ = 0`, the component of `x ∈ U_A⁻` of degree `β` is zero when `-βᵢ ≤ ⟨λ, hᵢ⟩` for all
`i`. -/
private theorem homogeneousComponent_eq_zero {lam : X} (hlam : D.IsDominant lam) {β : ι →₀ ℤ}
    (hβ : ∀ i, -β i ≤ D.coweight lam i) {x : integralFormNegative D K₀}
    (hx : negativeOrbit D K₀ lam x = 0) : homogeneousComponent (negativePiece D) β x = 0 := by
  rw [homogeneousComponent_apply]
  refine Subtype.ext ((Subalgebra.coe_decompose_grading _ _ x β).trans
    ((coe_decompose_restrictScalars (gradedPiece D v) _ β).trans ?_))
  rw [ZeroMemClass.coe_zero]
  by_cases h0 : β ≤ 0
  · obtain ⟨ν, rfl⟩ : ∃ ν : ι →₀ ℕ,
        -Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν = β := by
      refine ⟨(-β).mapRange Int.toNat Int.toNat_zero, Finsupp.ext fun i => ?_⟩
      have := h0 i
      simp_all
    obtain ⟨z, hz⟩ := exists_negativeHalf_eq_of_mem_integralFormNegative x.property
    have h1 : negativeHalf D v z • highestVector D v lam = 0 := by
      rw [hz, ← coe_negativeOrbit, hx, ZeroMemClass.coe_zero]
    rw [negativeHalf_smul_highestVector_eq_zero_iff (laurentParameter_ne_zero K₀) hlam] at h1
    rw [← hz, coe_decompose_negativeHalf, decompose_eq_zero_of_mem_integrableKernel h1 fun i => ?_,
      map_zero]
    have h2 := hβ i
    simp only [neg_apply, neg_neg, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange_apply, Nat.coe_castAddMonoidHom] at h2
    omega
  · have h := decompose_mem_integralFormNegativePiece D K₀ x.property β
    rwa [integralFormNegativePiece_eq_bot D K₀ h0, Submodule.mem_bot] at h

/-- The projection of `U_A⁻` to its part of degree `β` factors through `V_A(λ)`, when
`-βᵢ ≤ ⟨λ, hᵢ⟩` for all `i`. -/
private theorem exists_comp_negativeOrbit {lam : X} (hlam : D.IsDominant lam) {β : ι →₀ ℤ}
    (hβ : ∀ i, -β i ≤ D.coweight lam i) :
    ∃ r : weylLattice D K₀ lam →ₗ[ℤ[T;T⁻¹]] integralFormNegative D K₀,
      r ∘ₗ negativeOrbit D K₀ lam = homogeneousComponent (negativePiece D) β := by
  have h : LinearMap.ker (negativeOrbit D K₀ lam) ≤
      LinearMap.ker (homogeneousComponent (negativePiece D) β) := fun x hx =>
    LinearMap.mem_ker.2 (homogeneousComponent_eq_zero hlam hβ (LinearMap.mem_ker.1 hx))
  exact ((LinearMap.existsUnique_comp_eq_iff_ker_le (M' := weylLattice D K₀ lam)
    (homogeneousComponent (negativePiece D) β) (negativeOrbit D K₀ lam)
    (negativeOrbit_surjective D K₀ lam)).2 h).exists

/-! ### Separation over a commutative ring -/

section CommRing

attribute [local instance low] CentralBaseChange.module

variable {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R]

/-- The scalar extension of `U_A⁻ → V_A(λ)`, `x ↦ x v_λ`, is `u ↦ u (1 ⊗ v_λ)`. -/
theorem baseChange_negativeOrbit (lam : X) (u : NegativeBaseChange D R) :
    (negativeOrbit D K₀ lam).baseChange R u =
      negativeToForm D R R u • ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K₀ lam) := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, add_smul, hx, hy]
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, negativeOrbit_apply, negativeToForm_tmul,
      CentralBaseChange.tmul_smul_tmul, mul_one, Algebra.algebraMap_self_apply]

/-- **The modules `R ⊗_A V_A(λ)` separate the negative half**: for finitely many simple roots and a
commutative `A`-algebra `R`, an element of `R ⊗_A U_A⁻` that kills the highest vectors `1 ⊗ v_λ` of
all `R ⊗_A V_A(λ)`, `λ` dominant, is zero. -/
theorem eq_zero_of_forall_smul_one_tmul_weylLatticeHighestVector_eq_zero [Finite ι]
    {u : NegativeBaseChange D R} (hu : ∀ lam, D.IsDominant lam → negativeToForm D R R u •
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K₀ lam) = 0) : u = 0 := by
  refine homogeneousComponent_ext (fun β => (negativePiece D β).baseChange R) fun β => ?_
  obtain ⟨lam, hlam⟩ := D.exists_forall_le_coweight (β.mapRange Int.natAbs Int.natAbs_zero).degree
  have hdom : D.IsDominant lam := D.isDominant_iff.2 fun i => (Int.natCast_nonneg _).trans (hlam i)
  obtain ⟨r, hr⟩ := exists_comp_negativeOrbit hdom (β := β) fun i => by
    have h1 := Finsupp.le_degree i (β.mapRange Int.natAbs Int.natAbs_zero)
    have h2 := hlam i
    rw [Finsupp.mapRange_apply] at h1
    omega
  rw [map_zero, homogeneousComponent_baseChange, ← hr, LinearMap.baseChange_comp,
    LinearMap.comp_apply, baseChange_negativeOrbit, hu lam hdom, map_zero]

/-- For finitely many simple roots and a commutative `A`-algebra `R`, a nonzero element of
`R ⊗_A U_A⁻` acts nontrivially on the highest vector `1 ⊗ v_λ` of `R ⊗_A V_A(λ)` for some
dominant `λ`. -/
theorem exists_smul_one_tmul_weylLatticeHighestVector_ne_zero [Finite ι]
    {u : NegativeBaseChange D R} (hu : u ≠ 0) : ∃ lam, D.IsDominant lam ∧ negativeToForm D R R u •
      ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] weylLatticeHighestVector D K₀ lam) ≠ 0 := by
  by_contra! h
  exact hu (eq_zero_of_forall_smul_one_tmul_weylLatticeHighestVector_eq_zero h)

end CommRing

/-! ### Weyl modules -/

variable {k : Type*} [Field k] [Algebra ℤ[T;T⁻¹] k]

/-- **Weyl modules separate the negative half**: for finitely many simple roots, an element of
`k ⊗_A U_A⁻` that kills the highest vectors of all Weyl modules `Δ(λ)`, `λ` dominant, is zero. The
field `k` and the image `q ∈ kˣ` of `v` are arbitrary. -/
theorem eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero [Finite ι]
    {u : NegativeBaseChange D k} (hu : ∀ lam, D.IsDominant lam →
      negativeToForm D k k u • weylModuleHighestVector D k lam = 0) : u = 0 :=
  eq_zero_of_forall_smul_one_tmul_weylLatticeHighestVector_eq_zero fun lam hlam => by
    rw [← weylModuleHighestVector_def]
    exact hu lam hlam

/-- For finitely many simple roots, a nonzero element of `k ⊗_A U_A⁻` acts nontrivially on the
highest vector of the Weyl module `Δ(λ)` for some dominant `λ`. -/
theorem exists_smul_weylModuleHighestVector_ne_zero [Finite ι] {u : NegativeBaseChange D k}
    (hu : u ≠ 0) : ∃ lam, D.IsDominant lam ∧
      negativeToForm D k k u • weylModuleHighestVector D k lam ≠ 0 := by
  by_contra! h
  exact hu (eq_zero_of_forall_smul_weylModuleHighestVector_eq_zero h)

end TauCeti.QuantizedEnvelopingAlgebra
