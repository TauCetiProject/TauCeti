/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic
import Mathlib.Algebra.CharP.Algebra
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.LinearAlgebra.ExteriorAlgebra.Polynomial

/-!
# The exterior algebra on Milnor's primitive elements

Let `p` be an odd prime. The Steenrod algebra at `p` contains the elements `Q₀ = β` and
`Qₖ₊₁ = P^(p^k) Qₖ - Qₖ P^(p^k)`, which generate an exterior algebra. This file constructs the
exterior algebra `E = Λ(Q₀, Q₁, …)` over `𝔽_p` directly (`TauCeti.MilnorExterior`), with the
operators `P^i` on it (`TauCeti.MilnorExterior.reducedPower`) which satisfy the Cartan formula and

* `P^i(Qₖ) = Qₖ` for `i = 0`, `P^i(Qₖ) = Qₖ₊₁` for `i = p ^ k`, and `P^i(Qₖ) = 0` otherwise.

They satisfy the Adem relations. It follows that the Steenrod algebra acts on `E ⊗ B` whenever `B`
is an `𝔽_p`-algebra with elements `T₀ = 1, T₁, T₂, …` satisfying the Adem relations for reduced
powers: `β` acts as the multiplication by `Q₀`, and `P^i` as `∑ P^a ⊗ (T_b · )` over `a + b = i`
(`TauCeti.MilnorExterior.tensorAction`). The construction uses only the defining relations of the
Steenrod algebra, so the action can be used to show that elements of it are linearly independent.

The relations `P^i Qₖ = Qₖ P^i + Qₖ₊₁ P^(i - p^k)` between the operators on `E ⊗ B`, for the
multiplications by `Qₖ`, are `TauCeti.MilnorExterior.tensorReducedPower_primitive_mul`. The relation
for `P^(i + 1) β P^j` follows from them and the Adem relations for `P^i P^j`.

## Main definitions

* `TauCeti.MilnorExterior`: the exterior algebra `Λ(Q₀, Q₁, …)`.
* `TauCeti.MilnorExterior.primitive`: the generators `Qₖ`.
* `TauCeti.MilnorExterior.basis`: the basis of products of distinct generators.
* `TauCeti.MilnorExterior.totalPower`, `TauCeti.MilnorExterior.reducedPower`: the operators `P^i`
  and their generating function.
* `TauCeti.MilnorExterior.tensorAction`: the action of the Steenrod algebra on `E ⊗ B`.

## Main results

* `TauCeti.MilnorExterior.reducedPower_mul`: the Cartan formula.
* `TauCeti.MilnorExterior.isAdemFamily_reducedPower_reducedPower`: the Adem relations.
* `TauCeti.MilnorExterior.isAdemFamily_tensorReducedPower_mul_tensorReducedPower`: the Adem
  relations on `E ⊗ B`.

## References

* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171, §6.
* S. R. Bullett and I. G. Macdonald, *On the Adem relations*, Topology 21 (1982), 329–332.
-/

public section

open Finset Polynomial
open scoped TensorProduct

namespace TauCeti

variable (p : ℕ)

/-- The exterior algebra `Λ(Q₀, Q₁, …)` over `𝔽_p` on Milnor's primitive elements. -/
abbrev MilnorExterior : Type := ExteriorAlgebra (ZMod p) (ℕ →₀ ZMod p)

namespace MilnorExterior

/-- The generator `Qₖ` of the exterior algebra `Λ(Q₀, Q₁, …)`. -/
noncomputable def primitive (k : ℕ) : MilnorExterior p :=
  ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1)

variable {p}

/-- The generator `Qₖ` is the vector `single k 1` of the module `ℕ →₀ 𝔽_p`. -/
theorem primitive_def (k : ℕ) :
    primitive p k = ExteriorAlgebra.ι (ZMod p) (Finsupp.single k 1) := (rfl)

@[simp]
theorem primitive_mul_self (k : ℕ) : primitive p k * primitive p k = 0 := by
  rw [primitive_def, ExteriorAlgebra.ι_sq_zero]

/-- The generators `Qₖ` anticommute. -/
theorem primitive_mul_add_mul (k l : ℕ) :
    primitive p k * primitive p l + primitive p l * primitive p k = 0 := by
  rw [primitive_def, primitive_def, ExteriorAlgebra.ι_add_mul_swap]

/-- Induction on elements of `Λ(Q₀, Q₁, …)`, as sums of products of the generators. -/
@[elab_as_elim]
theorem induction {P : MilnorExterior p → Prop} (one : P 1)
    (primitive : ∀ k, P (primitive p k)) (smul : ∀ (a : ZMod p) x, P x → P (a • x))
    (mul : ∀ x y, P x → P y → P (x * y)) (add : ∀ x y, P x → P y → P (x + y))
    (x : MilnorExterior p) : P x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simpa [Algebra.algebraMap_eq_smul_one] using smul r 1 one
  | ι v =>
    induction v using Finsupp.induction_linear with
    | zero => simpa using smul 0 1 one
    | add v w hv hw => simpa using add _ _ hv hw
    | single k a =>
      have := smul a _ (primitive k)
      rwa [primitive_def, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] at this
  | mul x y hx hy => exact mul x y hx hy
  | add x y hx hy => exact add x y hx hy

/-! ### Products of the generators -/

variable (p) in
/-- The basis of `Λ(Q₀, Q₁, …)` whose vector for `s = {s₁ < ⋯ < sₘ}` is `Q_{s₁} ⋯ Q_{sₘ}`. -/
noncomputable def basis : Module.Basis (Finset ℕ) (ZMod p) (MilnorExterior p) :=
  (Finsupp.basisSingleOne (R := ZMod p)).ExteriorAlgebra

/-- The vector of the basis for `s = {s₁ < ⋯ < sₘ}` is `Q_{s₁} ⋯ Q_{sₘ}`. -/
theorem basis_apply (s : Finset ℕ) : basis p s = (s.sort.map (primitive p)).prod := by
  rw [basis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
    ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map, ← s.listMap_orderEmbOfFin_finRange rfl,
    List.map_map]
  simp [Function.comp_def, primitive_def, Set.powersetCard.ofFinEmbEquiv_symm_apply]

/-- The coordinates of `1`. -/
theorem basis_repr_one (s : Finset ℕ) :
    (basis p).repr 1 s = if s = ∅ then 1 else 0 := by
  have h : basis p ∅ = 1 := by simp [basis_apply]
  rw [← h, Module.Basis.repr_self, Finsupp.single_apply]

/-- Up to sign, multiplication by `Qₖ` moves the coordinate at `s` to `s ∪ {k}` if `k ∉ s`. -/
theorem basis_repr_primitive_mul (k : ℕ) (x : MilnorExterior p) (s : Finset ℕ) :
    ∃ u : ℤˣ, (basis p).repr (primitive p k * x) s =
      if k ∈ s then u • (basis p).repr x (s.erase k) else 0 := by
  have := (Finsupp.basisSingleOne (R := ZMod p)).exteriorAlgebra_repr_ι_mul k x s
  rw [Finsupp.coe_basisSingleOne, ← primitive_def] at this
  exact ⟨_, this⟩

/-- A product `Q_{l₁} ⋯ Q_{lₘ}` has nonzero coordinates only at sets with the sum `l₁ + ⋯ + lₘ`. -/
theorem basis_repr_prod_primitive_eq_zero {l : List ℕ} {s : Finset ℕ} (h : l.sum ≠ ∑ i ∈ s, i) :
    (basis p).repr (l.map (primitive p)).prod s = 0 := by
  induction l generalizing s with
  | nil =>
    rw [List.map_nil, List.prod_nil, basis_repr_one, ite_eq_right]
    rintro rfl
    simp at h
  | cons k l ih =>
    obtain ⟨u, hu⟩ := basis_repr_primitive_mul (p := p) k (l.map (primitive p)).prod s
    rw [List.map_cons, List.prod_cons, hu]
    split_ifs with hk
    · rw [ih, smul_zero]
      rw [List.sum_cons, ← add_sum_erase _ _ hk] at h
      simpa using h
    · rfl

/-- A product of distinct generators is a vector of the basis up to sign. -/
theorem basis_repr_prod_primitive {l : List ℕ} (hl : l.Nodup) (s : Finset ℕ) :
    ∃ u : ℤˣ,
      (basis p).repr (l.map (primitive p)).prod s = if s = l.toFinset then (u : ℤ) else 0 := by
  induction l generalizing s with
  | nil => exact ⟨1, by rw [List.map_nil, List.prod_nil, basis_repr_one]; split_ifs <;> simp_all⟩
  | cons k l ih =>
    obtain ⟨hk, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨u, hu⟩ := basis_repr_primitive_mul (p := p) k (l.map (primitive p)).prod s
    obtain ⟨v, hv⟩ := ih hl (s.erase k)
    refine ⟨u * v, ?_⟩
    rw [List.map_cons, List.prod_cons, hu, hv]
    have : k ∉ l.toFinset := by simpa using hk
    have hs : k ∈ s ∧ s.erase k = l.toFinset ↔ s = (k :: l).toFinset := by
      rw [List.toFinset_cons]
      constructor
      · rintro ⟨h, h'⟩
        rw [← h', insert_erase h]
      · rintro rfl
        exact ⟨mem_insert_self _ _, erase_insert this⟩
    simp only [← hs, ite_and]
    split_ifs <;> simp [Units.smul_def]

/-! ### The reduced powers -/

variable (p) in
/-- The total reduced power on `Λ(Q₀, Q₁, …)`, the homomorphism `Qₖ ↦ Qₖ + Qₖ₊₁ X ^ p ^ k`. Its
coefficient at `X ^ i` is `P^i`. -/
noncomputable def totalPower : MilnorExterior p →ₐ[ZMod p] (MilnorExterior p)[X] :=
  ExteriorAlgebra.lift (ZMod p) ⟨Finsupp.linearCombination (ZMod p) fun k ↦
    C (primitive p k) + C (primitive p (k + 1)) * X ^ p ^ k, fun v ↦
      ExteriorAlgebra.polynomial_mul_self_eq_zero fun i ↦ by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v w hv hw => simpa using add_mem hv hw
        | single k a =>
          simp only [primitive_def, Finsupp.linearCombination_single,
            AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_add, coeff_C, coeff_C_mul_X_pow]
          refine Submodule.smul_mem _ _ (add_mem ?_ ?_) <;> split_ifs <;> simp⟩

@[simp]
theorem totalPower_primitive (k : ℕ) : totalPower p (primitive p k) =
    C (primitive p k) + C (primitive p (k + 1)) * X ^ p ^ k := by
  simp [totalPower, primitive_def]

variable (p) in
/-- The reduced power `P^i` on `Λ(Q₀, Q₁, …)`. -/
noncomputable def reducedPower (i : ℕ) : MilnorExterior p →ₗ[ZMod p] MilnorExterior p :=
  (lcoeff (MilnorExterior p) i).restrictScalars (ZMod p) ∘ₗ (totalPower p).toLinearMap

/-- `P^i` is a coefficient of the total reduced power. -/
theorem reducedPower_apply (i : ℕ) (x : MilnorExterior p) :
    reducedPower p i x = (totalPower p x).coeff i := (rfl)

/-- **The Cartan formula** `P^i(x y) = ∑ P^a(x) P^b(y)`, over `a + b = i`. -/
theorem reducedPower_mul (i : ℕ) (x y : MilnorExterior p) :
    reducedPower p i (x * y) =
      ∑ ij ∈ antidiagonal i, reducedPower p ij.1 x * reducedPower p ij.2 y := by
  simp only [reducedPower_apply, map_mul, coeff_mul]

@[simp]
theorem reducedPower_one (i : ℕ) : reducedPower p i 1 = if i = 0 then 1 else 0 := by
  simp [reducedPower_apply, coeff_one]

/-- The Cartan formula for a product with a generator:
`P^i(Qₖ x) = Qₖ P^i(x) + Qₖ₊₁ P^(i - p^k)(x)`, where the second term is absent for `i < p ^ k`. -/
theorem reducedPower_primitive_mul (i k : ℕ) (x : MilnorExterior p) :
    reducedPower p i (primitive p k * x) = primitive p k * reducedPower p i x +
      if p ^ k ≤ i then primitive p (k + 1) * reducedPower p (i - p ^ k) x else 0 := by
  simp only [reducedPower_apply, map_mul, totalPower_primitive, add_mul, coeff_add, coeff_C_mul,
    mul_assoc, X_pow_mul, coeff_mul_X_pow']
  split_ifs <;> simp

/-- The reduced powers of the generators: `P^0(Qₖ) = Qₖ`, `P^(p^k)(Qₖ) = Qₖ₊₁`, and `P^i(Qₖ) = 0`
otherwise. -/
theorem reducedPower_primitive [NeZero p] (i k : ℕ) :
    reducedPower p i (primitive p k) =
      if i = 0 then primitive p k else if i = p ^ k then primitive p (k + 1) else 0 := by
  rw [reducedPower_apply, totalPower_primitive, coeff_add, coeff_C, coeff_C_mul_X_pow]
  have : p ^ k ≠ 0 := NeZero.ne _
  split_ifs <;> simp_all

@[simp]
theorem reducedPower_zero [NeZero p] : reducedPower p 0 = .id := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using induction with
  | one => simp
  | primitive k => simp [reducedPower_primitive]
  | smul a x hx => simp_all
  | mul x y hx hy => simp_all [reducedPower_mul]
  | add x y hx hy => simp_all

private theorem isAdemFamily_reducedPower_reducedPower_primitive [Fact p.Prime] (k : ℕ) :
    IsAdemFamily p fun i j ↦ reducedPower p i (reducedPower p j (primitive p k)) := by
  -- The sum is a polynomial in `X + Y` and `X ^ p Y`.
  have h {f : (ZMod p)[X][X]} (hf : f ∈ Algebra.adjoin (ZMod p) {X + C X, X ^ p * C X})
      (x : MilnorExterior p) := (isAdemFamily_coeff_coeff_of_mem_adjoin hf).map
    (LinearMap.toSpanSingleton (ZMod p) _ x).toAddMonoidHom
  have h₁ := Algebra.subset_adjoin (R := ZMod p) (s := {X + C X, X ^ p * C (X : (ZMod p)[X])})
    (Set.mem_insert _ _)
  have h₂ := Algebra.subset_adjoin (R := ZMod p) (s := {X + C X, X ^ p * C (X : (ZMod p)[X])})
    (Set.mem_insert_of_mem _ rfl)
  have key := ((h (one_mem _) (primitive p k)).add
    (h (pow_mem h₁ (p ^ k)) (primitive p (k + 1)))).add
    (h (pow_mem h₂ (p ^ k)) (primitive p (k + 2)))
  have hk' : p ^ (k + 1) ≠ 0 := NeZero.ne _
  have hkk : p ^ k ≠ p ^ (k + 1) :=
    (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt k.lt_succ_self).ne
  have e₁ : (X + C X : (ZMod p)[X][X]) ^ p ^ k = X ^ p ^ k + C (X ^ p ^ k) := by
    rw [add_pow_char_pow, C_pow]
  have e₂ : (X ^ p * C X : (ZMod p)[X][X]) ^ p ^ k = C (X ^ p ^ k) * X ^ p ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, ← C_pow, pow_succ', mul_comm]
  convert key using 3 with i j
  simp only [e₁, e₂, reducedPower_primitive, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C,
    coeff_one, LinearMap.toAddMonoidHom_coe, LinearMap.toSpanSingleton_apply]
  by_cases hj : j = 0 <;> by_cases hj' : j = p ^ k <;> by_cases hi : i = 0 <;>
    by_cases hi' : i = p ^ k <;> by_cases hi'' : i = p ^ (k + 1) <;>
      simp_all [reducedPower_primitive, coeff_X_pow, coeff_one]

/-- **The Adem relations** for the reduced powers on `Λ(Q₀, Q₁, …)`. -/
theorem isAdemFamily_reducedPower_reducedPower [Fact p.Prime] (x : MilnorExterior p) :
    IsAdemFamily p fun i j ↦ reducedPower p i (reducedPower p j x) := by
  induction x using induction with
  | one =>
    convert (isAdemFamily_ite_mul_ite p (MilnorExterior p)) using 3 with i j
    by_cases hj : j = 0 <;> simp [hj]
  | primitive k => exact isAdemFamily_reducedPower_reducedPower_primitive k
  | smul a x hx => simpa using hx.map (DistribSMul.toAddMonoidHom (MilnorExterior p) a)
  | mul x y hx hy =>
    convert hx.sum_antidiagonal_apply hy (LinearMap.mul (ZMod p) (MilnorExterior p)) using 3
      with i j
    simp only [reducedPower_mul, map_sum, LinearMap.mul_apply']
    exact sum_comm
  | add x y hx hy => simpa only [map_add] using hx.add hy

/-! ### The action of the Steenrod algebra on a tensor product -/

section Tensor

variable {B : Type*} [Ring B] [Algebra (ZMod p) B] (T : ℕ → B)

/-- The operator `P^i` on `Λ(Q₀, Q₁, …) ⊗ B`, for an algebra `B` with elements `T₀, T₁, …`. It is
the sum of `P^a ⊗ (T_b · )` over `a + b = i`. -/
noncomputable def tensorReducedPower (i : ℕ) :
    Module.End (ZMod p) (MilnorExterior p ⊗[ZMod p] B) :=
  ∑ ij ∈ antidiagonal i,
    TensorProduct.map (reducedPower p ij.1) (LinearMap.mulLeft (ZMod p) (T ij.2))

@[simp]
theorem tensorReducedPower_tmul (i : ℕ) (x : MilnorExterior p) (y : B) :
    tensorReducedPower T i (x ⊗ₜ y) =
      ∑ ij ∈ antidiagonal i, reducedPower p ij.1 x ⊗ₜ[ZMod p] (T ij.2 * y) := by
  simp [tensorReducedPower]

/-- The commutation relation `P^i Qₖ = Qₖ P^i + Qₖ₊₁ P^(i - p^k)` between operators on
`Λ(Q₀, Q₁, …) ⊗ B`, where the second term is absent for `i < p ^ k`. -/
theorem tensorReducedPower_primitive_mul (i k : ℕ) (z : MilnorExterior p ⊗[ZMod p] B) :
    tensorReducedPower T i ((LinearMap.mulLeft (ZMod p) (primitive p k)).rTensor B z) =
      (LinearMap.mulLeft (ZMod p) (primitive p k)).rTensor B (tensorReducedPower T i z) +
        if p ^ k ≤ i then (LinearMap.mulLeft (ZMod p) (primitive p (k + 1))).rTensor B
          (tensorReducedPower T (i - p ^ k) z) else 0 := by
  induction z with
  | add z w hz hw =>
    simp only [map_add, hz, hw]
    split_ifs <;> abel
  | tmul x y =>
    simp only [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, tensorReducedPower_tmul,
      reducedPower_primitive_mul, TensorProduct.add_tmul, sum_add_distrib, map_sum]
    congr 1
    split_ifs with h
    · rw [← sum_filter_add_sum_filter_not _ (fun ij : ℕ × ℕ ↦ p ^ k ≤ ij.1),
        Nat.antidiagonal_filter_le_fst_of_le h, sum_map, sum_eq_zero (s := {x ∈ _ | ¬ _}), add_zero]
      · simp
      · intro ij hij
        rw [ite_eq_right (mem_filter.1 hij).2, TensorProduct.zero_tmul]
    · refine sum_eq_zero fun ij hij ↦ ?_
      have := mem_antidiagonal.1 hij
      rw [ite_eq_right (by lia), TensorProduct.zero_tmul]

/-- **The Adem relations** for the operators `P^i` on `Λ(Q₀, Q₁, …) ⊗ B`, if they hold for the
elements `Tᵢ` of `B`. -/
theorem isAdemFamily_tensorReducedPower_mul_tensorReducedPower [Fact p.Prime] {T : ℕ → B}
    (hT : IsAdemFamily p fun i j ↦ T i * T j) :
    IsAdemFamily p fun i j ↦ (tensorReducedPower T i * tensorReducedPower T j :
      Module.End (ZMod p) (MilnorExterior p ⊗[ZMod p] B)) :=
  .of_forall_apply fun z ↦ by
    induction z with
    | add z w hz hw => simpa only [map_add] using hz.add hw
    | tmul x y =>
      convert (isAdemFamily_reducedPower_reducedPower x).sum_antidiagonal_apply
        (hT.map (AddMonoidHom.mulRight y)) (TensorProduct.mk (ZMod p) _ B) using 3 with i j
      simp only [mul_apply_eq_comp, tensorReducedPower_tmul, map_sum, mul_assoc,
        AddMonoidHom.coe_mulRight, TensorProduct.mk_apply]
      exact sum_comm

variable [Fact p.Prime] {T} (hT₀ : T 0 = 1) (hT : IsAdemFamily p fun i j ↦ T i * T j)

/-- The action of the Steenrod algebra at an odd prime `p` on `Λ(Q₀, Q₁, …) ⊗ B`, where `B` is an
algebra with elements `T₀ = 1, T₁, T₂, …` satisfying the Adem relations. The Bockstein acts as the
multiplication by `Q₀`, and `P^i` acts as `∑ P^a ⊗ (T_b · )` over `a + b = i`. -/
noncomputable def tensorAction :
    OddPrimeSteenrodAlgebra p →ₐ[ZMod p] Module.End (ZMod p) (MilnorExterior p ⊗[ZMod p] B) :=
  OddPrimeSteenrodAlgebra.lift ((LinearMap.mulLeft (ZMod p) (primitive p 0)).rTensor B)
    (tensorReducedPower T)
    (by ext; simp [← mul_assoc])
    (by ext; simp [hT₀])
    (isAdemFamily_tensorReducedPower_mul_tensorReducedPower hT)
    (by
      convert (isAdemFamily_tensorReducedPower_mul_tensorReducedPower hT).map (AddMonoidHom.mulLeft
        ((LinearMap.mulLeft (ZMod p) (primitive p 1)).rTensor B)) using 3 with i j
      refine LinearMap.ext fun z ↦ ?_
      simp [tensorReducedPower_primitive_mul])

@[simp]
theorem tensorAction_bockstein :
    tensorAction hT₀ hT OddPrimeSteenrodAlgebra.bockstein =
      (LinearMap.mulLeft (ZMod p) (primitive p 0)).rTensor B :=
  OddPrimeSteenrodAlgebra.lift_bockstein ..

@[simp]
theorem tensorAction_reducedPower (i : ℕ) :
    tensorAction hT₀ hT (OddPrimeSteenrodAlgebra.reducedPower i) = tensorReducedPower T i :=
  OddPrimeSteenrodAlgebra.lift_reducedPower ..

end Tensor

end MilnorExterior

end TauCeti
