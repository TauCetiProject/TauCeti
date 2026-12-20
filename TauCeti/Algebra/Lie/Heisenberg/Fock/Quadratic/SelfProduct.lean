/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module

public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Contraction
public import TauCeti.LinearAlgebra.BilinearForm.Contraction
public import Mathlib.LinearAlgebra.Trace

/-!
# Self products of finite quadratic Fock states

Finite weighted pairs of creation generators define a genuine quadratic Fock
state. A finite identity contraction determines its field on generators and
on two-particle states, and then all nonnegative self products. Taking the trace
of the contraction identifies the central coefficient with half the generator
rank. The mode normalization agrees with Kac, Introduction to Vertex Algebras,
arXiv:1512.00821v2, Example 2.5 and formulas (3.29), (4.23): the third self
product is half the central charge. The generic finite-contraction statements
here are project proofs; the cited text is not a source for their full scalar
or generator hypotheses. The inconsistent central coefficients printed in
(2.16) and Remark 3.4(a) are not used.
-/

public section
noncomputable section
open scoped VertexOperator
open SymmetricAlgebra VertexOperator
namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace
open TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace
open TauCeti.HeisenbergFockSpace
attribute [local instance 100] LieRing.ofAssociativeRing
section FiniteState
variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

/-- The finite quadratic state, without imposing a diagonal Gram presentation. -/
@[expose] def finiteQuadraticState (s : Finset I) (c : I → R) (a b : I → H) :
    HeisenbergFockSpace R H :=
  ∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
    ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))

end FiniteState

variable {R H I : Type*} [Field R] [CharZero R] [AddCommGroup H] [Module R H]

/-- Taking native trace of the finite identity contraction fixes the central scalar. -/
theorem finite_contraction_trace
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h) :
    ∑ i ∈ s, c i * B (a i) (b i) = (Module.finrank R H : R) / 2 := by
  let : Module.Finite R H := B.moduleFinite_of_contraction s c a b hc
  have he : (∑ i ∈ s, c i • ((B (a i)).smulRight (b i) +
      (B (b i)).smulRight (a i))) = (LinearMap.id : Module.End R H) := by
    ext h
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.smulRight_apply, LinearMap.id_apply, hB.eq] using hc h
  have ht := congrArg (LinearMap.trace R H) he
  simp only [map_sum, map_smul, map_add, LinearMap.trace_smulRight,
    LinearMap.trace_id, smul_eq_mul] at ht
  have he' : (2 : R) * (∑ i ∈ s, c i * B (a i) (b i)) = (Module.finrank R H : R) := by
    rw [Finset.mul_sum]
    simpa only [mul_add, two_mul, hB.eq] using ht
  linear_combination he' / 2

variable [HasUniqueDiv (HeisenbergFockSpace R H)]

omit [CharZero R] in
/-- The quadratic state has the identity and shifted-identity coefficients on generators. -/
theorem finite_quadratic_generator
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (h : H) (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
        if n = 0 then ι R (ℕ →₀ H) (Finsupp.single 1 h)
        else if n = 1 then ι R (ℕ →₀ H) (Finsupp.single 0 h) else 0 := by
  have hj (j : ℕ) := congrArg (ι R (ℕ →₀ H) ∘ₗ Finsupp.lsingle j) (hc h)
  simp only [map_sum, map_smul, map_add, LinearMap.comp_apply,
    Finsupp.lsingle_apply] at hj
  rw [finiteQuadraticState, weighted_quadratic_generator]
  split_ifs
  · simpa only [hB.eq, add_comm] using hj 1
  · simpa only [hB.eq, add_comm] using hj 0
  · simp

omit [CharZero R] in
/-- Commuting a negative creation coefficient evaluates the genuine quadratic field on
an arbitrary two-particle state. -/
theorem finite_quadratic_pair
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (u v : H) (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (ι R (ℕ →₀ H) (Finsupp.single 0 u) * ι R (ℕ →₀ H) (Finsupp.single 0 v)) =
    modeOperator B ((n : ℤ) - 2) u (ι R (ℕ →₀ H) (Finsupp.single 0 v)) +
      ι R (ℕ →₀ H) (Finsupp.single 0 u) *
        (if n = 0 then ι R (ℕ →₀ H) (Finsupp.single 1 v)
         else if n = 1 then ι R (ℕ →₀ H) (Finsupp.single 0 v) else 0) := by
  have hm := weighted_quadratic_mixed B hB s c a b hc u (n : ℤ) (-1)
  simp only [neg_neg, one_smul, ncoeff_bosonField, Ring.lie_def] at hm
  have hp := LinearMap.congr_fun hm (ι R (ℕ →₀ H) (Finsupp.single 0 v))
  change (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (modeOperator B (-1) u (ι R (ℕ →₀ H) (Finsupp.single 0 v))) -
    modeOperator B (-1) u
      ((((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
        (ι R (ℕ →₀ H) (Finsupp.single 0 v))) = _ at hp
  have hneg (p : HeisenbergFockSpace R H) : modeOperator B (-1) u p =
      ι R (ℕ →₀ H) (Finsupp.single 0 u) * p := by
    simpa using modeOperator_neg_natCast_sub_one_apply B 0 u p
  rw [hneg, hneg] at hp
  change _ - _ = _ at hp
  rw [show (n : ℤ) + -1 - 1 = (n : ℤ) - 2 by omega] at hp
  rw [finite_quadratic_generator B hB s c a b hc] at hp
  exact (sub_eq_iff_eq_add.mp hp)

end TauCeti.HeisenbergFockSpace

open scoped VertexOperator
open SymmetricAlgebra VertexOperator
namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace TauCeti.HeisenbergFockSpace
variable {R H I : Type*} [Field R] [CharZero R] [AddCommGroup H] [Module R H]

omit [CharZero R] in
/-- All nonnegative shifted boson modes on a one-particle state. -/
theorem shifted_boson_pair (B : LinearMap.BilinForm R H) (u v : H) (n : ℕ) :
    modeOperator B ((n : ℤ) - 2) u (ι R (ℕ →₀ H) (Finsupp.single 0 v)) =
      if n = 0 then ι R (ℕ →₀ H) (Finsupp.single 1 u) *
        ι R (ℕ →₀ H) (Finsupp.single 0 v)
      else if n = 1 then ι R (ℕ →₀ H) (Finsupp.single 0 u) *
        ι R (ℕ →₀ H) (Finsupp.single 0 v)
      else if n = 3 then (B u v) • (1 : HeisenbergFockSpace R H) else 0 := by
  rcases n with _ | (_ | (_ | (_ | n)))
  · simpa using modeOperator_neg_natCast_sub_one_apply B 1 u
      (ι R (ℕ →₀ H) (Finsupp.single 0 v))
  · simpa using modeOperator_neg_natCast_sub_one_apply B 0 u
      (ι R (ℕ →₀ H) (Finsupp.single 0 v))
  · simp
  · rw [show ((3 : ℕ) : ℤ) - 2 = (1 : ℤ) by omega]
    change modeOperator B 1 u (ι R (ℕ →₀ H) (Finsupp.single 0 v)) = B u v • 1
    have hh : modeOperator B 1 u (ι R (ℕ →₀ H) (Finsupp.single 0 v)) =
        algebraMap R (HeisenbergFockSpace R H) (B u v) := by
      simpa using ncoeff_natCast_bosonField_ι_single_zero B u v 1
    simpa only [Algebra.algebraMap_eq_smul_one] using hh
  · rw [show ((n + 4 : ℕ) : ℤ) - 2 = ((n + 2 : ℕ) : ℤ) by omega,
      ← ncoeff_bosonField, ncoeff_natCast_bosonField_ι_single_zero]
    simp [show n + 2 ≠ 1 by omega, show n + 4 ≠ 3 by omega]

variable [HasUniqueDiv (HeisenbergFockSpace R H)]

omit [CharZero R] in
/-- The complete quadratic-field coefficients on a two-particle state. -/
theorem finite_quadratic_pair_nat
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (u v : H) (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (ι R (ℕ →₀ H) (Finsupp.single 0 u) * ι R (ℕ →₀ H) (Finsupp.single 0 v)) =
      if n = 0 then ι R (ℕ →₀ H) (Finsupp.single 1 u) *
        ι R (ℕ →₀ H) (Finsupp.single 0 v) +
          ι R (ℕ →₀ H) (Finsupp.single 0 u) * ι R (ℕ →₀ H) (Finsupp.single 1 v)
      else if n = 1 then (2 : R) •
        (ι R (ℕ →₀ H) (Finsupp.single 0 u) * ι R (ℕ →₀ H) (Finsupp.single 0 v))
      else if n = 3 then (B u v) • (1 : HeisenbergFockSpace R H) else 0 := by
  rw [finite_quadratic_pair B hB s c a b hc, shifted_boson_pair]
  split_ifs <;> simp_all [two_smul]

omit [CharZero R] in
/-- The full self OPE, before replacing its finite contraction by half the rank. -/
theorem finite_quadratic_self_product_nat
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (finiteQuadraticState s c a b) =
      if n = 0 then translation (R := R) (H := H) (finiteQuadraticState s c a b)
      else if n = 1 then (2 : R) • finiteQuadraticState s c a b
      else if n = 3 then (∑ i ∈ s, c i * B (a i) (b i)) •
        (1 : HeisenbergFockSpace R H) else 0 := by
  by_cases h0 : n = 0
  · subst n
    simpa only [ite_true, Nat.cast_zero, finiteQuadraticState, Derivation.coeFn_coe]
      using LinearMap.congr_fun
      (weighted_quadratic_translation B hB s c a b hc) (finiteQuadraticState s c a b)
  have hs : (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (finiteQuadraticState s c a b) = ∑ i ∈ s, c i •
      (if n = 1 then (2 : R) • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
        ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))
      else if n = 3 then B (a i) (b i) • (1 : HeisenbergFockSpace R H) else 0) := by
    calc
      _ = (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
          (∑ i ∈ s, c i • (ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) *
            ι R (ℕ →₀ H) (Finsupp.single 0 (b i)))) := rfl
      _ = _ := by simp only [map_sum, map_smul, finite_quadratic_pair_nat B hB s c a b hc,
        h0, ite_false]
  rw [hs]
  by_cases h1 : n = 1
  · simp [h1, finiteQuadraticState, Finset.smul_sum, smul_smul, mul_comm]
  by_cases h3 : n = 3
  · subst n
    simp only [show ¬(3 : ℕ) = 0 by omega, show ¬(3 : ℕ) = 1 by omega,
      ite_false, ite_true, smul_smul, Finset.sum_smul]
  · simp [h0, h1, h3]

/-- A finite identity contraction has central scalar exactly half its finite rank. -/
theorem finite_quadratic_self_product_rank
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H)
    (hc : ∀ h : H, ∑ i ∈ s, c i • (B h (a i) • b i + B h (b i) • a i) = h)
    (n : ℕ) :
    (((formalVertexAxioms B hB).field (finiteQuadraticState s c a b))[[n]])
      (finiteQuadraticState s c a b) =
      if n = 0 then translation (R := R) (H := H) (finiteQuadraticState s c a b)
      else if n = 1 then (2 : R) • finiteQuadraticState s c a b
      else if n = 3 then ((Module.finrank R H : R) / 2) •
        (1 : HeisenbergFockSpace R H) else 0 := by
  rw [finite_quadratic_self_product_nat B hB s c a b hc,
    finite_contraction_trace B hB s c a b hc]

end TauCeti.HeisenbergFockSpace

