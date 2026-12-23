/-
Copyright (c) 2026 jcguu95. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
module

public import TauCeti.Algebra.Lie.Heisenberg.VertexAlgebra.Basic
public import TauCeti.Algebra.Lie.Heisenberg.Fock.Quadratic.Defs

/-!
# State fields of finite quadratic Fock states

The field of a finite weighted sum of pairs of index-zero creation generators
is the corresponding sum of normal-ordered boson fields. This equality identifies
all integer field coefficients on every Fock state. Its nonnegative coefficients
on a one-particle state are expressed by the two Gram contractions: the zeroth
coefficient shifts the creation index, the first preserves it, and higher
coefficients vanish. The fields use the existing Heisenberg reconstruction.
-/

public section
noncomputable section
open scoped VertexOperator
open SymmetricAlgebra VertexOperator

namespace TauCeti.HeisenbergFockSpace
open TauCeti TauCeti.HeisenbergFockSpace

variable {R H I : Type*} [CommRing R] [AddCommGroup H] [Module R H]

private theorem quadratic_field [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm) (a b : H) :
    (formalVertexAxioms B hB).field
        (ι R (ℕ →₀ H) (Finsupp.single 0 a) * ι R (ℕ →₀ H) (Finsupp.single 0 b)) =
      nthProduct (-1) (bosonField B a) (bosonField B b) := by
  have hx := formalVertexAxioms_field_modeOperator_apply B hB a (-(↑(0 : ℕ) : ℤ) - 1)
    (ι R (ℕ →₀ H) (Finsupp.single 0 b))
  rw [modeOperator_neg_natCast_sub_one_apply B 0 a] at hx
  simpa only [Nat.cast_zero, neg_zero, zero_sub, formalVertexAxioms_field_ι_single_zero]
    using hx

private theorem normal_quadratic_generator (B : LinearMap.BilinForm R H)
    (a b h : H) (n : ℕ) :
    ((nthProduct (-1) (bosonField B a) (bosonField B b))[[n]])
        (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
      if n = 0 then
        B b h • ι R (ℕ →₀ H) (Finsupp.single 1 a) +
          B a h • ι R (ℕ →₀ H) (Finsupp.single 1 b)
      else if n = 1 then
        B b h • ι R (ℕ →₀ H) (Finsupp.single 0 a) +
          B a h • ι R (ℕ →₀ H) (Finsupp.single 0 b)
      else 0 := by
  have h1 (k : H) : modeOperator B 1 k
      (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
      algebraMap R (HeisenbergFockSpace R H) (B k h) := by
    rw [← ncoeff_bosonField]
    simpa using ncoeff_natCast_bosonField_ι_single_zero B k h 1
  have hhigh (k : H) (m : ℤ) (hm : 2 ≤ m) : modeOperator B m k
      (ι R (ℕ →₀ H) (Finsupp.single 0 h)) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = (j : ℤ) := ⟨m.toNat, by omega⟩
    rw [← ncoeff_bosonField, ncoeff_natCast_bosonField_ι_single_zero]
    simp [show j ≠ 1 by omega]
  have hneg1 (k : H) (p : HeisenbergFockSpace R H) :
      modeOperator B (-1) k p = ι R (ℕ →₀ H) (Finsupp.single 0 k) * p := by
    simpa using modeOperator_neg_natCast_sub_one_apply B 0 k p
  rw [nthProduct_neg_one, normalOrderₗ_apply, ncoeff_normalOrder]
  rw [normalOrderCoeff_eq_sum (P := 2) (Q := 2)]
  · rcases n with _ | (_ | n)
    · simp [Finset.sum_range_succ, ncoeff_bosonField, h1,
        Algebra.algebraMap_eq_smul_one]
    · simp (disch := omega) [Finset.sum_range_succ, ncoeff_bosonField, h1, hhigh,
        hneg1, Algebra.algebraMap_eq_smul_one]
    · simp (disch := omega) [Finset.sum_range_succ, ncoeff_bosonField, h1, hhigh,
        Algebra.algebraMap_eq_smul_one, modeOperator_one_of_nonneg]
  · intro i hi
    rw [ncoeff_bosonField]
    exact hhigh b _ (by omega)
  · intro i hi
    rw [ncoeff_bosonField]
    exact hhigh a _ (by omega)

/-- The full state-field of a finite weighted quadratic numerator is a finite sum of
normal-ordered boson pairs, on every state and at every integer coefficient. -/
theorem formalVertexAxioms_field_finiteQuadraticState [HasUniqueDiv (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H) :
    (formalVertexAxioms B hB).field
        (finiteQuadraticState s c a b) =
      ∑ i ∈ s, c i • nthProduct (-1) (bosonField B (a i)) (bosonField B (b i)) := by
  simp only [finiteQuadraticState_def, map_sum, map_smul, quadratic_field]

/-- The nonnegative coefficients of a finite quadratic numerator on a one-particle state.
The first mode is Gram contraction, the zeroth mode shifts its surviving creation index,
and every mode at least two vanishes. -/
theorem ncoeff_formalVertexAxioms_field_finiteQuadraticState_apply_ι_single_zero [HasUniqueDiv
  (HeisenbergFockSpace R H)]
    (B : LinearMap.BilinForm R H) (hB : B.IsSymm)
    (s : Finset I) (c : I → R) (a b : I → H) (h : H) (n : ℕ) :
    (((formalVertexAxioms B hB).field
        (finiteQuadraticState s c a b))[[n]])
          (ι R (ℕ →₀ H) (Finsupp.single 0 h)) =
      ∑ i ∈ s, c i •
        (if n = 0 then
          B (b i) h • ι R (ℕ →₀ H) (Finsupp.single 1 (a i)) +
            B (a i) h • ι R (ℕ →₀ H) (Finsupp.single 1 (b i))
        else if n = 1 then
          B (b i) h • ι R (ℕ →₀ H) (Finsupp.single 0 (a i)) +
            B (a i) h • ι R (ℕ →₀ H) (Finsupp.single 0 (b i))
        else 0) := by
  rw [formalVertexAxioms_field_finiteQuadraticState]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, normal_quadratic_generator]

end TauCeti.HeisenbergFockSpace

