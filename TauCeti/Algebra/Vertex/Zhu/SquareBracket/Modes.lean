/-
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.SquareBracket.Coefficients
public import TauCeti.Algebra.Vertex.Conformal.SelfProduct

/-!
# Zhu square-bracket modes

This file transports Zhu's integer square-bracket coefficients to the state-field map of a vertex
operator algebra.  Every sum is locally finite: coefficients vanish below the square-bracket mode,
while native Laurent-field truncation kills sufficiently high ordinary modes.

The collapse identities are Gannon (5.3.16c), in Tau Ceti's native indexing.  This file does not
assert the later torus-Virasoro commutator or introduce a central cocycle hypothesis.

The proof is adapted from work of Fedor K. Popov and Leonardo Rastelli in *Vertex Operator
Algebras in Lean*, developed with Claude.
-/

public section

namespace TauCeti

open scoped BigOperators VertexOperator

universe u

variable {V : Type u} [AddCommGroup V] [Module ℂ V]

/-- A natural-index square-bracket coefficient, extended by zero to negative ordinary modes. -/
noncomputable def squareBracketCoeffNatZ (k n : ℕ) (i : ℤ) : ℂ :=
  if 0 ≤ i then squareBracketCoeffNat k n i.toNat else 0

/-- Natural-index coefficients vanish at negative ordinary modes. -/
theorem squareBracketCoeffNatZ_of_neg (k n : ℕ) {i : ℤ} (hi : i < 0) :
    squareBracketCoeffNatZ k n i = 0 := by
  simp only [squareBracketCoeffNatZ, not_le.mpr hi, ite_false]

/-- Integer coefficients agree with natural-index coefficients at a natural square-bracket mode. -/
theorem squareBracketCoeff_natMode (k m : ℕ) (i : ℤ) :
    squareBracketCoeff k (m : ℤ) i = squareBracketCoeffNatZ k m i := by
  by_cases h : 0 ≤ i
  · rw [squareBracketCoeffNatZ, ite_eq_left h]
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [squareBracketCoeff_natCast, Int.toNat_natCast]
  · push Not at h
    rw [squareBracketCoeff_of_lt k (by omega), squareBracketCoeffNatZ_of_neg k m h]

variable (A : VertexOperatorAlgebraAxioms ℂ V)

/-- The summand of a natural-index square-bracket mode has finite support. -/
theorem squareBracketModeNat_support_finite (v : V) (k n : ℕ) (x : V) :
    (Function.support fun i : ℤ ↦
      squareBracketCoeffNatZ k n i • ((A.field v)[[i]]) x).Finite := by
  obtain ⟨N, hN⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero x
  refine Set.Finite.subset (Set.finite_Ico 0 (N : ℤ)) ?_
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hi (by rw [squareBracketCoeffNatZ_of_neg k n (not_le.mp h), zero_smul])
  · by_contra h
    push Not at h
    exact hi (by rw [hN i h, smul_zero])

/-- The natural-index square-bracket mode of a state `v` with caller-supplied weight `k`. -/
noncomputable def squareBracketModeNat (v : V) (k n : ℕ) : Module.End ℂ V where
  toFun x := ∑ᶠ i : ℤ, squareBracketCoeffNatZ k n i • ((A.field v)[[i]]) x
  map_add' x y := by
    simp only [map_add, smul_add]
    rw [finsum_add_distrib (squareBracketModeNat_support_finite A v k n x)
      (squareBracketModeNat_support_finite A v k n y)]
  map_smul' c x := by
    change (∑ᶠ i : ℤ, squareBracketCoeffNatZ k n i • ((A.field v)[[i]]) (c • x)) =
      c • ∑ᶠ i : ℤ, squareBracketCoeffNatZ k n i • ((A.field v)[[i]]) x
    rw [smul_finsum' c (squareBracketModeNat_support_finite A v k n x)]
    refine finsum_congr fun i ↦ ?_
    rw [map_smul, smul_comm]

/-- Evaluation of a natural-index square-bracket mode. -/
@[simp] theorem squareBracketModeNat_apply (v : V) (k n : ℕ) (x : V) :
    squareBracketModeNat A v k n x =
      ∑ᶠ i : ℤ, squareBracketCoeffNatZ k n i • ((A.field v)[[i]]) x := by
  rw [squareBracketModeNat]
  rfl

/-- The summand of an integer-index square-bracket mode has finite support. -/
theorem squareBracketMode_support_finite (v : V) (k : ℕ) (m : ℤ) (x : V) :
    (Function.support fun i : ℤ ↦ squareBracketCoeff k m i • ((A.field v)[[i]]) x).Finite := by
  obtain ⟨N, hN⟩ := (A.field v).exists_forall_ncoeff_apply_eq_zero x
  refine Set.Finite.subset (Set.finite_Ico m (N : ℤ)) ?_
  intro i hi
  simp only [Function.mem_support, ne_eq] at hi
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hi (by rw [squareBracketCoeff_of_lt k (not_le.mp h), zero_smul])
  · by_contra h
    push Not at h
    exact hi (by rw [hN i h, smul_zero])

/-- The all-integer square-bracket mode `v[m]` of a state with caller-supplied weight `k`. -/
noncomputable def squareBracketMode (v : V) (k : ℕ) (m : ℤ) : Module.End ℂ V where
  toFun x := ∑ᶠ i : ℤ, squareBracketCoeff k m i • ((A.field v)[[i]]) x
  map_add' x y := by
    simp only [map_add, smul_add]
    rw [finsum_add_distrib (squareBracketMode_support_finite A v k m x)
      (squareBracketMode_support_finite A v k m y)]
  map_smul' c x := by
    change (∑ᶠ i : ℤ, squareBracketCoeff k m i • ((A.field v)[[i]]) (c • x)) =
      c • ∑ᶠ i : ℤ, squareBracketCoeff k m i • ((A.field v)[[i]]) x
    rw [smul_finsum' c (squareBracketMode_support_finite A v k m x)]
    refine finsum_congr fun i ↦ ?_
    rw [map_smul, smul_comm]

/-- Evaluation of an integer-index square-bracket mode. -/
@[simp] theorem squareBracketMode_apply (v : V) (k : ℕ) (m : ℤ) (x : V) :
    squareBracketMode A v k m x =
      ∑ᶠ i : ℤ, squareBracketCoeff k m i • ((A.field v)[[i]]) x := by
  rw [squareBracketMode]
  rfl

/-- Integer square-bracket modes extend the natural-index construction. -/
theorem squareBracketMode_natCast (v : V) (k m : ℕ) :
    squareBracketMode A v k (m : ℤ) = squareBracketModeNat A v k m := by
  ext x
  rw [squareBracketMode_apply, squareBracketModeNat_apply]
  exact finsum_congr fun i ↦ by rw [squareBracketCoeff_natMode]

/-- The vacuum square-bracket mode at index zero vanishes. -/
theorem squareBracketModeNat_vacuum_zero :
    squareBracketModeNat A A.vacuum 0 0 = 0 := by
  ext x
  rw [squareBracketModeNat_apply, LinearMap.zero_apply]
  have hzero : (fun i : ℤ ↦
      squareBracketCoeffNatZ 0 0 i • ((A.field A.vacuum)[[i]]) x) = fun _ ↦ 0 := by
    funext i
    rw [A.ncoeff_field_vacuum]
    rcases eq_or_ne i (-1) with rfl | hi
    · rw [ite_eq_left rfl, one_apply_eq_self,
        squareBracketCoeffNatZ_of_neg 0 0 (by norm_num), zero_smul]
    · rw [ite_eq_right hi, LinearMap.zero_apply, smul_zero]
  rw [hzero, finsum_zero]

/-- The conformal square-bracket zero mode is the sum of native modes zero and one. -/
theorem squareBracketModeNat_conformal_zero (x : V) :
    squareBracketModeNat A A.conformalVector 2 0 x =
      ((A.field A.conformalVector)[[0]]) x + ((A.field A.conformalVector)[[1]]) x := by
  rw [squareBracketModeNat_apply]
  have hsupp : (Function.support fun i : ℤ ↦
      squareBracketCoeffNatZ 2 0 i • ((A.field A.conformalVector)[[i]]) x) ⊆
        ↑({0, 1} : Finset ℤ) := by
    intro i hi
    simp only [Function.mem_support, ne_eq] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    push Not at h
    refine hi ?_
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [squareBracketCoeffNatZ_of_neg 2 0 hlt, zero_smul]
    · exact absurd rfl h.1
    · rw [squareBracketCoeffNatZ, ite_eq_left (le_of_lt hgt), squareBracketCoeffNat_zero 2 _
          (by norm_num), Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by norm_num)]
  have c0 : squareBracketCoeffNatZ 2 0 0 = 1 := by
    rw [squareBracketCoeffNatZ, ite_eq_left le_rfl, squareBracketCoeffNat_zero 2 _ (by norm_num)]
    norm_num
  have c1 : squareBracketCoeffNatZ 2 0 1 = 1 := by
    rw [squareBracketCoeffNatZ, ite_eq_left (by norm_num), squareBracketCoeffNat_zero 2 _
      (by norm_num)]
    norm_num
  rw [c0, c1, one_smul, one_smul]

/-- The reindexed square-bracket Virasoro operator `Lsq m = ω[m+1]`. -/
noncomputable def squareBracketVirasoroMode (m : ℤ) : Module.End ℂ V :=
  squareBracketMode A A.conformalVector 2 (m + 1)

/-- The square-bracket Virasoro operator acts by the reindexed finite sum of native modes. -/
theorem squareBracketVirasoroMode_apply (m : ℤ) (x : V) :
    squareBracketVirasoroMode A m x =
      ∑ᶠ a : ℤ, squareBracketCoeff 2 (m + 1) (a + 1) • A.L a x := by
  rw [squareBracketVirasoroMode, squareBracketMode_apply]
  refine finsum_eq_of_bijective (fun i ↦ i - 1)
    ⟨fun a b h ↦ by simpa using h, fun b ↦ ⟨b + 1, by ring⟩⟩ (fun i ↦ ?_)
  rw [show (i - 1) + 1 = i by ring]
  congr 1
  rw [A.L_def, show (i - 1) + 1 = i by ring]

/-- Gannon's collapse `ω[0] = L(-1) + L(0)` in Tau Ceti's native indexing. -/
theorem squareBracketVirasoroMode_neg_one :
    squareBracketVirasoroMode A (-1) = A.L (-1) + A.L 0 := by
  have hzero : ((-1 : ℤ) + 1) = ((0 : ℕ) : ℤ) := by norm_num
  ext x
  rw [squareBracketVirasoroMode, hzero, squareBracketMode_natCast,
    squareBracketModeNat_conformal_zero, LinearMap.add_apply, A.L_def, A.L_def]
  norm_num

end TauCeti
