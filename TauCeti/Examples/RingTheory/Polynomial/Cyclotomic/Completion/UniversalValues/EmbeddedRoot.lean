/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import TauCeti.Examples.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Jet
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.UniversalValues.EmbeddedRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The universal residue and the embedded ring `R[ζ]`: reference values

Over `ℤ` the universal residue modulo `Φ_4` is the ring `ℤ[i]`. Over `R = ℤ[2i]`, modelled as
`ℤ√(-4)` with `√(-4)` going to `2i` in `ℤ[i]`, the polynomial `Φ_4 = q ^ 2 + 1` is irreducible, but
evaluation at `i` kills the class of `2 + 2i q`, which is not zero modulo `Φ_4`. So `Φ_4` is
reducible over the fraction field of `R`, and irreducibility over `R` itself does not identify the
universal residue with an embedded ring.

A primitive root of unity need not be a root of the cyclotomic polynomial: `3` has order two in
`ℤ/8ℤ`, but `Φ_2(3) = 4 ≠ 0`.
-/

public section

open Polynomial

namespace TauCeti.Examples

open CycloCompletion PolyFamilyLimit

/-- Over `ℤ`, reduction modulo `Φ_4` is evaluation at `i ∈ ℤ[i]`. -/
example (S : Set ℕ) (h4 : 4 ∈ S) :
    ∃ e : (CycloCompletion ℤ S ⧸ Ideal.span {fromPoly ℤ S (cyclotomic 4 ℤ)}) ≃ₐ[ℤ]
        Algebra.adjoin ℤ {(⟨0, 1⟩ : GaussianInt)},
      ∀ x, (e (Ideal.Quotient.mk _ x) : GaussianInt) =
        evalRoot h4 ⟨0, 1⟩ aeval_I_cyclotomic_four x :=
  ⟨quotientSpanAlgEquivAdjoin h4 aeval_I_cyclotomic_four <|
    (irreducible_cyclotomic_iff_forall_dvd ℚ aeval_I_cyclotomic_four).1
      (cyclotomic.irreducible_rat (by decide)), fun _ ↦ coe_quotientSpanAlgEquivAdjoin_mk _ _ _ _⟩

/-- The inclusion of `ℤ[2i] = ℤ√(-4)` in `ℤ[i]`. -/
def twoIToGaussianInt : ℤ√(-4) →+* GaussianInt :=
  Zsqrtd.lift ⟨⟨0, 2⟩, by decide⟩

theorem twoIToGaussianInt_injective : Function.Injective twoIToGaussianInt :=
  Zsqrtd.lift_injective _ fun n h ↦ by nlinarith [mul_self_nonneg n]

/-- `ℤ[i]` as an algebra over `ℤ[2i]`. -/
local instance algebraTwoIGaussianInt : Algebra (ℤ√(-4)) GaussianInt :=
  twoIToGaussianInt.toAlgebra

local instance : IsDomain (ℤ√(-4)) := twoIToGaussianInt_injective.isDomain _

local instance : FaithfulSMul (ℤ√(-4)) GaussianInt :=
  (faithfulSMul_iff_algebraMap_injective _ _).2 twoIToGaussianInt_injective

/-- `Φ_4` is irreducible over `ℤ[2i]`: it has no root there. -/
theorem irreducible_cyclotomic_four_twoI : Irreducible (cyclotomic 4 (ℤ√(-4))) := by
  have hdeg : (cyclotomic 4 (ℤ√(-4))).natDegree = 2 := by rw [natDegree_cyclotomic]; decide
  rw [(cyclotomic.monic 4 _).irreducible_iff_roots_eq_zero_of_degree_le_three hdeg.ge
    (hdeg.trans_le (by decide)), Multiset.eq_zero_iff_forall_notMem]
  intro z hz
  have h := (mem_roots'.1 hz).2
  rw [cyclotomic_four, IsRoot, eval_add, eval_pow, eval_X, eval_one, pow_two] at h
  -- The real part of `z ^ 2 = -1` says that `-1` is a square modulo `4`.
  have hre : z.re * z.re + -4 * z.im * z.im + 1 = 0 := by simpa using congrArg Zsqrtd.re h
  rcases Int.emod_two_eq_zero_or_one z.re with hz | hz <;>
    obtain ⟨k, hk⟩ : ∃ k, z.re = 2 * k + z.re % 2 := ⟨z.re / 2, by omega⟩ <;>
    rw [hz] at hk <;> rw [hk] at hre <;> ring_nf at hre <;> omega

/-- Over `ℤ[2i]` evaluation at `i` kills `2 + 2i q`, although `Φ_4` does not divide it. -/
theorem evalRoot_two_add_twoI_mul_X (S : Set ℕ) (h4 : 4 ∈ S) :
    evalRoot h4 (⟨0, 1⟩ : GaussianInt) aeval_I_cyclotomic_four
        (fromPoly (ℤ√(-4)) S (C 2 + C ⟨0, 1⟩ * X)) = 0 ∧
      ¬fromPoly (ℤ√(-4)) S (cyclotomic 4 (ℤ√(-4))) ∣
        fromPoly (ℤ√(-4)) S (C 2 + C ⟨0, 1⟩ * X) := by
  constructor
  · rw [evalRoot_fromPoly, map_add, map_mul, aeval_C, aeval_C, aeval_X,
      RingHom.algebraMap_toAlgebra]
    decide
  · rw [← proj_eq_zero_iff_dvd ⟨_, cyclotomic_mem_cycloIndex h4⟩, proj_fromPoly,
      AdjoinRoot.mk_eq_zero]
    have hc : (C 2 + C ⟨0, 1⟩ * X : (ℤ√(-4))[X]).coeff 0 = 2 := by simp
    refine (cyclotomic.monic 4 _).not_dvd_of_natDegree_lt (fun h ↦ ?_) ?_
    · rw [h, coeff_zero] at hc
      exact absurd hc (by decide)
    · rw [natDegree_cyclotomic, add_comm]
      exact natDegree_linear_le.trans_lt (by decide)

/-- `Φ_4` is reducible over the fraction field of `ℤ[2i]`, although it is irreducible over
`ℤ[2i]`. -/
example : ¬Irreducible (cyclotomic 4 (FractionRing (ℤ√(-4)))) := by
  rw [irreducible_cyclotomic_iff_ker_evalRoot (Set.mem_univ 4)
    (aeval_I_cyclotomic_four (R := ℤ√(-4)))]
  obtain ⟨h0, hdvd⟩ := evalRoot_two_add_twoI_mul_X Set.univ (Set.mem_univ 4)
  exact fun hker ↦ hdvd (Ideal.mem_span_singleton.1 (hker ▸ (RingHom.mem_ker.2 h0)))

/-- `3` is a primitive square root of unity in `ℤ/8ℤ`, but it is not a root of `Φ_2`. -/
example : IsPrimitiveRoot (3 : ZMod 8) 2 ∧ aeval (3 : ZMod 8) (cyclotomic 2 (ZMod 8)) = 4 ∧
    (4 : ZMod 8) ≠ 0 := by
  refine ⟨.mk_of_lt _ two_pos (by decide) fun l h0 h2 ↦ ?_, ?_, by decide⟩
  · obtain rfl : l = 1 := by omega
    decide
  · simp only [cyclotomic_two, map_add, aeval_X, map_one]
    decide

end TauCeti.Examples
