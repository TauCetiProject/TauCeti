/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Cyclotomic
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Completed
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Primitive

/-!
# The Aramata quotient between cyclotomic levels

In a tower of full cyclotomic fields the quotient of the continued zeta functions
extends across the zeros of the lower zeta function and the common pole. The
extension is a product of primitive L-functions, omitting exactly those whose
conductors divide the lower level. With two lower levels, put back the overlap
at their greatest common divisor. Taking orders gives a multiplicity inequality
even at common zeros.
-/

public section

open DirichletCharacter Finset Filter NumberField
open scoped Topology

namespace TauCeti.LFunctions

variable {n a b : ℕ} [NeZero n] {K E : Type*} [Field K] [NumberField K] [Field E] [NumberField E]

/-- Compute the lower zeta function inside the higher character group. The factors
are indexed by conductor divisibility, including the principal character. -/
theorem dedekindZetaC_eq_prod_filter_conductor_dvd [IsCyclotomicExtension {a} ℚ E]
    (ha : a ∣ n) {s : ℂ} (hs : s ≠ 1) :
    dedekindZetaC E s =
      ∏ χ : DirichletCharacter ℂ n with χ.conductor ∣ a, χ.primitiveCharacter.LFunction s := by
  have : NeZero a := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) ha⟩
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := a) hs]
  refine prod_bij (fun χ _ ↦ changeLevel ha χ) ?_ ?_ ?_ ?_
  · intro χ _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [conductor_changeLevel]
    exact χ.conductor_dvd_level
  · exact fun _ _ _ _ h ↦ changeLevel_injective ha h
  · intro χ hχ
    obtain ⟨_, ψ, hψ⟩ := (χ.mem_conductorSet_iff_conductor_dvd ha).mpr (mem_filter.mp hχ).2
    exact ⟨ψ, mem_univ _, hψ.symm⟩
  · intro χ _
    rw [LFunction_primitiveCharacter_changeLevel]

/-- The primitive factors missing from both lower levels. Taking the two levels
equal gives the relative zeta function for a single lower field. -/
noncomputable def cyclotomicZetaComplement (n a b : ℕ) [NeZero n] (s : ℂ) : ℂ :=
  ∏ χ : DirichletCharacter ℂ n with ¬ χ.conductor ∣ a ∧ ¬ χ.conductor ∣ b,
    χ.primitiveCharacter.LFunction s

/-- The principal factor has conductor one, so the complement has no pole. -/
theorem differentiable_cyclotomicZetaComplement (n a b : ℕ) [NeZero n] :
    Differentiable ℂ (cyclotomicZetaComplement n a b) := by
  unfold cyclotomicZetaComplement
  refine Differentiable.fun_finsetProd fun χ hχ ↦ differentiable_LFunction ?_
  intro h
  apply (mem_filter.mp hχ).2.1
  rw [χ.primitiveCharacter_eq_one_iff.mp h, conductor_one]
  exact one_dvd _

variable [IsCyclotomicExtension {n} ℚ K] [IsCyclotomicExtension {a} ℚ E]

/-- Multiplicative form of the relative factorization, valid also at common zeros.
At the pole both zeta functions take their canonical value zero. -/
theorem dedekindZetaC_eq_mul_cyclotomicZetaComplement (ha : a ∣ n) (s : ℂ) :
    dedekindZetaC K s = dedekindZetaC E s * cyclotomicZetaComplement n a a s := by
  by_cases hs : s = 1
  · simp [hs]
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    dedekindZetaC_eq_prod_filter_conductor_dvd ha hs, cyclotomicZetaComplement]
  simp only [and_self]
  exact (prod_filter_mul_prod_filter_not _ _ _).symm

/-- The entire complement agrees with the quotient wherever ordinary division
is defined away from the pole, in particular throughout the half-plane of
absolute convergence. -/
theorem cyclotomicZetaComplement_eq_div (ha : a ∣ n) {s : ℂ}
    (hne : dedekindZetaC E s ≠ 0) :
    cyclotomicZetaComplement n a a s = dedekindZetaC K s / dedekindZetaC E s := by
  rw [dedekindZetaC_eq_mul_cyclotomicZetaComplement (E := E) ha s, mul_div_cancel_left₀ _ hne]

/-- At the common pole, the entire extension takes the ratio of the two
analytic class number formula constants. -/
theorem cyclotomicZetaComplement_one (ha : a ∣ n) :
    cyclotomicZetaComplement n a a 1 =
      (dedekindZeta_residue K : ℂ) / dedekindZeta_residue E := by
  have h : Tendsto (cyclotomicZetaComplement n a a) (𝓝[≠] 1)
      (𝓝 (cyclotomicZetaComplement n a a 1)) :=
    ((differentiable_cyclotomicZetaComplement n a a).continuous.tendsto 1).mono_left
      nhdsWithin_le_nhds
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero E)), mul_comm]
  refine tendsto_nhds_unique_of_eventuallyEq ((tendsto_sub_one_mul_dedekindZetaC E).mul h)
    (tendsto_sub_one_mul_dedekindZetaC K) ?_
  filter_upwards with s
  rw [dedekindZetaC_eq_mul_cyclotomicZetaComplement (K := K) (E := E) ha s, mul_assoc]

/-- A zero in the lower field persists with at least its multiplicity. This
inequality of signed orders also holds at the common simple pole. -/
theorem meromorphicOrderAt_dedekindZetaC_le_of_dvd (ha : a ∣ n) (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC E) s ≤ meromorphicOrderAt (dedekindZetaC K) s := by
  have he : dedekindZetaC K = dedekindZetaC E * cyclotomicZetaComplement n a a :=
    funext (dedekindZetaC_eq_mul_cyclotomicZetaComplement ha)
  have hd := (differentiable_cyclotomicZetaComplement n a a).analyticAt s
  rw [he, meromorphicOrderAt_mul
    (meromorphic_dedekindZetaC E s) hd.meromorphicAt]
  exact le_add_of_nonneg_right hd.meromorphicOrderAt_nonneg

variable {F G : Type*} [Field F] [NumberField F] [Field G] [NumberField G]
  [IsCyclotomicExtension {b} ℚ F] [IsCyclotomicExtension {a.gcd b} ℚ G]

/-- Remove both lower levels, restoring their intersection once. This describes the
remaining entire factor without dividing by a value at a possible common zero. -/
theorem dedekindZetaC_mul_gcd_eq_mul_cyclotomicZetaComplement (ha : a ∣ n) (hb : b ∣ n)
    (s : ℂ) :
    dedekindZetaC K s * dedekindZetaC G s =
      dedekindZetaC E s * dedekindZetaC F s * cyclotomicZetaComplement n a b s := by
  by_cases hs : s = 1
  · simp [hs]
  rw [dedekindZetaC_eq_prod_LFunction_primitiveCharacter (n := n) hs,
    dedekindZetaC_eq_prod_filter_conductor_dvd ((Nat.gcd_dvd_left a b).trans ha) hs,
    dedekindZetaC_eq_prod_filter_conductor_dvd ha hs,
    dedekindZetaC_eq_prod_filter_conductor_dvd hb hs, cyclotomicZetaComplement]
  simp only [prod_filter, Nat.dvd_gcd_iff, ← prod_mul_distrib]
  refine prod_congr rfl fun χ _ ↦ ?_
  by_cases ha' : χ.conductor ∣ a <;> by_cases hb' : χ.conductor ∣ b <;> simp [ha', hb']

/-- Supermodularity of the signed order on cyclotomic levels. The top level
may be any common multiple of the two lower levels, in particular their lcm. -/
theorem meromorphicOrderAt_dedekindZetaC_add_le_of_dvd (ha : a ∣ n) (hb : b ∣ n) (s : ℂ) :
    meromorphicOrderAt (dedekindZetaC E) s + meromorphicOrderAt (dedekindZetaC F) s ≤
      meromorphicOrderAt (dedekindZetaC K) s + meromorphicOrderAt (dedekindZetaC G) s := by
  have he : dedekindZetaC K * dedekindZetaC G =
      dedekindZetaC E * dedekindZetaC F * cyclotomicZetaComplement n a b :=
    funext (dedekindZetaC_mul_gcd_eq_mul_cyclotomicZetaComplement ha hb)
  have hd := (differentiable_cyclotomicZetaComplement n a b).analyticAt s
  have hE := meromorphic_dedekindZetaC E s
  have hF := meromorphic_dedekindZetaC F s
  rw [← meromorphicOrderAt_mul (meromorphic_dedekindZetaC K s) (meromorphic_dedekindZetaC G s),
    he, meromorphicOrderAt_mul (hE.mul hF) hd.meromorphicAt,
    meromorphicOrderAt_mul hE hF]
  exact le_add_of_nonneg_right hd.meromorphicOrderAt_nonneg

end TauCeti.LFunctions
