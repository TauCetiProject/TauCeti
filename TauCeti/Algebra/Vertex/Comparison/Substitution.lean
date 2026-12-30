/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import TauCeti.Algebra.Vertex.Comparison.Locality
public import TauCeti.Algebra.Vertex.Substitution
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Cast.SetInterval

/-!
# Exponent-index substitution and cancellation

The source integer sum and the native natural sum represent the same substitution
under the full two-index involution. The negative lower-index branch is zero.
Local additivity retains both weighted finite supports. Multiplication by every
power of the variable difference needs only finite support of the final antidiagonal.
A uniform source second-exponent lower bound gives the native antidiagonal tail;
the converse fails before imposing annihilation.

The source formulas are from Fedor K. Popov's maintained Lean_VOA revision
72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1, Substitution.lean and IteratedLaurent.lean.
The cancellation is used in PreVertexAlgebra.goddard_uniqueness_vac of WeakAssoc.lean.
See Popov and Leonardo Rastelli, Vertex Operator Algebras in Lean, v1.1,
printed pages 78–81 (PDF pages 124–127), Definitions 2.49 and 2.52,
Theorems 2.50 and 2.53. We deeply thank Fedor K. Popov and Leonardo Rastelli.
The original book credits Claude (Anthropic). Tau Ceti integration by Jin-Cheng Guu,
aided by Muse Spark and Codex. The original Apache-2.0 notices are retained.
-/

public section
noncomputable section

namespace Int

/-- Source integer-index generalized binomial, with zero negative lower-index branch.
Mathlib's binomial is the source falling product divided by the factorial. -/
def exponentBinomial (n k : ℤ) : ℂ :=
  if 0 ≤ k then Ring.choose (n : ℂ) k.toNat else 0

/-- A nonnegative lower index gives Mathlib's generalized binomial. -/
@[simp]
theorem exponentBinomial_of_nonneg (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    exponentBinomial n k = Ring.choose (n : ℂ) k.toNat :=
  ite_eq_left hk

/-- The source negative branch contributes no coefficient. -/
@[simp]
theorem exponentBinomial_of_neg (n : ℤ) {k : ℤ} (hk : k < 0) :
    exponentBinomial n k = 0 :=
  ite_eq_right (not_le.mpr hk)

/-- The nonnegative source weight is exactly the native alternating integer binomial. -/
theorem exponentBinomial_reindex (p : ℤ) (k : ℕ) :
    exponentBinomial (-p - 1 + k) k =
      (((-1 : ℤ) ^ k * Ring.choose p k : ℤ) : ℂ) := by
  have hi : Ring.choose (-p - 1 + (k : ℤ)) k = (-1 : ℤ) ^ k * Ring.choose p k := by
    rw [show -p - 1 + (k : ℤ) = -(p + 1 - k) by omega, Ring.choose_neg]
    rw [show p + 1 - (k : ℤ) + k - 1 = p by omega]
    rw [Units.smul_def, Int.coe_negOnePow_natCast, Int.zsmul_eq_mul]
  rw [exponentBinomial_of_nonneg _ (Int.natCast_nonneg k), Int.toNat_natCast]
  have hc := Ring.map_choose (Int.castRingHom ℂ) (-p - 1 + (k : ℤ)) k
  simpa only [eq_intCast, hi] using hc.symm

end Int

namespace TauCeti.VertexCoefficientComparison

section ComplexMonoid

variable {M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- The source substitution in exponent indices, using its integer-index binomial. -/
def exponentSubstitute (f : FormalDistribution M) : FormalDistribution M :=
  fun a b ↦ ∑ᶠ k : ℤ, Int.exponentBinomial (a + k) k • f (a + k) (b - k)

/-- A coefficient of the source substitution is its integer-index weighted sum. -/
@[simp]
theorem exponentSubstitute_apply (f : FormalDistribution M) (a b : ℤ) :
    exponentSubstitute f a b = ∑ᶠ k : ℤ, Int.exponentBinomial (a + k) k • f (a + k) (b - k) :=
  (rfl)

/-- Local source additivity requires both weighted coefficient sums to be finite. -/
theorem exponentSubstitute_add (f g : FormalDistribution M) (a b : ℤ)
    (hf : Function.HasFiniteSupport
      (fun k : ℤ ↦ Int.exponentBinomial (a + k) k • f (a + k) (b - k)))
    (hg : Function.HasFiniteSupport
      (fun k : ℤ ↦ Int.exponentBinomial (a + k) k • g (a + k) (b - k))) :
    exponentSubstitute (f + g) a b = exponentSubstitute f a b + exponentSubstitute g a b := by
  simp only [exponentSubstitute_apply, Pi.add_apply, smul_add]
  exact finsum_add_distrib hf hg

end ComplexMonoid

section ComplexModule

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The full substitution dictionary holds at every pair of integer indices. -/
theorem reindex_exponentSubstitute (f : FormalDistribution M) :
    reindex (exponentSubstitute f) = FormalDistribution.substitute (reindex f) := by
  funext p q
  rw [reindex_apply, FormalDistribution.substitute_apply]
  rw [exponentSubstitute_apply, ← TauCeti.finsum_comp_eq_of_injective
    (g := fun k : ℕ ↦ (k : ℤ)) (Nat.cast_injective (R := ℤ))]
  · apply finsum_congr
    intro k
    rw [Int.exponentBinomial_reindex, Int.cast_smul_eq_zsmul ℂ]
    congr 1
    rw [reindex_apply]
    congr 1 <;> omega
  · intro k hk
    have hneg : k < 0 := by simpa only [Nat.range_cast_int, Set.mem_Ici, not_le] using hk
    rw [Int.exponentBinomial_of_neg _ hneg, zero_smul]

/-- Every source difference power becomes the corresponding native substitution shift.
Only the final antidiagonal has a finite-support hypothesis. -/
theorem reindex_exponentSubstitute_mulSub_iterate (N : ℕ) (f : FormalDistribution M)
    (p q : ℤ) (hf : Function.HasFiniteSupport
      (fun k : ℕ ↦ reindex f (p + N - k) (q + k))) :
    reindex (exponentSubstitute ((exponentMulSub^[N]) f)) p q =
      reindex (exponentSubstitute f) (p + N) q := by
  rw [reindex_exponentSubstitute, reindex_exponentMulSub_iterate,
    FormalDistribution.substitute_mulSub_pow N _ p q hf, reindex_exponentSubstitute]

end ComplexModule

section Zero

variable {M : Type*} [Zero M]

/-- A uniform source second-exponent lower bound gives every native antidiagonal tail. -/
theorem antidiagonal_tail_of_uniform_lower_bound (f : FormalDistribution M)
    (hf : ∃ B : ℤ, ∀ a b : ℤ, b < B → f a b = 0) :
    ∀ s : ℤ, ∃ B : ℤ, ∀ n : ℤ, B ≤ n → reindex f (s - n) n = 0 := by
  obtain ⟨B, hB⟩ := hf
  intro s
  refine ⟨-B, fun n hn ↦ ?_⟩
  rw [reindex_apply]
  exact hB (-(s - n) - 1) (-n - 1) (by omega)

/-- Uniform source truncation supplies finite support on the final antidiagonal for every
shift. -/
theorem hasFiniteSupport_reindex_antidiagonal_of_uniform_lower_bound
    (f : FormalDistribution M) (hf : ∃ B : ℤ, ∀ a b : ℤ, b < B → f a b = 0)
    (N : ℕ) (p q : ℤ) :
    Function.HasFiniteSupport (fun k : ℕ ↦ reindex f (p + N - k) (q + k)) := by
  obtain ⟨B, hB⟩ := antidiagonal_tail_of_uniform_lower_bound f hf (p + N + q)
  exact FormalDistribution.hasFiniteSupport_antidiagonal_of_tail (reindex f) (p + N) q B hB

end Zero

/-- The native tail does not imply uniform source truncation: a diagonal indicator
has at most one nonzero coefficient on each antidiagonal, and no uniform lower bound. -/
theorem exists_antidiagonal_tail_not_uniform_lower_bound :
    ∃ f : FormalDistribution ℂ,
      (∀ s : ℤ, ∃ B : ℤ, ∀ n : ℤ, B ≤ n → reindex f (s - n) n = 0) ∧
      ¬ (∃ B : ℤ, ∀ a b : ℤ, b < B → f a b = 0) := by
  refine ⟨fun a b ↦ if a = b then 1 else 0, ?_, ?_⟩
  · intro s
    refine ⟨max s 0 + 1, fun n hn ↦ ?_⟩
    rw [reindex_apply]
    rw [ite_eq_right]
    have h₁ := le_max_left s 0
    have h₂ := le_max_right s 0
    omega
  · rintro ⟨B, hB⟩
    have h := hB (B - 1) (B - 1) (by omega)
    simp at h

section AddCommGroup

variable {M : Type*} [AddCommGroup M]

/-- A formal distribution whose source coefficients vanish below a uniform bound in the second
exponent is zero as soon as some power of the variable difference annihilates it. -/
theorem eq_zero_of_exponentMulSub_iterate_eq_zero_of_uniform_lower_bound
    {f : FormalDistribution M} {N : ℕ} (hN : (exponentMulSub^[N]) f = 0)
    (hf : ∃ B : ℤ, ∀ a b : ℤ, b < B → f a b = 0) : f = 0 := by
  apply (reindex_eq_zero_iff f).mp
  apply FormalDistribution.eq_zero_of_mulSub_pow_eq_zero_of_antidiagonal_tail
  · rw [← reindex_exponentMulSub_iterate, hN, reindex_zero]
  · exact antidiagonal_tail_of_uniform_lower_bound f hf

end AddCommGroup

end TauCeti.VertexCoefficientComparison
