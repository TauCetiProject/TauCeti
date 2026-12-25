/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Prime.Defs
public import Mathlib.RingTheory.Ideal.Maps

/-! # Subsemiring membership, finite patching and factorisation through a range

For a subsemiring containing the kernel of a ring homomorphism, membership can be
tested in its image, and pulling back that image recovers the original subsemiring.
Finite certificates for one also test membership from denominator-cleared products, in either
multiplication order. No membership assumption is needed on the denominators themselves.
Membership also follows in the prime-power case when the second clearing factor is
not divisible by the prime.

A ring homomorphism with values in the range of an injective ring homomorphism factors through it
(`RingHom.exists_comp_eq_of_forall_mem_rangeS`).
-/

public section

namespace Subsemiring

variable {A B : Type*} [Ring A] [Ring B]

/-- A subsemiring containing the kernel contains every lift of each image point. -/
theorem mem_map_iff_mem_of_ker_subset {f : A →+* B} {P : Subsemiring A}
    (hker : (RingHom.ker f : Set A) ⊆ P) {x : A} : f x ∈ P.map f ↔ x ∈ P := by
  rw [mem_map]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hk : x - y ∈ P := hker (RingHom.mem_ker.mpr (by rw [map_sub, hxy, sub_self]))
  simpa using P.add_mem hy hk

/-- Pulling back the image recovers a subsemiring containing the kernel. -/
@[simp] theorem comap_map_eq_of_ker_subset {f : A →+* B} {P : Subsemiring A}
    (hker : (RingHom.ker f : Set A) ⊆ P) : (P.map f).comap f = P := by
  ext x
  exact mem_map_iff_mem_of_ker_subset hker

/-- An element is in the subsemiring if a power of a prime regular in the ambient semiring
clears it into the subsemiring and another clearing factor is not divisible by that prime.
This is the prime-clearing argument from Fomin, Williams and Zelevinsky's
*Introduction to Cluster Algebras*, Chapter 3, adapted from AxiomMath's
`ClusterAlgebras/LaurentPhenomenon/StepOne.lean` at `c597eceb9b394614005208ea9c62fd4cfff7b589`. -/
theorem mem_of_mul_prime_pow_mem_of_mul_mem {D : Type*} [CommSemiring D]
    (A : Subsemiring D) {p q : A} (hp : Prime p) (hregular : IsRightRegular (p : D))
    (hn : ¬ p ∣ q) {x : D} {n : ℕ} (hpow : x * (p : D) ^ n ∈ A)
    (hq : x * (q : D) ∈ A) : x ∈ A := by
  induction n with
  | zero => simpa only [pow_zero, mul_one] using hpow
  | succ n ih =>
    let a : A := ⟨x * (p : D) ^ (n + 1), hpow⟩
    let b : A := ⟨x * (q : D), hq⟩
    have hd : p ∣ a * q := by
      refine ⟨b * p ^ n, Subtype.ext ?_⟩
      simp only [a, b, Subsemiring.coe_mul, Subsemiring.coe_pow, pow_succ]
      ac_rfl
    obtain ⟨w, hw⟩ := (hp.dvd_or_dvd hd).resolve_right hn
    have hw' : x * (p : D) ^ n * (p : D) = (w : D) * (p : D) := by
      simpa only [a, Subsemiring.coe_mul, pow_succ, ← mul_assoc, mul_comm (p : D) (w : D)] using
        congrArg Subtype.val hw
    exact ih ((hregular hw').symm ▸ w.property)

end Subsemiring


namespace NonUnitalSubsemiringClass

variable {R S ι : Type*} [Semiring R] [SetLike S R] [NonUnitalSubsemiringClass S R]

/-- A certificate `∑ aᵢ uᵢ = 1`, with `uᵢ` and `f aᵢ` in `H`, implies `f ∈ H`.
The individual `aᵢ` need not belong to `H`. -/
theorem mem_of_sum_mul_eq_one (H : S) (s : Finset ι) (a u : ι → R) {f : R}
    (h1 : ∑ i ∈ s, a i * u i = 1) (hu : ∀ i ∈ s, u i ∈ H)
    (hf : ∀ i ∈ s, f * a i ∈ H) : f ∈ H := by
  rw [← mul_one f, ← h1, Finset.mul_sum]
  exact sum_mem fun i hi ↦ by
    rw [← mul_assoc]
    exact mul_mem (hf i hi) (hu i hi)

/-- A certificate `∑ uᵢ aᵢ = 1`, with `uᵢ` and `aᵢ f` in `H`, implies `f ∈ H`.
The individual `aᵢ` need not belong to `H`. -/
theorem mem_of_sum_mul_eq_one_left (H : S) (s : Finset ι) (u a : ι → R) {f : R}
    (h1 : ∑ i ∈ s, u i * a i = 1) (hu : ∀ i ∈ s, u i ∈ H)
    (hf : ∀ i ∈ s, a i * f ∈ H) : f ∈ H := by
  rw [← one_mul f, ← h1, Finset.sum_mul]
  exact sum_mem fun i hi ↦ by
    rw [mul_assoc]
    exact mul_mem (hu i hi) (hf i hi)

end NonUnitalSubsemiringClass

namespace RingHom

/-- A ring homomorphism with values in the range of an injective ring homomorphism factors through
it. For algebra homomorphisms this is `AlgHom.range_comp_left_of_injective`. -/
theorem exists_comp_eq_of_forall_mem_rangeS {T A B : Type*} [NonAssocSemiring T]
    [NonAssocSemiring A] [NonAssocSemiring B] {i : A →+* B} (hi : Function.Injective i)
    (f : T →+* B) (hf : ∀ t, f t ∈ i.rangeS) : ∃ g : T →+* A, i.comp g = f := by
  choose g hg using hf
  exact ⟨{ toFun := g
           map_one' := hi (by simp [hg])
           map_mul' := fun x y ↦ hi (by simp [hg])
           map_zero' := hi (by simp [hg])
           map_add' := fun x y ↦ hi (by simp [hg]) }, RingHom.ext hg⟩

/-- If `ι u * ι p = 1` with `u ∈ S` and `ι p ^ m * b = ι w` with `w ∈ S`, then `b` lifts to `S`.

Adapted and generalized from `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed` in
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` in `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_mem_subsemiring_of_pow_mul_eq {A B : Type*} [Semiring A] [Semiring B]
    (ι : A →+* B) {S : Subsemiring A} {p u w : A} {b : B} {m : ℕ} (hu : u ∈ S) (hw : w ∈ S)
    (hup : ι u * ι p = 1) (hb : ι p ^ m * b = ι w) : ∃ s ∈ S, ι s = b :=
  ⟨u ^ m * w, S.mul_mem (S.pow_mem hu m) hw, by
    rw [map_mul, map_pow, ← hb, ← mul_assoc, pow_mul_pow_eq_one m hup, one_mul]⟩

end RingHom
