/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Hypergeometric.WildPrimes
public import TauCeti.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Totient

/-!
# The `p`-parts and prime-to-`p` parts of a cyclotomic datum

This file develops the `p`-parts and prime-to-`p` parts of a cyclotomic datum, following
D. P. Roberts and F. Rodriguez-Villegas, *Hypergeometric motives* (2022).  For a prime
`p` and an index `u = p^s v` with `p ∤ v`, the `p`-primary and prime-to-`p` projections of the
index multisets are

* `A' := A.bind (u ↦ (φ v) copies of p^s)` and `B'` likewise;
* `C := A' ∩ B'`, `A_p := A' − C`, `B_p := B' − C` (the primary projections);
* `A^(p) := A.bind (u ↦ (φ (p^s)) copies of v)` and `B^(p)` likewise (the raw prime-to-`p`
  projections), with `C^p := A^(p) ∩ B^(p)`, `A^p := A^(p) − C^p` and `B^p := B^(p) − C^p`.

Thus `A_p, B_p` and `A^p, B^p` are the cancelled projections of the paper, while `primaryA/B` and
`primeToPartA/B` name the raw uncancelled projections.

This milestone records the arithmetic decomposition `u = p^s v`, the multiplicity-preserving
totient sums, and the definitions of `primaryA/B`, `commonPart`, `primaryPartA/B`,
`primeToPartA/B`, `primeToPartCommon` and `primeToPartPartA/B`.
-/

public section

namespace TauCeti.Hypergeometric

/-! ### The `p`-part decomposition of a natural number -/

/-- Multiplicativity of `φ` along the `p`-part decomposition. -/
theorem totient_eq_mul_parts (n p : ℕ) :
    Nat.totient n = Nat.totient (ordProj[p] n) * Nat.totient (ordCompl[p] n) := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.totient_mul (Nat.coprime_ordProj_ordCompl n p)]

/-- The totient sum of a bind of replicated indices is the totient sum of the index multiset:
the multiplicity of `g u` is `φ(f u)`, chosen so that the contributions multiply to `φ(u)`. -/
private theorem sum_map_totient_bind_replicate (S : Multiset ℕ) (f g : ℕ → ℕ)
    (hfg : ∀ u ∈ S, Nat.totient (f u) * Nat.totient (g u) = Nat.totient u) :
    (((S.bind fun u ↦ Multiset.replicate (Nat.totient (f u)) (g u)).map Nat.totient).sum) =
      (S.map Nat.totient).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind]
  congr 1
  refine Multiset.map_congr rfl fun u hu ↦ ?_
  simp only [Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul]
  exact hfg u hu

/-! ### The projected multisets -/

namespace CyclotomicData

variable (D : CyclotomicData)

/-- The raw `p`-primary index multiset `A'`. -/
noncomputable def primaryA (p : ℕ) : Multiset ℕ :=
  D.A.bind fun u ↦ Multiset.replicate (Nat.totient (ordCompl[p] u)) (ordProj[p] u)

/-- The raw `p`-primary index multiset `B'`. -/
noncomputable def primaryB (p : ℕ) : Multiset ℕ :=
  D.B.bind fun u ↦ Multiset.replicate (Nat.totient (ordCompl[p] u)) (ordProj[p] u)

/-- The raw (uncancelled) prime-to-`p` index multiset `A^(p)`; the cancelled prime-to-`p`
projection `A^p` is `primeToPartPartA`. -/
noncomputable def primeToPartA (p : ℕ) : Multiset ℕ :=
  D.A.bind fun u ↦ Multiset.replicate (Nat.totient (ordProj[p] u)) (ordCompl[p] u)

/-- The raw (uncancelled) prime-to-`p` index multiset `B^(p)`; the cancelled prime-to-`p`
projection `B^p` is `primeToPartPartB`. -/
noncomputable def primeToPartB (p : ℕ) : Multiset ℕ :=
  D.B.bind fun u ↦ Multiset.replicate (Nat.totient (ordProj[p] u)) (ordCompl[p] u)

/-- The common submultiset `C_p = A' ∩ B'` of the primary projections. -/
noncomputable def commonPart (p : ℕ) : Multiset ℕ := D.primaryA p ∩ D.primaryB p

/-- `A_p = A' − C_p`: the primary projection of `A`. -/
noncomputable def primaryPartA (p : ℕ) : Multiset ℕ := D.primaryA p - D.commonPart p

/-- `B_p = B' − C_p`: the primary projection of `B`. -/
noncomputable def primaryPartB (p : ℕ) : Multiset ℕ := D.primaryB p - D.commonPart p

/-- The common submultiset `C^p = A^(p) ∩ B^(p)` of the raw prime-to-`p` projections; the
cancelled projections are `A^p = A^(p) − C^p` and `B^p = B^(p) − C^p`. -/
noncomputable def primeToPartCommon (p : ℕ) : Multiset ℕ :=
  D.primeToPartA p ∩ D.primeToPartB p

/-- `A^p = A^(p) − C^p`: the prime-to-`p` projection of `A`, after cancelling the common part. -/
noncomputable def primeToPartPartA (p : ℕ) : Multiset ℕ :=
  D.primeToPartA p - D.primeToPartCommon p

/-- `B^p = B^(p) − C^p`: the prime-to-`p` projection of `B`, after cancelling the common part. -/
noncomputable def primeToPartPartB (p : ℕ) : Multiset ℕ :=
  D.primeToPartB p - D.primeToPartCommon p

theorem commonPart_le_left (p : ℕ) : D.commonPart p ≤ D.primaryA p :=
  Multiset.inter_le_left

theorem commonPart_le_right (p : ℕ) : D.commonPart p ≤ D.primaryB p :=
  Multiset.inter_le_right

theorem primeToPartCommon_le_left (p : ℕ) : D.primeToPartCommon p ≤ D.primeToPartA p :=
  Multiset.inter_le_left

theorem primeToPartCommon_le_right (p : ℕ) : D.primeToPartCommon p ≤ D.primeToPartB p :=
  Multiset.inter_le_right

/-- Both raw `p`-primary projections preserve the degree (totient sum). -/
theorem sum_totient_primaryA (p : ℕ) :
    ((D.primaryA p).map Nat.totient).sum = D.degree := by
  rw [← D.sum_map_totient_A]
  refine sum_map_totient_bind_replicate D.A (fun u ↦ ordCompl[p] u) (fun u ↦ ordProj[p] u)
    fun u _ ↦ ?_
  rw [mul_comm]
  exact (totient_eq_mul_parts u p).symm

theorem sum_totient_primaryB (p : ℕ) :
    ((D.primaryB p).map Nat.totient).sum = D.degree := by
  rw [← D.sum_map_totient_B]
  refine sum_map_totient_bind_replicate D.B (fun u ↦ ordCompl[p] u) (fun u ↦ ordProj[p] u)
    fun u _ ↦ ?_
  rw [mul_comm]
  exact (totient_eq_mul_parts u p).symm

/-- Both raw prime-to-`p` projections preserve the degree (totient sum). -/
theorem sum_totient_primeToPartA (p : ℕ) :
    ((D.primeToPartA p).map Nat.totient).sum = D.degree := by
  rw [← D.sum_map_totient_A]
  refine sum_map_totient_bind_replicate D.A (fun u ↦ ordProj[p] u) (fun u ↦ ordCompl[p] u)
    fun u _ ↦ ?_
  exact (totient_eq_mul_parts u p).symm

theorem sum_totient_primeToPartB (p : ℕ) :
    ((D.primeToPartB p).map Nat.totient).sum = D.degree := by
  rw [← D.sum_map_totient_B]
  refine sum_map_totient_bind_replicate D.B (fun u ↦ ordProj[p] u) (fun u ↦ ordCompl[p] u)
    fun u _ ↦ ?_
  exact (totient_eq_mul_parts u p).symm

/-- The multisets `S − S ∩ T` and `T − S ∩ T` are disjoint: an element of both would give
strictly opposite count inequalities. -/
private theorem disjoint_sub_inter (S T : Multiset ℕ) :
    Disjoint (S - S ∩ T) (T - S ∩ T) := by
  rw [Multiset.sub_inter S T]
  have h : T - S ∩ T = T - S := by
    rw [Multiset.inter_comm S T, Multiset.sub_inter T S]
  rw [h, Multiset.disjoint_left]
  intro x hxS hxT
  rw [Multiset.mem_sub] at hxS hxT
  omega

theorem disjoint_primaryPart (p : ℕ) :
    Disjoint (D.primaryPartA p) (D.primaryPartB p) := by
  simpa only [primaryPartA, primaryPartB, commonPart] using
    disjoint_sub_inter (D.primaryA p) (D.primaryB p)

theorem disjoint_primeToPartPart (p : ℕ) :
    Disjoint (D.primeToPartPartA p) (D.primeToPartPartB p) := by
  simpa only [primeToPartPartA, primeToPartPartB, primeToPartCommon] using
    disjoint_sub_inter (D.primeToPartA p) (D.primeToPartB p)

/-- Cancelling a submultiset `C ≤ S` splits the totient sum of `S`. -/
private theorem sum_map_totient_sub_add_cancel {S C : Multiset ℕ} (hC : C ≤ S) :
    ((S - C).map Nat.totient).sum + (C.map Nat.totient).sum = (S.map Nat.totient).sum := by
  have h := congrArg (fun m ↦ (m.map Nat.totient).sum) (Multiset.sub_add_cancel hC)
  simpa [Multiset.map_add, Multiset.sum_add] using h

theorem sum_totient_primaryPartA_eq (p : ℕ) :
    ((D.primaryPartA p).map Nat.totient).sum =
      ((D.primaryPartB p).map Nat.totient).sum := by
  have hA := sum_map_totient_sub_add_cancel (D.commonPart_le_left p)
  have hB := sum_map_totient_sub_add_cancel (D.commonPart_le_right p)
  rw [D.sum_totient_primaryA p] at hA
  rw [D.sum_totient_primaryB p] at hB
  change ((D.primaryA p - D.commonPart p).map Nat.totient).sum =
    ((D.primaryB p - D.commonPart p).map Nat.totient).sum
  omega

theorem sum_totient_primeToPartPartA_eq (p : ℕ) :
    ((D.primeToPartPartA p).map Nat.totient).sum =
      ((D.primeToPartPartB p).map Nat.totient).sum := by
  have hA := sum_map_totient_sub_add_cancel (D.primeToPartCommon_le_left p)
  have hB := sum_map_totient_sub_add_cancel (D.primeToPartCommon_le_right p)
  rw [D.sum_totient_primeToPartA p] at hA
  rw [D.sum_totient_primeToPartB p] at hB
  change ((D.primeToPartA p - D.primeToPartCommon p).map Nat.totient).sum =
    ((D.primeToPartB p - D.primeToPartCommon p).map Nat.totient).sum
  omega

/-- An index of `S.bind (u ↦ replicate (f u) (g u))` that survives subtracting `C` is `g u`
for some `u ∈ S`. -/
private theorem exists_of_mem_bind_replicate_sub {S C : Multiset ℕ} {f g : ℕ → ℕ} {n : ℕ}
    (h : n ∈ S.bind (fun u ↦ Multiset.replicate (f u) (g u)) - C) :
    ∃ u ∈ S, n = g u := by
  have h' : n ∈ S.bind fun u ↦ Multiset.replicate (f u) (g u) :=
    Multiset.mem_of_le (Multiset.sub_le_self _ _) h
  simp only [Multiset.mem_bind, Multiset.mem_replicate] at h'
  obtain ⟨u, hu, _, rfl⟩ := h'
  exact ⟨u, hu, rfl⟩

private theorem mem_primaryA_of_mem_primaryPartA {n : ℕ}
    (h : n ∈ D.primaryPartA p) : ∃ u ∈ D.A, n = ordProj[p] u :=
  exists_of_mem_bind_replicate_sub (S := D.A) (C := D.commonPart p)
    (f := fun u ↦ Nat.totient (ordCompl[p] u)) (g := fun u ↦ ordProj[p] u) h

private theorem mem_primaryB_of_mem_primaryPartB {n : ℕ}
    (h : n ∈ D.primaryPartB p) : ∃ u ∈ D.B, n = ordProj[p] u :=
  exists_of_mem_bind_replicate_sub (S := D.B) (C := D.commonPart p)
    (f := fun u ↦ Nat.totient (ordCompl[p] u)) (g := fun u ↦ ordProj[p] u) h

private theorem mem_primeToPartA_of_mem_primeToPartPartA {n : ℕ}
    (h : n ∈ D.primeToPartPartA p) : ∃ u ∈ D.A, n = ordCompl[p] u :=
  exists_of_mem_bind_replicate_sub (S := D.A) (C := D.primeToPartCommon p)
    (f := fun u ↦ Nat.totient (ordProj[p] u)) (g := fun u ↦ ordCompl[p] u) h

private theorem mem_primeToPartB_of_mem_primeToPartPartB {n : ℕ}
    (h : n ∈ D.primeToPartPartB p) : ∃ u ∈ D.B, n = ordCompl[p] u :=
  exists_of_mem_bind_replicate_sub (S := D.B) (C := D.primeToPartCommon p)
    (f := fun u ↦ Nat.totient (ordProj[p] u)) (g := fun u ↦ ordCompl[p] u) h

/-- The `p`-primary projection `(A_p, B_p)` is again a cyclotomic datum. -/
noncomputable def primaryData (p : ℕ) (hp : p.Prime) : CyclotomicData where
  A := D.primaryPartA p
  B := D.primaryPartB p
  pos := by
    intro n hn
    rcases Multiset.mem_add.mp hn with hnA | hnB
    · obtain ⟨u, _, rfl⟩ := D.mem_primaryA_of_mem_primaryPartA hnA
      exact pow_pos hp.pos _
    · obtain ⟨u, _, rfl⟩ := D.mem_primaryB_of_mem_primaryPartB hnB
      exact pow_pos hp.pos _
  disjoint := D.disjoint_primaryPart p
  totient_sum_eq := D.sum_totient_primaryPartA_eq p

/-- The prime-to-`p` projection `(A^p, B^p)` is again a cyclotomic datum. -/
noncomputable def primeToPartData (p : ℕ) (hp : p.Prime) : CyclotomicData where
  A := D.primeToPartPartA p
  B := D.primeToPartPartB p
  pos := by
    intro n hn
    rcases Multiset.mem_add.mp hn with hnA | hnB
    · obtain ⟨u, hu, rfl⟩ := D.mem_primeToPartA_of_mem_primeToPartPartA hnA
      exact Nat.div_pos (Nat.ordProj_le p (D.pos_of_mem_A hu).ne') (pow_pos hp.pos _)
    · obtain ⟨u, hu, rfl⟩ := D.mem_primeToPartB_of_mem_primeToPartPartB hnB
      exact Nat.div_pos (Nat.ordProj_le p (D.pos_of_mem_B hu).ne') (pow_pos hp.pos _)
  disjoint := D.disjoint_primeToPartPart p
  totient_sum_eq := D.sum_totient_primeToPartPartA_eq p

/-- The wild primes of the primary projection are all equal to `p`. -/
theorem primaryData_wildPrimes_subset (hp : p.Prime) :
    (D.primaryData p hp).wildPrimes ⊆ {p} := by
  intro q hq
  rw [CyclotomicData.mem_wildPrimes] at hq
  obtain ⟨hqprime, n, hn, hqn⟩ := hq
  rcases Multiset.mem_add.mp hn with hnA | hnB
  · obtain ⟨u, _, rfl⟩ := D.mem_primaryA_of_mem_primaryPartA hnA
    simpa using Nat.prime_eq_prime_of_dvd_pow hqprime hp hqn
  · obtain ⟨u, _, rfl⟩ := D.mem_primaryB_of_mem_primaryPartB hnB
    simpa using Nat.prime_eq_prime_of_dvd_pow hqprime hp hqn

/-- `p` is not wild for the prime-to-`p` projection. -/
theorem primeToPartData_not_isWild (hp : p.Prime) :
    ¬ (D.primeToPartData p hp).IsWild p := by
  rw [CyclotomicData.isWild_iff]
  rintro ⟨_, n, hn, hpn⟩
  rcases Multiset.mem_add.mp hn with hnA | hnB
  · obtain ⟨u, hu, rfl⟩ := D.mem_primeToPartA_of_mem_primeToPartPartA hnA
    exact Nat.not_dvd_ordCompl hp (D.pos_of_mem_A hu).ne' hpn
  · obtain ⟨u, hu, rfl⟩ := D.mem_primeToPartB_of_mem_primeToPartPartB hnB
    exact Nat.not_dvd_ordCompl hp (D.pos_of_mem_B hu).ne' hpn

theorem primeToPartData_denominator_coprime (hp : p.Prime) :
    Nat.Coprime p (D.primeToPartData p hp).toParameters.denominator :=
  (CyclotomicData.not_isWild_iff_coprime_denominator _ hp).mp
    (D.primeToPartData_not_isWild hp)

/-- The common denominator of the primary projection is a power of `p`. -/
theorem primaryData_denominator_primePower (hp : p.Prime) :
    ∃ s, (D.primaryData p hp).toParameters.denominator = p ^ s := by
  refine ⟨(D.primaryData p hp).toParameters.denominator.primeFactorsList.length, ?_⟩
  refine Nat.eq_prime_pow_of_unique_prime_dvd
    (D.primaryData p hp).toParameters.denominator_pos.ne' ?_
  intro q hqprime hq
  have hwild : q ∈ (D.primaryData p hp).wildPrimes :=
    ((D.primaryData p hp).isWild_iff_mem).mp
      (((D.primaryData p hp).isWild_iff_dvd_denominator hqprime).mpr hq)
  simpa using D.primaryData_wildPrimes_subset hp hwild

theorem primaryData_degree_add_common (hp : p.Prime) :
    (D.primaryData p hp).degree +
      ((D.commonPart p).map Nat.totient).sum = D.degree := by
  rw [← (D.primaryData p hp).sum_map_totient_A]
  dsimp only [primaryData]
  rw [primaryPartA, sum_map_totient_sub_add_cancel (D.commonPart_le_left p),
    D.sum_totient_primaryA p]

theorem primeToPartData_degree_add_common (hp : p.Prime) :
    (D.primeToPartData p hp).degree +
      ((D.primeToPartCommon p).map Nat.totient).sum = D.degree := by
  rw [← (D.primeToPartData p hp).sum_map_totient_A]
  dsimp only [primeToPartData]
  rw [primeToPartPartA, sum_map_totient_sub_add_cancel (D.primeToPartCommon_le_left p),
    D.sum_totient_primeToPartA p]

/-! ### Primitive classes of the projections -/

/-- Replicating an index multiplies the multiset of primitive classes.  The proof is extensional,
through `count_primitiveClasses`; `primitiveClasses` itself is not unfolded, since its body is
not exposed outside `Dictionary`. -/
theorem primitiveClasses_replicate (m a : ℕ) :
    primitiveClasses (Multiset.replicate m a) =
      m • primitiveClasses {a} := by
  ext x
  simp only [count_primitiveClasses, Multiset.count_nsmul, Multiset.count_replicate,
    Multiset.count_singleton]
  split_ifs <;> simp_all

/-- Primitive classes commute with `Multiset.bind`.  The proof is extensional, through
`count_primitiveClasses` and `Multiset.count_bind`; `primitiveClasses` itself is not unfolded,
since its body is not exposed outside `Dictionary`. -/
theorem primitiveClasses_bind (A : Multiset ℕ) (f : ℕ → Multiset ℕ) :
    primitiveClasses (A.bind f) = A.bind fun u => primitiveClasses (f u) := by
  ext x
  rw [count_primitiveClasses, Multiset.count_bind, Multiset.count_bind]
  congr 1
  refine Multiset.map_congr rfl fun u _ => ?_
  rw [count_primitiveClasses]

theorem primitiveClasses_primaryA (p : ℕ) :
    primitiveClasses (D.primaryA p) =
      D.A.bind fun u => (Nat.totient (ordCompl[p] u)) •
        (primitiveClasses {ordProj[p] u}) := by
  simp only [primaryA, primitiveClasses_bind, primitiveClasses_replicate]

theorem primitiveClasses_primaryB (p : ℕ) :
    primitiveClasses (D.primaryB p) =
      D.B.bind fun u => (Nat.totient (ordCompl[p] u)) •
        (primitiveClasses {ordProj[p] u}) := by
  simp only [primaryB, primitiveClasses_bind, primitiveClasses_replicate]

theorem primitiveClasses_primeToPartA (p : ℕ) :
    primitiveClasses (D.primeToPartA p) =
      D.A.bind fun u => (Nat.totient (ordProj[p] u)) •
        (primitiveClasses {ordCompl[p] u}) := by
  simp only [primeToPartA, primitiveClasses_bind, primitiveClasses_replicate]

theorem primitiveClasses_primeToPartB (p : ℕ) :
    primitiveClasses (D.primeToPartB p) =
      D.B.bind fun u => (Nat.totient (ordProj[p] u)) •
        (primitiveClasses {ordCompl[p] u}) := by
  simp only [primeToPartB, primitiveClasses_bind, primitiveClasses_replicate]

/-- Taking primitive classes commutes with multiset subtraction, with no containment
hypothesis. -/
theorem primitiveClasses_sub (A C : Multiset ℕ) :
    primitiveClasses (A - C) = primitiveClasses A - primitiveClasses C := by
  ext x
  simp only [count_primitiveClasses, Multiset.count_sub]

/-- The primary parameter multiset is the retained-multiplicity `p`-primary projection
`D.A.bind (u ↦ φ(v) • α(p^s))`, minus the common part after cancellation. -/
theorem toParameters_primaryData_α_eq (hp : p.Prime) :
    (D.primaryData p hp).toParameters.α =
      (D.A.bind fun u => (Nat.totient (ordCompl[p] u)) •
        (primitiveClasses {ordProj[p] u})) - primitiveClasses (D.commonPart p) := by
  rw [(D.primaryData p hp).toParameters_α]
  dsimp only [primaryData]
  rw [primaryPartA, primitiveClasses_sub, D.primitiveClasses_primaryA p]

theorem toParameters_primaryData_β_eq (hp : p.Prime) :
    (D.primaryData p hp).toParameters.β =
      (D.B.bind fun u => (Nat.totient (ordCompl[p] u)) •
        (primitiveClasses {ordProj[p] u})) - primitiveClasses (D.commonPart p) := by
  rw [(D.primaryData p hp).toParameters_β]
  dsimp only [primaryData]
  rw [primaryPartB, primitiveClasses_sub, D.primitiveClasses_primaryB p]

theorem toParameters_primeToPartData_α_eq (hp : p.Prime) :
    (D.primeToPartData p hp).toParameters.α =
      (D.A.bind fun u => (Nat.totient (ordProj[p] u)) •
        (primitiveClasses {ordCompl[p] u})) -
          primitiveClasses (D.primeToPartCommon p) := by
  rw [(D.primeToPartData p hp).toParameters_α]
  dsimp only [primeToPartData]
  rw [primeToPartPartA, primitiveClasses_sub, D.primitiveClasses_primeToPartA p]

theorem toParameters_primeToPartData_β_eq (hp : p.Prime) :
    (D.primeToPartData p hp).toParameters.β =
      (D.B.bind fun u => (Nat.totient (ordProj[p] u)) •
        (primitiveClasses {ordCompl[p] u})) -
          primitiveClasses (D.primeToPartCommon p) := by
  rw [(D.primeToPartData p hp).toParameters_β]
  dsimp only [primeToPartData]
  rw [primeToPartPartB, primitiveClasses_sub, D.primitiveClasses_primeToPartB p]

theorem primaryData_alpha_addOrderOf (hp : p.Prime)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ (D.primaryData p hp).toParameters.α) :
    ∃ s, addOrderOf x = p ^ s := by
  rw [(D.primaryData p hp).toParameters_α, mem_primitiveClasses] at hx
  dsimp only [primaryData] at hx
  obtain ⟨u, _, hu⟩ := D.mem_primaryA_of_mem_primaryPartA hx
  exact ⟨u.factorization p, hu⟩

theorem primaryData_beta_addOrderOf (hp : p.Prime)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ (D.primaryData p hp).toParameters.β) :
    ∃ s, addOrderOf x = p ^ s := by
  rw [(D.primaryData p hp).toParameters_β, mem_primitiveClasses] at hx
  dsimp only [primaryData] at hx
  obtain ⟨u, _, hu⟩ := D.mem_primaryB_of_mem_primaryPartB hx
  exact ⟨u.factorization p, hu⟩

theorem primeToPartData_alpha_coprime (hp : p.Prime)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ (D.primeToPartData p hp).toParameters.α) :
    Nat.Coprime p (addOrderOf x) := by
  have hmem : x ∈ (D.primeToPartData p hp).toParameters.α +
      (D.primeToPartData p hp).toParameters.β :=
    Multiset.mem_add.mpr (Or.inl hx)
  exact (D.primeToPartData_denominator_coprime hp).of_dvd_right
    ((D.primeToPartData p hp).toParameters.addOrderOf_dvd_denominator hmem)

theorem primeToPartData_beta_coprime (hp : p.Prime)
    {x : AddCircle (1 : ℚ)} (hx : x ∈ (D.primeToPartData p hp).toParameters.β) :
    Nat.Coprime p (addOrderOf x) := by
  have hmem : x ∈ (D.primeToPartData p hp).toParameters.α +
      (D.primeToPartData p hp).toParameters.β :=
    Multiset.mem_add.mpr (Or.inr hx)
  exact (D.primeToPartData_denominator_coprime hp).of_dvd_right
    ((D.primeToPartData p hp).toParameters.addOrderOf_dvd_denominator hmem)

end CyclotomicData

end TauCeti.Hypergeometric
