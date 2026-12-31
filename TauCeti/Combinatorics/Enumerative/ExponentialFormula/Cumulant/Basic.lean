/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula.BellPolynomial.Basic
public import TauCeti.Order.Partition.Setoid
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Setoid
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# Formal moments and cumulants

A sequence `κ` with `κ 0 = 0` determines the sequence `μ = blockProductSum κ`, whose value at `n`
is the sum over the set partitions of `Fin n` of the products of the `κ #B` over the blocks `B`.
If `κ` is the sequence of cumulants of a probability law, `μ` is its sequence of moments. This file
inverts the relation: the *cumulant sequence* of `μ` is, for `n ≥ 1`,
`κₙ = ∑_P (-1) ^ (|P| - 1) (|P| - 1)! ∏_{B ∈ P} μ_{|B|}`,
the sum over the set partitions `P` of `Fin n`, and `κ₀ = 0`. Everything is formal: `μ` is any
sequence in a commutative ring, with `μ 0 = 1` where the inversion needs it.

Over a `ℚ`-algebra the relation between the exponential generating functions is
`egf μ = exp (egf κ)`, and the inversion is `egf κ = logOf (egf μ)`, where `PowerSeries.logOf F` is
the series `log (1 + X)` evaluated at `F - 1`. It is the compositional formula
`TauCeti.egf_sum_finpartition_eq_subst` for the outer series `log (1 + X)`. The two sides of each
identity of sequences are polynomials with integer coefficients in the entries of the sequences, so
the identity holds over `ℤ[x₀, x₁, …]`, which embeds in `ℚ[x₀, x₁, …]`, and therefore over every
commutative ring.

The coefficient `(-1) ^ (|P| - 1) (|P| - 1)!` is the Möbius function `μ(P, ⊤)` of the lattice of
set partitions, so the formula is also a Möbius inversion.

## Main declarations

* `TauCeti.cumulantSeq`: the cumulant sequence of a sequence.
* `TauCeti.cumulantSeq_eq_sum_Icc`: the formula for `cumulantSeq μ n` grouped by the number of
  blocks, `κₙ = ∑_{k=1}^n (-1) ^ (k - 1) (k - 1)! B_{n,k}(μ₁, μ₂, …)`, where `B_{n,k}` is the
  partial Bell polynomial `MvPolynomial.partialBell`.
* `TauCeti.eq_cumulantSeq_iff`: for `κ 0 = 0`, this formula at every `n ≥ 1` characterizes
  `κ = cumulantSeq μ`.
* `TauCeti.cumulantSeq_eq_sum_mu`: the formula with the Möbius function of the partition lattice.
* `TauCeti.egf_cumulantSeq`: `egf (cumulantSeq μ) = logOf (egf μ)` for `μ 0 = 1`.
* `TauCeti.egf_eq_subst_exp_iff_eq_cumulantSeq`: `egf μ = exp (egf κ)` if and only if
  `κ = cumulantSeq μ`, for `μ 0 = 1` and `κ 0 = 0`.
* `TauCeti.egf_eq_subst_exp_iff`: the same equivalence with the formula in partial Bell polynomials.
* `TauCeti.blockProductSum_cumulantSeq`, `TauCeti.cumulantSeq_blockProductSum`,
  `TauCeti.eq_blockProductSum_iff_eq_cumulantSeq`: over every commutative ring, `cumulantSeq` and
  `blockProductSum` are inverse to each other on the sequences with `μ 0 = 1` and `κ 0 = 0`.
* `TauCeti.forall_eq_eval_completeBell_iff`: over every commutative ring, for `μ 0 = 1`, the
  moments are the complete Bell polynomials in the cumulants, `μₙ = Yₙ(κ₁, …, κₙ)`, if and only if
  the cumulants are given by the formula in partial Bell polynomials.
* `TauCeti.cumulantSeq_hurwitzMul`: cumulants are additive, turning the binomial convolution of two
  moment sequences into a sum.

## References

* Jim Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Mathematics 1875, Springer,
  2006, Exercise 1.3.1, (1.30), p. 21.
* Ch. A. Charalambides, *Enumerative Combinatorics*, Chapman & Hall/CRC, 2002, (11.22), p. 424, and
  Example 11.4, p. 426.
-/

public section

open scoped Nat

namespace TauCeti

open Finset PowerSeries

variable {R : Type*} [CommRing R]

/-- The *cumulant sequence* of a sequence `μ`, thought of as a sequence of moments. Its value at
`n ≥ 1` is the sum, over the set partitions `P` of `Fin n`, of
`(-1) ^ (#P.parts - 1) * (#P.parts - 1)! * ∏ B ∈ P.parts, μ #B`, and its value at `0` is `0`. -/
def cumulantSeq (μ : ℕ → R) (n : ℕ) : R :=
  if n = 0 then 0 else
    ∑ P : Finpartition (univ : Finset (Fin n)),
      (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : R) * ∏ B ∈ P.parts, μ #B

@[simp]
theorem cumulantSeq_zero (μ : ℕ → R) : cumulantSeq μ 0 = 0 := by
  simp [cumulantSeq]

/-- The defining formula for the cumulants, at `n ≠ 0`. -/
theorem cumulantSeq_of_ne_zero (μ : ℕ → R) {n : ℕ} (hn : n ≠ 0) :
    cumulantSeq μ n = ∑ P : Finpartition (univ : Finset (Fin n)),
      (-1) ^ (#P.parts - 1) * ((#P.parts - 1)! : R) * ∏ B ∈ P.parts, μ #B :=
  ite_eq_right hn

/-- **The cumulants by number of blocks**: for every `n`,
`κₙ = ∑_{k=1}^n (-1) ^ (k - 1) (k - 1)! B_{n,k}(μ₁, μ₂, …)`, where the partial Bell polynomial
`B_{n,k}` collects the set partitions of `Fin n` into `k` blocks. For `n = 0` the sum is empty. -/
theorem cumulantSeq_eq_sum_Icc (μ : ℕ → R) (n : ℕ) :
    cumulantSeq μ n = ∑ k ∈ Icc 1 n, (-1) ^ (k - 1) * ((k - 1)! : R) *
      MvPolynomial.eval μ (MvPolynomial.partialBell R n k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [cumulantSeq_of_ne_zero μ hn, sum_finpartition_eq_sum_range_card_parts, card_univ,
    Fintype.card_fin]
  refine (sum_congr rfl fun k _ => ?_).trans (sum_subset (fun k hk => ?_) fun k _ hk => ?_).symm
  · rw [MvPolynomial.eval_partialBell, mul_sum]
    exact sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2]
  · exact mem_range.2 (Nat.lt_succ_of_le (mem_Icc.1 hk).2)
  · -- Only `k = 0` is left, and `B_{n,0} = 0` for `n ≠ 0`.
    obtain rfl : k = 0 := by simp_all
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

/-- A sequence `κ` with `κ 0 = 0` is the cumulant sequence of `μ` if and only if
`κₙ = ∑_{k=1}^n (-1) ^ (k - 1) (k - 1)! B_{n,k}(μ₁, μ₂, …)` for every `n ≥ 1`. -/
theorem eq_cumulantSeq_iff {μ κ : ℕ → R} (hκ : κ 0 = 0) :
    κ = cumulantSeq μ ↔ ∀ n, 1 ≤ n → κ n = ∑ k ∈ Icc 1 n, (-1) ^ (k - 1) * ((k - 1)! : R) *
      MvPolynomial.eval μ (MvPolynomial.partialBell R n k) := by
  refine ⟨fun h n _ => h ▸ cumulantSeq_eq_sum_Icc μ n, fun h => ?_⟩
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [hκ, cumulantSeq_zero]
  · rw [h n (Nat.one_le_iff_ne_zero.2 hn), cumulantSeq_eq_sum_Icc μ n]

/-- **The Möbius form of the cumulants**: for `n ≠ 0`, `κₙ` is the sum, over the set partitions
`P` of `Fin n`, of `μ(P, ⊤) ∏_{B ∈ P} μ_{|B|}`, with the Möbius function of the lattice of set
partitions, here the lattice of equivalence relations. -/
theorem cumulantSeq_eq_sum_mu (μ : ℕ → R) {n : ℕ} (hn : n ≠ 0)
    [LocallyFiniteOrder (Setoid (Fin n))] [DecidableEq (Setoid (Fin n))] :
    cumulantSeq μ n = ∑ P : Finpartition (univ : Finset (Fin n)),
      IncidenceAlgebra.mu R P.equivSetoid ⊤ * ∏ B ∈ P.parts, μ #B := by
  classical
  let _ (r : Setoid (Fin n)) : LocallyFiniteOrder (Setoid (Quotient r)) :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  rw [cumulantSeq_of_ne_zero μ hn]
  refine sum_congr rfl fun P _ => ?_
  rw [Setoid.mu_top_eq_mu_bot_top, Setoid.mu_bot_top, Finpartition.card_quotient_equivSetoid]

/-- The cumulants commute with ring homomorphisms. -/
theorem map_cumulantSeq {F S : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (μ : ℕ → R) (n : ℕ) : f (cumulantSeq μ n) = cumulantSeq (f ∘ μ) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [cumulantSeq_of_ne_zero _ hn]

/-- The cumulants commute with ring homomorphisms, as sequences. -/
theorem comp_cumulantSeq {F S : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (μ : ℕ → R) : f ∘ cumulantSeq μ = cumulantSeq (f ∘ μ) :=
  funext (map_cumulantSeq f μ)

section Algebra

variable [Algebra ℚ R]

/-- The exponential generating function of the cumulants is the logarithm of that of the
moments. -/
theorem egf_cumulantSeq (μ : ℕ → R) (hμ : μ 0 = 1) :
    egf (cumulantSeq μ) = logOf (egf μ) := by
  -- `egf μ - 1` is the exponential generating function of `μ` with `0` in place of its entry `μ 0`.
  have hsub : egf μ - 1 = egf (Function.update μ 0 0) := by
    ext (_ | n) <;> simp [hμ, coeff_one]
  rw [logOf_eq, hsub, log_eq_egf, ← egf_sum_finpartition_eq_subst _ _ (by simp), egf_inj]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    rw [cumulantSeq_of_ne_zero μ hn]
    refine sum_congr rfl fun P _ => ?_
    rw [ite_eq_right (P.parts_nonempty univ_nonempty.ne_empty).card_pos.ne']
    congr 1
    exact prod_congr rfl fun B hB => by
      rw [Function.update_of_ne (card_pos.2 (P.nonempty_of_mem_parts hB)).ne']

/-- **The moment–cumulant formula** for exponential generating functions. For sequences with
`μ 0 = 1` and `κ 0 = 0`, `egf μ = exp (egf κ)` if and only if `κ` is the cumulant sequence of `μ`,
that is, `κₙ = ∑_P (-1) ^ (|P| - 1) (|P| - 1)! ∏_{B ∈ P} μ_{|B|}` for every `n ≥ 1`. -/
theorem egf_eq_subst_exp_iff_eq_cumulantSeq {μ κ : ℕ → R} (hμ : μ 0 = 1) (hκ : κ 0 = 0) :
    egf μ = (exp R).subst (egf κ) ↔ κ = cumulantSeq μ := by
  rw [← egf_inj, egf_cumulantSeq μ hμ]
  constructor
  · intro h
    rw [h, logOf_subst_exp (by simpa using hκ)]
  · intro h
    rw [h, subst_exp_logOf (by simpa using hμ)]

/-- **The inverse moment–cumulant formula** (Pitman, Exercise 1.3.1, (1.30), p. 21; Charalambides,
(11.22), p. 424, and Example 11.4, p. 426). For sequences with `μ 0 = 1` and `κ 0 = 0`,
`egf μ = exp (egf κ)` if and only if
`κₙ = ∑_{k=1}^n (-1) ^ (k - 1) (k - 1)! B_{n,k}(μ₁, μ₂, …)` for every `n ≥ 1`, with the partial
Bell polynomials `B_{n,k}`. -/
theorem egf_eq_subst_exp_iff {μ κ : ℕ → R} (hμ : μ 0 = 1) (hκ : κ 0 = 0) :
    egf μ = (exp R).subst (egf κ) ↔
      ∀ n, 1 ≤ n → κ n = ∑ k ∈ Icc 1 n, (-1) ^ (k - 1) * ((k - 1)! : R) *
        MvPolynomial.eval μ (MvPolynomial.partialBell R n k) := by
  rw [egf_eq_subst_exp_iff_eq_cumulantSeq hμ hκ, eq_cumulantSeq_iff hκ]

end Algebra

section CommRing

/-- The universal sequence with the value `a` at `0`: its value at `n ≠ 0` is the indeterminate
`X (e n)` over `ℤ`. -/
private noncomputable def universalSeq {σ : Type*} (a : ℤ) (e : ℕ → σ) (n : ℕ) :
    MvPolynomial σ ℤ :=
  if n = 0 then .C a else .X (e n)

private theorem map_comp_universalSeq_zero {σ : Type*} (a : ℤ) (e : ℕ → σ) :
    (MvPolynomial.map (Int.castRingHom ℚ) ∘ universalSeq a e) 0 = a := by
  simp [universalSeq]

/-- Every sequence `μ` in a commutative ring with `μ 0 = a` is a specialization of the universal
one. -/
private theorem eval₂Hom_comp_universalSeq {σ : Type*} {a : ℤ} {e : ℕ → σ} {x : σ → R}
    {μ : ℕ → R} (h0 : μ 0 = a) (hx : ∀ n, x (e n) = μ n) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ universalSeq a e = μ := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Function.comp_apply, universalSeq, ite_eq_left rfl, h0, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_C, eq_intCast]
  · simp [universalSeq, hn, hx]

/-- Two sequences of integral polynomials that agree over `ℚ` agree after every specialization in a
commutative ring. -/
private theorem eval₂Hom_comp_eq_of_map_comp_eq {σ : Type*} {u v : ℕ → MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) ∘ u = MvPolynomial.map (Int.castRingHom ℚ) ∘ v)
    (x : σ → R) :
    MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ u =
      MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ v := by
  rw [(MvPolynomial.map_injective _ Int.cast_injective).comp_left h]

/-- **Moments from cumulants.** If `μ 0 = 1`, then `μ n` is the sum, over the set partitions of
`Fin n`, of the products of the cumulants of `μ` at the block sizes. -/
theorem blockProductSum_cumulantSeq (μ : ℕ → R) (hμ : μ 0 = 1) :
    blockProductSum (cumulantSeq μ) = μ := by
  let u := universalSeq 1 (id : ℕ → ℕ)
  have h : MvPolynomial.map (Int.castRingHom ℚ) ∘ blockProductSum (cumulantSeq u) =
      MvPolynomial.map (Int.castRingHom ℚ) ∘ u := by
    have hu : (MvPolynomial.map (Int.castRingHom ℚ) ∘ u) 0 = 1 := by
      simpa using map_comp_universalSeq_zero 1 id
    rw [comp_blockProductSum, comp_cumulantSeq, ← egf_inj,
      egf_blockProductSum _ (cumulantSeq_zero _), egf_cumulantSeq _ hu,
      subst_exp_logOf (by simpa using hu)]
  have h' := eval₂Hom_comp_eq_of_map_comp_eq h μ
  rwa [comp_blockProductSum, comp_cumulantSeq,
    eval₂Hom_comp_universalSeq (by simpa using hμ) fun _ => rfl] at h'

/-- **Cumulants from moments.** If `κ 0 = 0`, then `κ` is the cumulant sequence of its sequence of
block-product sums. -/
theorem cumulantSeq_blockProductSum (κ : ℕ → R) (hκ : κ 0 = 0) :
    cumulantSeq (blockProductSum κ) = κ := by
  let u := universalSeq 0 (id : ℕ → ℕ)
  have h : MvPolynomial.map (Int.castRingHom ℚ) ∘ cumulantSeq (blockProductSum u) =
      MvPolynomial.map (Int.castRingHom ℚ) ∘ u := by
    have hu : (MvPolynomial.map (Int.castRingHom ℚ) ∘ u) 0 = 0 := by
      simpa using map_comp_universalSeq_zero 0 id
    rw [comp_cumulantSeq, comp_blockProductSum, ← egf_inj,
      egf_cumulantSeq _ (blockProductSum_zero _), egf_blockProductSum _ hu,
      logOf_subst_exp (by simpa using hu)]
  have h' := eval₂Hom_comp_eq_of_map_comp_eq h κ
  rwa [comp_cumulantSeq, comp_blockProductSum,
    eval₂Hom_comp_universalSeq (by simpa using hκ) fun _ => rfl] at h'

/-- **The moment–cumulant formula** over a commutative ring. For sequences with `μ 0 = 1` and
`κ 0 = 0`, `μₙ = ∑_P ∏_{B ∈ P} κ_{|B|}` for every `n` if and only if
`κₙ = ∑_P (-1) ^ (|P| - 1) (|P| - 1)! ∏_{B ∈ P} μ_{|B|}` for every `n ≥ 1`, the sums over the set
partitions of `Fin n`. -/
theorem eq_blockProductSum_iff_eq_cumulantSeq {μ κ : ℕ → R} (hμ : μ 0 = 1) (hκ : κ 0 = 0) :
    μ = blockProductSum κ ↔ κ = cumulantSeq μ :=
  ⟨fun h => by rw [h, cumulantSeq_blockProductSum κ hκ],
    fun h => by rw [h, blockProductSum_cumulantSeq μ hμ]⟩

/-- **The moment–cumulant formula in Bell polynomials**, over a commutative ring. For `μ 0 = 1`,
the forward formula `μₙ = Yₙ(κ₁, …, κₙ)` with the complete Bell polynomials holds for every `n` if
and only if the inverse formula `κₙ = ∑_{k=1}^n (-1) ^ (k - 1) (k - 1)! B_{n,k}(μ₁, μ₂, …)` with
the partial Bell polynomials holds for every `n ≥ 1`. The entry `κ 0` occurs on neither side. -/
theorem forall_eq_eval_completeBell_iff {μ κ : ℕ → R} (hμ : μ 0 = 1) :
    (∀ n, μ n = MvPolynomial.eval κ (MvPolynomial.completeBell R n)) ↔
      ∀ n, 1 ≤ n → κ n = ∑ k ∈ Icc 1 n, (-1) ^ (k - 1) * ((k - 1)! : R) *
        MvPolynomial.eval μ (MvPolynomial.partialBell R n k) := by
  -- Neither side changes when the entry `κ 0` is replaced by `0`.
  have hne {m : ℕ} (hm : m ≠ 0) : Function.update κ 0 0 m = κ m := Function.update_of_ne hm _ _
  have hκ : blockProductSum κ = blockProductSum (Function.update κ 0 0) := by
    ext n
    simp only [blockProductSum_def]
    exact sum_congr rfl fun P _ => prod_congr rfl fun B hB =>
      (hne (P.nonempty_of_mem_parts hB).card_ne_zero).symm
  simp_rw [MvPolynomial.eval_completeBell, hκ]
  rw [← funext_iff, eq_blockProductSum_iff_eq_cumulantSeq hμ (Function.update_self ..),
    eq_cumulantSeq_iff (Function.update_self ..)]
  exact forall₂_congr fun n hn => by rw [hne (Nat.one_le_iff_ne_zero.1 hn)]

/-- **Additivity of cumulants.** For sequences with `μ 0 = 1` and `ν 0 = 1`, the cumulants of the
binomial convolution `n ↦ ∑ₖ (n choose k) μₖ νₙ₋ₖ` are the sums of the cumulants of `μ` and `ν`.
The convolution is the moment sequence of the sum of two independent random variables with the
moment sequences `μ` and `ν`. -/
theorem cumulantSeq_hurwitzMul (μ ν : ℕ → R) (hμ : μ 0 = 1) (hν : ν 0 = 1) :
    cumulantSeq (hurwitzMul μ ν) = cumulantSeq μ + cumulantSeq ν := by
  let u := universalSeq 1 (Sum.inl : ℕ → ℕ ⊕ ℕ)
  let v := universalSeq 1 (Sum.inr : ℕ → ℕ ⊕ ℕ)
  have h : MvPolynomial.map (Int.castRingHom ℚ) ∘ cumulantSeq (hurwitzMul u v) =
      MvPolynomial.map (Int.castRingHom ℚ) ∘ (cumulantSeq u + cumulantSeq v) := by
    have hu : (MvPolynomial.map (Int.castRingHom ℚ) ∘ u) 0 = 1 := by
      simpa using map_comp_universalSeq_zero 1 Sum.inl
    have hv : (MvPolynomial.map (Int.castRingHom ℚ) ∘ v) 0 = 1 := by
      simpa using map_comp_universalSeq_zero 1 Sum.inr
    rw [comp_cumulantSeq, comp_hurwitzMul, map_comp_add, comp_cumulantSeq, comp_cumulantSeq,
      ← egf_inj, egf_cumulantSeq _ (by rw [hurwitzMul_zero, hu, hv, one_mul]), ← egf_mul_egf,
      logOf_mul (by simpa using hu) (by simpa using hv), egf_add, egf_cumulantSeq _ hu,
      egf_cumulantSeq _ hv]
  have h' := eval₂Hom_comp_eq_of_map_comp_eq h (Sum.elim μ ν)
  rwa [comp_cumulantSeq, comp_hurwitzMul, map_comp_add, comp_cumulantSeq, comp_cumulantSeq,
    eval₂Hom_comp_universalSeq (by simpa using hμ) fun _ => rfl,
    eval₂Hom_comp_universalSeq (by simpa using hν) fun _ => rfl] at h'

end CommRing

end TauCeti
