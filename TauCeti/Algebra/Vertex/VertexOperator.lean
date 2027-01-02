/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Prepared by jcguu95@gmail.com, aided by Muse Spark, Codex, Claude.
module

public import Mathlib.Algebra.Vertex.VertexOperator
public import TauCeti.RingTheory.LaurentSeries.Lattice
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Finset.JointCutoff
import Mathlib.Tactic.Module

/-!
# Extensionality and locality of vertex operators

A vertex operator `A(z) = ∑ₙ A₍ₙ₎ z^{-n-1}` on an `R`-module `V` (Mathlib's `VertexOperator R V`)
is determined by its normalized coefficients `A₍ₙ₎ = A[[n]]`
(`VertexOperator.ext_ncoeff`). Multiplying `A(z)` by a monomial in `z` shifts them
(`VertexOperator.ncoeff_single_smul`).

Two vertex operators `A` and `B` are *mutually local of order at most `N`* if

`(z - w)ᴺ [A(z), B(w)] = 0`

as a formal distribution in two variables. Expanding `(z - w)ᴺ` by the binomial theorem and taking
the coefficient of `z^{-m-1} w^{-n-1}`, this says that for all integers `m` and `n`

`∑_{i + j = N} (-1)ʲ (N choose i) [A₍ₘ₊ᵢ₎, B₍ₙ₊ⱼ₎] = 0`

in `Module.End R V` (`VertexOperator.IsLocalOfOrder`). This coefficientwise form needs no product
of formal distributions in two variables, which for `A(z) B(w)` and `B(w) A(z)` live in Hahn series
over the two opposite lexicographic orders on `ℤ × ℤ`. Locality is the defining property of the
fields of a vertex algebra and of its modules. Locality of order `N` implies locality of every
larger order (`VertexOperator.IsLocalOfOrder.mono`), and it is symmetric in `A` and `B`
(`VertexOperator.IsLocalOfOrder.symm`).

Conjugating fields by a linear equivalence sends every mode to `e ∘ A[[n]] ∘ e⁻¹`
and preserves the supplied locality order. The field map respects identity, composition
and both inverse laws.

## Main definitions

* `LinearEquiv.conjVertexOperator`: conjugation of all fields along a linear equivalence.
* `VertexOperator.IsLocalOfOrder`: mutual locality of order at most `N`.
* `VertexOperator.idField`: the identity field, with `id₍₋₁₎ = 1` and all other modes zero.

## Main results

* `LinearEquiv.ncoeff_conjVertexOperator`: the mode dictionary for conjugation.
* `LinearEquiv.conjVertexOperator_refl`, `LinearEquiv.conjVertexOperator_trans`: identity
  and composition of the field map.
* `VertexOperator.IsLocalOfOrder.conjVertexOperator`: conjugation preserves locality order.

* `VertexOperator.ext_ncoeff`: vertex operators with the same normalized coefficients are equal.
* `VertexOperator.exists_forall_ncoeff_add_apply_ncoeff_eq_zero`,
  `VertexOperator.exists_forall_ncoeff_apply_ncoeff_eq_zero`: joint cutoffs for the products of the
  nonnegative modes of two fields on a vector.
* `VertexOperator.IsLocalOfOrder.mono`, `VertexOperator.IsLocalOfOrder.symm`: locality is
  monotone in the order and symmetric.
* `VertexOperator.IsLocalOfOrder.add_left`, `VertexOperator.IsLocalOfOrder.smul_left` and
  `VertexOperator.exists_isLocalOfOrder_of_mem_span`: locality is compatible with the linear
  structure, so it passes from generating families to their spans.
* `VertexOperator.IsLocalOfOrder.ncoeff_apply_ncoeff_apply_eq_zero`: if all modes of `A` kill
  `v` and `A` is local with `B`, then they kill every `B₍ₘ₎ v`.
* `VertexOperator.isLocalOfOrder_idField`: the identity field is local of order `0` with every
  field.
* `VertexOperator.isLocalOfOrder_idField_comp`: the constant field of an endomorphism is local of
  order `0` with every field whose modes commute with it.
* `VertexOperator.eq_of_ncoeff_apply_vacuum_eq`: for a creating family `F`, fields `A` and `B`
  that are each local with every `F a` and agree in all integer vacuum coefficients are equal;
  no preassembled formal vertex algebra or translation premise is required.

## References

* V. Kac, *Vertex Algebras for Beginners*, 2nd ed., §2.1 and §2.3, for formal distributions and
  locality.
* E. Frenkel, D. Ben-Zvi, *Vertex Algebras and Algebraic Curves*, 2nd ed., §1.2.
* S. Carnahan, leanprover-community/mathlib4#25822, a prospective Mathlib development of vertex
  algebras, whose order-bounded locality predicate `IsLocalToOrderLeq`, stated through
  compositions of two-variable Hahn series, is mirrored coefficientwise by
  `VertexOperator.IsLocalOfOrder`.
-/

public section

/-- Eventual vanishing of normalized modes gives bounded-below exponent support. -/
theorem Function.bddBelow_support_of_eventually_mode_eq_zero {M : Type*} [Zero M]
    (f : ℤ → M) {N : ℤ} (h : ∀ n : ℤ, N ≤ n → f (-n - 1) = 0) :
    BddBelow (Function.support f) := by
  rw [bddBelow_iff_subset_Ici]
  refine ⟨-N, ?_⟩
  rw [Function.support_subset_iff']
  intro k hk
  have hm : N ≤ -k - 1 := by
    rw [Set.notMem_Ici] at hk
    omega
  simpa only [neg_sub, sub_neg_eq_add, add_sub_cancel_left] using h (-k - 1) hm

noncomputable section

open scoped LaurentSeries
open Finset

namespace VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- **Extensionality.** Vertex operators with the same normalized coefficients are equal. -/
theorem ext_ncoeff {A B : VertexOperator R V} (h : ∀ n : ℤ, A[[n]] = B[[n]]) : A = B := by
  refine HVertexOperator.coeff_inj (funext fun n ↦ ?_)
  rw [coeff_eq_ncoeff, coeff_eq_ncoeff, h]

/-- Vertex operators are equal exactly when their normalized coefficients are. -/
theorem ext_ncoeff_iff {A B : VertexOperator R V} : A = B ↔ ∀ n : ℤ, A[[n]] = B[[n]] :=
  ⟨fun h _ ↦ h ▸ rfl, ext_ncoeff⟩

/-- Multiplying a field by `r zᵏ` shifts its modes by `k`. -/
theorem ncoeff_single_smul (k : ℤ) (r : R) (B : VertexOperator R V) (n : ℤ) :
    ((HahnSeries.single k r : R⸨X⸩) • B)[[n]] = r • B[[n + k]] := by
  ext v
  rw [ncoeff_apply, ncoeff_apply, LinearMap.smul_apply, HVertexOperator.coeff_apply_apply,
    HVertexOperator.coeff_apply_apply, LinearMap.smul_apply]
  have h := HahnModule.coeff_single_smul_vadd (r := r) (x := B v) (a := -(n + k) - 1) (b := k)
  rwa [vadd_eq_add, show k + (-(n + k) - 1) = -n - 1 by ring] at h

/-- Every vector is killed by all sufficiently high normalized coefficients of a field. -/
theorem exists_forall_ncoeff_apply_eq_zero (A : VertexOperator R V) (v : V) :
    ∃ N : ℕ, ∀ n : ℤ, (N : ℤ) ≤ n → (A[[n]]) v = 0 := by
  refine ⟨(-((HahnModule.of R).symm (A v)).order + 1).toNat, fun n hn ↦ ?_⟩
  apply ncoeff_eq_zero_of_lt_order
  omega

/-- Every vector is killed by all sufficiently high shifted normalized coefficients `A[[s + i]]`
(`i : ℕ`) of a field. -/
theorem exists_forall_ncoeff_add_apply_eq_zero (A : VertexOperator R V) (v : V) (s : ℤ) :
    ∃ K : ℕ, ∀ i : ℕ, K ≤ i → (A[[s + i]]) v = 0 :=
  let ⟨P, hP⟩ := A.exists_forall_ncoeff_apply_eq_zero v
  ⟨(P - s).toNat, fun i hi ↦ hP (s + i) (by omega)⟩

/-- The shifted normalized coefficients `A[[s i + j]]` (`j : ℕ`) kill all the vectors `B₍ᵢ₎ v`
(`i : ℕ`) once `j` is large, with a cutoff which does not depend on `i`. The shift `s i` may depend
on `i`, since only finitely many of these vectors are nonzero. -/
theorem exists_forall_ncoeff_add_apply_ncoeff_eq_zero (A B : VertexOperator R V) (v : V)
    (s : ℕ → ℤ) :
    ∃ K : ℕ, ∀ i j : ℕ, K ≤ j → (A[[s i + j]]) ((B[[(i : ℤ)]]) v) = 0 := by
  obtain ⟨I, hI⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K, hK⟩ := TauCeti.exists_joint_nat_cutoff_of_eventually_zero
    (fun i j : ℕ ↦ (A[[s i + j]]) ((B[[(i : ℤ)]]) v)) (K := I)
    (fun i hi j ↦ by rw [hI i (by omega), map_zero])
    fun i ↦ A.exists_forall_ncoeff_add_apply_eq_zero _ (s i)
  exact ⟨K, fun i j hj ↦ hK i j (.inr hj)⟩

/-- The vectors `A₍ⱼ₎ B₍ᵢ₎ v` with `i j : ℕ` vanish once `i + j` is large. -/
theorem exists_forall_ncoeff_apply_ncoeff_eq_zero (A B : VertexOperator R V) (v : V) :
    ∃ K : ℕ, ∀ i j : ℕ, K ≤ i + j → (A[[(j : ℤ)]]) ((B[[(i : ℤ)]]) v) = 0 := by
  obtain ⟨I, hI⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  obtain ⟨K, hK⟩ := A.exists_forall_ncoeff_add_apply_ncoeff_eq_zero B v 0
  refine ⟨I + K, fun i j hij ↦ ?_⟩
  obtain hi | hj : I ≤ i ∨ K ≤ j := by omega
  · rw [hI i (by omega), map_zero]
  · simpa using hK i j hj

/-- `A` and `B` are **mutually local of order at most `N`**: `(z - w)ᴺ [A(z), B(w)] = 0`. In
normalized coefficients, for all integers `m` and `n`,
`∑_{i + j = N} (-1)ʲ (N choose i) [A₍ₘ₊ᵢ₎, B₍ₙ₊ⱼ₎] = 0`. -/
def IsLocalOfOrder (A B : VertexOperator R V) (N : ℕ) : Prop :=
  ∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
    (A[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1]]) = 0

/-- Unfolding mutual locality of order at most `N` into normalized coefficients. -/
theorem isLocalOfOrder_iff {A B : VertexOperator R V} {N : ℕ} :
    A.IsLocalOfOrder B N ↔ ∀ m n : ℤ, ∑ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
      (A[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1]]) = 0 :=
  Iff.rfl

namespace IsLocalOfOrder

variable {A B : VertexOperator R V} {N : ℕ}

/-- Locality of order `N` implies locality of order `N + 1`: the sum for `N + 1` at `(m, n)` is
the sum for `N` at `(m + 1, n)` minus the sum for `N` at `(m, n + 1)`. -/
theorem succ (h : A.IsLocalOfOrder B N) : A.IsLocalOfOrder B (N + 1) := by
  intro m n
  rw [sum_antidiagonal_choose_succ_nsmul
    (fun i j ↦ (-1 : ℤ) ^ j • (A[[m + i]] * B[[n + j]] - B[[n + j]] * A[[m + i]])) N]
  have h₁ := h m (n + 1)
  have h₂ := h (m + 1) n
  -- Rewrite each rank-`N + 1` sum as a rank-`N` sum at shifted indices.
  have e₁ : ∀ ij ∈ antidiagonal N, N.choose ij.1 • (-1 : ℤ) ^ (ij.2 + 1) •
      (A[[m + ij.1]] * B[[n + ↑(ij.2 + 1)]] - B[[n + ↑(ij.2 + 1)]] * A[[m + ij.1]]) =
      -(N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[m + ij.1]] * B[[n + 1 + ij.2]] - B[[n + 1 + ij.2]] * A[[m + ij.1]])) := by
    intro ij _
    rw [show n + ↑(ij.2 + 1) = n + 1 + ij.2 by push_cast; ring, pow_succ]
    module
  have e₂ : ∀ ij ∈ antidiagonal N, N.choose ij.2 • (-1 : ℤ) ^ ij.2 •
      (A[[m + ↑(ij.1 + 1)]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ↑(ij.1 + 1)]]) =
      N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[m + 1 + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + 1 + ij.1]]) := by
    intro ij hij
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm,
      show m + ↑(ij.1 + 1) = m + 1 + ij.1 by push_cast; ring]
  rw [sum_congr rfl e₁, sum_congr rfl e₂, sum_neg_distrib, h₁, h₂, neg_zero, add_zero]

/-- Locality is monotone in the order. -/
theorem mono (h : A.IsLocalOfOrder B N) {N' : ℕ} (hN : N ≤ N') : A.IsLocalOfOrder B N' := by
  induction hN with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Locality is symmetric: if `A` is local to `B` of order `N`, then `B` is local to `A` of the
same order. -/
theorem symm (h : A.IsLocalOfOrder B N) : B.IsLocalOfOrder A N := by
  intro n m
  rw [← Nat.sum_antidiagonal_swap]
  have e : ∀ ij ∈ antidiagonal N, N.choose ij.swap.1 • (-1 : ℤ) ^ ij.swap.2 •
      (B[[n + ij.swap.1]] * A[[m + ij.swap.2]] - A[[m + ij.swap.2]] * B[[n + ij.swap.1]]) =
      (-(-1 : ℤ) ^ N) • (N.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (A[[m + ij.1]] * B[[n + ij.2]] - B[[n + ij.2]] * A[[m + ij.1]])) := by
    intro ij hij
    have hN : (-1 : ℤ) ^ ij.1 = (-1) ^ N * (-1) ^ ij.2 := by
      rw [← mem_antidiagonal.1 hij]
      simp [pow_add, mul_assoc, ← mul_pow]
    rw [Prod.fst_swap, Prod.snd_swap, Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, hN]
    module
  rw [sum_congr rfl e, ← smul_sum, h m n, smul_zero]

/-- The zero field is local of every order with every field. -/
theorem zero_left (B : VertexOperator R V) (N : ℕ) : (0 : VertexOperator R V).IsLocalOfOrder B N :=
  fun m n ↦ by simp

/-- The zero field is local of every order with every field. -/
theorem zero_right (A : VertexOperator R V) (N : ℕ) : A.IsLocalOfOrder 0 N :=
  (zero_left A N).symm

/-- Locality of a given order is preserved by sums in the first field. -/
theorem add_left {A' : VertexOperator R V} (h : A.IsLocalOfOrder B N)
    (h' : A'.IsLocalOfOrder B N) : (A + A').IsLocalOfOrder B N := by
  intro m n
  have hsum := congrArg₂ (· + ·) (h m n) (h' m n)
  rw [add_zero, ← sum_add_distrib] at hsum
  rw [← hsum]
  refine sum_congr rfl fun ij _ ↦ ?_
  simp only [map_add, Pi.add_apply, add_mul, mul_add]
  module

/-- Locality of a given order is preserved by sums in the second field. -/
theorem add_right {B' : VertexOperator R V} (h : A.IsLocalOfOrder B N)
    (h' : A.IsLocalOfOrder B' N) : A.IsLocalOfOrder (B + B') N :=
  (h.symm.add_left h'.symm).symm

/-- Locality of a given order is preserved by scalar multiples of the first field. -/
theorem smul_left (h : A.IsLocalOfOrder B N) (r : R) : (r • A).IsLocalOfOrder B N := by
  intro m n
  rw [← smul_zero r, ← h m n, smul_sum]
  refine sum_congr rfl fun ij _ ↦ ?_
  simp only [map_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [smul_comm r, smul_comm r]

/-- Locality of a given order is preserved by scalar multiples of the second field. -/
theorem smul_right (h : A.IsLocalOfOrder B N) (r : R) : A.IsLocalOfOrder (r • B) N :=
  (h.symm.smul_left r).symm

/-- If all modes of `A` kill `v` and `A` is local with `B`, then all modes of `A` kill every
`B₍ₘ₎ v`. This is the step behind Goddard's uniqueness theorem: the vectors killed by every mode
of `A` form a subspace stable under the modes of every field local with `A`. -/
theorem ncoeff_apply_ncoeff_apply_eq_zero (h : A.IsLocalOfOrder B N) {v : V}
    (hv : ∀ n : ℤ, (A[[n]]) v = 0) (n m : ℤ) : (A[[n]]) ((B[[m]]) v) = 0 := by
  obtain ⟨P, hP⟩ := B.exists_forall_ncoeff_apply_eq_zero v
  -- Descend from the truncation `B₍ₘ₎ v = 0` for `m ≥ P`: in locality at `(n - N, m)` applied
  -- to `v`, every term other than `A₍ₙ₎ B₍ₘ₎ v` involves some `B₍ₘ₊ⱼ₎ v` with `j > 0`.
  suffices hd : ∀ d : ℕ, ∀ m : ℤ, (P : ℤ) - d ≤ m → ∀ n : ℤ, (A[[n]]) ((B[[m]]) v) = 0 from
    hd (P - m).toNat m (by omega) n
  intro d
  induction d with
  | zero => exact fun m hm n ↦ by rw [hP m (by omega), map_zero]
  | succ d ih =>
    intro m hm n
    have h₀ := LinearMap.congr_fun (h (n - N) m) v
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      hv, map_zero, sub_zero, LinearMap.zero_apply] at h₀
    rw [sum_eq_single (N, 0) (fun ij hij hne ↦ ?_) (by simp)] at h₀
    · simpa using h₀
    · have hj : ij.2 ≠ 0 := fun hj ↦ hne (Prod.ext (by simpa [hj] using mem_antidiagonal.1 hij) hj)
      rw [ih (m + ij.2) (by omega), smul_zero, smul_zero]

end IsLocalOfOrder

/-- Locality of order `0` says that all modes of the two fields commute. -/
theorem isLocalOfOrder_zero_iff {A B : VertexOperator R V} :
    A.IsLocalOfOrder B 0 ↔ ∀ m n : ℤ, Commute (A[[m]]) (B[[n]]) := by
  simp [isLocalOfOrder_iff, commute_iff_eq, sub_eq_zero]

/-- The modes of a vertex operator precomposed with an endomorphism `f` are `A₍ₙ₎ ∘ f`. -/
@[simp]
theorem ncoeff_comp (A : VertexOperator R V) (f : Module.End R V) (n : ℤ) :
    ncoeff (A ∘ₗ f) n = A[[n]] * f := by
  ext v
  rw [mul_apply_eq_comp, ncoeff_apply, ncoeff_apply, HVertexOperator.coeff_apply_apply,
    HVertexOperator.coeff_apply_apply, LinearMap.comp_apply]

/-- The identity field `Y(|0⟩, z) = id`, with `id₍₋₁₎ = 1` and all other modes zero. -/
def idField : VertexOperator R V :=
  of_coeff (fun m ↦ if m = 0 then 1 else 0) fun _ ↦
    ((Set.finite_singleton (0 : ℤ)).subset fun m hm ↦ by
      by_contra h
      exact hm (by simp_all)).bddBelow

/-- The only nonzero mode of the identity field is `id₍₋₁₎ = 1`. -/
@[simp]
theorem ncoeff_idField (n : ℤ) :
    (idField : VertexOperator R V)[[n]] = if n = -1 then 1 else 0 := by
  rw [idField, ncoeff_of_coeff]
  exact if_congr (by omega) rfl rfl

-- Not a simp lemma: simp proves it from `ncoeff_comp` and `ncoeff_idField`.
/-- The only nonzero mode of the constant field of an endomorphism `f` is its mode `f` of index
`-1`. -/
theorem ncoeff_idField_comp (f : Module.End R V) (n : ℤ) :
    ncoeff (idField ∘ₗ f) n = if n = -1 then f else 0 := by
  rw [ncoeff_comp, ncoeff_idField, ite_mul, one_mul, zero_mul]

/-- The constant field of an endomorphism `f` is local of order `0` with every field whose modes
commute with `f`. -/
theorem isLocalOfOrder_idField_comp {f : Module.End R V} {B : VertexOperator R V}
    (hB : ∀ n, Commute f (B[[n]])) : IsLocalOfOrder (idField ∘ₗ f) B 0 :=
  isLocalOfOrder_zero_iff.2 fun m n ↦ by
    rw [ncoeff_idField_comp]
    split_ifs
    exacts [hB n, Commute.zero_left _]

/-- The identity field is local of order `0` with every field. -/
theorem isLocalOfOrder_idField (B : VertexOperator R V) :
    (idField : VertexOperator R V).IsLocalOfOrder B 0 := by
  simpa only [Module.End.one_eq_id, LinearMap.comp_id] using
    isLocalOfOrder_idField_comp (f := 1) (B := B) fun _ ↦ Commute.one_left _

/-- If every field of `s` is local, of some order, with every field of `t`, then so is every field
in the span of `s` with every field in the span of `t`. -/
theorem exists_isLocalOfOrder_of_mem_span {s t : Set (VertexOperator R V)}
    (h : ∀ A ∈ s, ∀ B ∈ t, ∃ N, A.IsLocalOfOrder B N) {A B : VertexOperator R V}
    (hA : A ∈ Submodule.span R s) (hB : B ∈ Submodule.span R t) : ∃ N, A.IsLocalOfOrder B N :=
  Submodule.span_induction₂ (p := fun A B _ _ ↦ ∃ N, A.IsLocalOfOrder B N)
    (fun A B hA hB ↦ h A hA B hB)
    (fun B _ ↦ ⟨0, .zero_left B 0⟩) (fun A _ ↦ ⟨0, .zero_right A 0⟩)
    (fun _ _ _ _ _ _ ⟨N, hN⟩ ⟨N', hN'⟩ ↦
      ⟨max N N', (hN.mono (le_max_left N N')).add_left (hN'.mono (le_max_right N N'))⟩)
    (fun _ _ _ _ _ _ ⟨N, hN⟩ ⟨N', hN'⟩ ↦
      ⟨max N N', (hN.mono (le_max_left N N')).add_right (hN'.mono (le_max_right N N'))⟩)
    (fun r _ _ _ _ ⟨N, hN⟩ ↦ ⟨N, hN.smul_left r⟩) (fun r _ _ _ _ ⟨N, hN⟩ ↦ ⟨N, hN.smul_right r⟩)
    hA hB

/-- For a family `F` with creation `(F a)[[-1]] vac = a`, two fields each local with every
`F a` and agreeing in all vacuum coefficients are equal.
No translation assumption is needed when the entire vacuum series is compared. -/
theorem eq_of_ncoeff_apply_vacuum_eq
    (F : V → VertexOperator R V) (vac : V)
    (hc : ∀ a : V, ((F a)[[-1]]) vac = a)
    (A B : VertexOperator R V)
    (hA : ∀ a : V, ∃ N : ℕ, A.IsLocalOfOrder (F a) N)
    (hB : ∀ a : V, ∃ N : ℕ, B.IsLocalOfOrder (F a) N)
    (hv : ∀ n : ℤ, (A[[n]]) vac = (B[[n]]) vac) : A = B := by
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro a
  obtain ⟨NA, hNA⟩ := hA a
  obtain ⟨NB, hNB⟩ := hB a
  have hl : (A - B).IsLocalOfOrder (F a) (max NA NB) := by
    have hh := (hNA.mono (le_max_left NA NB)).add_left
      ((hNB.mono (le_max_right NA NB)).smul_left (-1 : R))
    rw [neg_one_smul R B] at hh
    simpa only [sub_eq_add_neg] using hh
  have hz : ∀ m : ℤ, ((A - B)[[m]]) vac = 0 := by
    intro m
    simp only [map_sub, Pi.sub_apply, LinearMap.sub_apply, hv m, sub_self]
  have e := hl.ncoeff_apply_ncoeff_apply_eq_zero hz n (-1)
  rw [hc] at e
  simpa only [map_sub, Pi.sub_apply, LinearMap.sub_apply, sub_eq_zero] using e
end VertexOperator

namespace LinearEquiv

open VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

variable {W : Type*} [AddCommGroup W] [Module R W]

/-- Conjugation of fields by a linear equivalence, with every mode sent to
`e ∘ A[[n]] ∘ e⁻¹`. -/
def conjVertexOperator (e : V ≃ₗ[R] W) : VertexOperator R V →ₗ[R] VertexOperator R W :=
  LinearMap.compRight R e.toLinearMap.hahnModuleMap.toLinearMap ∘ₗ
    LinearMap.lcomp R (HahnModule ℤ R V) e.symm.toLinearMap

/-- Every normalized coefficient is the conjugate endomorphism. -/
@[simp] theorem ncoeff_conjVertexOperator (e : V ≃ₗ[R] W) (A : VertexOperator R V) (n : ℤ) :
    (conjVertexOperator e A)[[n]] = e.conjAlgEquiv R (A[[n]]) := by
  apply LinearMap.ext
  intro w
  simp only [ncoeff_apply, HVertexOperator.coeff_apply_apply, conjVertexOperator,
    LinearMap.comp_apply, LinearMap.compRight_apply, LinearMap.lcomp_apply,
    LinearEquiv.conjAlgEquiv_apply, LinearEquiv.coe_toLinearMap]
  exact LinearMap.coeff_hahnModuleMap e.toLinearMap (A (e.symm w)) (-n - 1)

/-- Conjugation by the identity equivalence is the identity map on all fields. -/
@[simp] theorem conjVertexOperator_refl :
    (LinearEquiv.refl R V).conjVertexOperator = LinearMap.id := by
  apply LinearMap.ext
  intro A
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro v
  simp [ncoeff_conjVertexOperator, LinearEquiv.conjAlgEquiv_apply]

/-- Conjugation respects composition of linear equivalences on the entire field space. -/
theorem conjVertexOperator_trans {X : Type*} [AddCommGroup X] [Module R X]
    (e : V ≃ₗ[R] W) (f : W ≃ₗ[R] X) :
    (e.trans f).conjVertexOperator = f.conjVertexOperator ∘ₗ e.conjVertexOperator := by
  apply LinearMap.ext
  intro A
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro x
  simp [LinearMap.comp_apply, ncoeff_conjVertexOperator, LinearEquiv.conjAlgEquiv_apply]

/-- Conjugation by an equivalence followed by its inverse is the identity on all fields. -/
@[simp] theorem conjVertexOperator_symm_conjVertexOperator (e : V ≃ₗ[R] W) :
    e.symm.conjVertexOperator ∘ₗ e.conjVertexOperator = LinearMap.id := by
  rw [← conjVertexOperator_trans, LinearEquiv.self_trans_symm, conjVertexOperator_refl]

/-- Conjugation by the inverse followed by the equivalence is the identity on all fields. -/
@[simp] theorem conjVertexOperator_conjVertexOperator_symm (e : V ≃ₗ[R] W) :
    e.conjVertexOperator ∘ₗ e.symm.conjVertexOperator = LinearMap.id := by
  simpa only [LinearEquiv.symm_symm] using conjVertexOperator_symm_conjVertexOperator e.symm

end LinearEquiv

namespace VertexOperator

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- Conjugation preserves any supplied locality bound `N`. -/
theorem IsLocalOfOrder.conjVertexOperator {A B : VertexOperator R V} {N : ℕ}
    (h : A.IsLocalOfOrder B N) (e : V ≃ₗ[R] W) :
    (e.conjVertexOperator A).IsLocalOfOrder (e.conjVertexOperator B) N := by
  rw [VertexOperator.isLocalOfOrder_iff]
  intro m n
  have hmap := congrArg (e.conjAlgEquiv R) ((VertexOperator.isLocalOfOrder_iff.mp h) m n)
  simpa only [LinearEquiv.ncoeff_conjVertexOperator, map_sum, map_nsmul, map_zsmul, map_sub,
    map_mul, map_zero] using hmap

end VertexOperator
