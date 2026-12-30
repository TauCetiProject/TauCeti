/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.Data.Finsupp.RowSymmetric
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Finrank
import TauCeti.LinearAlgebra.Eigenspace.Separation
import TauCeti.LinearAlgebra.Eigenspace.Split

/-!
# Hyperbolic shifts of an `sl₂` triple and their weight multiplicities

Let `(h, e, f)` be a zero-inclusive `sl₂` triple in a Lie algebra `L` over a field `K` of
characteristic zero (`TauCeti.IsSl2TripleOrZero`), and let `M` be a finite-dimensional `L`-module.
Write `n_z(i)` for the dimension of the eigenspace of `z : L` on `M` at `i : ℤ`, and `U_n` for the
space of primitive vectors of weight `n`, those killed by `e` in the eigenspace of `h` at `n`. The
dimension of `U_n` is the number of Jordan blocks of `e` of size `n + 1`.

For a finite set `J` of natural numbers, a *hyperbolic shift* of the triple is an element `y` of `L`
commuting with `e` and `f` that acts on `U_n` with the eigenvalues `1` and `-1` once each and `0`
otherwise if `n ∈ J`, and by zero if `n ∉ J` (`TauCeti.IsHyperbolicShift`). This file compares the
weight multiplicities of `h + y` with those of `h`. Every vector of `M` is a sum of vectors `fᵏ p`
with `p` primitive, so `y` splits `M` into its eigenspaces at `0`, `1` and `-1`, each stable under
the triple, and those at `1` and `-1` are sums of one copy of the irreducible module of highest
weight `n` for each `n ∈ J`. If `c(i)` is the number of `n ∈ J` with `|i| ≤ n` and `n ≡ i` modulo
`2`, then

`n_{h+y}(i) + 2 c(i) = n_h(i) + c(i - 1) + c(i + 1)`.

So if `J` has the greatest element `n₀`, then `n₀ + 1` is the greatest integer at which the two
multiplicities differ, and `n_{h+y}(n₀ + 1) = n_h(n₀ + 1) + 1`.

For the standard module of an orthogonal or symplectic Lie algebra, Ciubotaru and Harris attach to
the orbit of `e` the central real part `h / 2` and finitely many extraneous ones, which have the
form `(h + y) / 2` for a hyperbolic shift `y` with `J` nonempty; the eigenspace of `(h + y) / 2` at
`i / 2` is that of `h + y` at `i`. For example, for `sp(6)` and the partition `(2, 2, 2)`, with
`J = {1}`, the multiplicities of `h` are `3, 3` at `1, -1`, and those of `h + y` are
`1, 1, 2, 1, 1` at `2, 1, 0, -1, -2`. Such shifts are constructed in
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/HyperbolicShift/Existence.lean`.

The comparison goes in the opposite direction to Property A
(`Finsupp.mapDomain_fst_lt_mapDomain_snd_of_isGreatest`), by which the row margin of an array with
rows symmetric about the diagonal is the smaller one at the greatest discrepancy. Hence such an
array has the row margin `n_{h+y}` and the column margin `n_h` only if `J` is empty.

## Main definitions

* `TauCeti.IsHyperbolicShift`: the hyperbolic shifts of a triple for a finite set `J`.

## Main results

* `TauCeti.IsHyperbolicShift.of_forall_lie_mem_span`: a criterion in terms of eigenvectors.
* `TauCeti.IsHyperbolicShift.unique`: a hyperbolic shift determines the set `J`.
* `TauCeti.IsHyperbolicShift.finrank_eigenspace_add_add_two_mul_card`: the weight multiplicities of
  `h + y`.
* `TauCeti.IsHyperbolicShift.isGreatest_finrank_eigenspace_add_ne` and
  `TauCeti.IsHyperbolicShift.finrank_eigenspace_add_eq_add_one`: the greatest discrepancy with the
  weight multiplicities of `h`, and its value `1`.
* `TauCeti.IsHyperbolicShift.eq_empty_of_mapDomain_eq`: if the multiplicities of `h + y` and `h` are
  the row and column margins of an array with rows symmetric about the diagonal, then `J` is empty.
* `TauCeti.IsHyperbolicShift.map`: hyperbolic shifts and homomorphisms of Lie algebras.
* `TauCeti.IsHyperbolicShift.lie_eq_zero_of_notMem` and `TauCeti.IsHyperbolicShift.lie_eq_zero`: a
  hyperbolic shift kills the primitive vectors of the weights `n ∉ J`, and acts by zero if `J = ∅`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2, Theorem 8.5 and Remark 8.6, and §10.2, proof of Theorem 10.3.
-/

public section

open LieModule Module
open scoped Finset

namespace TauCeti

/-- **Hyperbolic shifts of a triple.** For elements `h`, `e`, `f` of a Lie algebra `L` acting on `M`
and a finite set `J` of natural numbers, an element `y` of `L` is a hyperbolic shift if it commutes
with `e` and `f`, satisfies `y³ = y` on the kernel of `e`, and its eigenspaces at `1` and at `-1` on
the space `U_n` of primitive vectors of weight `n` have `finrank` one if `n ∈ J`, and zero if
`n ∉ J`. If `(h, e, f)` is a zero-inclusive triple, then `y` commutes with `h` as well
(`TauCeti.IsHyperbolicShift.lie_h`), so it preserves every `U_n`. If moreover `K` has characteristic
zero and `M` is finite-dimensional, these conditions say that `y` acts on `U_n` with the eigenvalues
`1` and `-1` once each and `0` otherwise if `n ∈ J`, and by zero if `n ∉ J`
(`TauCeti.IsHyperbolicShift.lie_eq_zero_of_notMem`). A criterion in terms of eigenvectors is
`TauCeti.IsHyperbolicShift.of_forall_lie_mem_span`; hyperbolic shifts in orthogonal and symplectic
Lie algebras are constructed in `TauCeti.IsSl2TripleOrZero.exists_isHyperbolicShift`. -/
structure IsHyperbolicShift (K M : Type*) {L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (h e f y : L)
    (J : Finset ℕ) : Prop where
  /-- `y` commutes with the raising element. -/
  lie_e : ⁅e, y⁆ = 0
  /-- `y` commutes with the lowering element. -/
  lie_f : ⁅f, y⁆ = 0
  /-- On the vectors killed by `e`, `y` satisfies `y³ = y`. -/
  lie_lie_lie_of_lie_e_eq_zero (m : M) (hm : ⁅e, m⁆ = 0) : ⁅y, ⁅y, ⁅y, m⁆⁆⁆ = ⁅y, m⁆
  /-- The eigenspace of `y` at `1` on the primitive vectors of weight `n` has `finrank` one if
  `n ∈ J`, and zero otherwise. -/
  finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one (n : ℕ) :
    finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) ⊓
      (toEnd K L M y).eigenspace 1) = if n ∈ J then 1 else 0
  /-- The eigenspace of `y` at `-1` on the primitive vectors of weight `n` has `finrank` one if
  `n ∈ J`, and zero otherwise. -/
  finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one (n : ℕ) :
    finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K) ⊓
      (toEnd K L M y).eigenspace (-1)) = if n ∈ J then 1 else 0

namespace IsHyperbolicShift

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  {h e f y : L} {J : Finset ℕ}

/-- A hyperbolic shift commutes with the neutral element `h = ⁅e, f⁆`. -/
theorem lie_h (s : IsHyperbolicShift K M h e f y J) (t : IsSl2TripleOrZero h e f) :
    ⁅h, y⁆ = 0 := by
  rw [← t.lie_e_f, lie_lie, s.lie_e, s.lie_f, lie_zero, lie_zero, sub_zero]

/-- **A hyperbolic shift determines its set.** If `y` is a hyperbolic shift for `J` and for `J'`,
then `J = J'`: both are the set of the `n` such that `y` has the eigenvalue `1` on the primitive
vectors of weight `n`. -/
theorem unique {J' : Finset ℕ} (s : IsHyperbolicShift K M h e f y J)
    (s' : IsHyperbolicShift K M h e f y J') : J = J' := by
  ext n
  have h1 := s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one n
  rw [s'.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one] at h1
  grind

/-- **Change of Lie algebra.** A homomorphism of Lie algebras `φ : L → L'` that is compatible with
the actions of `L` and `L'` on `M` maps hyperbolic shifts to hyperbolic shifts. -/
theorem map {L' : Type*} [LieRing L'] [LieAlgebra K L'] [LieRingModule L' M] [LieModule K L' M]
    (s : IsHyperbolicShift K M h e f y J) (φ : L →ₗ⁅K⁆ L')
    (hφ : ∀ (x : L) (m : M), ⁅φ x, m⁆ = ⁅x, m⁆) :
    IsHyperbolicShift K M (φ h) (φ e) (φ f) (φ y) J := by
  have h' (x : L) : toEnd K L' M (φ x) = toEnd K L M x := LinearMap.ext (hφ x)
  constructor
  · rw [← LieHom.map_lie, s.lie_e, map_zero]
  · rw [← LieHom.map_lie, s.lie_f, map_zero]
  · simpa only [hφ] using s.lie_lie_lie_of_lie_e_eq_zero
  · intro n
    rw [h' h, h' e, h' y, s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one]
  · intro n
    rw [h' h, h' e, h' y, s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one]

/-- The kernel of `y³ - y` on `M`, in terms of brackets. -/
private theorem mem_ker_toEnd_pow_three_sub {m : M} :
    m ∈ LinearMap.ker (toEnd K L M y ^ 3 - toEnd K L M y) ↔ ⁅y, ⁅y, ⁅y, m⁆⁆⁆ = ⁅y, m⁆ := by
  simp [pow_succ, sub_eq_zero]

variable [CharZero K] [FiniteDimensional K M]

/-- **A criterion for hyperbolic shifts.** Let `y` commute with `e` and `f`. If for `n ∈ J` there
are nonzero primitive vectors `u` and `v` of weight `n` with `y u = u` and `y v = -v` such that `y`
maps the primitive vectors of weight `n` into the span of `u` and `v`, and for `n ∉ J` it kills the
primitive vectors of weight `n`, then `y` is a hyperbolic shift for `J`. -/
theorem of_forall_lie_mem_span (t : IsSl2TripleOrZero h e f) (hey : ⁅e, y⁆ = 0) (hfy : ⁅f, y⁆ = 0)
    (hJ : ∀ n ∈ J, ∃ u ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
      ∃ v ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
        u ≠ 0 ∧ v ≠ 0 ∧ ⁅y, u⁆ = u ∧ ⁅y, v⁆ = -v ∧
        ∀ p ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K),
          ⁅y, p⁆ ∈ Submodule.span K {u, v})
    (hJ' : ∀ n : ℕ, n ∉ J →
      ∀ p ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K), ⁅y, p⁆ = 0) :
    IsHyperbolicShift K M h e f y J where
  lie_e := hey
  lie_f := hfy
  lie_lie_lie_of_lie_e_eq_zero m hm := by
    suffices hle : LinearMap.ker (toEnd K L M e) ≤
        LinearMap.ker (toEnd K L M y ^ 3 - toEnd K L M y) by
      exact mem_ker_toEnd_pow_three_sub.mp (hle (by simpa using hm))
    rw [t.ker_toEnd_e_eq_iSup_inf_eigenspace, iSup_le_iff]
    intro n p hp
    rw [mem_ker_toEnd_pow_three_sub]
    by_cases hn : n ∈ J
    · obtain ⟨u, -, v, -, -, -, hu, hv, hY⟩ := hJ n hn
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hY p hp)
      simp [← hab, hu, hv]
    · simp [hJ' n hn p hp]
  finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one n := by
    split_ifs with hn
    · obtain ⟨u, huP, v, -, hu0, -, hu, hv, hY⟩ := hJ n hn
      rw [End.inf_eigenspace_eq_span_singleton one_ne_zero (neg_ne_self.mpr one_ne_zero) huP
        (by simpa using hu) (by simpa using hv) hY, finrank_span_singleton hu0]
    · rw [End.inf_eigenspace_eq_bot_of_forall_apply_eq_zero one_ne_zero (hJ' n hn), finrank_bot]
  finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one n := by
    split_ifs with hn
    · obtain ⟨u, -, v, hvP, -, hv0, hu, hv, hY⟩ := hJ n hn
      rw [End.inf_eigenspace_eq_span_singleton (neg_ne_zero.mpr one_ne_zero)
        (self_ne_neg.mpr one_ne_zero) hvP (by simpa using hv) (by simpa using hu)
        fun p hp ↦ Set.pair_comm u v ▸ hY p hp, finrank_span_singleton hv0]
    · rw [End.inf_eigenspace_eq_bot_of_forall_apply_eq_zero (neg_ne_zero.mpr one_ne_zero)
        (hJ' n hn), finrank_bot]

/-- A hyperbolic shift satisfies `y³ = y` on the whole module, since it does so on the kernel of
`e`, which generates the module under `f`. -/
theorem lie_lie_lie (s : IsHyperbolicShift K M h e f y J) (t : IsSl2TripleOrZero h e f) (m : M) :
    ⁅y, ⁅y, ⁅y, m⁆⁆⁆ = ⁅y, m⁆ := by
  -- The kernel of `y³ - y` is stable under `f` and contains the kernel of `e`.
  have htop := t.eq_top_of_ker_toEnd_e_le
    (N := LinearMap.ker (toEnd K L M y ^ 3 - toEnd K L M y))
    (fun m hm ↦ mem_ker_toEnd_pow_three_sub.mpr
      (s.lie_lie_lie_of_lie_e_eq_zero m (by simpa using hm)))
    (fun m hm ↦ by
      rw [mem_ker_toEnd_pow_three_sub] at hm ⊢
      simp [← lie_lie_comm_of_lie_eq_zero s.lie_f, hm])
  exact mem_ker_toEnd_pow_three_sub.mp (htop ▸ Submodule.mem_top)

/-- A hyperbolic shift is diagonalizable: its eigenspaces span the module. -/
theorem iSup_eigenspace_toEnd_eq_top (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) : ⨆ c, (toEnd K L M y).eigenspace c = ⊤ := by
  classical
  refine top_unique (le_trans ?_ ((Module.End.ker_aeval_prod_X_sub_C_le (toEnd K L M y)
    {0, 1, -1}).trans (iSup₂_le fun c _ ↦ le_iSup (toEnd K L M y).eigenspace c)))
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simpa using self_ne_neg.mpr one_ne_zero),
    Finset.prod_singleton]
  intro m _
  simp [s.lie_lie_lie t m, add_comm]

/-- The only possible eigenvalues of a hyperbolic shift are `0`, `1` and `-1`. -/
theorem eigenspace_toEnd_eq_bot (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) {c : K} (h0 : c ≠ 0) (h1 : c ≠ 1) (h2 : c ≠ -1) :
    (toEnd K L M y).eigenspace c = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun m hm ↦ ?_
  have hm : ⁅y, m⁆ = c • m := by simpa using hm
  have key : (c * (c - 1) * (c + 1)) • m = 0 := by
    have := s.lie_lie_lie t m
    simp only [hm, lie_smul] at this
    linear_combination (norm := module) this
  exact (smul_eq_zero.mp key).resolve_left
    (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) (by rwa [Ne, ← eq_neg_iff_add_eq_zero]))

/-- An eigenvector of a hyperbolic shift has the eigenvalue `0`, `1` or `-1`. -/
theorem eq_zero_or_eq_one_or_eq_neg_one (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) {c : K} {m : M} (hm : m ≠ 0) (hym : ⁅y, m⁆ = c • m) :
    c = 0 ∨ c = 1 ∨ c = -1 := by
  by_contra! hc
  exact hm ((Submodule.eq_bot_iff _).mp (s.eigenspace_toEnd_eq_bot t hc.1 hc.2.1 hc.2.2) m
    (End.mem_eigenspace_iff.mpr hym))

/-- The eigenspaces of a hyperbolic shift at the integers span the module. -/
theorem iSup_eigenspace_toEnd_intCast_eq_top (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) : ⨆ i : ℤ, (toEnd K L M y).eigenspace (i : K) = ⊤ := by
  refine top_unique (s.iSup_eigenspace_toEnd_eq_top t ▸ iSup_le fun c m hm ↦ ?_)
  by_cases hm0 : m = 0
  · exact hm0 ▸ Submodule.zero_mem _
  rcases s.eq_zero_or_eq_one_or_eq_neg_one t hm0 (End.mem_eigenspace_iff.mp hm) with
    rfl | rfl | rfl
  · exact Submodule.mem_iSup_of_mem 0 (by simpa using hm)
  · exact Submodule.mem_iSup_of_mem 1 (by simpa using hm)
  · exact Submodule.mem_iSup_of_mem (-1) (by simpa using hm)

/-- A sum over the eigenvalues of `y` has only the terms at `0`, `1` and `-1`. -/
private theorem finsum_finrank_inf_eigenspace (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (p : K → Submodule K M) :
    ∑ᶠ c, finrank K ↥(p c ⊓ (toEnd K L M y).eigenspace c) =
      finrank K ↥(p 0 ⊓ (toEnd K L M y).eigenspace 0) +
        finrank K ↥(p 1 ⊓ (toEnd K L M y).eigenspace 1) +
        finrank K ↥(p (-1) ⊓ (toEnd K L M y).eigenspace (-1)) := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := {0, 1, -1})]
  · rw [Finset.sum_insert (by simp),
      Finset.sum_insert (by simpa using self_ne_neg.mpr one_ne_zero), Finset.sum_singleton,
      add_assoc]
  · intro c hc
    contrapose hc
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hc
    rw [Function.notMem_support, s.eigenspace_toEnd_eq_bot t hc.1 hc.2.1 hc.2.2, inf_bot_eq,
      finrank_bot]

/-- The common argument for the eigenvalues `c = 1` and `c = -1`: the eigenspace of `y` at `c` is
stable under the triple, so its weight multiplicities are determined by its primitive vectors. -/
private theorem finrank_inf_eigenspace_eq_card (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) {c : K}
    (hc : ∀ n : ℕ, finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓
      (toEnd K L M h).eigenspace (n : K) ⊓ (toEnd K L M y).eigenspace c) = if n ∈ J then 1 else 0)
    (i : ℤ) :
    finrank K ↥((toEnd K L M h).eigenspace (i : K) ⊓ (toEnd K L M y).eigenspace c) =
      #{n ∈ J | i.natAbs ≤ n ∧ Even (n + i.natAbs)} := by
  have hstable {x : L} (hx : ⁅x, y⁆ = 0) (m : M) (hm : m ∈ (toEnd K L M y).eigenspace c) :
      ⁅x, m⁆ ∈ (toEnd K L M y).eigenspace c := by
    rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hm ⊢
    rw [← lie_smul, ← hm, lie_lie_comm_of_lie_eq_zero hx]
  rw [inf_comm, t.finrank_inf_eigenspace_intCast_eq_finsum (hstable s.lie_e) (hstable s.lie_f),
    finsum_congr fun k ↦ (congrArg (fun p : Submodule K M ↦ finrank K p)
      (inf_comm _ _)).trans (hc (i.natAbs + 2 * k))]
  -- The terms are indexed by the `n = |i| + 2k`, that is, by the `n ≥ |i|` of the parity of `i`.
  have hinj : Function.Injective fun k : ℕ ↦ i.natAbs + 2 * k := fun a b hab ↦ by
    simpa using hab
  rw [← finsum_mem_range (f := fun n ↦ if n ∈ J then 1 else 0) hinj, Finset.card_eq_sum_ones,
    finsum_mem_eq_sum_of_inter_support_eq (fun n ↦ if n ∈ J then 1 else 0)
      (t := {n ∈ J | i.natAbs ≤ n ∧ Even (n + i.natAbs)})]
  · exact Finset.sum_congr rfl fun n hn ↦ ite_eq_left (Finset.mem_filter.mp hn).1
  · ext n
    simp only [Set.mem_inter_iff, Set.mem_range, Function.mem_support, Finset.coe_filter,
      Set.mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    constructor
    · rintro ⟨⟨k, rfl⟩, hn⟩
      exact ⟨⟨hn, by grind, by grind⟩, hn⟩
    · rintro ⟨⟨hn, hle, hpar⟩, -⟩
      exact ⟨⟨(n - i.natAbs) / 2, by grind⟩, hn⟩

/-- **The weights of `h` on the eigenspace of `y` at `1`.** The multiplicity of `i` is the number of
`n ∈ J` with `|i| ≤ n` and `n ≡ i` modulo `2`: this eigenspace is a sum of irreducible modules, one
of highest weight `n` for each `n ∈ J`. -/
theorem finrank_inf_eigenspace_one (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    finrank K ↥((toEnd K L M h).eigenspace (i : K) ⊓ (toEnd K L M y).eigenspace 1) =
      #{n ∈ J | i.natAbs ≤ n ∧ Even (n + i.natAbs)} :=
  s.finrank_inf_eigenspace_eq_card t s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one i

/-- **The weights of `h` on the eigenspace of `y` at `-1`.** The multiplicity of `i` is the number
of `n ∈ J` with `|i| ≤ n` and `n ≡ i` modulo `2`, as on the eigenspace at `1`. -/
theorem finrank_inf_eigenspace_neg_one (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    finrank K ↥((toEnd K L M h).eigenspace (i : K) ⊓ (toEnd K L M y).eigenspace (-1)) =
      #{n ∈ J | i.natAbs ≤ n ∧ Even (n + i.natAbs)} :=
  s.finrank_inf_eigenspace_eq_card t s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one i

/-- **The weight multiplicities of `h + y`.** Let `c(i)` be the number of `n ∈ J` with `|i| ≤ n` and
`n ≡ i` modulo `2`. Then `n_{h+y}(i) + 2 c(i) = n_h(i) + c(i - 1) + c(i + 1)`, where `n_z(i)` is the
dimension of the eigenspace of `z` at `i`: the shift moves the weights of the eigenspaces of `y` at
`1` and `-1` up and down by one, and leaves those of the eigenspace at `0` unchanged. -/
theorem finrank_eigenspace_add_add_two_mul_card (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (i : ℤ) :
    finrank K ((toEnd K L M (h + y)).eigenspace (i : K)) +
        2 * #{n ∈ J | i.natAbs ≤ n ∧ Even (n + i.natAbs)} =
      finrank K ((toEnd K L M h).eigenspace (i : K)) +
        #{n ∈ J | (i - 1).natAbs ≤ n ∧ Even (n + (i - 1).natAbs)} +
        #{n ∈ J | (i + 1).natAbs ≤ n ∧ Even (n + (i + 1).natAbs)} := by
  have hcomm : Commute (toEnd K L M h) (toEnd K L M y) :=
    LieModule.commute_toEnd_of_lie_eq_zero M (s.lie_h t)
  have htop := s.iSup_eigenspace_toEnd_eq_top t
  have h₀ := (Module.End.finrank_eq_finsum_finrank_inf_eigenspace
    (p := (toEnd K L M h).eigenspace (i : K)) htop
    (Module.End.mapsTo_genEigenspace_of_comm hcomm (i : K) 1)).trans
      (s.finsum_finrank_inf_eigenspace t fun _ ↦ (toEnd K L M h).eigenspace (i : K))
  have h₁ := (Module.End.finrank_eigenspace_add_eq_finsum hcomm htop (i : K)).trans
      (s.finsum_finrank_inf_eigenspace t fun c ↦ (toEnd K L M h).eigenspace (i - c))
  rw [s.finrank_inf_eigenspace_one t, s.finrank_inf_eigenspace_neg_one t] at h₀
  have hsub : (i : K) - 1 = ((i - 1 : ℤ) : K) := by rw [Int.cast_sub, Int.cast_one]
  have hadd : (i : K) - -1 = ((i + 1 : ℤ) : K) := by
    rw [Int.cast_add, Int.cast_one, sub_neg_eq_add]
  rw [← map_add, sub_zero, hsub, hadd, s.finrank_inf_eigenspace_one t,
    s.finrank_inf_eigenspace_neg_one t] at h₁
  omega

variable {n₀ : ℕ}

/-- No `n ∈ J` is at least `j` when `j` exceeds the greatest element of `J`. -/
private theorem card_filter_eq_zero_of_lt (hn₀ : n₀ ∈ upperBounds (J : Set ℕ)) {j : ℤ}
    (hj : n₀ < j) : #{n ∈ J | j.natAbs ≤ n ∧ Even (n + j.natAbs)} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn
  have := hn₀ hn
  omega

/-- If no element of `J` exceeds `n₀`, then `h + y` and `h` have the same weight multiplicities
above `n₀ + 1`. -/
theorem finrank_eigenspace_add_eq_of_lt (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (hn₀ : n₀ ∈ upperBounds (J : Set ℕ)) {i : ℤ} (hi : n₀ + 1 < i) :
    finrank K ((toEnd K L M (h + y)).eigenspace (i : K)) =
      finrank K ((toEnd K L M h).eigenspace (i : K)) := by
  have := s.finrank_eigenspace_add_add_two_mul_card t i
  rwa [card_filter_eq_zero_of_lt hn₀ (by omega), card_filter_eq_zero_of_lt hn₀ (by omega),
    card_filter_eq_zero_of_lt hn₀ (by omega)] at this

/-- **The value of the greatest discrepancy.** If `n₀` is the greatest element of `J`, then the
multiplicity of the weight `n₀ + 1` for `h + y` is one more than for `h`. -/
theorem finrank_eigenspace_add_eq_add_one (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (hn₀ : IsGreatest (J : Set ℕ) n₀) :
    finrank K ((toEnd K L M (h + y)).eigenspace ((n₀ + 1 : ℤ) : K)) =
      finrank K ((toEnd K L M h).eigenspace ((n₀ + 1 : ℤ) : K)) + 1 := by
  have hone : #{n ∈ J | (n₀ : ℤ).natAbs ≤ n ∧ Even (n + (n₀ : ℤ).natAbs)} = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨n₀, Finset.ext fun n ↦ ?_⟩
    simp only [Int.natAbs_natCast, Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h ↦ (hn₀.2 h.1).antisymm h.2.1, by rintro rfl; exact ⟨hn₀.1, le_rfl, n, rfl⟩⟩
  have := s.finrank_eigenspace_add_add_two_mul_card t (n₀ + 1)
  rwa [card_filter_eq_zero_of_lt hn₀.2 (by omega),
    card_filter_eq_zero_of_lt (j := n₀ + 1 + 1) hn₀.2 (by omega), add_sub_cancel_right,
    hone] at this

/-- **The greatest discrepancy.** If `n₀` is the greatest element of `J`, then `n₀ + 1` is the
greatest integer at which the weight multiplicities of `h + y` and `h` differ. In terms of the
Jordan blocks of `e`, it is the greatest block size involved in the shift. -/
theorem isGreatest_finrank_eigenspace_add_ne (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) (hn₀ : IsGreatest (J : Set ℕ) n₀) :
    IsGreatest {i : ℤ | finrank K ((toEnd K L M (h + y)).eigenspace (i : K)) ≠
      finrank K ((toEnd K L M h).eigenspace (i : K))} (n₀ + 1) := by
  refine ⟨?_, fun i hi ↦ not_lt.mp fun hlt ↦
    hi (s.finrank_eigenspace_add_eq_of_lt t hn₀.2 hlt)⟩
  rw [Set.mem_ofPred_eq, s.finrank_eigenspace_add_eq_add_one t hn₀]
  exact Nat.succ_ne_self _

/-- The weight multiplicities of `h + y` and `h` agree everywhere exactly when `J` is empty. -/
theorem forall_finrank_eigenspace_add_eq_iff (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) :
    (∀ i : ℤ, finrank K ((toEnd K L M (h + y)).eigenspace (i : K)) =
      finrank K ((toEnd K L M h).eigenspace (i : K))) ↔ J = ∅ := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · by_contra hJ
    exact (s.isGreatest_finrank_eigenspace_add_ne t
      (J.isGreatest_max' (Finset.ne_empty_iff_nonempty.mp hJ))).1 (hall _)
  · rintro rfl i
    simpa using s.finrank_eigenspace_add_add_two_mul_card t i

/-- **Property A excludes hyperbolic shifts.** Let `a` be a finitely supported array of
multiplicities with rows symmetric about the diagonal. If its row margin is given by the weight
multiplicities of `h + y`, and its column margin by those of `h`, then `J` is empty: at the greatest
discrepancy the row margin would have to be both the smaller one, by Property A, and
the larger one. -/
theorem eq_empty_of_mapDomain_eq (s : IsHyperbolicShift K M h e f y J)
    (t : IsSl2TripleOrZero h e f) {a : ℤ × ℤ →₀ ℕ} (ha : ∀ i j, a (i, i + j) = a (i, i - j))
    (hfst : ∀ i : ℤ, a.mapDomain Prod.fst i =
      finrank K ((toEnd K L M (h + y)).eigenspace (i : K)))
    (hsnd : ∀ i : ℤ, a.mapDomain Prod.snd i = finrank K ((toEnd K L M h).eigenspace (i : K))) :
    J = ∅ := by
  by_contra hJ
  have hn₀ := J.isGreatest_max' (Finset.ne_empty_iff_nonempty.mp hJ)
  have hlt := Finsupp.mapDomain_fst_lt_mapDomain_snd_of_isGreatest ha
    (by simpa only [hfst, hsnd] using s.isGreatest_finrank_eigenspace_add_ne t hn₀)
  rw [hfst, hsnd, s.finrank_eigenspace_add_eq_add_one t hn₀] at hlt
  omega

/-- A hyperbolic shift for `J` kills the primitive vectors of every weight `n ∉ J`. -/
theorem lie_eq_zero_of_notMem (s : IsHyperbolicShift K M h e f y J) (t : IsSl2TripleOrZero h e f)
    {n : ℕ} (hn : n ∉ J) {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K L M e) ⊓ (toEnd K L M h).eigenspace (n : K)) : ⁅y, p⁆ = 0 := by
  simp only [Submodule.mem_inf, LinearMap.mem_ker, End.mem_eigenspace_iff, toEnd_apply_apply] at hp
  have hy := s.lie_lie_lie_of_lie_e_eq_zero p hp.1
  -- As `y³ p = y p`, the vectors `y² p ± y p` are eigenvectors of `y` for `±1`, so they vanish.
  have hbot {c : K} (hc : finrank K ↥(LinearMap.ker (toEnd K L M e) ⊓
      (toEnd K L M h).eigenspace (n : K) ⊓ (toEnd K L M y).eigenspace c) = 0)
      (hcy : ⁅y, ⁅y, ⁅y, p⁆⁆ + c • ⁅y, p⁆⁆ = c • (⁅y, ⁅y, p⁆⁆ + c • ⁅y, p⁆)) :
      ⁅y, ⁅y, p⁆⁆ + c • ⁅y, p⁆ = 0 := by
    refine (Submodule.eq_bot_iff _).mp (Submodule.finrank_eq_zero.mp hc) _ ?_
    simp only [Submodule.mem_inf, LinearMap.mem_ker, End.mem_eigenspace_iff, toEnd_apply_apply]
    refine ⟨⟨?_, ?_⟩, hcy⟩ <;>
      simp [lie_lie_comm_of_lie_eq_zero s.lie_e, lie_lie_comm_of_lie_eq_zero (s.lie_h t), hp.1,
        hp.2, smul_comm c (n : K)]
  have h₁ := hbot (c := 1)
    (by simp [s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_one, hn]) (by simp [hy, add_comm])
  have h₂ := hbot (c := -1)
    (by simp [s.finrank_ker_toEnd_e_inf_eigenspace_inf_eigenspace_neg_one, hn])
    (by simp [hy, add_comm])
  have h : (2 : K) • ⁅y, p⁆ = 0 := by
    rw [← sub_eq_zero.mpr (h₁.trans h₂.symm)]
    module
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- A hyperbolic shift for the empty set acts on the module by zero, so `h + y` acts as `h`. -/
theorem lie_eq_zero (s : IsHyperbolicShift K M h e f y ∅) (t : IsSl2TripleOrZero h e f) (m : M) :
    ⁅y, m⁆ = 0 :=
  t.lie_eq_zero_of_forall_ker_toEnd_e_inf_eigenspace s.lie_f
    (fun n _ hp ↦ s.lie_eq_zero_of_notMem t (Finset.notMem_empty n) hp) m

end IsHyperbolicShift

end TauCeti
