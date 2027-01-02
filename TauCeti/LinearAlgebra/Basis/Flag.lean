/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.LinearAlgebra.Basis.Semilinear
public import TauCeti.Order.ProperPart
import TauCeti.Data.Fin.Crossing
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Data.Fin.StrictMono
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Recursion
import TauCeti.LinearAlgebra.Span.Flag

/-!
# Pivots of a subspace relative to a basis flag and Schubert cells

Let `b` be a basis of a vector space `V` over a division ring `K`, indexed by `Fin n`, and let
`F_j = b.flag j` be the increasing flag spanned by its first `j` vectors. The relative position of
a subspace `W` with respect to this flag is recorded by its *pivots*, the finite set
`b.flagPivots W ⊆ Fin n` of indices `i` at which `W ⊓ F_j` jumps, from `j = i` to `j = i + 1`.
In the one-based notation of Schubert calculus the pivots of an `r`-dimensional `W` are
`p₁ < ⋯ < p_r`, the elements of `b.flagPivots W` being the zero-based indices `p_k - 1 : Fin n`,
and the dimension formula reads `dim (W ⊓ F_j) = #{k | p_k ≤ j}`.

The set of subspaces with a given pivot set `S` is the Schubert cell of `S` relative to the flag.
On points, it is an affine space: every such subspace has a unique reduced echelon basis
(the row with pivot `s` has coordinate `1` at `s`, `0` at the other pivots and after `s`), and the
cell is in bijection with the free entries of these echelon matrices. There are `∑ k, (p_k - k)`
free entries, which is `r (n - r) - |λ|` for the partition `λ_k = n - r + k - p_k` in the
`r × (n - r)` rectangle.

These statements concern the points of Grassmannians over fields: they compare subspaces,
pivot positions and the Schubert cells of the increasing flag as sets of subspaces, and do not
construct the Schubert cells or their closures as schemes.

## Main definitions

* `Module.Basis.flagPivots b W`: the pivots of `W` relative to `b.flag`.
* `Module.Basis.flagEchelon b W`: the reduced echelon basis of `W` adapted to `b.flag`. Its
  pivots are the *last* nonzero coordinates of its vectors, as suits the increasing flag; this is
  the reverse of the leading-entry convention of Mathlib's `Matrix.IsReducedRowEchelon`.
* `Finset.echelonFreeEntries S`: the free entries of a reduced echelon matrix with pivot set `S`.
* `Module.Basis.flagCellEquiv b S`: the Schubert cell of `S` is in bijection with
  `S.echelonFreeEntries → K`.

## Main results

* `Module.Basis.exists_flag_separating`: over a nontrivial Dedekind-finite semiring, a complete
  flag spanned by subsets of a basis separates any two distinct vectors of that basis.
* `Module.Basis.finrank_flag`: the flag subspace `F_k` has dimension `k`.
* `Module.Basis.flag_eq_span_range_castLE`: `F_j` is the span of the first `j` basis vectors,
  indexed by `Fin j`.
* `Module.Basis.flag_eq_of_span_singleton_eq`: the flag depends only on the lines spanned by the
  basis vectors.
* `Module.Basis.flag_reindex_eq_flag_of_lt_iff`: `F_k` is unchanged by a permutation of
  the basis that preserves the first `k` indices.
* `Module.Basis.flag_reindex_eq_flag_iff`: a nontrivial permutation of the basis changes the flag.
* `Module.Basis.flag_mapₛₗ`: the flag of the image of a basis under a semilinear equivalence.
* `Module.Basis.properFlag`: the chain of proper nonzero submodules of the flag of a basis.
* `Module.Basis.flag_baseChange`: the flag of a base-changed basis is the base change of the flag.
* `Module.Basis.flag_reindex`: the flag of a reindexed basis.
* `Module.Basis.flagPivots_mono`, `Module.Basis.flagPivots_congr`, `Module.Basis.flagPivots_map`:
  pivots grow with the subspace, depend on the basis only through its flag, and are invariant under
  linear equivalences.
* `Module.Basis.mem_flagPivots_span_image`: the pivots of the span of some basis vectors are their
  indices.
* `Module.Basis.flag_eq_iff`: `b.flag = W` exactly when `b i ∈ W (i + 1) \ W i` for all `i`, for
  subspaces `W 0 ≤ ⋯ ≤ W n` with `dim W i = i`.
* `Module.Basis.exists_flag_eq`: vectors `v i ∈ W (i + 1) \ W i` form a basis with flag `W`.
* `Module.Basis.finrank_inf_flag`: `dim (W ⊓ F_j)` is the number of pivots of `W` below `j`.
* `Module.Basis.card_flagPivots`: `W` has `dim W` pivots.
* `Module.Basis.flagPivots_span_image`: the span of the basis vectors `b i`, `i ∈ S`, has pivot
  set `S`.
* `Module.Basis.flagPivots_map_of_map_flag_eq`: a linear equivalence carrying one flag to another
  preserves pivots.
* `Module.Basis.flagPivots_eq_iff`, `Module.Basis.flagPivots_eq_image_iff`: the pivot set is the
  only set (or strictly increasing sequence) of indices counting the dimensions of `W ⊓ F_j`, so
  every subspace lies in exactly one Schubert cell.
* `Module.Basis.existsUnique_flagEchelon`, `Module.Basis.span_flagEchelon`: existence and
  uniqueness of the reduced echelon basis.
* `Module.Basis.mem_iff_forall_repr_eq_sum_flagEchelon`: the equations of a subspace given by its
  reduced echelon basis.
* `StrictMono.card_echelonFreeEntries_image`: the number of free entries of a cell is
  `∑ k, (p_k - k)`. This is `r (n - r) - |λ|` by `StrictMono.sum_sub_add_sum_sub_eq_mul`, and
  `λ_k = n - r + k - p_k` is a partition by `StrictMono.antitone_sub_sub`; both are in
  `TauCeti.Data.Fin.StrictMono`.
* `Finset.card_echelonFreeEntries_add_choose_two`: a cell with pivot set `S` has
  `∑ s ∈ S, s - (#S).choose 2` free entries.
* `Module.Basis.sum_flagPivots_eq_sum_powersetCard`: a sum over the `r`-dimensional subspaces of a
  function of the pivot set, cell by cell.

## References

* W. Fulton, *Young tableaux*, London Mathematical Society Student Texts 35, Cambridge University
  Press (1997), §9.4.
-/

public section

open Module Submodule Finset

namespace Finset

variable {n : ℕ}

/-- The free entries of a reduced echelon matrix with pivot set `S` relative to the increasing
flag: the positions `(s, j)` with `s ∈ S` a pivot and `j < s` a non-pivot column. The row with
pivot `s` has entry `1` at `s`, zero entries at the other pivots and after `s`, and arbitrary
entries at the free positions. -/
def echelonFreeEntries (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  {x | x.1 ∈ S ∧ x.2 < x.1 ∧ x.2 ∉ S}

@[simp]
theorem mem_echelonFreeEntries {S : Finset (Fin n)} {x : Fin n × Fin n} :
    x ∈ S.echelonFreeEntries ↔ x.1 ∈ S ∧ x.2 < x.1 ∧ x.2 ∉ S := by
  simp [echelonFreeEntries]

end Finset

namespace StrictMono

variable {n r : ℕ} {p : Fin r → Fin n}

/-- The number of free entries of a reduced echelon matrix with pivots `p 0 < ⋯ < p (r - 1)` is
`∑ i, (p i - i)`. -/
theorem card_echelonFreeEntries_image (hp : StrictMono p) :
    #(univ.image p).echelonFreeEntries = ∑ i, ((p i : ℕ) - i) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ.image p) fun x hx ↦
      (mem_echelonFreeEntries.mp hx).1, sum_image fun i _ k _ h ↦ hp.injective h]
  refine sum_congr rfl fun i _ ↦ ?_
  -- The fibre over `p i` is the set of non-pivots below `p i`.
  have hfib : {x ∈ (univ.image p).echelonFreeEntries | x.1 = p i} =
      ({j ∈ Iio (p i) | j ∉ univ.image p}).map ⟨(p i, ·), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨s, j⟩
    simp only [mem_filter, mem_echelonFreeEntries, mem_map, mem_Iio]
    constructor
    · rintro ⟨⟨-, hj, hjS⟩, rfl⟩
      exact ⟨j, ⟨hj, hjS⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hjS⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨⟨mem_image_of_mem _ (mem_univ _), hj, hjS⟩, rfl⟩
  -- The pivots below `p i` are the `p k` with `k < i`.
  have hpiv : {j ∈ Iio (p i) | j ∈ univ.image p} = (Iio i).image p := by
    ext j
    simp only [mem_filter, mem_Iio, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hj, k, rfl⟩
      exact ⟨k, hp.lt_iff_lt.mp hj, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hp hk, k, rfl⟩
  have h := card_filter_add_card_filter_not (s := Iio (p i)) (· ∈ univ.image p)
  rw [hpiv, card_image_of_injective _ hp.injective, Fin.card_Iio, Fin.card_Iio] at h
  rw [hfib, card_map]
  omega

end StrictMono

namespace Finset

variable {n : ℕ}

/-- A cell with pivot set `S` has `∑ s ∈ S, s - (#S).choose 2` free entries. -/
theorem card_echelonFreeEntries_add_choose_two (S : Finset (Fin n)) :
    #S.echelonFreeEntries + (#S).choose 2 = ∑ s ∈ S, (s : ℕ) := by
  have hp := (S.orderEmbOfFin rfl).strictMono
  have hS : univ.image (S.orderEmbOfFin rfl) = S := by
    rw [← coe_inj, coe_image, coe_univ, Set.image_univ, range_orderEmbOfFin]
  have hcard := hp.card_echelonFreeEntries_image
  have hsum : ∑ s ∈ S, (s : ℕ) = ∑ i, (S.orderEmbOfFin rfl i : ℕ) := by
    conv_lhs => rw [← hS]
    exact sum_image hp.injective.injOn
  rw [hS] at hcard
  rw [hcard, hsum, Nat.choose_two_right, ← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i ↦ i),
    ← sum_add_distrib]
  exact sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hp.val_le_val_apply i)

/-- The free entries of the cell whose pivot set is the reversal of `S` are counted by the pairs
`a < b` with `a ∈ S` and `b ∉ S`. -/
theorem card_echelonFreeEntries_map_revPerm (S : Finset (Fin n)) :
    #(S.map Fin.revPerm.toEmbedding).echelonFreeEntries = #{x ∈ S ×ˢ Sᶜ | x.1 < x.2} := by
  refine card_equiv (Fin.revPerm.prodCongr Fin.revPerm) fun x ↦ ?_
  simp [and_left_comm, and_comm, Fin.lt_rev_iff]

end Finset

namespace Module.Basis

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n : ℕ}
  (b : Basis (Fin n) R M) (W : Submodule R M)

/-- A complete flag spanned by subsets of a basis separates any two distinct basis vectors.
It suffices that the scalars form a nontrivial semiring in which every one-sided inverse is
two-sided, as holds in particular for commutative semirings. -/
theorem exists_flag_separating {ι : Type*} [Nontrivial R] [IsDedekindFiniteMonoid R]
    (cb : Basis ι R M) (bas : Basis (Fin n) R M)
    (hcoord : ∀ r, bas.flag r = Submodule.span R (cb '' {j | cb j ∈ bas.flag r}))
    {a b : ι} (hab : a ≠ b) :
    ∃ r, ¬ (cb a ∈ bas.flag r ↔ cb b ∈ bas.flag r) := by
  by_contra! hsame
  obtain ⟨i, ha, har⟩ := Fin.exists_not_castSucc_and_succ (fun r ↦ cb a ∈ bas.flag r)
    (by simp [cb.ne_zero a]) (by simp)
  have hb : cb b ∉ bas.flag i.castSucc := fun h ↦ ha ((hsame _).mpr h)
  have hbr : cb b ∈ bas.flag i.succ := (hsame _).mp har
  have hzero {j : ι} (hj : cb j ∉ bas.flag i.castSucc) {z : M} (hz : z ∈ bas.flag i.castSucc) :
      cb.repr z j = 0 :=
    cb.mem_span_image_iff_repr_eq_zero.mp (hcoord _ ▸ hz) j hj
  rw [bas.flag_succ] at har hbr
  obtain ⟨va, hva, ua, hua, hsum_a⟩ := Submodule.mem_sup.mp har
  obtain ⟨vb, hvb, ub, hub, hsum_b⟩ := Submodule.mem_sup.mp hbr
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hva
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hvb
  have hxa : x * cb.coord a (bas i) = 1 := by
    simpa [Basis.coord_apply, hzero ha hua] using
      congrArg (cb.coord a) hsum_a
  have hxb : x * cb.coord b (bas i) = 0 := by
    simpa [Basis.coord_apply, hab, hab.symm, hzero hb hua] using
      congrArg (cb.coord b) hsum_a
  have hyb : y * cb.coord b (bas i) = 1 := by
    simpa [Basis.coord_apply, hzero hb hub] using
      congrArg (cb.coord b) hsum_b
  -- Both factors in the vanishing cross term are units.
  exact ((IsUnit.of_mul_eq_one _ hxa).mul (IsUnit.of_mul_eq_one_right _ hyb)).ne_zero hxb

open scoped Classical in
/-- The pivots of a subspace `W` relative to the flag `b.flag` of a basis `b` indexed by `Fin n`:
the indices `i` at which the flag `W ⊓ b.flag` jumps, that is, at which `W ⊓ b.flag i.succ` is not
contained in `b.flag i.castSucc`. These are the (zero-based) Schubert symbol of `W`. -/
noncomputable def flagPivots : Finset (Fin n) :=
  {i | ¬ W ⊓ b.flag i.succ ≤ b.flag i.castSucc}

variable {b W}

theorem mem_flagPivots_iff_not_le {i : Fin n} :
    i ∈ b.flagPivots W ↔ ¬ W ⊓ b.flag i.succ ≤ b.flag i.castSucc := by
  classical
  simp [flagPivots]

/-- A vector of `b.flag i.succ` lies in `b.flag i.castSucc` exactly when its `i`-th coordinate
vanishes. -/
theorem mem_flag_castSucc_iff_of_mem_flag_succ {i : Fin n} {x : M} (hx : x ∈ b.flag i.succ) :
    x ∈ b.flag i.castSucc ↔ b.repr x i = 0 := by
  rw [mem_flag_iff_repr_eq_zero] at hx ⊢
  refine ⟨fun h ↦ h i le_rfl, fun h j hj ↦ ?_⟩
  rcases hj.eq_or_lt with hij | hij
  · rwa [Fin.castSucc_inj.mp hij] at h
  · exact hx j (Fin.castSucc_lt_iff_succ_le.mp hij)

/-- `i` is a pivot of `W` exactly when `W` contains a vector whose last nonzero coordinate is the
`i`-th one. -/
theorem mem_flagPivots {i : Fin n} :
    i ∈ b.flagPivots W ↔ ∃ x ∈ W, x ∈ b.flag i.succ ∧ b.repr x i ≠ 0 := by
  rw [mem_flagPivots_iff_not_le, not_le_iff_exists_mem_notMem]
  constructor
  · rintro ⟨x, ⟨hxW, hxF⟩, hx⟩
    exact ⟨x, hxW, hxF, fun h ↦ hx ((mem_flag_castSucc_iff_of_mem_flag_succ hxF).mpr h)⟩
  · rintro ⟨x, hxW, hxF, hx⟩
    exact ⟨x, ⟨hxW, hxF⟩, fun h ↦ hx ((mem_flag_castSucc_iff_of_mem_flag_succ hxF).mp h)⟩

/-- The last index in the support of the coordinates of a vector of `W` is a pivot of `W`. -/
theorem max'_support_mem_flagPivots {x : M} (hx : x ∈ W) (hs : (b.repr x).support.Nonempty) :
    (b.repr x).support.max' hs ∈ b.flagPivots W := by
  refine mem_flagPivots.mpr ⟨x, hx, ?_,
    Finsupp.mem_support_iff.mp ((b.repr x).support.max'_mem hs)⟩
  rw [mem_flag_iff_repr_eq_zero]
  intro j hj
  by_contra hj'
  exact (Fin.castSucc_lt_iff_succ_le.mpr hj).not_ge
    (Fin.castSucc_le_castSucc_iff.mpr ((b.repr x).support.le_max' j (by simpa using hj')))

/-- A vector of `W` whose coordinates at the pivots `j` of `W` with `k ≤ j.castSucc` vanish lies in
`b.flag k`. -/
theorem mem_flag_of_repr_flagPivots_eq_zero {k : Fin (n + 1)} {x : M} (hx : x ∈ W)
    (h : ∀ j ∈ b.flagPivots W, k ≤ j.castSucc → b.repr x j = 0) : x ∈ b.flag k := by
  rw [mem_flag_iff_repr_eq_zero]
  intro j hj
  by_contra hj'
  have hs : (b.repr x).support.Nonempty := ⟨j, by simpa using hj'⟩
  have hjk : j ≤ (b.repr x).support.max' hs := (b.repr x).support.le_max' j (by simpa using hj')
  exact (Finsupp.mem_support_iff.mp ((b.repr x).support.max'_mem hs))
    (h _ (max'_support_mem_flagPivots hx hs) (hj.trans (Fin.castSucc_le_castSucc_iff.mpr hjk)))

variable (b) in
/-- A vector of `W` whose coordinates at the pivots of `W` all vanish is zero. -/
theorem eq_zero_of_repr_flagPivots_eq_zero {x : M} (hx : x ∈ W)
    (h : ∀ i ∈ b.flagPivots W, b.repr x i = 0) : x = 0 := by
  simpa using mem_flag_of_repr_flagPivots_eq_zero (b := b) (k := 0) hx fun i hi _ ↦ h i hi

/-- The coordinate subspace spanned by the basis vectors `b i`, `i ∈ S`, has pivot set `S`. -/
@[simp]
theorem flagPivots_span_image [Nontrivial R] (b : Basis (Fin n) R M) (S : Finset (Fin n)) :
    b.flagPivots (span R (b '' S)) = S := by
  ext i
  rw [mem_flagPivots]
  constructor
  · rintro ⟨x, hx, -, hxi⟩
    exact b.mem_span_image.mp hx (Finsupp.mem_support_iff.mpr hxi)
  · exact fun hi ↦ ⟨b i, subset_span (Set.mem_image_of_mem b hi),
      b.self_mem_flag Fin.castSucc_lt_succ, by simp⟩

/-- A linear equivalence that carries the flag of `b` to the flag of `b'` carries a subspace to one
with the same pivots. -/
theorem flagPivots_map_of_map_flag_eq {M' : Type*} [AddCommMonoid M'] [Module R M']
    {b' : Basis (Fin n) R M'} (e : M ≃ₗ[R] M')
    (he : ∀ j, (b.flag j).map (e : M →ₗ[R] M') = b'.flag j)
    (W : Submodule R M) :
    b'.flagPivots (W.map (e : M →ₗ[R] M')) = b.flagPivots W := by
  ext i
  rw [mem_flagPivots_iff_not_le, mem_flagPivots_iff_not_le, ← he, ← he,
    ← Submodule.map_inf _ e.injective, Submodule.map_le_map_iff_of_injective e.injective]

/-- The `k`-th subspace of the flag of a basis indexed by `Fin n`, spanned by its first `k`
vectors, has dimension `k`. -/
@[simp]
theorem finrank_flag [StrongRankCondition R] (b : Basis (Fin n) R M) (k : Fin (n + 1)) :
    finrank R (b.flag k) = k := by
  have h : b.flag k = TauCeti.spanFlag R b k := by
    simp only [flag, TauCeti.spanFlag_def, Fin.lt_def, Fin.val_castSucc]
  rw [h, b.linearIndependent.finrank_spanFlag (Nat.lt_succ_iff.1 k.isLt)]

/-- The member `b.flag j` of the flag of a basis `b` indexed by `Fin n` is the span of the first
`j` basis vectors. -/
theorem flag_eq_span_range_castLE (b : Basis (Fin n) R M) {j : ℕ} (hj : j ≤ n) :
    b.flag ⟨j, Nat.lt_succ_of_le hj⟩ = span R (Set.range fun i : Fin j ↦ b (i.castLE hj)) := by
  simp [flag, Set.range_comp' b, Fin.range_castLE, Fin.lt_def]

/-- If `x` lies in the span of basis vectors `b (e j)` whose indices `e j` are all below `k`, then
every index in the support of `b.repr x` is below `k`. -/
theorem lt_of_mem_support_repr_of_mem_span_range {k : ℕ} (b : Basis (Fin n) R M)
    (e : Fin k → Fin n) (he : ∀ j, (e j).val < k) {x : M}
    (hx : x ∈ Submodule.span R (Set.range fun j ↦ b (e j))) {i : Fin n}
    (hi : i ∈ (b.repr x).support) : i.val < k := by
  have hsupp := b.repr_support_subset_of_mem_span (Set.range e)
    (by simpa only [← Set.range_comp, Function.comp_def] using hx)
  rcases hsupp hi with ⟨i', hi'⟩
  rw [← hi']
  exact he i'

/-- The flag of a reindexed basis: for `e : ι ≃ Fin n`, `(b.reindex e).flag k` is spanned by the
vectors `b i` with `e i < k`. -/
theorem flag_reindex {ι : Type*} (b : Basis ι R M) (e : ι ≃ Fin n) (k : Fin (n + 1)) :
    (b.reindex e).flag k = span R (b '' {i | (e i).castSucc < k}) := by
  rw [flag, coe_reindex, Set.image_comp, e.symm.image_eq_preimage_symm, Equiv.symm_symm,
    Set.preimage_ofPred_eq]

/-- The flag of a basis depends only on the lines spanned by the basis vectors. -/
theorem flag_eq_of_span_singleton_eq {b b' : Basis (Fin n) R M} (h : ∀ i, R ∙ b i = R ∙ b' i) :
    b.flag = b'.flag := by
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ i ih => rw [flag_succ, flag_succ, h, ih]

/-- Reindexing a basis along a permutation that preserves the first `k` indices does not change the
span of the first `k` basis vectors. -/
theorem flag_reindex_eq_flag_of_lt_iff (b : Basis (Fin n) R M) {k : Fin (n + 1)}
    {e : Equiv.Perm (Fin n)} (he : ∀ i, (e i).castSucc < k ↔ i.castSucc < k) :
    (b.reindex e).flag k = b.flag k := by
  rw [b.flag_reindex e k]
  simp only [he, flag]

/-- Permuting a basis changes its flag, unless the permutation is trivial. -/
@[simp]
theorem flag_reindex_eq_flag_iff [Nontrivial R] (b : Basis (Fin n) R M) {e : Equiv.Perm (Fin n)} :
    (b.reindex e).flag = b.flag ↔ e = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have key (i : Fin n) (k : Fin (n + 1)) : (e i).castSucc < k ↔ i.castSucc < k := by
      rw [← (b.reindex e).self_mem_flag_iff, h, reindex_apply, e.symm_apply_apply,
        b.self_mem_flag_iff]
    ext1 i
    refine le_antisymm ?_ ?_
    · simpa [Fin.castSucc_lt_succ_iff] using key i i.succ
    · simpa [Fin.castSucc_lt_succ_iff] using key i (e i).succ
  · rintro rfl
    rw [Equiv.Perm.one_def, reindex_refl]

-- `mapₛₗ_eq_map` rewrites `b.mapₛₗ e` to `b.map e` for a linear equivalence `e`, so the flags of
-- both have to simplify to the image of the flag of `b`.
attribute [simp] flag_map

/-- The flag of the image of a basis under a semilinear equivalence consists of the images of the
subspaces of the flag of the basis. -/
@[simp]
theorem flag_mapₛₗ {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N] {σ : R →+* S}
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ] (b : Basis (Fin n) R M)
    (e : M ≃ₛₗ[σ] N) (k : Fin (n + 1)) :
    (b.mapₛₗ e).flag k = (b.flag k).map (e : M →ₛₗ[σ] N) := by
  simp [flag, Submodule.map_span, Set.image_image]

/-- The flag of a basis `b₀, …, bₙ`, without its first and last terms `0` and `M`: the chain of the
nonzero proper submodules `⟨b₀, …, bᵢ⟩` for `i < n`. -/
noncomputable def properFlag [Nontrivial R] (b : Basis (Fin (n + 1)) R M) :
    Fin n →o TauCeti.ProperPart (Submodule R M) where
  toFun i := ⟨b.flag i.castSucc.succ,
    b.flag_zero ▸ (b.flag_strictMono (Fin.succ_pos _)).ne',
    b.flag_last ▸ (b.flag_strictMono (by grind)).ne⟩
  monotone' _ _ h := b.flag_mono (Fin.succ_le_succ_iff.2 (Fin.castSucc_le_castSucc_iff.2 h))

@[simp]
lemma coe_properFlag_apply [Nontrivial R] (b : Basis (Fin (n + 1)) R M) (i : Fin n) :
    (b.properFlag i : Submodule R M) = b.flag i.castSucc.succ := (rfl)

/-- Exchanging the basis vectors `bᵢ` and `bᵢ₊₁` changes only the `i`-th term of the proper flag. -/
lemma properFlag_reindex_swap [Nontrivial R] (b : Basis (Fin (n + 1)) R M) {i j : Fin n}
    (h : j ≠ i) :
    (b.reindex (Equiv.swap i.castSucc i.succ)).properFlag j = b.properFlag j := by
  ext1
  refine b.flag_reindex_eq_flag_of_lt_iff fun l ↦ ?_
  grind

/-- The chain of proper submodules of a basis determines its flag. -/
@[simp]
lemma properFlag_eq_properFlag_iff [Nontrivial R] {b b' : Basis (Fin (n + 1)) R M} :
    b.properFlag = b'.properFlag ↔ b.flag = b'.flag := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by ext i : 3; simp [h]⟩
  induction k using Fin.cases with
  | zero => simp
  | succ k =>
    induction k using Fin.lastCases with
    | last => simp
    | cast i => simpa using congrArg (fun s ↦ (s i : Submodule R M)) h

/-- The proper submodules in the flag of a basis are pairwise distinct. -/
lemma properFlag_strictMono [Nontrivial R] (b : Basis (Fin (n + 1)) R M) :
    StrictMono b.properFlag :=
  fun _ _ h ↦ b.flag_strictMono (Fin.succ_lt_succ_iff.2 (Fin.castSucc_lt_castSucc_iff.2 h))

/-- A larger subspace has more pivots. -/
theorem flagPivots_mono : Monotone b.flagPivots := fun _ _ h _ hi ↦
  mem_flagPivots_iff_not_le.mpr fun h' ↦
    mem_flagPivots_iff_not_le.mp hi ((inf_le_inf_right _ h).trans h')

/-- The pivots of a subspace depend on the basis only through its flag. -/
theorem flagPivots_congr {e : Basis (Fin n) R M} (h : b.flag = e.flag) :
    b.flagPivots W = e.flagPivots W := by
  ext i
  rw [mem_flagPivots_iff_not_le, mem_flagPivots_iff_not_le, h]

/-- Pivots are invariant under linear equivalences: the pivots of `W.map g` relative to the flag of
`b.map g` are those of `W` relative to the flag of `b`. -/
@[simp]
theorem flagPivots_map {M₂ : Type*} [AddCommMonoid M₂] [Module R M₂] (g : M ≃ₗ[R] M₂) :
    (b.map g).flagPivots (W.map (g : M →ₗ[R] M₂)) = b.flagPivots W :=
  flagPivots_map_of_map_flag_eq g (fun _ ↦ (flag_map ..).symm) W

/-- The pivots of the coordinate subspace spanned by the basis vectors `b i`, `i ∈ s`, are the
indices in `s`. -/
@[simp]
theorem mem_flagPivots_span_image [Nontrivial R] {s : Set (Fin n)} {i : Fin n} :
    i ∈ b.flagPivots (span R (b '' s)) ↔ i ∈ s := by
  refine ⟨fun hi ↦ ?_, fun hi ↦ mem_flagPivots.mpr ⟨b i, subset_span ⟨i, hi, rfl⟩,
    b.self_mem_flag Fin.castSucc_lt_succ, by simp⟩⟩
  obtain ⟨x, hx, -, hxi⟩ := mem_flagPivots.mp hi
  by_contra his
  exact hxi (b.mem_span_image_iff_repr_eq_zero.mp hx i his)

end Semiring

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {n : ℕ}

/-- `flag` commutes with base change: the flag of the base change of `b` to an `R`-algebra `A`
consists of the base changes of the subspaces of the flag of `b`. -/
theorem flag_baseChange (A : Type*) [Semiring A] [Algebra R A] (b : Basis (Fin n) R M)
    (k : Fin (n + 1)) : (b.baseChange A).flag k = (b.flag k).baseChange A := by
  rw [flag, flag, Submodule.baseChange_span, Set.image_image]
  simp

end CommSemiring

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}
  {b : Basis (Fin n) K V} {W : Submodule K V}

/-- Let `W₀ ≤ W₁ ≤ ⋯ ≤ Wₙ` be subspaces with `dim Wᵢ = i`. A basis `b` has the flag `W` exactly when
`bᵢ ∈ Wᵢ₊₁ \ Wᵢ` for every `i < n`. -/
theorem flag_eq_iff (b : Basis (Fin n) K V) {W : Fin (n + 1) → Submodule K V} (hW : Monotone W)
    (hdim : ∀ i, finrank K (W i) = i) :
    b.flag = W ↔ ∀ i : Fin n, b i ∈ W i.succ ∧ b i ∉ W i.castSucc := by
  refine ⟨fun h i ↦ by simp [← h], fun h ↦ funext fun k ↦ ?_⟩
  have : FiniteDimensional K V := b.finiteDimensional_of_finite
  refine eq_of_le_of_finrank_eq (b.flag_le_iff.2 fun i hi ↦ ?_) (by rw [finrank_flag, hdim])
  exact hW (Fin.castSucc_lt_iff_succ_le.1 hi) (h i).1

/-- Let `W₀ ≤ W₁ ≤ ⋯ ≤ Wₙ` be subspaces of an `n`-dimensional space with `dim Wᵢ = i`. Vectors
`vᵢ ∈ Wᵢ₊₁ \ Wᵢ`, one for each `i < n`, form a basis, whose flag is `W`. -/
theorem exists_flag_eq [FiniteDimensional K V] (hn : finrank K V = n)
    {W : Fin (n + 1) → Submodule K V} (hW : Monotone W) (hdim : ∀ i, finrank K (W i) = i)
    {v : Fin n → V} (hv : ∀ i : Fin n, v i ∈ W i.succ ∧ v i ∉ W i.castSucc) :
    ∃ b : Basis (Fin n) K V, ⇑b = v ∧ b.flag = W := by
  have hli : LinearIndependent K v := TauCeti.linearIndependent_of_notMem_span_Iio fun i hi ↦
    (hv i).2 <| span_le.2 (Set.forall_mem_image.2 fun j hj ↦
      hW (Fin.succ_le_castSucc_iff.2 hj) (hv j).1) hi
  have hb : ⇑(basisOfLinearIndependentOfCardEqFinrank' v hli (by simp [hn])) = v := by simp
  exact ⟨_, hb, (flag_eq_iff _ hW hdim).2 (by simpa only [hb] using hv)⟩

/-- Passing from `b.flag i.castSucc` to `b.flag i.succ`, the dimension of `W ⊓ b.flag` grows by
one at a pivot of `W` and stays constant otherwise. -/
theorem finrank_inf_flag_succ (i : Fin n) :
    finrank K ↥(W ⊓ b.flag i.succ) =
      finrank K ↥(W ⊓ b.flag i.castSucc) + if i ∈ b.flagPivots W then 1 else 0 := by
  have := Module.Finite.of_basis b
  split_ifs with hi
  · obtain ⟨x, hxW, hxF, hx⟩ := mem_flagPivots.mp hi
    have hxF' : x ∉ W ⊓ b.flag i.castSucc := fun h ↦
      hx ((mem_flag_castSucc_iff_of_mem_flag_succ hxF).mp h.2)
    have heq : W ⊓ b.flag i.succ = W ⊓ b.flag i.castSucc ⊔ K ∙ x := by
      refine le_antisymm (fun y hy ↦ ?_) (sup_le (inf_le_inf_left _ (b.flag_mono
        Fin.castSucc_lt_succ.le)) ((span_singleton_le_iff_mem _ _).mpr ⟨hxW, hxF⟩))
      have hz : y - (b.repr y i / b.repr x i) • x ∈ W ⊓ b.flag i.castSucc := by
        refine ⟨W.sub_mem hy.1 (W.smul_mem _ hxW), ?_⟩
        refine (mem_flag_castSucc_iff_of_mem_flag_succ
          (sub_mem hy.2 (smul_mem _ _ hxF))).mpr ?_
        simp [div_mul_cancel₀ _ hx]
      simpa using add_mem_sup hz (mem_span_singleton.mpr ⟨b.repr y i / b.repr x i, rfl⟩ :
        (b.repr y i / b.repr x i) • x ∈ K ∙ x)
    rw [heq]
    exact finrank_sup_span_singleton hxF'
  · rw [add_zero, le_antisymm
      (le_inf inf_le_left (not_not.mp (mem_flagPivots_iff_not_le.not.mp hi)))
      (inf_le_inf_left _ (b.flag_mono Fin.castSucc_lt_succ.le))]

variable (b W) in
/-- The dimension of `W ⊓ b.flag j` is the number of pivots of `W` below `j`. In one-based
notation, with pivots `p₁ < ⋯ < p_r` and `F_j` spanned by the first `j` basis vectors, this reads
`dim (W ⊓ F_j) = #{i | p_i ≤ j}`. -/
theorem finrank_inf_flag (j : Fin (n + 1)) :
    finrank K ↥(W ⊓ b.flag j) = #{i ∈ b.flagPivots W | i.castSucc < j} := by
  induction j using Fin.induction with
  | zero => rw [b.flag_zero, inf_bot_eq, finrank_bot]; simp
  | succ i ih => rw [finrank_inf_flag_succ, ih, Finset.card_filter_castSucc_lt_succ]

variable (b W) in
/-- A subspace has as many pivots as its dimension. -/
@[simp]
theorem card_flagPivots : #(b.flagPivots W) = finrank K W := by
  have h := finrank_inf_flag b W (Fin.last n)
  rw [flag_last, inf_top_eq, filter_true_of_mem fun i _ ↦ Fin.castSucc_lt_last i] at h
  exact h.symm

@[simp]
theorem flagPivots_bot : b.flagPivots (⊥ : Submodule K V) = ∅ := by
  rw [← card_eq_zero, card_flagPivots, finrank_bot]

@[simp]
theorem flagPivots_top : b.flagPivots (⊤ : Submodule K V) = univ := by
  rw [← card_eq_iff_eq_univ, card_flagPivots, finrank_top, finrank_eq_card_basis b]

/-- The pivots of `W` are the only set of indices counting the dimensions of `W ⊓ b.flag j`: a
subspace lies in exactly one Schubert cell of the flag `b.flag`. -/
theorem flagPivots_eq_iff {S : Finset (Fin n)} :
    b.flagPivots W = S ↔ ∀ j, finrank K ↥(W ⊓ b.flag j) = #{i ∈ S | i.castSucc < j} := by
  refine ⟨fun h ↦ h ▸ finrank_inf_flag b W, fun h ↦ ?_⟩
  ext i
  have h₁ := finrank_inf_flag_succ (b := b) (W := W) i
  rw [h, h, Finset.card_filter_castSucc_lt_succ] at h₁
  split_ifs at h₁ with h₂ h₃ h₃ <;> simp_all

/-- The pivot set of `W` is the image of a strictly increasing `p : Fin r → Fin n` exactly when
`p` counts the dimensions of `W ⊓ b.flag j`. -/
theorem flagPivots_eq_image_iff {r : ℕ} {p : Fin r → Fin n} (hp : StrictMono p) :
    b.flagPivots W = univ.image p ↔
      ∀ j, finrank K ↥(W ⊓ b.flag j) = #{i | (p i).castSucc < j} := by
  rw [flagPivots_eq_iff]
  refine forall_congr' fun j ↦ ?_
  rw [filter_image, card_image_of_injective _ hp.injective]

variable (b W) in
/-- There is a unique vector of `W ⊓ b.flag i.succ` whose coordinates at the pivots of `W` are
those of `b i`. For a pivot `i` of `W` it is the row with pivot `i` of the reduced echelon basis of
`W` adapted to the flag; otherwise it is `0`. -/
theorem existsUnique_flagEchelon (i : Fin n) :
    ∃! x, x ∈ W ⊓ b.flag i.succ ∧ ∀ j ∈ b.flagPivots W, b.repr x j = Finsupp.single i 1 j := by
  have := Module.Finite.of_basis b
  refine existsUnique_of_exists_of_unique ?_ fun x y hx hy ↦ ?_
  · -- The coordinates at the pivots up to `i` form an isomorphism on `W ⊓ b.flag i.succ`.
    set T : Finset (Fin n) := {j ∈ b.flagPivots W | j.castSucc < i.succ}
    let φ : ↥(W ⊓ b.flag i.succ) →ₗ[K] (T → K) :=
      LinearMap.pi fun j ↦ (b.coord j).comp (Submodule.subtype _)
    have hlt {x : V} (hx : x ∈ b.flag i.succ) {j : Fin n} (hj : ¬ j.castSucc < i.succ) :
        b.repr x j = 0 :=
      (b.mem_flag_iff_repr_eq_zero.mp hx) j (not_lt.mp hj)
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      refine Subtype.ext (b.eq_zero_of_repr_flagPivots_eq_zero x.property.1 fun j hj ↦ ?_)
      by_cases hji : j.castSucc < i.succ
      · simpa [φ] using congr_fun hx ⟨j, mem_filter.mpr ⟨hj, hji⟩⟩
      · exact hlt x.property.2 hji
    have hrank : finrank K ↥(W ⊓ b.flag i.succ) = finrank K (T → K) := by
      rw [finrank_inf_flag, finrank_fintype_fun_eq_card, Fintype.card_coe]
    obtain ⟨x, hx⟩ :=
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hφ)
        fun j : T ↦ Finsupp.single i 1 (j : Fin n)
    refine ⟨x, x.property, fun j hj ↦ ?_⟩
    by_cases hji : j.castSucc < i.succ
    · simpa [φ] using congr_fun hx ⟨j, mem_filter.mpr ⟨hj, hji⟩⟩
    · rw [hlt x.property.2 hji, Finsupp.single_eq_of_ne]
      rintro rfl
      exact hji Fin.castSucc_lt_succ
  · rw [← sub_eq_zero]
    refine b.eq_zero_of_repr_flagPivots_eq_zero (W.sub_mem hx.1.1 hy.1.1) fun j hj ↦ ?_
    rw [map_sub, sub_apply, hx.2 j hj, hy.2 j hj, sub_self]

/-- The span of a family indexed by `S`, whose `s`-th member lies in `b.flag s.succ` and has the
coordinates of `b s` at the indices in `S`, has pivot set `S`. -/
theorem flagPivots_span_eq {S : Finset (Fin n)} {v : S → V}
    (hv : ∀ s : S, v s ∈ b.flag (s : Fin n).succ)
    (hv' : ∀ s : S, ∀ t ∈ S, b.repr (v s) t = Finsupp.single (s : Fin n) 1 t) :
    b.flagPivots (span K (Set.range v)) = S := by
  refine (eq_of_subset_of_card_le (fun s hs ↦ ?_) ?_).symm
  · refine mem_flagPivots.mpr ⟨v ⟨s, hs⟩, subset_span (Set.mem_range_self _), hv ⟨s, hs⟩, ?_⟩
    rw [hv' ⟨s, hs⟩ s hs, Finsupp.single_eq_same]
    exact one_ne_zero
  · rw [card_flagPivots, finrank_span_eq_card (b.linearIndependent_of_repr_eq_single
        (j := Subtype.val) fun s t ↦
          (hv' s t t.property).trans (Finsupp.single_apply_left Subtype.val_injective s t 1)),
      Fintype.card_coe]

variable (b W) in
/-- The reduced echelon basis of `W` adapted to the flag `b.flag`: for each index `i`, the unique
vector of `W ⊓ b.flag i.succ` whose coordinates at the pivots of `W` are those of `b i` (see
`Module.Basis.existsUnique_flagEchelon`). For a pivot `i` of `W` this is the row with pivot `i`;
at an index which is not a pivot it is `0` (`Module.Basis.flagEchelon_of_notMem`). -/
noncomputable def flagEchelon (i : Fin n) : V :=
  (existsUnique_flagEchelon b W i).exists.choose

variable (b W) in
@[simp]
theorem flagEchelon_mem (i : Fin n) : b.flagEchelon W i ∈ W :=
  (existsUnique_flagEchelon b W i).exists.choose_spec.1.1

variable (b W) in
@[simp]
theorem flagEchelon_mem_flag (i : Fin n) : b.flagEchelon W i ∈ b.flag i.succ :=
  (existsUnique_flagEchelon b W i).exists.choose_spec.1.2

@[simp]
theorem repr_flagEchelon (i : Fin n) {j : Fin n} (hj : j ∈ b.flagPivots W) :
    b.repr (b.flagEchelon W i) j = Finsupp.single i 1 j :=
  (existsUnique_flagEchelon b W i).exists.choose_spec.2 j hj

/-- A vector of `W` whose coordinates at the pivots of `W` are those of `b i` equals
`b.flagEchelon W i`, for any index `i`. -/
theorem eq_flagEchelon {i : Fin n} {x : V} (hx : x ∈ W)
    (h : ∀ j ∈ b.flagPivots W, b.repr x j = Finsupp.single i 1 j) : x = b.flagEchelon W i :=
  sub_eq_zero.mp <| b.eq_zero_of_repr_flagPivots_eq_zero (W.sub_mem hx (b.flagEchelon_mem W i))
    fun j hj ↦ by simp [h j hj, repr_flagEchelon i hj]

@[simp]
theorem flagEchelon_of_notMem {i : Fin n} (hi : i ∉ b.flagPivots W) : b.flagEchelon W i = 0 :=
  Eq.symm <| eq_flagEchelon (zero_mem W) fun _ hj ↦ by simp [hj.ne_of_notMem hi]

/-- The coordinate at a pivot `j` of a combination of the reduced echelon basis is the coefficient
of the basis vector of `j`. -/
theorem repr_sum_smul_flagEchelon (c : Fin n → K) {j : Fin n} (hj : j ∈ b.flagPivots W) :
    b.repr (∑ i ∈ b.flagPivots W, c i • b.flagEchelon W i) j = c j := by
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, repr_flagEchelon _ hj, smul_eq_mul]
  rw [sum_eq_single_of_mem j hj fun i _ hij ↦ by rw [Finsupp.single_eq_of_ne hij.symm, mul_zero],
    Finsupp.single_eq_same, mul_one]

/-- A vector of `W` is the combination of the reduced echelon basis whose coefficients are its
coordinates at the pivots. -/
theorem sum_repr_smul_flagEchelon {x : V} (hx : x ∈ W) :
    ∑ i ∈ b.flagPivots W, b.repr x i • b.flagEchelon W i = x :=
  sub_eq_zero.mp <| b.eq_zero_of_repr_flagPivots_eq_zero (W.sub_mem
    (W.sum_mem fun i _ ↦ W.smul_mem _ (b.flagEchelon_mem W i)) hx) fun j hj ↦ by
      rw [map_sub, sub_apply, repr_sum_smul_flagEchelon _ hj, sub_self]

/-- The equations of `W` given by its reduced echelon basis: a vector lies in `W` exactly when its
coordinates at the non-pivots are the combinations of its coordinates at the pivots given by the
entries of the reduced echelon basis. -/
theorem mem_iff_forall_repr_eq_sum_flagEchelon {x : V} :
    x ∈ W ↔ ∀ j ∉ b.flagPivots W,
      b.repr x j = ∑ i ∈ b.flagPivots W, b.repr x i * b.repr (b.flagEchelon W i) j := by
  have hrepr (j : Fin n) : b.repr (∑ i ∈ b.flagPivots W, b.repr x i • b.flagEchelon W i) j =
      ∑ i ∈ b.flagPivots W, b.repr x i * b.repr (b.flagEchelon W i) j := by
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
  refine ⟨fun hx j _ ↦ by rw [← hrepr, sum_repr_smul_flagEchelon hx], fun h ↦ ?_⟩
  have hx : ∑ i ∈ b.flagPivots W, b.repr x i • b.flagEchelon W i = x :=
    b.repr.injective <| Finsupp.ext fun j ↦ by
      by_cases hj : j ∈ b.flagPivots W
      · exact repr_sum_smul_flagEchelon _ hj
      · rw [hrepr, h j hj]
  exact hx ▸ W.sum_mem fun i _ ↦ W.smul_mem _ (b.flagEchelon_mem W i)

variable (b W) in
theorem linearIndependent_flagEchelon :
    LinearIndependent K fun i : b.flagPivots W ↦ b.flagEchelon W i :=
  b.linearIndependent_of_repr_eq_single (j := Subtype.val) fun s t ↦
    (repr_flagEchelon (b := b) (W := W) s t.property).trans
      (Finsupp.single_apply_left Subtype.val_injective s t 1)

variable (b W) in
/-- The reduced echelon basis vectors of `W` span `W`. -/
@[simp]
theorem span_flagEchelon : span K (Set.range fun i : b.flagPivots W ↦ b.flagEchelon W i) = W := by
  have := Module.Finite.of_basis b
  refine eq_of_le_of_finrank_eq
    (span_le.mpr (Set.range_subset_iff.mpr fun i ↦ b.flagEchelon_mem W i)) ?_
  rw [finrank_span_eq_card (b.linearIndependent_flagEchelon W), Fintype.card_coe,
    card_flagPivots]

end DivisionRing

/-! ### Schubert cells as affine spaces -/

section Semiring

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {n : ℕ}
  {b : Basis (Fin n) R M}

variable (b) in
/-- The row with pivot `s` of the reduced echelon matrix with pivot set `S` and free entries
`a`: its coordinates are `1` at `s`, `a (s, j)` at a free position `(s, j)`, and `0` elsewhere. -/
noncomputable def echelonRow (S : Finset (Fin n)) (a : S.echelonFreeEntries → R) (s : Fin n) :
    M :=
  b.equivFun.symm fun j ↦ if j = s then 1 else if h : (s, j) ∈ S.echelonFreeEntries then
    a ⟨(s, j), h⟩ else 0

theorem repr_echelonRow (S : Finset (Fin n)) (a : S.echelonFreeEntries → R) (s j : Fin n) :
    b.repr (b.echelonRow S a s) j = if j = s then 1 else if h : (s, j) ∈ S.echelonFreeEntries then
      a ⟨(s, j), h⟩ else 0 := by
  rw [echelonRow, ← equivFun_apply, LinearEquiv.apply_symm_apply]

@[simp]
theorem repr_echelonRow_of_mem {S : Finset (Fin n)} (a : S.echelonFreeEntries → R) (s : Fin n)
    {j : Fin n} (hj : j ∈ S) : b.repr (b.echelonRow S a s) j = Finsupp.single s 1 j := by
  rw [repr_echelonRow, Finsupp.single_apply]
  by_cases hjs : j = s
  · simp [hjs]
  · rw [ite_eq_right hjs, dite_eq_right fun h ↦ (mem_echelonFreeEntries.mp h).2.2 hj,
      ite_eq_right hjs]

theorem echelonRow_mem_flag (S : Finset (Fin n)) (a : S.echelonFreeEntries → R) (s : Fin n) :
    b.echelonRow S a s ∈ b.flag s.succ := by
  rw [mem_flag_iff_repr_eq_zero]
  intro j hj
  have hsj : s < j := Fin.succ_le_castSucc_iff.mp hj
  rw [repr_echelonRow, ite_eq_right hsj.ne',
    dite_eq_right fun h ↦ (mem_echelonFreeEntries.mp h).2.1.not_gt hsj]

end Semiring

section DivisionRing

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] {n : ℕ}
  {b : Basis (Fin n) K V}

/-- The span of the rows of the reduced echelon matrix with pivot set `S` and free entries `a` has
pivot set `S`. -/
theorem flagPivots_span_echelonRow (S : Finset (Fin n)) (a : S.echelonFreeEntries → K) :
    b.flagPivots (span K (Set.range fun s : S ↦ b.echelonRow S a s)) = S :=
  flagPivots_span_eq (fun _ ↦ echelonRow_mem_flag _ _ _) fun s _ ht ↦ repr_echelonRow_of_mem a s ht

variable (b) in
/-- The Schubert cell of the flag `b.flag` with pivot set `S`, that is the set of subspaces `W`
with `b.flagPivots W = S`, is in bijection with the affine space `K ^ S.echelonFreeEntries`: a
subspace corresponds to the free entries of its reduced echelon basis. -/
noncomputable def flagCellEquiv (S : Finset (Fin n)) :
    {W : Submodule K V // b.flagPivots W = S} ≃ (S.echelonFreeEntries → K) where
  toFun W x := b.repr (b.flagEchelon W x.val.1) x.val.2
  invFun a := ⟨span K (Set.range fun s : S ↦ b.echelonRow S a s), flagPivots_span_echelonRow S a⟩
  left_inv := by
    rintro ⟨W, rfl⟩
    refine Subtype.ext ((congrArg (span K) (congrArg Set.range (funext fun s ↦ ?_))).trans
      (b.span_flagEchelon W))
    -- The row built from the free entries of the echelon basis vector is that vector.
    refine b.repr.injective (Finsupp.ext fun j ↦ ?_)
    by_cases hj : j ∈ b.flagPivots W
    · rw [repr_echelonRow_of_mem _ _ hj, repr_flagEchelon _ hj]
    rw [repr_echelonRow, ite_eq_right (fun h : j = s ↦ hj (h ▸ s.property))]
    split_ifs with h
    · rfl
    · have hsj : (s : Fin n) < j := lt_of_not_ge fun hjs ↦ h (mem_echelonFreeEntries.mpr
        ⟨s.property, lt_of_le_of_ne hjs fun h' : j = s ↦ hj (h' ▸ s.property), hj⟩)
      exact ((b.mem_flag_iff_repr_eq_zero.mp (b.flagEchelon_mem_flag W s)) j
        (Fin.succ_le_castSucc_iff.mpr hsj)).symm
  right_inv a := by
    funext ⟨⟨s, j⟩, hx⟩
    have hs : s ∈ S := (mem_echelonFreeEntries.mp hx).1
    have hS := flagPivots_span_echelonRow (b := b) S a
    have h := eq_flagEchelon (W := span K (Set.range fun s : S ↦ b.echelonRow S a s))
      (subset_span ⟨⟨s, hs⟩, rfl⟩) fun t ht ↦ repr_echelonRow_of_mem a s (by rwa [hS] at ht)
    dsimp only
    rw [← h, repr_echelonRow, ite_eq_right (mem_echelonFreeEntries.mp hx).2.1.ne,
      dite_eq_left hx]

@[simp]
theorem flagCellEquiv_apply (S : Finset (Fin n)) (W : {W : Submodule K V // b.flagPivots W = S})
    (x : S.echelonFreeEntries) : b.flagCellEquiv S W x = b.repr (b.flagEchelon W x.val.1) x.val.2 :=
  (rfl)

@[simp]
theorem coe_flagCellEquiv_symm_apply (S : Finset (Fin n)) (a : S.echelonFreeEntries → K) :
    ((b.flagCellEquiv S).symm a : Submodule K V) =
      span K (Set.range fun s : S ↦ b.echelonRow S a s) :=
  (rfl)

/-- A sum over the `r`-dimensional subspaces of a function of their pivot sets is the sum over the
`r`-element sets `S` of indices, each weighted by the number of points of the Schubert cell of `S`,
which is an affine space of dimension `#S.echelonFreeEntries`. -/
theorem sum_flagPivots_eq_sum_powersetCard {A : Type*} [Semiring A] {r : ℕ}
    [Fintype {W : Submodule K V // finrank K W = r}] (f : Finset (Fin n) → A) :
    ∑ W : {W : Submodule K V // finrank K W = r}, f (b.flagPivots W) =
      ∑ S ∈ powersetCard r univ, (Nat.card K : A) ^ #S.echelonFreeEntries * f S := by
  classical
  have hmaps (W : {W : Submodule K V // finrank K W = r}) :
      b.flagPivots W ∈ powersetCard r univ :=
    mem_powersetCard_univ.mpr (by rw [card_flagPivots, W.property])
  rw [← sum_fiberwise_of_maps_to fun W _ ↦ hmaps W]
  refine sum_congr rfl fun S hS ↦ ?_
  rw [sum_congr rfl fun W hW ↦ congrArg f (mem_filter.mp hW).2, sum_const, nsmul_eq_mul]
  congr 1
  -- The fibre over `S` is the whole Schubert cell of `S`.
  let e : {W : {W : Submodule K V // finrank K W = r} // b.flagPivots W = S} ≃
      {W : Submodule K V // b.flagPivots W = S} :=
    Equiv.subtypeSubtypeEquivSubtype (p := fun W : Submodule K V ↦ finrank K W = r)
      (q := fun W ↦ b.flagPivots W = S) fun {W} hW ↦ by
        rw [← b.card_flagPivots W, hW, mem_powersetCard_univ.mp hS]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (e.trans
    (b.flagCellEquiv S)), Nat.card_fun, Nat.card_eq_fintype_card (α := S.echelonFreeEntries),
    Fintype.card_coe, Nat.cast_pow]

end DivisionRing

end Module.Basis
