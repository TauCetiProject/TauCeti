/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.LinearAlgebra.AffineSpace.Combination

/-!
# The smallest face of full index of a lattice simplex

Let `s` be an affinely independent finite set of points of a lattice `L : Submodule ℤ E`. The
lattice points of the affine span of `s` modulo the edge lattice of `s` are the box points of `s`.
The box support of `s` is the set of the vertices at which some box point has a barycentric
coordinate that is not an integer.

The box support is the smallest face of `s` with the same index as `s`: a face `t ⊆ s` has the
index of `s` exactly when it contains the box support. If the index of `s` is a prime number, every
nontrivial box point generates the group of box points, so none of its barycentric coordinates at
the vertices of the box support is an integer. Such a box point is called non-degenerate. Dilating
and subdividing a triangulation around non-degenerate box points lowers the index of its simplices.

## Main definitions

* `Submodule.boxSupport L s`: the points of `s` at which some lattice point of the affine span of
  `s` has a barycentric coordinate that is not an integer.

## Main statements

* `Submodule.latticeIndex_eq_iff_boxSupport_subset`: a face `t` of a lattice simplex `s` of finite
  index has the same index as `s` exactly when `L.boxSupport s ⊆ t`.
* `Submodule.boxSupport_mono`: the box support of a subset of `s` is contained in that of `s`.
* `Submodule.boxSupport_eq_of_latticeIndex_eq`: a face of the same index has the same box support.
* `Submodule.boxSupport_boxSupport`: the box support is its own box support.
* `Submodule.boxSupport_eq_boxSupport_of_latticeIndex_le`: two faces of a lattice simplex whose
  indices are at least that of the simplex have the same box support.
* `Submodule.boxSupport_eq_empty_iff`: the box support is empty exactly when the index is `1`.
* `Submodule.ne_intCast_of_mem_boxSupport_of_prime`: if the index is prime, a box point with one
  coordinate that is not an integer has no integer coordinate on the box support.
* `Submodule.exists_forall_ne_intCast_boxSupport_of_prime`: if the index is prime, the box support
  has a non-degenerate box point.
* `Submodule.exists_forall_mem_Ioo_sum_eq_natCast`: reducing the weights of a non-degenerate box
  point modulo `1` gives a point of `L`, in general a different one, with weights strictly between
  `0` and `1` whose sum is a natural number.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.3 and
  Lemma 4.21.
-/

public noncomputable section

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E) (s : Finset E)

open Classical in
/-- The box support of a finite set `s`: the points `v` of `s` such that some point
`∑ x ∈ s, a x • x` of `L` with `∑ x ∈ s, a x = 1` has a weight `a v` that is not an integer. -/
def boxSupport : Finset E :=
  s.filter fun v ↦ ∃ a : E → ℝ, ∑ x ∈ s, a x = 1 ∧ ∑ x ∈ s, a x • x ∈ L ∧ ∀ n : ℤ, a v ≠ n

variable {L s} {t : Finset E} {a : E → ℝ} {v : E} {m : ℤ}

/-- A point of `s` lies in the box support when some lattice point of the affine span of `s` has a
barycentric coordinate at it that is not an integer. -/
theorem mem_boxSupport :
    v ∈ L.boxSupport s ↔ v ∈ s ∧
      ∃ a : E → ℝ, ∑ x ∈ s, a x = 1 ∧ ∑ x ∈ s, a x • x ∈ L ∧ ∀ n : ℤ, a v ≠ n := by
  simp [boxSupport]

variable (L s) in
/-- The box support of `s` is a subset of `s`. -/
theorem boxSupport_subset : L.boxSupport s ⊆ s := fun _ hv ↦ (mem_boxSupport.1 hv).1

variable (L) in
/-- The box support is monotone: a barycentric coordinate on `t ⊆ s` is one on `s`. -/
theorem boxSupport_mono (hts : t ⊆ s) : L.boxSupport t ⊆ L.boxSupport s := by
  classical
  intro v hv
  obtain ⟨hvt, a, ha, haL, hav⟩ := mem_boxSupport.1 hv
  refine mem_boxSupport.2 ⟨hts hvt, fun x ↦ if x ∈ t then a x else 0, ?_, ?_, by simpa [hvt]⟩
  · simpa [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts] using ha
  · simpa [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hts] using haL

/-- If a combination of the points of `s` with weights of integer sum lies in `L` and its weight at
`v ∈ s` is not an integer, then `v` lies in the box support of `s`. -/
theorem mem_boxSupport_of_sum_eq_intCast (hs : (s : Set E) ⊆ L) (hv : v ∈ s)
    (hsum : ∑ x ∈ s, a x = m) (hL : ∑ x ∈ s, a x • x ∈ L) (hav : ∀ n : ℤ, a v ≠ n) :
    v ∈ L.boxSupport s := by
  obtain ⟨b, hb, hbL, hba⟩ := exists_sum_eq_intCast hs ⟨v, hv⟩ hsum hL 1
  obtain ⟨k, hk⟩ := hba v
  refine mem_boxSupport.2 ⟨hv, b, by simpa using hb, hbL, fun n h ↦ hav (n - k) ?_⟩
  push_cast
  linarith

/-- Let `b` and `c` be weights of sum `0` on the points of a lattice simplex `s`. If the
combinations with weights `b` and `c` differ by a vector of the edge lattice of `s`, then `b` and
`c` differ by integers. -/
private theorem exists_eq_add_intCast (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) {b c : E → ℝ} (hb : ∑ x ∈ s, b x = 0)
    (hc : ∑ x ∈ s, c x = 0) {e : E} (he : e ∈ L.edgeLattice s)
    (h : e + ∑ x ∈ s, c x • x = ∑ x ∈ s, b x • x) (hv : v ∈ s) : ∃ n : ℤ, b v = c v + n := by
  have hw : ∑ x ∈ s, (b x - c x) = 0 := by rw [Finset.sum_sub_distrib, hb, hc, sub_zero]
  have hwe : ∑ x ∈ s, (b x - c x) • x = e := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← h, add_sub_cancel_right]
  obtain ⟨n, hn⟩ := (L.sum_smul_mem_edgeLattice_iff s hs hind hw).1 (hwe ▸ he) v hv
  exact ⟨n, by linarith⟩

/-- A face `t` of a lattice simplex `s` contains the box support of `s` exactly when the edge
lattice of `s` and the direction lattice of `t` generate the direction lattice of `s`. -/
theorem boxSupport_subset_iff_directionLattice_le (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hts : t ⊆ s) :
    L.boxSupport s ⊆ t ↔ L.directionLattice s ≤ L.edgeLattice s ⊔ L.directionLattice t := by
  classical
  constructor
  · intro h z hz
    obtain ⟨hzL, hzV⟩ := (L.mem_directionLattice s).1 hz
    obtain ⟨a, ha, rfl⟩ := TauCeti.mem_vectorSpan_finset_iff.1 hzV
    have hint : ∀ x ∈ s, x ∉ t → ∃ n : ℤ, a x = n := fun x hx hxt ↦ by
      by_contra! hne
      exact hxt (h (mem_boxSupport_of_sum_eq_intCast (m := 0) hs hx (by simpa using ha) hzL hne))
    obtain rfl | ⟨p, hp⟩ := t.eq_empty_or_nonempty
    · exact AddSubgroup.mem_sup_left ((L.sum_smul_mem_edgeLattice_iff s hs hind ha).2
        fun x hx ↦ hint x hx (Finset.notMem_empty x))
    -- The part of the combination off `t`, taken relative to `p ∈ t`, lies in the edge lattice.
    have hsplit : ∑ x ∈ s, a x • x = ∑ x ∈ s \ t, a x • (x - p) + ∑ x ∈ t, a x • (x - p) := by
      rw [Finset.sum_sdiff hts]
      simp [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ha]
    have hedge : ∑ x ∈ s \ t, a x • (x - p) ∈ L.edgeLattice s := by
      refine sum_mem fun x hx ↦ ?_
      obtain ⟨hxs, hxt⟩ := Finset.mem_sdiff.1 hx
      obtain ⟨n, hn⟩ := hint x hxs hxt
      rw [hn, Int.cast_smul_eq_zsmul]
      exact zsmul_mem (L.sub_mem_edgeLattice s hxs (hts hp) (L.sub_mem (hs hxs) (hs (hts hp)))) n
    rw [hsplit] at hzL ⊢
    refine AddSubgroup.add_mem_sup hedge ((L.mem_directionLattice t).2 ⟨?_, ?_⟩)
    · exact (L.add_mem_iff_right
        ((L.mem_directionLattice s).1 (L.edgeLattice_le_directionLattice s hedge)).1).1 hzL
    · exact sum_mem fun x hx ↦ smul_mem _ _ (vsub_mem_vectorSpan ℝ hx hp)
  · intro h v hv
    obtain ⟨hvs, a, ha, haL, hav⟩ := mem_boxSupport.1 hv
    by_contra hvt
    obtain ⟨b, hb, hbL, hba⟩ :=
      exists_sum_eq_intCast (m := 1) hs ⟨v, hvs⟩ (by simpa using ha) haL 0
    rw [Int.cast_zero] at hb
    obtain ⟨e, he, d, hd, hed⟩ := AddSubgroup.mem_sup.1 <| h <| (L.mem_directionLattice s).2
      ⟨hbL, TauCeti.mem_vectorSpan_finset_iff.2 ⟨b, hb, rfl⟩⟩
    -- The vector `d` has weights supported on `t`, so `b v` is an integer.
    obtain ⟨c, hc, rfl⟩ := TauCeti.mem_vectorSpan_finset_iff.1 ((L.mem_directionLattice t).1 hd).2
    obtain ⟨n, hn⟩ := exists_eq_add_intCast (c := fun x ↦ if x ∈ t then c x else 0) hs hind hb
      (by simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hts, hc]) he
      (by simpa [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hts] using hed) hvs
    obtain ⟨k, hk⟩ := hba v
    refine hav (n - k) ?_
    simp only [hvt, ite_false] at hn
    push_cast
    linarith

/-- **The smallest face of full index.** Let `s` be a lattice simplex of finite index. A face `t`
of `s` has the same index as `s` exactly when it contains the box support of `s`. -/
theorem latticeIndex_eq_iff_boxSupport_subset (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (h0 : L.latticeIndex s ≠ 0) (hts : t ⊆ s) :
    L.latticeIndex t = L.latticeIndex s ↔ L.boxSupport s ⊆ t := by
  have hle := sup_le (L.edgeLattice_le_directionLattice s) (L.directionLattice_mono s hts)
  have ht : L.latticeIndex t =
      (L.edgeLattice s).relIndex (L.edgeLattice s ⊔ L.directionLattice t) := by
    rw [latticeIndex_def, ← L.edgeLattice_inf_directionLattice_of_subset s hs hind hts,
      AddSubgroup.inf_relIndex_right, AddSubgroup.relIndex_sup_left]
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ le_sup_left hle
  rw [← ht, ← latticeIndex_def] at hmul
  rw [boxSupport_subset_iff_directionLattice_le hs hind hts, ← AddSubgroup.relIndex_eq_one]
  constructor
  · intro h
    rw [h] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) (hmul.trans (mul_one _).symm)
  · intro h
    rwa [h, mul_one] at hmul

/-- The box support of a lattice simplex `s` of finite index has the same index as `s`. -/
theorem latticeIndex_boxSupport (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (h0 : L.latticeIndex s ≠ 0) :
    L.latticeIndex (L.boxSupport s) = L.latticeIndex s :=
  (latticeIndex_eq_iff_boxSupport_subset hs hind h0 (L.boxSupport_subset s)).2 subset_rfl

/-- A face of a lattice simplex `s` of finite index with the same index as `s` has the same box
support as `s`. -/
theorem boxSupport_eq_of_latticeIndex_eq (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (h0 : L.latticeIndex s ≠ 0) (hts : t ⊆ s)
    (h : L.latticeIndex t = L.latticeIndex s) : L.boxSupport t = L.boxSupport s := by
  have ht := (Finset.coe_subset.2 hts).trans hs
  have htind := hind.mono (Finset.coe_subset.2 hts)
  refine (L.boxSupport_mono hts).antisymm ?_
  rw [← latticeIndex_eq_iff_boxSupport_subset hs hind h0 ((L.boxSupport_subset t).trans hts),
    latticeIndex_boxSupport ht htind (h ▸ h0), h]

/-- The box support of a lattice simplex of finite index is its own box support. -/
theorem boxSupport_boxSupport (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (h0 : L.latticeIndex s ≠ 0) :
    L.boxSupport (L.boxSupport s) = L.boxSupport s :=
  boxSupport_eq_of_latticeIndex_eq hs hind h0 (L.boxSupport_subset s)
    (latticeIndex_boxSupport hs hind h0)

/-- Two faces of a lattice simplex `u` of finite index whose indices are at least the index of `u`
have the same box support. -/
theorem boxSupport_eq_boxSupport_of_latticeIndex_le {u : Finset E} (hu : (u : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : u → E)) (h0 : L.latticeIndex u ≠ 0) (hsu : s ⊆ u)
    (htu : t ⊆ u) (hs : L.latticeIndex u ≤ L.latticeIndex s)
    (ht : L.latticeIndex u ≤ L.latticeIndex t) : L.boxSupport s = L.boxSupport t :=
  (boxSupport_eq_of_latticeIndex_eq hu hind h0 hsu
    (L.latticeIndex_eq_of_subset_of_le u hu hind h0 hsu hs)).trans
    (boxSupport_eq_of_latticeIndex_eq hu hind h0 htu
      (L.latticeIndex_eq_of_subset_of_le u hu hind h0 htu ht)).symm

/-- The box support of a lattice simplex is empty exactly when its index is `1`. -/
theorem boxSupport_eq_empty_iff (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) : L.boxSupport s = ∅ ↔ L.latticeIndex s = 1 := by
  rw [← Finset.subset_empty,
    boxSupport_subset_iff_directionLattice_le hs hind (Finset.empty_subset s),
    L.directionLattice_eq_bot_of_subsingleton ∅ (by simp), sup_bot_eq, latticeIndex_eq_one_iff]

/-- Let `s` be a lattice simplex of prime index. If a combination of its points with weights of
integer sum lies in `L` and has a weight that is not an integer, then none of its weights on the box
support of `s` is an integer. -/
theorem ne_intCast_of_mem_boxSupport_of_prime (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hp : (L.latticeIndex s).Prime)
    (hsum : ∑ x ∈ s, a x = m) (hL : ∑ x ∈ s, a x • x ∈ L) {u : E} (hu : u ∈ s)
    (hau : ∀ n : ℤ, a u ≠ n) (hv : v ∈ L.boxSupport s) (n : ℤ) : a v ≠ n := by
  intro hvn
  have hvs := L.boxSupport_subset s hv
  obtain ⟨b, hb, hbL, hba⟩ := exists_sum_eq_intCast hs ⟨v, hvs⟩ hsum hL 0
  obtain ⟨-, c, hc, hcL, hcv⟩ := mem_boxSupport.1 hv
  obtain ⟨d, hd, hdL, hdc⟩ := exists_sum_eq_intCast (m := 1) hs ⟨v, hvs⟩ (by simpa using hc) hcL 0
  rw [Int.cast_zero] at hb hd
  have hmem {w : E → ℝ} (hw : ∑ x ∈ s, w x = 0) (hwL : ∑ x ∈ s, w x • x ∈ L) :
      ∑ x ∈ s, w x • x ∈ L.directionLattice s :=
    (L.mem_directionLattice s).2 ⟨hwL, TauCeti.mem_vectorSpan_finset_iff.2 ⟨w, hw, rfl⟩⟩
  -- The vector with weights `b` is not in the edge lattice, so it generates the direction lattice
  -- modulo the edge lattice, which has prime index.
  have hbE : ∑ x ∈ s, b x • x ∉ L.edgeLattice s := fun h ↦ by
    obtain ⟨j, hj⟩ := (L.sum_smul_mem_edgeLattice_iff s hs hind hb).1 h u hu
    obtain ⟨k, hk⟩ := hba u
    exact hau (j - k) (by push_cast; linarith)
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := AddSubgroup.exists_sub_zsmul_mem_of_relIndex_eq (L.latticeIndex_def s).symm
    (hmem hb hbL) hbE (hmem hd hdL)
  -- So the weight `d v` is an integer multiple of `b v` plus an integer, hence an integer.
  obtain ⟨i, hi⟩ := exists_eq_add_intCast (c := fun x ↦ j * b x) hs hind hd
    (by rw [← Finset.mul_sum, hb, mul_zero]) hj
    (by simp [mul_smul, ← Finset.smul_sum, Int.cast_smul_eq_zsmul]) hvs
  obtain ⟨k, hk⟩ := hba v
  obtain ⟨l, hl⟩ := hdc v
  refine hcv (j * (n + k) + i - l) ?_
  rw [hk, hvn] at hi
  push_cast
  linarith

/-- The box support of a lattice simplex of prime index has a non-degenerate box point: a point of
`L` in its affine span with no integer barycentric coordinate. -/
theorem exists_forall_ne_intCast_boxSupport_of_prime (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hp : (L.latticeIndex s).Prime) :
    ∃ a : E → ℝ, ∑ x ∈ L.boxSupport s, a x = 1 ∧ ∑ x ∈ L.boxSupport s, a x • x ∈ L ∧
      ∀ v ∈ L.boxSupport s, ∀ n : ℤ, a v ≠ n := by
  have hts := L.boxSupport_subset s
  have ht := (Finset.coe_subset.2 hts).trans hs
  have htind := hind.mono (Finset.coe_subset.2 hts)
  have hidx := latticeIndex_boxSupport hs hind hp.ne_zero
  have hsupp := boxSupport_boxSupport hs hind hp.ne_zero
  obtain ⟨u, hu⟩ : (L.boxSupport s).Nonempty := Finset.ne_empty_iff_nonempty.1 fun h ↦
    hp.ne_one ((boxSupport_eq_empty_iff hs hind).1 h)
  obtain ⟨-, a, ha, haL, hau⟩ := mem_boxSupport.1 (hsupp.ge hu)
  exact ⟨a, ha, haL, fun v hv ↦ ne_intCast_of_mem_boxSupport_of_prime (m := 1) ht htind
    (hidx ▸ hp) (by simpa using ha) haL hu hau (hsupp.ge hv)⟩

/-- **Reduced weights of a box point.** If a combination of points of `L` with weights of integer
sum lies in `L` and none of its weights is an integer, replacing the weights by their fractional
parts gives a point of `L` with weights strictly between `0` and `1` whose sum is a natural number.
The new weights differ from the old ones by integers. -/
theorem exists_forall_mem_Ioo_sum_eq_natCast (hs : (s : Set E) ⊆ L) (hsum : ∑ x ∈ s, a x = m)
    (hL : ∑ x ∈ s, a x • x ∈ L) (ha : ∀ v ∈ s, ∀ n : ℤ, a v ≠ n) :
    ∃ b : E → ℝ, (∀ v ∈ s, b v ∈ Set.Ioo 0 1) ∧ (∀ v ∉ s, b v = 0) ∧
      (∃ h : ℕ, ∑ x ∈ s, b x = h) ∧ ∑ x ∈ s, b x • x ∈ L ∧ ∀ v ∈ s, ∃ k : ℤ, b v = a v + k := by
  classical
  have hb {v : E} (hv : v ∈ s) : (if v ∈ s then Int.fract (a v) else 0) = a v - ⌊a v⌋ := by
    simp [hv]
  refine ⟨fun v ↦ if v ∈ s then Int.fract (a v) else 0, fun v hv ↦ ?_, fun v hv ↦ by simp [hv],
    ?_, ?_, fun v hv ↦ ⟨-⌊a v⌋, by simp [hb hv, sub_eq_add_neg]⟩⟩
  · have h0 : Int.fract (a v) ≠ 0 := fun h ↦ ha v hv ⌊a v⌋ (by linarith [Int.self_sub_floor (a v)])
    simpa [hv] using ⟨(Int.fract_nonneg _).lt_of_ne' h0, Int.fract_lt_one _⟩
  · have hnonneg : 0 ≤ m - ∑ x ∈ s, ⌊a x⌋ := by
      have : (0 : ℝ) ≤ ∑ x ∈ s, (a x - ⌊a x⌋) := Finset.sum_nonneg fun x _ ↦ Int.fract_nonneg (a x)
      rw [Finset.sum_sub_distrib, hsum] at this
      exact_mod_cast this
    obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le hnonneg
    refine ⟨h, ?_⟩
    rw [Finset.sum_congr rfl fun x hx ↦ hb hx, Finset.sum_sub_distrib, hsum]
    exact_mod_cast hh
  · have hsmul : ∑ x ∈ s, (if x ∈ s then Int.fract (a x) else 0) • x =
        ∑ x ∈ s, a x • x - ∑ x ∈ s, ⌊a x⌋ • x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hb hx, sub_smul, Int.cast_smul_eq_zsmul]
    rw [hsmul]
    exact L.sub_mem hL (sum_mem fun x hx ↦ L.smul_mem _ (hs hx))

end Submodule
