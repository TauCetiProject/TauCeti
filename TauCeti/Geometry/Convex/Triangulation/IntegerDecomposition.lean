/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Combination
import TauCeti.LinearAlgebra.Basis.IntSpan

/-!
# Unimodular triangulations, box points, and the integer decomposition property

Let `L : Submodule ℤ E` be a lattice (or any `ℤ`-submodule) in a real vector space `E`. A finite
set `s` of points of `E` has index `1` (`L.latticeIndex s = 1`) exactly when its edge lattice
equals its direction lattice. For an affinely independent set `s` of lattice points, this holds
precisely when every lattice point in the affine span of `s` has integer barycentric coordinates
with respect to `s`, and more generally when any lattice point with barycentric coordinates summing
to an integer `m` has all coordinates integral.

A *non-degenerate box point* of a finite set `F` (`Submodule.IsNondegenerateBoxPoint L F x`) is a
point of `L` in the affine span of `F` all of whose barycentric coordinates on `F` are
non-integers. Such a point forces `2 ≤ F.card`, and an affinely independent set `s` of lattice
points fails to have index `1` if and only if some subset `F ⊆ s` admits a non-degenerate box
point.

A geometric simplicial complex `K` in `E` is *unimodular* with respect to `L`
(`Submodule.IsUnimodular L K`) when every face of `K` has index `1`. For a unimodular lattice
simplex `s`, every lattice point of `k • convexHull ℝ s` is a sum of `k` vertices of `s`, and in
particular `s` is empty (`convexHull ℝ s ∩ L = s`). Consequently, every unimodular lattice
triangulation `K` of a set `P` is full (`K.vertices = P ∩ L`) and satisfies the *integer
decomposition property*: for every `k : ℕ`, every lattice point of `k • P` is a sum of `k` lattice
points of `P` (in fact, of `k` vertices of `K`).

## Main definitions

* `Submodule.IsUnimodular L K`: every face of the simplicial complex `K` has lattice index `1`.
* `Submodule.IsNondegenerateBoxPoint L F x`: `x ∈ L` lies in the affine span of `F` with all
  barycentric coordinates on `F` non-integral.

## Main statements

* `Submodule.latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice`: index `1` is equivalent to
  equality of the edge and direction lattices.
* `Submodule.exists_int_eq_of_latticeIndex_eq_one`: on an affinely independent set of lattice
  points of index `1`, any lattice point with weights summing to an integer has integer weights.
* `Submodule.latticeIndex_eq_one_iff_forall_exists_int`: characterization of unimodular lattice
  simplices by integrality of barycentric coordinates.
* `Submodule.latticeIndex_ne_one_iff_exists_isNondegenerateBoxPoint`: a lattice simplex fails to
  be unimodular if and only if some face admits a non-degenerate box point.
* `Submodule.exists_sum_eq_of_latticeIndex_eq_one`: integer decomposition for a unimodular lattice
  simplex.
* `Submodule.convexHull_inter_eq_of_latticeIndex_eq_one`: every unimodular lattice simplex is
  empty.
* `Submodule.isUnimodular_iff_forall_not_isNondegenerateBoxPoint`: a lattice complex is unimodular
  if and only if no face has a non-degenerate box point.
* `Submodule.IsUnimodular.vertices_eq_space_inter`: every unimodular lattice complex is full.
* `Submodule.IsUnimodular.exists_sum_eq_vertices`: integer decomposition into vertices for any
  unimodular simplicial complex with vertices in `L` (without assuming finiteness of faces).
* `Submodule.exists_sum_eq_of_isUnimodular`: if `P` has a unimodular lattice triangulation, then
  for every `k : ℕ`, every lattice point of `k • P` is a sum of `k` lattice points of `P`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3,
  Section 1.2.2 and Section 4.3.
-/

public section

open Geometry
open scoped Pointwise

namespace Submodule

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (L : Submodule ℤ E)

/-! ### Unimodular simplices and barycentric integrality -/

/-- A finite set has lattice index `1` exactly when its edge lattice equals its direction
lattice. -/
theorem latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice {s : Finset E} :
    L.latticeIndex s = 1 ↔ L.edgeLattice s = L.directionLattice s := by
  rw [latticeIndex_def, AddSubgroup.relIndex_eq_one]
  exact ⟨fun h ↦ le_antisymm (L.edgeLattice_le_directionLattice s) h, fun h ↦ h.ge⟩

/-- On an affinely independent set `s` of lattice points with `L.latticeIndex s = 1`, any linear
combination `∑ v ∈ s, μ v • v ∈ L` whose weights sum to an integer `m` has all weights integral. -/
theorem exists_int_eq_of_latticeIndex_eq_one {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hidx : L.latticeIndex s = 1)
    {m : ℤ} {μ : E → ℝ} (hsum : ∑ v ∈ s, μ v = m) (hmem : ∑ v ∈ s, μ v • v ∈ L) :
    ∀ v ∈ s, ∃ n : ℤ, μ v = n := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · intro v hv
    exact (Finset.notMem_empty v hv).elim
  have hdiffL : (∑ v ∈ s, μ v • v) - m • v₀ ∈ L :=
    L.sub_mem hmem (L.smul_mem m (hs hv₀))
  have hdiffV : (∑ v ∈ s, μ v • v) - m • v₀ ∈ vectorSpan ℝ (s : Set E) := by
    refine TauCeti.mem_vectorSpan_finset_iff.2 ⟨fun v ↦ μ v - if v = v₀ then (m : ℝ) else 0, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib, hv₀, hsum]
    · simp [sub_smul, Finset.sum_sub_distrib, ite_smul, hv₀, Int.cast_smul_eq_zsmul]
  have hdiffE : (∑ v ∈ s, μ v • v) - m • v₀ ∈ L.edgeLattice s :=
    (L.latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice.1 hidx).ge
      ((L.mem_directionLattice s).2 ⟨hdiffL, hdiffV⟩)
  rw [L.edgeLattice_eq_vectorSpan_int s hs, Submodule.mem_toAddSubgroup,
    TauCeti.mem_vectorSpan_finset_iff] at hdiffE
  obtain ⟨n, hnsum, hneq⟩ := hdiffE
  let n' : E → ℤ := fun v ↦ n v + if v = v₀ then m else 0
  have heq : ∀ v ∈ s, μ v = (n' v : ℝ) := by
    refine hind.eq_of_sum_eq_sum_subtype ?_ ?_
    · simp [n', Finset.sum_add_distrib, hv₀, hsum, ← Int.cast_sum, hnsum]
    · simp only [n', Int.cast_add, add_smul, Finset.sum_add_distrib, apply_ite Int.cast,
        Int.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq', hv₀, ↓reduceIte,
        Int.cast_smul_eq_zsmul]
      rw [hneq, sub_add_cancel]
  exact fun v hv ↦ ⟨n' v, heq v hv⟩

/-- An affinely independent set `s` of lattice points has index `1` if and only if every lattice
point in its affine span has integer barycentric coordinates on `s`. -/
theorem latticeIndex_eq_one_iff_forall_exists_int {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) :
    L.latticeIndex s = 1 ↔
      ∀ μ : E → ℝ, ∑ v ∈ s, μ v = 1 → ∑ v ∈ s, μ v • v ∈ L → ∀ v ∈ s, ∃ n : ℤ, μ v = n := by
  classical
  refine ⟨fun hidx μ hsum hmem ↦
    L.exists_int_eq_of_latticeIndex_eq_one hs hind hidx (m := 1) (by simpa using hsum) hmem,
    fun h ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact L.latticeIndex_empty
  rw [L.latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice]
  refine le_antisymm (L.edgeLattice_le_directionLattice s) fun z hz ↦ ?_
  obtain ⟨hzL, hzV⟩ := (L.mem_directionLattice s).1 hz
  obtain ⟨a, hasum, haz⟩ := TauCeti.mem_vectorSpan_finset_iff.1 hzV
  let μ : E → ℝ := fun v ↦ a v + if v = v₀ then 1 else 0
  have hμsum : ∑ v ∈ s, μ v = 1 := by simp [μ, Finset.sum_add_distrib, hv₀, hasum]
  have hμmem : ∑ v ∈ s, μ v • v ∈ L := by
    have hval : ∑ v ∈ s, μ v • v = z + v₀ := by
      simp [μ, add_smul, Finset.sum_add_distrib, ite_smul, hv₀, haz]
    rw [hval]
    exact L.add_mem hzL (hs hv₀)
  have hint : ∀ v ∈ s, ∃ n : ℤ, a v = n := fun v hv ↦ by
    obtain ⟨n, hn⟩ := h μ hμsum hμmem v hv
    refine ⟨n - if v = v₀ then 1 else 0, ?_⟩
    by_cases hvv₀ : v = v₀ <;> simp only [μ, hvv₀, ↓reduceIte] at hn ⊢ <;> push_cast <;> linarith
  choose n hn using fun v : s ↦ hint v.val v.property
  let n' : E → ℤ := fun v ↦ if hv : v ∈ s then n ⟨v, hv⟩ else 0
  have hn' : ∀ v ∈ s, (n' v : ℝ) = a v := fun v hv ↦ by simp [n', hv, (hn ⟨v, hv⟩).symm]
  rw [L.edgeLattice_eq_vectorSpan_int s hs, Submodule.mem_toAddSubgroup,
    TauCeti.mem_vectorSpan_finset_iff]
  refine ⟨n', ?_, ?_⟩
  · exact_mod_cast (show ((∑ v ∈ s, n' v : ℤ) : ℝ) = (0 : ℤ) by
      rw [Int.cast_sum, Finset.sum_congr rfl hn', hasum, Int.cast_zero])
  · calc ∑ v ∈ s, n' v • v = ∑ v ∈ s, (n' v : ℝ) • v := by simp [Int.cast_smul_eq_zsmul]
      _ = ∑ v ∈ s, a v • v := Finset.sum_congr rfl fun v hv ↦ by rw [hn' v hv]
      _ = z := haz

/-! ### Non-degenerate box points -/

/-- A non-degenerate box point of a finite set `F` with respect to `L` is a point of `L` in the
affine span of `F` whose barycentric coordinates on `F` are all non-integers. -/
def IsNondegenerateBoxPoint (F : Finset E) (x : E) : Prop :=
  x ∈ L ∧ ∃ μ : E → ℝ, ∑ y ∈ F, μ y = 1 ∧ ∑ y ∈ F, μ y • y = x ∧
    ∀ y ∈ F, ∀ n : ℤ, μ y ≠ n

/-- A finite set with a non-degenerate box point is nonempty. -/
theorem IsNondegenerateBoxPoint.nonempty {L : Submodule ℤ E} {F : Finset E} {x : E}
    (h : L.IsNondegenerateBoxPoint F x) : F.Nonempty := by
  obtain ⟨-, μ, hsum, -, -⟩ := h
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp at hsum
  · exact hne

/-- A finite set with a non-degenerate box point has at least two elements. -/
theorem IsNondegenerateBoxPoint.two_le_card {L : Submodule ℤ E} {F : Finset E} {x : E}
    (h : L.IsNondegenerateBoxPoint F x) : 2 ≤ F.card := by
  obtain ⟨-, μ, hsum, -, hni⟩ := h
  by_contra hlt
  have hle : F.card ≤ 1 := by omega
  rcases Finset.card_le_one_iff_subset_singleton.1 hle with ⟨a, ha⟩
  rcases F.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · simp at hsum
  · have hEq : F = {a} := by
      refine Finset.Subset.antisymm ha ?_
      rw [Finset.singleton_subset_iff]
      rwa [← Finset.mem_singleton.1 (ha hb)]
    subst hEq
    simp only [Finset.sum_singleton] at hsum
    exact hni a (Finset.mem_singleton_self a) 1 (by simpa using hsum)

/-- An affinely independent set of lattice points admitting a non-degenerate box point cannot
have lattice index `1`. -/
theorem IsNondegenerateBoxPoint.latticeIndex_ne_one {L : Submodule ℤ E} {F : Finset E} {x : E}
    (h : L.IsNondegenerateBoxPoint F x) (hF : (F : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : F → E)) : L.latticeIndex F ≠ 1 := by
  intro hidx
  obtain ⟨v, hv⟩ := h.nonempty
  obtain ⟨hxL, μ, hsum, hcomb, hni⟩ := h
  have hmem : ∑ y ∈ F, μ y • y ∈ L := hcomb.symm ▸ hxL
  obtain ⟨n, hn⟩ := L.exists_int_eq_of_latticeIndex_eq_one hF hind hidx (m := 1)
    (by simpa using hsum) hmem v hv
  exact hni v hv n hn

/-- Extract a non-degenerate box point on the non-integer support of a barycentric representation
of a lattice point. -/
private theorem exists_isNondegenerateBoxPoint_of_exists_not_int {s : Finset E}
    (hs : (s : Set E) ⊆ L) {μ : E → ℝ} (hsum : ∑ v ∈ s, μ v = 1) (hmem : ∑ v ∈ s, μ v • v ∈ L)
    {v₁ : E} (hv₁ : v₁ ∈ s) (hni : ∀ n : ℤ, μ v₁ ≠ n) :
    ∃ F ⊆ s, ∃ x, L.IsNondegenerateBoxPoint F x := by
  classical
  let F : Finset E := s.filter fun v ↦ ∀ n : ℤ, μ v ≠ n
  have hFs : F ⊆ s := Finset.filter_subset _ s
  have hv₁F : v₁ ∈ F := Finset.mem_filter.2 ⟨hv₁, hni⟩
  have hint : ∀ v ∈ s \ F, ∃ n : ℤ, μ v = n := fun v hv ↦ by
    have hnot : ¬ ∀ n : ℤ, μ v ≠ n := fun h ↦
      (Finset.mem_sdiff.1 hv).right (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).left, h⟩)
    push Not at hnot
    exact hnot
  choose n hn using fun v : (s \ F : Finset E) ↦ hint v.val v.property
  let n' : E → ℤ := fun v ↦ if hv : v ∈ s \ F then n ⟨v, hv⟩ else 0
  have hn' : ∀ v ∈ s \ F, μ v = (n' v : ℝ) := fun v hv ↦ by
    simp only [n', dite_eq_left hv]
    exact hn ⟨v, hv⟩
  let h : ℤ := ∑ v ∈ s \ F, n' v
  let μ' : E → ℝ := fun v ↦ μ v + if v = v₁ then (h : ℝ) else 0
  let x' : E := (∑ v ∈ s, μ v • v) - (∑ v ∈ s \ F, n' v • v) + h • v₁
  have hsplit_sum : ∑ v ∈ s \ F, μ v + ∑ v ∈ F, μ v = 1 := (Finset.sum_sdiff hFs).trans hsum
  have hsplit_vec : ∑ v ∈ s \ F, μ v • v + ∑ v ∈ F, μ v • v = ∑ v ∈ s, μ v • v :=
    Finset.sum_sdiff hFs
  refine ⟨F, hFs, x', ?_, μ', ?_, ?_, ?_⟩
  · exact L.add_mem (L.sub_mem hmem (sum_mem fun v hv ↦
      L.smul_mem (n' v) (hs (Finset.mem_sdiff.1 hv).left))) (L.smul_mem h (hs (hFs hv₁F)))
  · have hh : ∑ v ∈ s \ F, μ v = (h : ℝ) := by rw [Finset.sum_congr rfl hn', ← Int.cast_sum]
    simp only [μ', Finset.sum_add_distrib, Finset.sum_ite_eq', hv₁F, ↓reduceIte, ← hh]
    rw [add_comm, hsplit_sum]
  · have hvec : ∑ v ∈ s \ F, μ v • v = ∑ v ∈ s \ F, n' v • v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hn' v hv, Int.cast_smul_eq_zsmul]
    simp only [μ', add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      hv₁F, ↓reduceIte, Int.cast_smul_eq_zsmul]
    dsimp only [x']
    rw [← hvec, ← hsplit_vec, add_sub_cancel_left]
  · intro v hv m hm
    by_cases hvv₁ : v = v₁
    · subst hvv₁
      exact (Finset.mem_filter.1 hv).right (m - h) (by
        simp only [μ', ↓reduceIte] at hm; push_cast; linarith)
    · exact (Finset.mem_filter.1 hv).right m (by simpa [μ', hvv₁] using hm)

/-- An affinely independent set `s` of lattice points has index different from `1` if and only if
some subset `F ⊆ s` admits a non-degenerate box point. -/
theorem latticeIndex_ne_one_iff_exists_isNondegenerateBoxPoint {s : Finset E}
    (hs : (s : Set E) ⊆ L) (hind : AffineIndependent ℝ ((↑) : s → E)) :
    L.latticeIndex s ≠ 1 ↔ ∃ F ⊆ s, ∃ x, L.IsNondegenerateBoxPoint F x := by
  constructor
  · intro hne
    rw [ne_eq, L.latticeIndex_eq_one_iff_forall_exists_int hs hind] at hne
    push Not at hne
    obtain ⟨μ, hsum, hmem, v₁, hv₁, hni⟩ := hne
    exact L.exists_isNondegenerateBoxPoint_of_exists_not_int hs hsum hmem hv₁ hni
  · rintro ⟨F, hFs, x, hbox⟩ hidx
    have hFsub : (F : Set E) ⊆ L := (Finset.coe_subset.2 hFs).trans hs
    have hFind : AffineIndependent ℝ ((↑) : F → E) :=
      hind.comp_embedding ⟨Set.inclusion (Finset.coe_subset.2 hFs), Set.inclusion_injective _⟩
    have hdvd : L.latticeIndex F ∣ L.latticeIndex s := L.latticeIndex_dvd_of_subset s hs hind hFs
    rw [hidx] at hdvd
    exact hbox.latticeIndex_ne_one hFsub hFind (Nat.dvd_one.1 hdvd)

/-! ### Integer decomposition for unimodular simplices -/

omit [Module ℝ E] in
/-- Turn a nonnegative integer multiplicity assignment on a finite set into an indexed family of
elements of that set with the same sum. -/
private theorem exists_fin_sum_eq_of_nat_sum_eq {s : Finset E} {c : E → ℕ} {k : ℕ} {x : E}
    (hcard : ∑ v ∈ s, c v = k) (hsum : ∑ v ∈ s, c v • v = x) :
    ∃ y : Fin k → E, (∀ i, y i ∈ s) ∧ ∑ i, y i = x := by
  classical
  let t : Finset (Σ _ : E, ℕ) := s.sigma fun v ↦ Finset.range (c v)
  have ht : t.card = k := by simp [t, hcard]
  let e : Fin k ≃ t := (t.equivFinOfCardEq ht).symm
  refine ⟨fun i ↦ (e i).val.fst, fun i ↦ (Finset.mem_sigma.1 (e i).property).left, ?_⟩
  calc ∑ i : Fin k, (e i).val.fst
      = ∑ p : t, p.val.fst := Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ p ∈ t, p.fst := Finset.sum_coe_sort t fun p ↦ p.fst
    _ = ∑ v ∈ s, ∑ _ ∈ Finset.range (c v), v := Finset.sum_sigma s _ _
    _ = ∑ v ∈ s, c v • v := by simp
    _ = x := hsum

/-- **Integer decomposition for a unimodular simplex (multiplicity form).** On an affinely
independent set `s` of lattice points with `L.latticeIndex s = 1`, every lattice point of
`k • convexHull ℝ s` is a nonnegative integer combination of the points of `s` with multiplicities
summing to `k`. -/
theorem exists_nat_sum_eq_of_latticeIndex_eq_one {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hidx : L.latticeIndex s = 1)
    {k : ℕ} {x : E} (hx : x ∈ L) (hxs : x ∈ (k : ℝ) • convexHull ℝ (s : Set E)) :
    ∃ c : E → ℕ, ∑ v ∈ s, c v = k ∧ ∑ v ∈ s, c v • v = x := by
  classical
  obtain ⟨p, hp, rfl⟩ := hxs
  obtain ⟨w, hw₀, hw₁, hwp⟩ := Finset.mem_convexHull'.1 hp
  let μ : E → ℝ := fun v ↦ (k : ℝ) * w v
  have hμsum : ∑ v ∈ s, μ v = ((k : ℤ) : ℝ) := by
    simp [μ, ← Finset.mul_sum, hw₁]
  have hμvec : ∑ v ∈ s, μ v • v = (k : ℝ) • p := by
    simp [μ, mul_smul, ← Finset.smul_sum, hwp]
  have hnat : ∀ v ∈ s, ∃ c : ℕ, μ v = c := fun v hv ↦ by
    obtain ⟨n, hn⟩ := L.exists_int_eq_of_latticeIndex_eq_one hs hind hidx hμsum (hμvec.symm ▸ hx)
      v hv
    have hn0 : 0 ≤ n := by
      have hμ0 : 0 ≤ μ v := mul_nonneg (Nat.cast_nonneg k) (hw₀ v hv)
      exact_mod_cast hn ▸ hμ0
    refine ⟨n.toNat, ?_⟩
    rw [hn]
    exact_mod_cast (Int.toNat_of_nonneg hn0).symm
  choose c hc using fun v : s ↦ hnat v.val v.property
  let c' : E → ℕ := fun v ↦ if hv : v ∈ s then c ⟨v, hv⟩ else 0
  have hc' : ∀ v ∈ s, (c' v : ℝ) = μ v := fun v hv ↦ by simp [c', hv, (hc ⟨v, hv⟩).symm]
  refine ⟨c', ?_, ?_⟩
  · exact_mod_cast (show ((∑ v ∈ s, c' v : ℕ) : ℝ) = (k : ℝ) by
      rw [Nat.cast_sum, Finset.sum_congr rfl hc', hμsum, Int.cast_natCast])
  · calc ∑ v ∈ s, c' v • v = ∑ v ∈ s, (c' v : ℝ) • v := by simp [Nat.cast_smul_eq_nsmul]
      _ = ∑ v ∈ s, μ v • v := Finset.sum_congr rfl fun v hv ↦ by rw [hc' v hv]
      _ = (k : ℝ) • p := hμvec

/-- **Integer decomposition for a unimodular simplex.** On an affinely independent set `s` of
lattice points with `L.latticeIndex s = 1`, every lattice point of `k • convexHull ℝ s` is a sum
of `k` vertices of `s`. -/
theorem exists_sum_eq_of_latticeIndex_eq_one {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hidx : L.latticeIndex s = 1)
    (k : ℕ) {x : E} (hx : x ∈ L) (hxs : x ∈ (k : ℝ) • convexHull ℝ (s : Set E)) :
    ∃ y : Fin k → E, (∀ i, y i ∈ s) ∧ ∑ i, y i = x := by
  obtain ⟨c, hcard, hsum⟩ := L.exists_nat_sum_eq_of_latticeIndex_eq_one hs hind hidx hx hxs
  exact exists_fin_sum_eq_of_nat_sum_eq hcard hsum

/-- A sum of `k` points of a convex set `P` lies in `k • P`, provided `P` is nonempty or
`1 ≤ k`. -/
private theorem sum_mem_smul_of_convex {P : Set E} (hP : Convex ℝ P) {k : ℕ}
    (hk : P.Nonempty ∨ 1 ≤ k) {y : Fin k → E} (hy : ∀ i, y i ∈ P) :
    ∑ i, y i ∈ (k : ℝ) • P := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rcases hk with ⟨p, hp⟩ | hle
    · exact ⟨p, hp, by simp⟩
    · omega
  · have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0
    refine ⟨(k : ℝ)⁻¹ • ∑ i, y i, ?_, smul_inv_smul₀ hkR _⟩
    rw [Finset.smul_sum]
    exact hP.sum_mem (fun _ _ ↦ inv_nonneg.2 (Nat.cast_nonneg k))
      (by simp [mul_inv_cancel₀ hkR]) (fun i _ ↦ hy i)

/-- On an affinely independent set `s` of lattice points with `L.latticeIndex s = 1`, a point lies
in `k • convexHull ℝ s ∩ L` if and only if it is a sum of `k` vertices of `s` (provided `s` is
nonempty or `1 ≤ k`). -/
theorem mem_smul_convexHull_inter_iff_exists_sum_eq {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hidx : L.latticeIndex s = 1)
    {k : ℕ} (hk : s.Nonempty ∨ 1 ≤ k) {x : E} :
    x ∈ (k : ℝ) • convexHull ℝ (s : Set E) ∧ x ∈ L ↔
      ∃ y : Fin k → E, (∀ i, y i ∈ s) ∧ ∑ i, y i = x := by
  refine ⟨fun ⟨hxs, hxL⟩ ↦ L.exists_sum_eq_of_latticeIndex_eq_one hs hind hidx k hxL hxs, ?_⟩
  rintro ⟨y, hy, rfl⟩
  have hne : (convexHull ℝ (s : Set E)).Nonempty ∨ 1 ≤ k :=
    hk.imp (fun h ↦ (Finset.coe_nonempty.2 h).convexHull) id
  exact ⟨sum_mem_smul_of_convex (convex_convexHull ℝ _) hne fun i ↦ subset_convexHull ℝ _ (hy i),
    sum_mem fun i _ ↦ hs (hy i)⟩

/-- Every unimodular lattice simplex is empty: the only lattice points in its convex hull are its
vertices. -/
theorem convexHull_inter_eq_of_latticeIndex_eq_one {s : Finset E} (hs : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) (hidx : L.latticeIndex s = 1) :
    convexHull ℝ (s : Set E) ∩ L = s := by
  refine Set.Subset.antisymm (fun x ⟨hxs, hxL⟩ ↦ ?_) fun x hx ↦
    ⟨subset_convexHull ℝ _ hx, hs hx⟩
  have h1 : x ∈ ((1 : ℕ) : ℝ) • convexHull ℝ (s : Set E) := by simpa using hxs
  obtain ⟨y, hy, hsum⟩ := L.exists_sum_eq_of_latticeIndex_eq_one hs hind hidx 1 hxL h1
  simpa [← hsum] using hy 0

/-! ### Unimodular triangulations and the integer decomposition property -/

/-- A geometric simplicial complex `K` is unimodular with respect to `L` when every face of `K`
has lattice index `1`. -/
def IsUnimodular (K : SimplicialComplex ℝ E) : Prop :=
  ∀ s ∈ K.faces, L.latticeIndex s = 1

/-- A simplicial complex is unimodular when every face has lattice index `1`. -/
theorem isUnimodular_iff {K : SimplicialComplex ℝ E} :
    L.IsUnimodular K ↔ ∀ s ∈ K.faces, L.latticeIndex s = 1 := Iff.rfl

/-- Every subcomplex of a unimodular simplicial complex is unimodular. -/
theorem IsUnimodular.mono {L : Submodule ℤ E} {K₁ K₂ : SimplicialComplex ℝ E}
    (hU : L.IsUnimodular K₂) (h : K₁ ≤ K₂) : L.IsUnimodular K₁ :=
  fun s hs ↦ hU s (h hs)

/-- The empty simplicial complex is unimodular. -/
@[simp]
theorem isUnimodular_bot : L.IsUnimodular (⊥ : SimplicialComplex ℝ E) :=
  fun _ hs ↦ (Set.notMem_empty _ hs).elim

/-- A simplicial complex with vertices in `L` is unimodular if and only if no face admits a
non-degenerate box point. -/
theorem isUnimodular_iff_forall_not_isNondegenerateBoxPoint {K : SimplicialComplex ℝ E}
    (hvert : K.vertices ⊆ L) :
    L.IsUnimodular K ↔ ∀ F ∈ K.faces, ∀ x, ¬ L.IsNondegenerateBoxPoint F x := by
  constructor
  · intro hU F hF x hbox
    have hFsub : (F : Set E) ⊆ L :=
      fun _ hv ↦ hvert (K.mem_vertices_of_mem_faces hF hv)
    exact hbox.latticeIndex_ne_one hFsub (K.indep hF) (hU F hF)
  · intro h s hs
    by_contra hne
    have hssub : (s : Set E) ⊆ L :=
      fun _ hv ↦ hvert (K.mem_vertices_of_mem_faces hs hv)
    obtain ⟨F, hFs, x, hbox⟩ :=
      (L.latticeIndex_ne_one_iff_exists_isNondegenerateBoxPoint hssub (K.indep hs)).1 hne
    exact h F (K.down_closed hs hFs hbox.nonempty) x hbox

/-- Every unimodular simplicial complex with vertices in `L` is full: its vertices are exactly the
lattice points of its underlying space. -/
theorem IsUnimodular.vertices_eq_space_inter {L : Submodule ℤ E} {K : SimplicialComplex ℝ E}
    (hU : L.IsUnimodular K) (hvert : K.vertices ⊆ L) : K.vertices = K.space ∩ L := by
  refine Set.Subset.antisymm (Set.subset_inter K.vertices_subset_space hvert) ?_
  rintro x ⟨hxK, hxL⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hxK
  have hssub : (s : Set E) ⊆ L := fun _ hv ↦ hvert (K.mem_vertices_of_mem_faces hs hv)
  have hxmem : x ∈ (s : Set E) := by
    rw [← L.convexHull_inter_eq_of_latticeIndex_eq_one hssub (K.indep hs) (hU s hs)]
    exact ⟨hxs, hxL⟩
  exact K.mem_vertices_of_mem_faces hs hxmem

/-- **Integer decomposition into vertices.** If `K` is a unimodular simplicial complex with
vertices in `L`, then for every `k : ℕ`, every lattice point of `k • K.space` is a sum of `k`
vertices of `K`. The complex `K` need not have finitely many faces. -/
theorem IsUnimodular.exists_sum_eq_vertices {L : Submodule ℤ E} {K : SimplicialComplex ℝ E}
    (hU : L.IsUnimodular K) (hvert : K.vertices ⊆ L) (k : ℕ) {x : E}
    (hx : x ∈ L) (hxK : x ∈ (k : ℝ) • K.space) :
    ∃ y : Fin k → E, (∀ i, y i ∈ K.vertices) ∧ ∑ i, y i = x := by
  obtain ⟨p, hp, rfl⟩ := hxK
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
  have hssub : (s : Set E) ⊆ L := fun _ hv ↦ hvert (K.mem_vertices_of_mem_faces hs hv)
  have hxs : (k : ℝ) • p ∈ (k : ℝ) • convexHull ℝ (s : Set E) := ⟨p, hps, rfl⟩
  obtain ⟨y, hy, hsum⟩ := L.exists_sum_eq_of_latticeIndex_eq_one hssub (K.indep hs) (hU s hs) k
    hx hxs
  exact ⟨y, fun i ↦ K.mem_vertices_of_mem_faces hs (hy i), hsum⟩

/-- **Integer decomposition property.** If `K` is a unimodular lattice triangulation of `P`, then
for every `k : ℕ`, every lattice point of `k • P` is a sum of `k` lattice points of `P`. -/
theorem exists_sum_eq_of_isUnimodular {K : SimplicialComplex ℝ E} {P : Set E}
    (hK : L.IsLatticeTriangulation K P) (hU : L.IsUnimodular K) (k : ℕ) {x : E}
    (hx : x ∈ L) (hxP : x ∈ (k : ℝ) • P) :
    ∃ y : Fin k → E, (∀ i, y i ∈ P ∩ L) ∧ ∑ i, y i = x := by
  rw [← hK.space_eq] at hxP
  obtain ⟨y, hy, hsum⟩ := hU.exists_sum_eq_vertices hK.vertices_subset k hx hxP
  exact ⟨y, fun i ↦ ⟨hK.space_eq ▸ K.vertices_subset_space (hy i), hK.vertices_subset (hy i)⟩,
    hsum⟩

/-- For a convex set `P` admitting a unimodular lattice triangulation, a point lies in
`k • P ∩ L` if and only if it is a sum of `k` lattice points of `P` (provided `P` is nonempty or
`1 ≤ k`). -/
theorem mem_smul_inter_iff_exists_sum_eq_of_isUnimodular {K : SimplicialComplex ℝ E} {P : Set E}
    (hK : L.IsLatticeTriangulation K P) (hU : L.IsUnimodular K) (hP : Convex ℝ P)
    {k : ℕ} (hk : P.Nonempty ∨ 1 ≤ k) {x : E} :
    x ∈ (k : ℝ) • P ∧ x ∈ L ↔ ∃ y : Fin k → E, (∀ i, y i ∈ P ∩ L) ∧ ∑ i, y i = x := by
  refine ⟨fun ⟨hxP, hxL⟩ ↦ L.exists_sum_eq_of_isUnimodular hK hU k hxL hxP, ?_⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨sum_mem_smul_of_convex hP hk fun i ↦ (hy i).left, sum_mem fun i _ ↦ (hy i).right⟩

end General

/-! ### Sharpness examples -/

section Examples

/-- The vertices of Reeve's tetrahedron with parameter `q = 2` in `ℝ³`. -/
private noncomputable def reeveVerts : Finset (Fin 3 → ℝ) :=
  {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![2, 1, 1]}

/-- Sum over the four distinct vertices of Reeve's tetrahedron (`q = 2`). -/
private theorem sum_reeveVerts {M : Type*} [AddCommMonoid M] (f : (Fin 3 → ℝ) → M) :
    ∑ v ∈ reeveVerts, f v = f ![0, 0, 0] + (f ![0, 0, 1] + (f ![0, 1, 0] + f ![2, 1, 1])) := by
  have hv01 : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 0, 1] := fun h ↦ by
    have := congrFun h 2; norm_num at this
  have hv02 : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![0, 1, 0] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have hv03 : (![0, 0, 0] : Fin 3 → ℝ) ≠ ![2, 1, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hv12 : (![0, 0, 1] : Fin 3 → ℝ) ≠ ![0, 1, 0] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have hv13 : (![0, 0, 1] : Fin 3 → ℝ) ≠ ![2, 1, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hv23 : (![0, 1, 0] : Fin 3 → ℝ) ≠ ![2, 1, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  simp only [reeveVerts, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, hv01, hv02, hv03, hv12, hv13, hv23, or_self, not_false_eq_true]

/-- Every lattice point in Reeve's tetrahedron (`q = 2`) is one of its four vertices. -/
private theorem reeve_convexHull_inter_subset :
    convexHull ℝ (reeveVerts : Set (Fin 3 → ℝ)) ∩
      (span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) : Set (Fin 3 → ℝ)) ⊆ reeveVerts := by
  rintro p ⟨hp, hpL⟩
  rw [Pi.coe_span_int_basisFun] at hpL
  obtain ⟨z, rfl⟩ := hpL
  obtain ⟨w, hw₀, hw₁, hwp⟩ := Finset.mem_convexHull'.1 hp
  rw [sum_reeveVerts] at hw₁ hwp
  have h0 := congrFun hwp 0; have h1 := congrFun hwp 1; have h2 := congrFun hwp 2
  have hw0 : 0 ≤ w ![0, 0, 0] := hw₀ _ (by simp [reeveVerts])
  have hw1 : 0 ≤ w ![0, 0, 1] := hw₀ _ (by simp [reeveVerts])
  have hw2 : 0 ≤ w ![0, 1, 0] := hw₀ _ (by simp [reeveVerts])
  have hw3 : 0 ≤ w ![2, 1, 1] := hw₀ _ (by simp [reeveVerts])
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AddMonoidHom.compLeft_apply,
    Function.comp_apply, Int.coe_castAddHom] at h0 h1 h2
  norm_num at h0 h1 h2
  have hz0_ge : (0 : ℤ) ≤ z 0 := by exact_mod_cast (show (0 : ℝ) ≤ z 0 by linarith)
  have hz0_le : z 0 ≤ 2 := by exact_mod_cast (show (z 0 : ℝ) ≤ 2 by linarith)
  have hz1_ge : (0 : ℤ) ≤ z 1 := by exact_mod_cast (show (0 : ℝ) ≤ z 1 by linarith)
  have hz2_ge : (0 : ℤ) ≤ z 2 := by exact_mod_cast (show (0 : ℝ) ≤ z 2 by linarith)
  have h2sum : 2 * (z 1 + z 2) ≤ 2 + z 0 := by
    exact_mod_cast (show (2 * (z 1 + z 2) : ℝ) ≤ 2 + z 0 by linarith)
  have hz1_ge' : z 0 ≤ 2 * z 1 := by exact_mod_cast (show (z 0 : ℝ) ≤ 2 * z 1 by linarith)
  have hz2_ge' : z 0 ≤ 2 * z 2 := by exact_mod_cast (show (z 0 : ℝ) ≤ 2 * z 2 by linarith)
  have hcases : (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 0) ∨ (z 0 = 0 ∧ z 1 = 0 ∧ z 2 = 1) ∨
      (z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 0) ∨ (z 0 = 2 ∧ z 1 = 1 ∧ z 2 = 1) := by omega
  simp only [Finset.mem_coe, reeveVerts, Finset.mem_insert, Finset.mem_singleton]
  rcases hcases with ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩ | ⟨c0, c1, c2⟩
  · exact Or.inl (by ext i; fin_cases i <;> simp [c0, c1, c2])
  · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [c0, c1, c2]))
  · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [c0, c1, c2])))
  · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [c0, c1, c2])))

/-- Unimodularity cannot be dropped from `exists_sum_eq_of_isUnimodular`: for Reeve's tetrahedron
with `q = 2` (which is empty of interior and boundary lattice points other than its four vertices),
`(1, 1, 1)` is a non-degenerate box point and lies in `2 • P ∩ ℤ³`, yet is not a sum of two lattice
points of `P`. -/
example :
    let L : Submodule ℤ (Fin 3 → ℝ) := span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))
    let P : Set (Fin 3 → ℝ) := convexHull ℝ (reeveVerts : Set (Fin 3 → ℝ))
    L.IsNondegenerateBoxPoint reeveVerts ![1, 1, 1] ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∈ (2 : ℝ) • P ∧
      (![1, 1, 1] : Fin 3 → ℝ) ∈ L ∧
      ¬ ∃ y : Fin 2 → (Fin 3 → ℝ), (∀ i, y i ∈ P ∩ L) ∧ ∑ i, y i = ![1, 1, 1] := by
  intro L P
  have hL : (![1, 1, 1] : Fin 3 → ℝ) ∈ L := by
    rw [← SetLike.mem_coe, Pi.coe_span_int_basisFun]
    exact ⟨![1, 1, 1], by ext i; fin_cases i <;> simp⟩
  have hv01 : (![0, 0, 1] : Fin 3 → ℝ) ≠ ![0, 0, 0] := fun h ↦ by
    have := congrFun h 2; norm_num at this
  have hv02 : (![0, 1, 0] : Fin 3 → ℝ) ≠ ![0, 0, 0] := fun h ↦ by
    have := congrFun h 1; norm_num at this
  have hv03 : (![2, 1, 1] : Fin 3 → ℝ) ≠ ![0, 0, 0] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  refine ⟨⟨hL, fun v ↦ if v = ![0, 0, 0] then (-1 / 2 : ℝ) else 1 / 2, ?_, ?_, ?_⟩,
    ?_, hL, ?_⟩
  · rw [sum_reeveVerts]; simp [hv01, hv02, hv03]; norm_num
  · rw [sum_reeveVerts]; ext i; simp only [hv01, hv02, hv03, ↓reduceIte, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; fin_cases i <;> norm_num
  · intro v _ n hn
    by_cases h0 : v = ![0, 0, 0]
    · have : (2 * n : ℤ) = -1 := by
        have hn' : (-1 / 2 : ℝ) = n := by simpa [h0] using hn
        exact_mod_cast (show (2 * n : ℝ) = -1 by linarith)
      omega
    · have : (2 * n : ℤ) = 1 := by
        have hn' : (1 / 2 : ℝ) = n := by simpa [h0] using hn
        exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
      omega
  · refine ⟨![1 / 2, 1 / 2, 1 / 2], Finset.mem_convexHull'.2 ⟨fun _ ↦ 1 / 4,
      fun _ _ ↦ by norm_num, by rw [sum_reeveVerts]; norm_num, ?_⟩, ?_⟩
    · rw [sum_reeveVerts]; ext i; fin_cases i <;> norm_num
    · ext i; fin_cases i <;> norm_num
  · rintro ⟨y, hy, hsum⟩
    have h0 : ∀ i, y i 0 = 0 ∨ y i 0 = 2 := fun i ↦ by
      have hm := reeve_convexHull_inter_subset (hy i)
      simp only [Finset.mem_coe, reeveVerts, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h | h <;> simp [h]
    have hs0 := congrFun hsum 0
    simp only [Fin.sum_univ_two, Pi.add_apply, Matrix.cons_val_zero] at hs0
    rcases h0 0 with h00 | h00 <;> rcases h0 1 with h10 | h10 <;> linarith

/-- The lattice-vertex hypothesis `(s : Set E) ⊆ L` cannot be dropped from
`exists_int_eq_of_latticeIndex_eq_one`: in `ℝ` with `L = ℤ`, the shifted segment `{1/2, 3/2}` is
affinely independent and has lattice index `1`, yet `1 = (1/2) • (1/2) + (1/2) • (3/2) ∈ ℤ` has
non-integer barycentric coordinates. -/
example :
    let L : Submodule ℤ ℝ := AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range
    let s : Finset ℝ := {1 / 2, 3 / 2}
    AffineIndependent ℝ ((↑) : s → ℝ) ∧ L.latticeIndex s = 1 ∧
      ∃ μ : ℝ → ℝ, ∑ v ∈ s, μ v = (1 : ℤ) ∧ ∑ v ∈ s, μ v • v ∈ L ∧
        ∃ v ∈ s, ∀ n : ℤ, μ v ≠ n := by
  intro L s
  have hne : (1 / 2 : ℝ) ≠ 3 / 2 := by norm_num
  refine ⟨?_, ?_, fun _ ↦ 1 / 2, ?_, ?_, 1 / 2, by simp [s], fun n hn ↦ ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro w hw hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hsum
    have hcard : ∀ x : s, x = ⟨1 / 2, by simp [s]⟩ ∨ x = ⟨3 / 2, by simp [s]⟩ := fun ⟨x, hx⟩ ↦ by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    have hu : (Finset.univ : Finset s) = {⟨1 / 2, by simp [s]⟩, ⟨3 / 2, by simp [s]⟩} := by
      ext x; simpa using hcard x
    have hne' : (⟨1 / 2, by simp [s]⟩ : s) ≠ ⟨3 / 2, by simp [s]⟩ := fun h ↦
      hne (congrArg Subtype.val h)
    rw [hu, Finset.sum_pair hne'] at hw hsum
    simp only [smul_eq_mul] at hsum
    rcases hcard i with rfl | rfl <;> linarith
  · rw [L.latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice]
    refine le_antisymm (L.edgeLattice_le_directionLattice s) fun z hz ↦ ?_
    obtain ⟨n, rfl⟩ := ((L.mem_directionLattice s).1 hz).left
    have h1 : (1 : ℝ) ∈ L.edgeLattice s := by
      have h := L.sub_mem_edgeLattice s (p := 3 / 2) (q := 1 / 2)
        (by simp [s]) (by simp [s]) ⟨1, by norm_num⟩
      rwa [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num] at h
    simpa [zsmul_eq_mul] using zsmul_mem h1 n
  · simp [s]; norm_num
  · refine ⟨1, ?_⟩
    simp [s]; norm_num
  · have : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
    omega

/-- Affine independence cannot be dropped from `exists_int_eq_of_latticeIndex_eq_one`: in `ℝ` with
`L = ℤ`, the collinear set `{0, 1, 2}` lies in `ℤ` and has lattice index `1`, yet
`1 = (1/2) • 0 + 0 • 1 + (1/2) • 2 ∈ ℤ` has non-integer weights. -/
example :
    let L : Submodule ℤ ℝ := AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range
    let s : Finset ℝ := {0, 1, 2}
    (s : Set ℝ) ⊆ L ∧ L.latticeIndex s = 1 ∧
      ∃ μ : ℝ → ℝ, ∑ v ∈ s, μ v = (1 : ℤ) ∧ ∑ v ∈ s, μ v • v ∈ L ∧
        ∃ v ∈ s, ∀ n : ℤ, μ v ≠ n := by
  intro L s
  have h01 : (0 : ℝ) ≠ 1 := by norm_num
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have h12 : (1 : ℝ) ≠ 2 := by norm_num
  refine ⟨?_, ?_, fun x ↦ if x = 1 then 0 else 1 / 2, ?_, ?_, 0, by simp [s], fun n hn ↦ ?_⟩
  · intro x hx
    simp only [s, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, by simp⟩
  · rw [L.latticeIndex_eq_one_iff_edgeLattice_eq_directionLattice]
    refine le_antisymm (L.edgeLattice_le_directionLattice s) fun z hz ↦ ?_
    obtain ⟨n, rfl⟩ := ((L.mem_directionLattice s).1 hz).left
    have h1 : (1 : ℝ) ∈ L.edgeLattice s := by
      have h := L.sub_mem_edgeLattice s (p := 1) (q := 0)
        (by simp [s]) (by simp [s]) ⟨1, by norm_num⟩
      rwa [sub_zero] at h
    simpa [zsmul_eq_mul] using zsmul_mem h1 n
  · simp [s, Finset.sum_insert, h01, h02, h12]; norm_num
  · refine ⟨1, ?_⟩
    simp [s, Finset.sum_insert, h01, h02, h12]
  · have : (2 * n : ℤ) = 1 := by
      have hn' : (1 / 2 : ℝ) = n := by simpa [h01] using hn
      exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
    omega

/-- Unimodularity cannot be dropped from `convexHull_inter_eq_of_latticeIndex_eq_one`: in `ℝ` with
`L = ℤ`, `1` is a non-degenerate box point of `{0, 2}` and lies in `convexHull ℝ {0, 2} ∩ ℤ`
without being a vertex of `{0, 2}`. -/
example :
    let L : Submodule ℤ ℝ := AddSubgroup.toIntSubmodule (Int.castAddHom ℝ).range
    let s : Finset ℝ := {0, 2}
    L.IsNondegenerateBoxPoint s 1 ∧
      (1 : ℝ) ∈ convexHull ℝ (s : Set ℝ) ∩ (L : Set ℝ) ∧ (1 : ℝ) ∉ s := by
  intro L s
  have h02 : (0 : ℝ) ≠ 2 := by norm_num
  have h1L : (1 : ℝ) ∈ L := ⟨1, by simp⟩
  have h1conv : (1 : ℝ) ∈ convexHull ℝ (s : Set ℝ) :=
    Finset.mem_convexHull'.2 ⟨fun _ ↦ 1 / 2, fun _ _ ↦ by norm_num,
      by simp [s, Finset.sum_pair h02]; norm_num, by simp [s, Finset.sum_pair h02]⟩
  refine ⟨⟨h1L, fun _ ↦ 1 / 2, by simp [s, Finset.sum_pair h02]; norm_num,
    by simp [s, Finset.sum_pair h02], fun _ _ n hn ↦ ?_⟩, ⟨h1conv, h1L⟩, by simp [s]⟩
  have : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 * n : ℝ) = 1 by linarith)
  omega

end Examples

end Submodule
