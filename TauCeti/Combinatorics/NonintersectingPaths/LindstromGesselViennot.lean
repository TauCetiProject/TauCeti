/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NonintersectingPaths.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Lemmas
import TauCeti.Combinatorics.Quiver.FinitePaths
import TauCeti.Combinatorics.Quiver.Vertices
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.Order.Interval.Finset.Basic

/-!
# The Lindström–Gessel–Viennot lemma

If there are only finitely many paths from each source `a i` to each sink `b j` of a quiver whose
arrows carry weights in a commutative ring, then the determinant of the path matrix is the signed
sum, over permutations `σ`, of the total weight of the vertex-disjoint families whose `k`-th path
runs from `a (σ k)` to `b k` (`TauCeti.Quiver.det_pathMatrix`). When only the identity
permutation admits vertex-disjoint families, the determinant is `disjointWeight w a b`
(`TauCeti.Quiver.det_pathMatrix_eq_disjointWeight`). This happens when the indices are linearly
ordered and any two paths that join their sources to their sinks in the opposite order have a common
vertex (`TauCeti.Quiver.not_isVertexDisjoint_of_crossing`), as for lattice paths with suitably
ordered endpoints.

The finiteness hypothesis makes every path from a source to a sink simple
(`Quiver.Path.vertices_nodup_of_finite`); directed cycles elsewhere in the quiver are allowed.

## Proof

Expanding the determinant writes it as the signed sum over all families of paths, and the
vertex-disjoint families give the right-hand side. The remaining families cancel in pairs under a
sign-reversing, weight-preserving involution. A family is recorded by the source and the path
ending at each sink. For an intersecting family let `i` be the least sink index whose path meets
another path, let `v` be the last vertex of that path lying on another path, and let `j` be the
least index other than `i` whose path passes through `v`. Exchanging the parts of the `i`-th and
`j`-th paths before `v` swaps their sources and keeps the multiset of arrows. Because the paths
are simple, the exchanged family selects the same `i`, `v` and `j`, so the exchange undoes itself.
This is a variant of the classical exchange of path segments at a common vertex from the
references below, with its own rule for choosing `i`, `v` and `j`. The rules printed there
differ: Krattenthaler takes the lexicographically largest pair of intersecting paths and swaps
their parts before the last common point, but as stated that choice need not be an involution,
because the pair it selects can change after the swap. Stanley, for lattice paths, takes the least
`i` whose path meets another path, then the least first coordinate at which it meets a path of
index greater than `i`, then the least index `j` of such a path, and swaps the parts of these two
paths after the first point where the `i`-th meets the `j`-th.

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. M. Gessel and X. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv.
  Math. 58 (1985), 300–321.
* C. Krattenthaler, *Lattice path enumeration*, in *Handbook of Enumerative Combinatorics*,
  CRC Press (2015), Theorem 10.13.1.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge University Press (2012),
  Theorem 2.7.1.
-/

public section

open scoped BigOperators

namespace TauCeti.Quiver

open _root_.Quiver Finset Equiv

variable {V R ι : Type*} [Quiver V] {a b : ι → V}

/-! ### Exchanging initial segments of intersecting paths -/

section Exchange

variable [LinearOrder ι]

/-- Some path of `F` other than the `k`-th one passes through `u`. -/
private def Meets (F : ∀ k, Σ s, Path (a s) (b k)) (k : ι) (u : V) : Prop :=
  ∃ l, l ≠ k ∧ u ∈ (F l).2.vertices

/-- `G` arises from the intersecting family `F` by the exchange of the proof sketch: `i` is the
least index whose path meets another path, `v` the last vertex of the `i`-th path on another
path, and `j` the least index other than `i` whose path passes through `v`. The parts before
`v` of the `i`-th and `j`-th paths are exchanged. -/
private def IsExchange (F G : ∀ k, Σ s, Path (a s) (b k)) : Prop :=
  ∃ (i j : ι) (v : V) (s t : ι) (p₁ : Path (a s) v) (p₂ : Path v (b i)) (q₁ : Path (a t) v)
    (q₂ : Path v (b j)),
    F i = ⟨s, p₁.comp p₂⟩ ∧ F j = ⟨t, q₁.comp q₂⟩ ∧
    IsLeast {k | ∃ u ∈ (F k).2.vertices, Meets F k u} i ∧
    Meets F i v ∧ (∀ u ∈ p₂.vertices, u ≠ v → ¬Meets F i u) ∧
    IsLeast {l | l ≠ i ∧ v ∈ (F l).2.vertices} j ∧
    G = Function.update (Function.update F i ⟨t, q₁.comp p₂⟩) j ⟨s, p₁.comp q₂⟩

/-- The entries of a family after its `i`-th and `j`-th entries are replaced. -/
private theorem update_update_apply (F : ∀ k, Σ s, Path (a s) (b k)) {i j : ι} (hij : i ≠ j)
    (x : Σ s, Path (a s) (b i)) (y : Σ s, Path (a s) (b j)) :
    Function.update (Function.update F i x) j y i = x ∧
      Function.update (Function.update F i x) j y j = y ∧
      ∀ l, l ≠ i → l ≠ j → Function.update (Function.update F i x) j y l = F l := by
  refine ⟨?_, Function.update_self .., fun l hli hlj ↦ ?_⟩
  · rw [Function.update_of_ne hij, Function.update_self]
  · rw [Function.update_of_ne hlj, Function.update_of_ne hli]

/-- If `G` agrees with `F` away from `i` and `j`, and the `i`-th and `j`-th paths of `G` together
pass through every vertex that those of `F` pass through, then a path of index `k ≠ i, j` meets
the other paths of `G` wherever it meets the other paths of `F`. -/
private theorem Meets.of_union {F G : ∀ k, Σ s, Path (a s) (b k)} {i j k : ι} {u : V}
    (h : Meets F k u) (hki : k ≠ i) (hkj : k ≠ j)
    (hunion : u ∈ (F i).2.vertices ∨ u ∈ (F j).2.vertices →
      u ∈ (G i).2.vertices ∨ u ∈ (G j).2.vertices)
    (hFG : ∀ l, l ≠ i → l ≠ j → F l = G l) : Meets G k u := by
  obtain ⟨l, hlk, hu⟩ := h
  by_cases hli : l = i
  · subst hli
    rcases hunion (.inl hu) with hu | hu
    exacts [⟨l, hlk, hu⟩, ⟨j, hkj.symm, hu⟩]
  by_cases hlj : l = j
  · subst hlj
    rcases hunion (.inr hu) with hu | hu
    exacts [⟨i, hki.symm, hu⟩, ⟨l, hlk, hu⟩]
  exact ⟨l, hlk, hFG l hli hlj ▸ hu⟩

/-- Away from the two exchanged indices, an exchange does not change which other paths pass
through a vertex. -/
private theorem meets_update_iff {F : ∀ k, Σ s, Path (a s) (b k)} {i j k : ι} {v : V} {s t : ι}
    {p₁ : Path (a s) v} {p₂ : Path v (b i)} {q₁ : Path (a t) v} {q₂ : Path v (b j)}
    (hFi : F i = ⟨s, p₁.comp p₂⟩) (hFj : F j = ⟨t, q₁.comp q₂⟩) (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (u : V) :
    Meets (Function.update (Function.update F i ⟨t, q₁.comp p₂⟩) j ⟨s, p₁.comp q₂⟩) k u ↔
      Meets F k u := by
  obtain ⟨hGi, hGj, hG⟩ :=
    update_update_apply F hij (⟨t, q₁.comp p₂⟩ : Σ s, Path (a s) (b i)) ⟨s, p₁.comp q₂⟩
  have hunion : u ∈ (F i).2.vertices ∨ u ∈ (F j).2.vertices ↔
      u ∈ (Function.update (Function.update F i ⟨t, q₁.comp p₂⟩) j ⟨s, p₁.comp q₂⟩ i).2.vertices ∨
        u ∈ (Function.update (Function.update F i ⟨t, q₁.comp p₂⟩) j ⟨s, p₁.comp q₂⟩ j).2.vertices
      := by
    rw [hGi, hGj, hFi, hFj]
    simp only [Path.mem_vertices_comp]
    tauto
  exact ⟨fun h ↦ h.of_union hki hkj hunion.2 fun l hli hlj ↦ hG l hli hlj,
    fun h ↦ h.of_union hki hkj hunion.1 fun l hli hlj ↦ (hG l hli hlj).symm⟩

variable (hs : ∀ s k (p : Path (a s) (b k)), p.vertices.Nodup)
include hs

/-- If all paths from a source to a sink are simple, exchanging again undoes an exchange. -/
private theorem IsExchange.symm {F G : ∀ k, Σ s, Path (a s) (b k)} (h : IsExchange F G) :
    IsExchange G F := by
  obtain ⟨i, j, v, s, t, p₁, p₂, q₁, q₂, hFi, hFj, hi, -, hlast, hj, rfl⟩ := h
  have hji : j ≠ i := hj.1.1
  have hvi : v ∈ (F i).2.vertices :=
    hFi ▸ Path.junction_mem_vertices_comp _ _
  have hij : i ≤ j := hi.2 ⟨v, hj.1.2, i, hji.symm, hvi⟩
  obtain ⟨hGi, hGj, hG⟩ :=
    update_update_apply F hji.symm (⟨t, q₁.comp p₂⟩ : Σ s, Path (a s) (b i)) ⟨s, p₁.comp q₂⟩
  set G := Function.update (Function.update F i ⟨t, q₁.comp p₂⟩) j ⟨s, p₁.comp q₂⟩
  have hvGi : v ∈ (G i).2.vertices :=
    hGi ▸ Path.junction_mem_vertices_comp _ _
  have hvGj : v ∈ (G j).2.vertices :=
    hGj ▸ Path.junction_mem_vertices_comp _ _
  refine ⟨i, j, v, t, s, q₁, p₂, p₁, q₂, hGi, hGj, ⟨⟨v, hvGi, j, hji, hvGj⟩, ?_⟩,
    ⟨j, hji, hvGj⟩, ?_, ⟨⟨hji, hvGj⟩, ?_⟩, ?_⟩
  · -- Paths of index below `i` are unchanged and still meet no other path.
    rintro k ⟨u, hu, hmu⟩
    refine le_of_not_gt fun hk ↦ ?_
    have hki : k ≠ i := hk.ne
    have hkj : k ≠ j := (hk.trans_le hij).ne
    rw [meets_update_iff hFi hFj hji.symm hki hkj] at hmu
    rw [hG k hki hkj] at hu
    exact hk.not_ge (hi.2 ⟨u, hu, hmu⟩)
  · -- After `v`, the new `i`-th path is the old one, which meets no other path there.
    rintro u hu huv ⟨l, hli, hul⟩
    by_cases hlj : l = j
    · subst hlj
      rw [hGj, Path.mem_vertices_comp] at hul
      rcases hul with hul | hul
      · exact huv (Path.eq_of_mem_vertices_of_mem_vertices (hs s i (p₁.comp p₂)) hul hu)
      · refine hlast u hu huv ⟨l, hli, ?_⟩
        rw [hFj, Path.mem_vertices_comp]
        exact .inr hul
    · exact hlast u hu huv ⟨l, hli, hG l hli hlj ▸ hul⟩
  · -- No index below `j` other than `i` passes through `v`, before or after the exchange.
    rintro l ⟨hli, hvl⟩
    refine le_of_not_gt fun hl ↦ ?_
    have hlj : l ≠ j := hl.ne
    rw [hG l hli hlj] at hvl
    exact hl.not_ge (hj.2 ⟨hli, hvl⟩)
  · obtain ⟨hFi', hFj', hF⟩ := update_update_apply G hji.symm
      (⟨s, p₁.comp p₂⟩ : Σ s, Path (a s) (b i)) ⟨t, q₁.comp q₂⟩
    funext k
    by_cases hkj : k = j
    · rw [hkj, hFj', hFj]
    by_cases hki : k = i
    · rw [hki, hFi', hFi]
    rw [hF k hki hkj, hG k hki hkj]

/-- If all paths from a source to a sink are simple, an intersecting family determines its
exchange. -/
private theorem IsExchange.unique {F G G' : ∀ k, Σ s, Path (a s) (b k)} (h : IsExchange F G)
    (h' : IsExchange F G') : G = G' := by
  obtain ⟨i, j, v, s, t, p₁, p₂, q₁, q₂, hFi, hFj, hi, hv, hlast, hj, rfl⟩ := h
  obtain ⟨i', j', v', s', t', p₁', p₂', q₁', q₂', hFi', hFj', hi', hv', hlast', hj', rfl⟩ := h'
  obtain rfl := hi.unique hi'
  obtain ⟨rfl, hp⟩ := Sigma.mk.inj_iff.1 (hFi.symm.trans hFi')
  have hp := eq_of_heq hp
  have hnp := hs s i (p₁.comp p₂)
  -- The last vertex on another path is determined by the `i`-th path.
  obtain rfl : v = v' := by
    by_contra hne
    have hv'i : v' ∈ (p₁.comp p₂).vertices := by
      rw [hp]
      exact Path.junction_mem_vertices_comp _ _
    rw [Path.mem_vertices_comp] at hv'i
    rcases hv'i with hv'1 | hv'2
    · obtain ⟨r₁, r₂, rfl⟩ := p₁.exists_eq_comp_of_mem_vertices hv'1
      rw [Path.comp_assoc] at hp hnp
      have hr := ((Path.comp_inj_of_nodup hnp).1 hp).2
      refine hlast' v ?_ hne hv
      rw [← hr]
      exact Path.junction_mem_vertices_comp _ _
    · exact hlast v' hv'2 (Ne.symm hne) hv'
  obtain ⟨rfl, rfl⟩ := (Path.comp_inj_of_nodup hnp).1 hp
  obtain rfl := hj.unique hj'
  obtain ⟨rfl, hq⟩ := Sigma.mk.inj_iff.1 (hFj.symm.trans hFj')
  obtain ⟨rfl, rfl⟩ := (Path.comp_inj_of_nodup (hs t j (q₁.comp q₂))).1 (eq_of_heq hq)
  rfl

omit hs in
/-- An exchanged family is intersecting. -/
private theorem IsExchange.not_pairwise {F G : ∀ k, Σ s, Path (a s) (b k)} (h : IsExchange F G) :
    ¬Pairwise fun k l ↦ (F k).2.vertices.Disjoint (F l).2.vertices := by
  obtain ⟨i, j, v, s, t, p₁, p₂, q₁, q₂, hFi, -, -, -, -, hj, -⟩ := h
  have hvi : v ∈ (F i).2.vertices :=
    hFi ▸ Path.junction_mem_vertices_comp _ _
  exact fun hF ↦ hF hj.1.1.symm hvi hj.1.2

omit hs in
/-- Every intersecting family has an exchange. -/
private theorem exists_isExchange [Finite ι] (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : ¬Pairwise fun k l ↦ (F k).2.vertices.Disjoint (F l).2.vertices) :
    ∃ G, IsExchange F G := by
  have hne : {k | ∃ u ∈ (F k).2.vertices, Meets F k u}.Nonempty := by
    simp only [Pairwise, List.Disjoint, not_forall] at hF
    obtain ⟨k, l, hkl, u, hk, hl, -⟩ := hF
    exact ⟨k, u, hk, l, Ne.symm hkl, hl⟩
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ id (Set.toFinite _) hne
  obtain ⟨v, p₁, p₂, hFi, hv, hlast⟩ :=
    Path.exists_eq_comp_and_forall_not_of_mem_vertices (Meets F i) (F i).2 hi
  obtain ⟨l, hli, hvl⟩ := hv
  obtain ⟨j, hj, hjmin⟩ :=
    Set.exists_min_image {l | l ≠ i ∧ v ∈ (F l).2.vertices} id (Set.toFinite _) ⟨l, hli, hvl⟩
  obtain ⟨q₁, q₂, hFj⟩ := (F j).2.exists_eq_comp_of_mem_vertices hj.2
  exact ⟨_, i, j, v, (F i).1, (F j).1, p₁, p₂, q₁, q₂, Sigma.ext rfl (heq_of_eq hFi),
    Sigma.ext rfl (heq_of_eq hFj), ⟨hi, hmin⟩, ⟨l, hli, hvl⟩, hlast, ⟨hj, hjmin⟩, rfl⟩

omit hs in
/-- An exchange swaps the sources of two distinct paths and keeps the others. -/
private theorem IsExchange.exists_swap {F G : ∀ k, Σ s, Path (a s) (b k)} (h : IsExchange F G) :
    ∃ i j, i ≠ j ∧ (fun k ↦ (G k).1) = (fun k ↦ (F k).1) ∘ swap i j := by
  obtain ⟨i, j, v, s, t, p₁, p₂, q₁, q₂, hFi, hFj, -, -, -, hj, rfl⟩ := h
  obtain ⟨hGi, hGj, hG⟩ := update_update_apply F hj.1.1.symm
    (⟨t, q₁.comp p₂⟩ : Σ s, Path (a s) (b i)) ⟨s, p₁.comp q₂⟩
  refine ⟨i, j, hj.1.1.symm, funext fun k ↦ ?_⟩
  simp only [Function.comp_apply]
  by_cases hkj : k = j
  · rw [hkj, hGj, swap_apply_right, hFi]
  by_cases hki : k = i
  · rw [hki, hGi, swap_apply_left, hFj]
  rw [hG k hki hkj, swap_apply_of_ne_of_ne hki hkj]

omit hs in
/-- An exchange keeps the multiset of arrows, hence the weight of the family. -/
private theorem IsExchange.prod_weight [Fintype ι] [CommMonoid R] (w : ∀ {x y : V}, (x ⟶ y) → R)
    {F G : ∀ k, Σ s, Path (a s) (b k)} (h : IsExchange F G) :
    ∏ k, (G k).2.weight w = ∏ k, (F k).2.weight w := by
  obtain ⟨i, j, v, s, t, p₁, p₂, q₁, q₂, hFi, hFj, -, -, -, hj, rfl⟩ := h
  have hij : i ≠ j := hj.1.1.symm
  obtain ⟨hGi, hGj, hG⟩ :=
    update_update_apply F hij (⟨t, q₁.comp p₂⟩ : Σ s, Path (a s) (b i)) ⟨s, p₁.comp q₂⟩
  -- The two families agree away from `{i, j}`, and on `{i, j}` they use the same four pieces.
  rw [← prod_mul_prod_compl {i, j}, ← prod_mul_prod_compl {i, j} fun k ↦ (F k).2.weight w]
  congr 1
  · rw [prod_pair hij, prod_pair hij, hGi, hGj, hFi, hFj]
    simp only [Path.weight_comp]
    ac_rfl
  · refine prod_congr rfl fun k hk ↦ ?_
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hk
    rw [hG k hk.1 hk.2]

/-- The exchange of an intersecting family, chosen by `exists_isExchange`. -/
private noncomputable def exchange [Finite ι] (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : ¬Pairwise fun k l ↦ (F k).2.vertices.Disjoint (F l).2.vertices) :
    ∀ k, Σ s, Path (a s) (b k) :=
  Classical.choose (exists_isExchange F hF)

omit hs in
/-- `exchange F hF` is an exchange of `F`. -/
private theorem isExchange_exchange [Finite ι] (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : ¬Pairwise fun k l ↦ (F k).2.vertices.Disjoint (F l).2.vertices) :
    IsExchange F (exchange F hF) :=
  Classical.choose_spec (exists_isExchange F hF)

end Exchange

/-! ### Families of paths of a given type -/

/-- Record a family of type `σ` by the source and the path ending at each sink. -/
private def toSigmaFamily (x : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k)) :
    ∀ k, Σ s, Path (a s) (b k) :=
  fun k ↦ ⟨x.1 k, x.2 k⟩

/-- A family whose sources form a permutation is a family of that type. -/
private noncomputable def ofSigmaFamily (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : Function.Bijective fun k ↦ (F k).1) : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k) :=
  ⟨Equiv.ofBijective _ hF, fun k ↦ (F k).2⟩

@[simp]
private theorem toSigmaFamily_apply (x : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k)) (k : ι) :
    toSigmaFamily x k = ⟨x.1 k, x.2 k⟩ :=
  rfl

@[simp]
private theorem ofSigmaFamily_fst_apply (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : Function.Bijective fun k ↦ (F k).1) (k : ι) : (ofSigmaFamily F hF).1 k = (F k).1 :=
  rfl

/-- The paths of `ofSigmaFamily F hF` are those of `F`, so the weights agree. This is the
second-component apply lemma in the form used below. A bare `(ofSigmaFamily F hF).2 k = (F k).2`
is no use to `rw` or `simp`: the types of its sides agree only definitionally (through the sources
`(ofSigmaFamily F hF).1 k` and `(F k).1`), so rewriting under `Path.weight` leaves a term that is
not type-correct. -/
private theorem prod_weight_ofSigmaFamily [Fintype ι] [CommMonoid R]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (F : ∀ k, Σ s, Path (a s) (b k))
    (hF : Function.Bijective fun k ↦ (F k).1) :
    ∏ k, ((ofSigmaFamily F hF).2 k).weight w = ∏ k, (F k).2.weight w :=
  rfl

private theorem ofSigmaFamily_toSigmaFamily (x : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k))
    (hx : Function.Bijective fun k ↦ (toSigmaFamily x k).1) :
    ofSigmaFamily (toSigmaFamily x) hx = x :=
  -- Both components hold by `rfl`: `Equiv.ofBijective_apply` and `toSigmaFamily_apply` are
  -- definitional, so the permutations agree pointwise and the two path families have the same
  -- type and the same value.
  Sigma.ext (Equiv.ext fun _ ↦ rfl) HEq.rfl

open Classical in
/-- The families of paths that are not vertex-disjoint cancel in the signed sum: the exchange is a
sign-reversing, weight-preserving involution on them. -/
private theorem sum_sign_smul_prod_weight_eq_zero [CommRing R] [Fintype ι] [LinearOrder ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) [∀ s k, Fintype (Path (a s) (b k))] :
    ∑ x ∈ univ.sigma fun σ : Perm ι ↦ {P : ∀ k, Path (a (σ k)) (b k) | ¬IsVertexDisjoint P},
      Perm.sign x.1 • ∏ k, (x.2 k).weight w = 0 := by
  have hs (s k : ι) (p : Path (a s) (b k)) : p.vertices.Nodup := p.vertices_nodup_of_finite
  have hmem (x : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k)) :
      x ∈ univ.sigma (fun σ : Perm ι ↦ {P : ∀ k, Path (a (σ k)) (b k) | ¬IsVertexDisjoint P}) ↔
        ¬Pairwise fun k l ↦ (toSigmaFamily x k).2.vertices.Disjoint
          (toSigmaFamily x l).2.vertices := by
    simp only [mem_sigma, mem_univ, mem_filter, true_and, isVertexDisjoint_iff,
      toSigmaFamily_apply]
  have hbij (x : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k))
      (hx : ¬Pairwise fun k l ↦ (toSigmaFamily x k).2.vertices.Disjoint
        (toSigmaFamily x l).2.vertices) :
      Function.Bijective fun k ↦ (exchange (toSigmaFamily x) hx k).1 := by
    obtain ⟨i, j, -, hsrc⟩ := (isExchange_exchange (toSigmaFamily x) hx).exists_swap
    rw [hsrc]
    exact x.1.bijective.comp (swap i j).bijective
  refine sum_involution (fun x hx ↦ ofSigmaFamily _ (hbij x ((hmem x).1 hx))) ?_ ?_ ?_ ?_
  · intro x hx
    have hE := isExchange_exchange (toSigmaFamily x) ((hmem x).1 hx)
    obtain ⟨i, j, hij, hsrc⟩ := hE.exists_swap
    have hσ : (ofSigmaFamily _ (hbij x ((hmem x).1 hx))).1 = x.1 * swap i j :=
      Equiv.ext fun k ↦ by simpa [Perm.mul_apply] using congrFun hsrc k
    have hw := hE.prod_weight w
    rw [prod_weight_ofSigmaFamily, hw, hσ]
    simp [Perm.sign_mul, Perm.sign_swap hij]
  · intro x hx _ hfix
    obtain ⟨i, j, hij, hsrc⟩ := (isExchange_exchange (toSigmaFamily x) ((hmem x).1 hx)).exists_swap
    have h1 := congrArg (fun y : Σ σ : Perm ι, ∀ k, Path (a (σ k)) (b k) ↦ y.1 i) hfix
    have h2 := congrFun hsrc i
    simp only [ofSigmaFamily_fst_apply, Function.comp_apply, swap_apply_left,
      toSigmaFamily_apply] at h1 h2
    exact hij (x.1.injective (h2.symm.trans h1)).symm
  · intro x hx
    rw [hmem]
    exact ((isExchange_exchange _ ((hmem x).1 hx)).symm hs).not_pairwise
  · intro x hx
    have hE := isExchange_exchange (toSigmaFamily x) ((hmem x).1 hx)
    have hback := (isExchange_exchange (toSigmaFamily (ofSigmaFamily _ (hbij x ((hmem x).1 hx))))
      ((hmem _).1 ((hmem _).2 (hE.symm hs).not_pairwise))).unique hs (hE.symm hs)
    have key (G : ∀ k, Σ s, Path (a s) (b k)) (hG : Function.Bijective fun k ↦ (G k).1)
        (h : G = toSigmaFamily x) : ofSigmaFamily G hG = x := by
      subst h
      exact ofSigmaFamily_toSigmaFamily x hG
    exact key _ _ hback

/-- The Lindström–Gessel–Viennot lemma, for a linearly ordered index type. -/
private theorem det_pathMatrix_of_linearOrder [CommRing R] [Fintype ι] [LinearOrder ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) [∀ i j, Finite (Path (a i) (b j))] :
    (pathMatrix w a b).det = ∑ σ : Perm ι, Perm.sign σ • disjointWeight w (a ∘ σ) b := by
  classical
  let (i j : ι) : Fintype (Path (a i) (b j)) := Fintype.ofFinite _
  have hdet : (pathMatrix w a b).det = ∑ σ : Perm ι,
      ∑ P : ∀ k, Path (a (σ k)) (b k), Perm.sign σ • ∏ k, (P k).weight w := by
    rw [Matrix.det_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    simp_rw [pathMatrix_apply, finsum_eq_sum_of_fintype]
    rw [Fintype.prod_sum, smul_sum]
  have hrhs (σ : Perm ι) : (∑ P : ∀ k, Path (a (σ k)) (b k), Perm.sign σ • ∏ k, (P k).weight w) -
      Perm.sign σ • disjointWeight w (a ∘ σ) b =
      ∑ P : ∀ k, Path (a (σ k)) (b k) with ¬IsVertexDisjoint P,
        Perm.sign σ • ∏ k, (P k).weight w := by
    rw [Function.comp_def, disjointWeight_eq_sum_filter, smul_sum, sub_eq_iff_eq_add',
      sum_filter_add_sum_filter_not]
  rw [hdet, ← sub_eq_zero, ← sum_sub_distrib, sum_congr rfl fun σ _ ↦ hrhs σ, sum_sigma']
  exact sum_sign_smul_prod_weight_eq_zero w

/-- **The Lindström–Gessel–Viennot lemma.** If there are only finitely many paths from each
source `a i` to each sink `b j`, the determinant of the path matrix is the signed sum, over
permutations `σ`, of the total weight of the vertex-disjoint families whose `k`-th path runs
from `a (σ k)` to `b k`. -/
theorem det_pathMatrix [CommRing R] [Fintype ι] [DecidableEq ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) [∀ i j, Finite (Path (a i) (b j))] :
    (pathMatrix w a b).det = ∑ σ : Perm ι, Perm.sign σ • disjointWeight w (a ∘ σ) b := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  convert det_pathMatrix_of_linearOrder w a b

/-- **Crossing paths exclude the permutations other than the identity.** Let the sources `a` and the
sinks `b` be indexed by a finite linear order. Suppose that a path from `a t` to `b i` and a path
from `a s` to `b k` have a common vertex whenever `s < t` and `i < k`. Then for a permutation
`σ ≠ 1` no family of paths from `a (σ k)` to `b k` is vertex-disjoint. -/
theorem not_isVertexDisjoint_of_crossing [Finite ι] [LinearOrder ι]
    (h : ∀ ⦃s t : ι⦄, s < t → ∀ ⦃i k : ι⦄, i < k → ∀ (p : Path (a t) (b i)) (q : Path (a s) (b k)),
      ∃ v ∈ p.vertices, v ∈ q.vertices)
    {σ : Perm ι} (hσ : σ ≠ 1) (P : ∀ k, Path (a (σ k)) (b k)) : ¬IsVertexDisjoint P := fun hP ↦ by
  obtain ⟨i, k, hik, hσ'⟩ := exists_covBy_inversion_of_not_monotone (f := σ)
    fun h ↦ hσ (Perm.eq_one_of_monotone h)
  obtain ⟨v, hv, hv'⟩ := h hσ' hik.lt (P i) (P k)
  exact (isVertexDisjoint_iff P).1 hP hik.ne hv hv'

/-- If only the identity permutation admits vertex-disjoint families, the determinant of the path
matrix is the total weight of the vertex-disjoint families from `a k` to `b k`. -/
theorem det_pathMatrix_eq_disjointWeight [CommRing R] [Fintype ι] [DecidableEq ι]
    (w : ∀ {x y : V}, (x ⟶ y) → R) (a b : ι → V) [∀ i j, Finite (Path (a i) (b j))]
    (h : ∀ σ : Perm ι, σ ≠ 1 → ∀ P : ∀ k, Path (a (σ k)) (b k), ¬IsVertexDisjoint P) :
    (pathMatrix w a b).det = disjointWeight w a b := by
  rw [det_pathMatrix, sum_eq_single (1 : Perm ι)]
  · simp
  · intro σ _ hσ
    have : IsEmpty {P : ∀ k, Path ((a ∘ σ) k) (b k) // IsVertexDisjoint P} :=
      ⟨fun P ↦ h σ hσ P.val P.property⟩
    rw [disjointWeight_def, finsum_of_isEmpty, smul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim

end TauCeti.Quiver
