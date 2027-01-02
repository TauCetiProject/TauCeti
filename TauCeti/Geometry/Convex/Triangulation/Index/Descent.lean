/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.Triangulation.Index.Class
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.Triangulation.BoxSupport
import TauCeti.Geometry.Convex.Triangulation.Carrier
import TauCeti.Geometry.Convex.Triangulation.Cells
import TauCeti.Geometry.Convex.Triangulation.Index.Reduction
import TauCeti.Geometry.Convex.Triangulation.Pure
import TauCeti.Geometry.Convex.Triangulation.Refinement
import TauCeti.Geometry.Convex.Triangulation.VertexOrder
import TauCeti.LinearAlgebra.AffineSpace.Pointwise

/-!
# Unimodular triangulations of dilated lattice polytopes

Let `L` be a lattice in a real vector space. In dimension three and more there are lattice polytopes
without a unimodular triangulation, that is, one into simplices whose edge vectors generate all
lattice vectors parallel to them. This file proves that every lattice polytope has a positive dilate
`c • P` with such a triangulation, and then so has every multiple of this dilate. Here `L` need not
span the vector space, and `P` need not be full-dimensional.

The simplices of a lattice triangulation have a positive index (`Submodule.latticeIndex`), which is
`1` exactly for the unimodular ones, and the triangulation is refined, after dilation, until all
indices are `1`. Let `d` be the dimension of `P`, let `V > 1` be the largest index, and let `c > 0`
be divisible by `1, …, d + 1`, such as `(d + 1)!`. One refinement of the dilate by `c`
(`Submodule.IsLatticeTriangulation.exists_latticeIndex_lt`) removes an A-equivalence class of
`d`-dimensional simplices of index `V` and adds none. There are finitely many classes, so after
finitely many dilations by `c` all indices of `d`-dimensional simplices are smaller than `V`, and
with them all indices, because each simplex is a face of a `d`-dimensional one. If `V` is a prime
number, a single refinement is enough.

The refinements stay inside the dilates of the simplices of the given triangulation. So
`Submodule.IsLatticeTriangulation.exists_pow_latticeIndex_eq_one` also applies to a triangulation
that is part of the data.

## Main statements

* `Submodule.IsLatticeTriangulation.exists_latticeIndex_lt_of_prime`: if all indices are at most a
  prime number `V`, every dilate by a common multiple of `1, …, d + 1` has a refinement with all
  indices smaller than `V`.
* `Submodule.IsLatticeTriangulation.exists_pow_latticeIndex_eq_one`: for every common
  multiple `c` of `1, …, d + 1`, the dilate by some power of `c` has a unimodular refinement.
* `Submodule.IsLatticePolytope.exists_forall_exists_latticeIndex_eq_one`: every lattice polytope has
  a positive dilate all of whose multiples have unimodular triangulations.

The theorem of Knudsen, Mumford and Waterman also says that the triangulations can be chosen
regular. This is not proved here.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Theorems 4.1,
  4.8 and 4.19 and Corollary 4.23.
* G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal embeddings I*, Lecture Notes in
  Math. 339, Springer (1973), Chapter III.
-/

public section

open Finset Geometry Module TauCeti TauCeti.TopologicalCombinatorics
open scoped Nat Pointwise

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}
  {K : SimplicialComplex ℝ E} {n c V : ℕ} {w : Fin n → E}

namespace IsLatticeTriangulation

/-- The refinement of `Submodule.IsLatticeTriangulation.exists_latticeIndex_lt` in the form in which
the comparison of indices in `Submodule.latticeIndex_lt_of_refinement` and
`Submodule.indexClasses_ssubset_of_refinement` uses it. -/
private theorem exists_refinement [DecidableEq E] [L.IsLattice ℝ]
    (hK : L.IsLatticeTriangulation K P) (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hc : 0 < c) (hdc : ∀ k : ℕ, 0 < k → k ≤ finrank ℝ (vectorSpan ℝ P) + 1 → k ∣ c)
    {T : Set (Finset E)} (hTK : T ⊆ K.faces)
    (hbox : ∀ F ∈ T, ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧
      ∀ x ∈ F, ∀ j : ℤ, a x ≠ j)
    (hT : T.Pairwise fun F G ↦ F ∪ G ∉ K.faces) :
    ∃ (K' : SimplicialComplex ℝ E) (ω : E → ℝ), L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ K.faces, ∀ t ∈ K'.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
        (K'.vertices ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω t) ∧
      (∀ s ∈ K.faces, #s = finrank ℝ (vectorSpan ℝ P) + 1 → (∃ F ∈ T, F ⊆ s) →
        ∀ t ∈ K'.faces, #t = finrank ℝ (vectorSpan ℝ P) + 1 →
          (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
            L.latticeIndex t < L.latticeIndex s) ∧
      ∀ v ∈ K.orderedSimplices w (finrank ℝ (vectorSpan ℝ P)),
        (∀ F ∈ T, ¬F ⊆ univ.image v) → ∀ t ∈ K'.faces,
          #t = finrank ℝ (vectorSpan ℝ P) + 1 →
            (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (Set.range v) →
              ∃ a ∈ kuhnCells (finrank ℝ (vectorSpan ℝ P)) c,
                t = (kuhnCellVertices a).image fun x ↦ ∑ i, x i • v i := by
  obtain ⟨K', ω, hK', hsub, hlow, hcell, hlt⟩ := hK.exists_latticeIndex_lt hw hbox hT
    fun F hF ↦ hdc _ (card_pos.2 (K.nonempty_of_mem_faces (hTK hF)))
      (hK.card_le_finrank_vectorSpan_add_one (hTK hF))
  exact ⟨K', ω, hK', hsub, hlow,
    fun s hs hcs hF t ht hct ↦ hlt s hs hF t ht (hct.trans hcs.symm),
    fun v hv hvT t ht hct htv ↦ SimplicialComplex.exists_mem_kuhnCells_eq_image hc
      (hcell _ v hv hvT) ht htv hct.ge⟩

/-- The dilate of `P` by `0` has a unimodular lattice triangulation, whose faces lie in the dilates
by `0` of faces of `K` and are lower faces of its vertices there. -/
private theorem exists_zero_smul [L.IsLattice ℝ] (hK : L.IsLatticeTriangulation K P) :
    ∃ (K' : SimplicialComplex ℝ E) (ω : E → ℝ), L.IsLatticeTriangulation K' (((0 : ℕ) : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ ((0 : ℕ) : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ K.faces, ∀ t ∈ K'.faces, (t : Set E) ⊆ ((0 : ℕ) : ℝ) • convexHull ℝ (s : Set E) →
        (K'.vertices ∩ ((0 : ℕ) : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω t) ∧
      ∀ t ∈ K'.faces, L.latticeIndex t = 1 := by
  classical
  obtain ⟨K', ω, hK', hsub, hlow, -⟩ := hK.exists_latticeIndex_lt (c := 0) (T := ∅)
    (w := Fin.elim0) (fun i ↦ i.elim0) (by simp) (Set.pairwise_empty _) (by simp)
  refine ⟨K', ω, hK', hsub, hlow, fun t ht ↦ ?_⟩
  obtain ⟨s, -, hts⟩ := hsub t ht
  rw [Nat.cast_zero] at hts
  exact L.latticeIndex_eq_one_of_subsingleton t
    (Set.subsingleton_singleton.anti (hts.trans (Set.zero_smul_set_subset _)))

/-- **Removing a class of simplices of maximal index.** Let `K` be a lattice triangulation of a
convex set `P` of dimension `d`, whose vertices are listed by `w` without repetition. Let all
indices be at most `V ≠ 1`, and let some simplex with `d + 1` vertices have index `V`. For every
positive common multiple `c` of `1, …, d + 1`, the dilate `c • P` has a lattice triangulation `K'`,
with vertices listed by some `w'`, whose faces lie in the dilates of faces of `K`, whose indices are
at most `V`, and in which the simplices with `d + 1` vertices and index `V` form fewer A-equivalence
classes than in `K`. -/
private theorem exists_indexClasses_ssubset [DecidableEq E] [L.IsLattice ℝ]
    (hK : L.IsLatticeTriangulation K P) (hP : Convex ℝ P) (hw : Set.InjOn w (w ⁻¹' K.vertices))
    (hwK : K.vertices ⊆ Set.range w) (hV : V ≠ 1) (hle : ∀ s ∈ K.faces, L.latticeIndex s ≤ V)
    (hne : (L.indexClasses K w (finrank ℝ (vectorSpan ℝ P)) V).Nonempty)
    (hc : 0 < c) (hdc : ∀ k : ℕ, 0 < k → k ≤ finrank ℝ (vectorSpan ℝ P) + 1 → k ∣ c) :
    ∃ (K' : SimplicialComplex ℝ E) (n' : ℕ) (w' : Fin n' → E),
      L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ t ∈ K'.faces, L.latticeIndex t ≤ V) ∧ w'.Injective ∧ Set.range w' = K'.vertices ∧
      L.indexClasses K' w' (finrank ℝ (vectorSpan ℝ P)) V ⊂
        L.indexClasses K w (finrank ℝ (vectorSpan ℝ P)) V := by
  obtain ⟨_, hq⟩ := hne
  obtain ⟨r, hr, hrV, -⟩ := mem_indexClasses.1 hq
  obtain ⟨T, hTK, hbox, hpair, hT⟩ := exists_subset_faces_of_latticeIndex_ne_one
    hK.vertices_subset (SimplicialComplex.affineIndependent_of_mem_orderedSimplices hr)
    (hrV.trans_ne hV)
  obtain ⟨K', -, hK', hsub, -, hlt, hcell⟩ := hK.exists_refinement hw hc hdc hTK hbox hpair
  -- List the vertices of `K'` along the canonical cells.
  obtain ⟨n', w', hw', hwK', hanti⟩ := K.exists_range_eq_forall_kuhnVertex_lt hw c
    (SimplicialComplex.finite_vertices hK'.finite_faces)
  have hdim (s) (hs : s ∈ K.faces) := hK.card_le_finrank_vectorSpan_add_one hs
  have hspan (s) (hs : s ∈ K.faces) (_ : #s = finrank ℝ (vectorSpan ℝ P) + 1) := hK.vectorSpan_le hs
  have hle' (s) (hs : s ∈ K.faces) (_ : #s = finrank ℝ (vectorSpan ℝ P) + 1) := hle s hs
  refine ⟨K', n', w', hK', hsub, fun t ht ↦ Nat.lt_succ_iff.1 <|
    (hK'.forall_latticeIndex_lt_iff (hP.smul _)).2 (fun t ht hct ↦ Nat.lt_succ_iff.2 ?_) t ht,
    hw', hwK', ?_⟩
  · rw [(Nat.cast_ne_zero.2 hc.ne').isUnit.vectorSpan_smul] at hct
    exact latticeIndex_le_of_refinement hwK hdim hsub hlt hcell hspan hle' ht hct
  · refine indexClasses_ssubset_of_refinement hwK hdim hsub hlt hcell hspan hle' hr hrV
      (fun v hv hrv ↦ hT v hrv (SimplicialComplex.image_mem_faces_of_mem_orderedSimplices hv)) ?_
    intro v hv _ _ a ha i j hij p q hp hq
    obtain ⟨-, hvK, e, he, rfl⟩ := SimplicialComplex.mem_orderedSimplices.1 hv
    exact hanti _ hvK _ e he (fun j ↦ mem_image_of_mem _ (mem_univ j)) a ha i j hij p q hp hq

/-- **Index reduction, the prime case.** Let `K` be a lattice triangulation of a convex set `P` of
dimension `d` with all indices at most a prime number `V`. For every common multiple `c` of
`1, …, d + 1`, such as `(d + 1)!`, the dilate `c • P` has a lattice triangulation `K'` with all
indices smaller than `V`, each of whose faces lies in the dilate `c • conv s` of a face `s` of `K`.
For some heights `ω`, the faces of `K'` in the dilate of a face `s` of `K` are lower faces of the
vertices of `K'` in this dilate. -/
theorem exists_latticeIndex_lt_of_prime [L.IsLattice ℝ] (hK : L.IsLatticeTriangulation K P)
    (hP : Convex ℝ P) (hV : V.Prime) (hle : ∀ s ∈ K.faces, L.latticeIndex s ≤ V)
    (hdc : ∀ k : ℕ, 0 < k → k ≤ finrank ℝ (vectorSpan ℝ P) + 1 → k ∣ c) :
    ∃ (K' : SimplicialComplex ℝ E) (ω : E → ℝ), L.IsLatticeTriangulation K' ((c : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E)) ∧
      (∀ s ∈ K.faces, ∀ t ∈ K'.faces, (t : Set E) ⊆ (c : ℝ) • convexHull ℝ (s : Set E) →
        (K'.vertices ∩ (c : ℝ) • convexHull ℝ (s : Set E)).IsLowerFace ω t) ∧
      ∀ t ∈ K'.faces, L.latticeIndex t < V := by
  classical
  obtain rfl | hc := c.eq_zero_or_pos
  · obtain ⟨K', ω, hK', hsub, hlow, h⟩ := hK.exists_zero_smul
    exact ⟨K', ω, hK', hsub, hlow, fun t ht ↦ (h t ht).trans_lt hV.one_lt⟩
  obtain ⟨n, w, hw, hwK⟩ := (SimplicialComplex.finite_vertices hK.finite_faces).fin_param
  obtain ⟨T, hTK, hbox, hpair, hT⟩ :=
    exists_subset_faces_latticeIndex_eq_iff_of_prime hK.vertices_subset hV hle
  obtain ⟨K', ω, hK', hsub, hlow, hlt, hcell⟩ :=
    hK.exists_refinement hw.injOn hc hdc hTK hbox hpair
  refine ⟨K', ω, hK', hsub, hlow, (hK'.forall_latticeIndex_lt_iff (hP.smul _)).2
    fun t ht hct ↦ ?_⟩
  rw [(Nat.cast_ne_zero.2 hc.ne').isUnit.vectorSpan_smul] at hct
  exact latticeIndex_lt_of_refinement hwK.superset
    (fun s hs ↦ hK.card_le_finrank_vectorSpan_add_one hs) hsub hlt hcell
    (fun s hs _ ↦ hK.vectorSpan_le hs) (fun s hs _ ↦ hle s hs) (fun s hs _ ↦ (hT s hs).1) ht hct

/-- **Index reduction.** Let `K` be a lattice triangulation of a convex set `P` of dimension `d`
with all indices at most `V ≠ 1`, and let `c` be a positive common multiple of `1, …, d + 1`. Then
for some power `c ^ N` the dilate `c ^ N • P` has a lattice triangulation with all indices smaller
than `V`, each of whose faces lies in the dilate `c ^ N • conv s` of a face `s` of `K`. -/
private theorem exists_pow_latticeIndex_lt [L.IsLattice ℝ] (hK : L.IsLatticeTriangulation K P)
    (hP : Convex ℝ P) (hV : V ≠ 1) (hle : ∀ s ∈ K.faces, L.latticeIndex s ≤ V)
    (hc : 0 < c) (hdc : ∀ k : ℕ, 0 < k → k ≤ finrank ℝ (vectorSpan ℝ P) + 1 → k ∣ c) :
    ∃ (N : ℕ) (K' : SimplicialComplex ℝ E),
      L.IsLatticeTriangulation K' (((c ^ N : ℕ) : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces,
        (t : Set E) ⊆ ((c ^ N : ℕ) : ℝ) • convexHull ℝ (s : Set E)) ∧
      ∀ t ∈ K'.faces, L.latticeIndex t < V := by
  classical
  obtain ⟨n, w, hw, hwK⟩ := (SimplicialComplex.finite_vertices hK.finite_faces).fin_param
  replace hw : Set.InjOn w (w ⁻¹' K.vertices) := hw.injOn
  replace hwK : K.vertices ⊆ Set.range w := hwK.superset
  -- Induct on the number of A-equivalence classes of simplices of index `V`.
  induction hk : (L.indexClasses K w (finrank ℝ (vectorSpan ℝ P)) V).ncard using
    Nat.strong_induction_on generalizing K P n w with
  | _ k ih =>
  obtain h | h := (L.indexClasses K w (finrank ℝ (vectorSpan ℝ P)) V).eq_empty_or_nonempty
  · refine ⟨0, K, by simpa using hK, fun t ht ↦ ⟨t, ht, by simpa using subset_convexHull ℝ _⟩,
      (hK.forall_latticeIndex_lt_iff hP).2 fun s hs hcs ↦ (hle s hs).lt_of_ne ?_⟩
    exact (indexClasses_eq_empty_iff hwK).1 h s hs hcs
  · obtain ⟨K₁, n₁, w₁, hK₁, hsub₁, hle₁, hw₁, hwK₁, hlt⟩ :=
      hK.exists_indexClasses_ssubset hP hw hwK hV hle h hc hdc
    have hd : vectorSpan ℝ ((c : ℝ) • P) = vectorSpan ℝ P :=
      (Nat.cast_ne_zero.2 hc.ne').isUnit.vectorSpan_smul P
    obtain ⟨N, K', hK', hsub, hlt'⟩ := ih _
      (hk ▸ Set.ncard_lt_ncard hlt finite_indexClasses) hK₁ (hP.smul _) hle₁
      (hd.symm ▸ hdc) n₁ w₁ hw₁.injOn hwK₁.superset (by rw [hd])
    refine ⟨N + 1, K', ?_, ?_, hlt'⟩
    · rwa [pow_succ, Nat.cast_mul, mul_smul]
    · rw [pow_succ', Nat.cast_mul]
      exact SimplicialComplex.exists_subset_mul_smul_convexHull hsub₁ hsub

/-- **Unimodular refinements of dilated triangulations.** Let `K` be a lattice triangulation of a
convex set `P` of dimension `d`, and let `c` be a common multiple of `1, …, d + 1`, such as
`(d + 1)!`. Then for some power `c ^ N` the dilate `c ^ N • P` has a unimodular lattice
triangulation, that is, one with all indices equal to `1`, each of whose faces lies in the dilate
`c ^ N • conv s` of a face `s` of `K`. -/
theorem exists_pow_latticeIndex_eq_one [L.IsLattice ℝ] (hK : L.IsLatticeTriangulation K P)
    (hP : Convex ℝ P) (hdc : ∀ k : ℕ, 0 < k → k ≤ finrank ℝ (vectorSpan ℝ P) + 1 → k ∣ c) :
    ∃ (N : ℕ) (K' : SimplicialComplex ℝ E),
      L.IsLatticeTriangulation K' (((c ^ N : ℕ) : ℝ) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces,
        (t : Set E) ⊆ ((c ^ N : ℕ) : ℝ) • convexHull ℝ (s : Set E)) ∧
      ∀ t ∈ K'.faces, L.latticeIndex t = 1 := by
  obtain rfl | hc := c.eq_zero_or_pos
  · obtain ⟨K', -, hK', hsub, -, h⟩ := hK.exists_zero_smul
    exact ⟨1, K', by rwa [pow_one], by rwa [pow_one], h⟩
  obtain ⟨V, hV⟩ : ∃ V, ∀ s ∈ K.faces, L.latticeIndex s ≤ V :=
    ⟨hK.finite_faces.toFinset.sup fun s ↦ L.latticeIndex s,
      fun _ hs ↦ le_sup (f := fun s ↦ L.latticeIndex s) (hK.finite_faces.mem_toFinset.2 hs)⟩
  -- Lower the bound `V` until it is at most `1`.
  induction V using Nat.strong_induction_on generalizing K P with
  | _ V ih =>
  obtain hV₁ | hV₁ := le_or_gt V 1
  · exact ⟨0, K, by simpa using hK, fun t ht ↦ ⟨t, ht, by simpa using subset_convexHull ℝ _⟩,
      fun t ht ↦ ((hV t ht).trans hV₁).antisymm (L.latticeIndex_ne_zero t (hK.coe_subset ht)).pos⟩
  · obtain ⟨N₁, K₁, hK₁, hsub₁, hlt⟩ :=
      hK.exists_pow_latticeIndex_lt hP hV₁.ne' hV hc hdc
    have hd : vectorSpan ℝ (((c ^ N₁ : ℕ) : ℝ) • P) = vectorSpan ℝ P :=
      (Nat.cast_ne_zero.2 (pow_pos hc N₁).ne').isUnit.vectorSpan_smul P
    obtain ⟨N, K', hK', hsub, h⟩ := ih (V - 1) (by omega) hK₁ (hP.smul _)
      (hd.symm ▸ hdc) fun t ht ↦ Nat.le_sub_one_of_lt (hlt t ht)
    refine ⟨N₁ + N, K', ?_, ?_, h⟩
    · rwa [add_comm, pow_add, Nat.cast_mul, mul_smul]
    · rw [pow_add, Nat.cast_mul]
      exact SimplicialComplex.exists_subset_mul_smul_convexHull hsub₁ hsub

end IsLatticeTriangulation

/-- **Unimodular triangulations of dilated lattice polytopes.** For every lattice polytope `P` there
is a positive number `c` such that the dilate of `P` by every multiple of `c` has a unimodular
lattice triangulation, that is, one with all indices equal to `1`. -/
theorem IsLatticePolytope.exists_forall_exists_latticeIndex_eq_one [L.IsLattice ℝ]
    (hP : L.IsLatticePolytope ℝ P) :
    ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∃ K : SimplicialComplex ℝ E,
      L.IsLatticeTriangulation K (((c * m : ℕ) : ℝ) • P) ∧ ∀ s ∈ K.faces, L.latticeIndex s = 1 := by
  classical
  obtain ⟨K₀, hK₀, -⟩ := hP.exists_isRegular_vertices_eq
  obtain ⟨N, K, hK, -, h⟩ := hK₀.exists_pow_latticeIndex_eq_one hP.convex
    (c := (finrank ℝ (vectorSpan ℝ P) + 1)!) fun _ ↦ Nat.dvd_factorial
  refine ⟨(finrank ℝ (vectorSpan ℝ P) + 1)! ^ N, by positivity, fun m ↦ ?_⟩
  obtain rfl | hm := m.eq_zero_or_pos
  · obtain ⟨K', -, hK', -, -, h'⟩ := hK₀.exists_zero_smul
    exact ⟨K', by rwa [mul_zero], h'⟩
  -- List the vertices of `K`, and the point `0` so that the list is not empty.
  obtain ⟨n, w, hw⟩ :=
    ((SimplicialComplex.finite_vertices hK.finite_faces).insert (0 : E)).fin_embedding
  obtain _ | n := n
  · obtain ⟨i, -⟩ := hw.superset (Set.mem_insert 0 _)
    exact i.elim0
  have hwK : K.vertices ⊆ Set.range w := (Set.subset_insert _ _).trans hw.superset
  refine ⟨K.canonicalRefinement w m, ?_, fun s hs ↦
    latticeIndex_eq_one_of_mem_faces_canonicalRefinement hK.vertices_subset h hs⟩
  rw [mul_comm, Nat.cast_mul, mul_smul]
  exact hK.canonicalRefinement hwK hm

end Submodule
