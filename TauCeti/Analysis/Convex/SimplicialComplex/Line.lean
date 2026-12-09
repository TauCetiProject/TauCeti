/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.SuccPred.LinearLocallyFinite
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

/-!
# Triangulations of the line with prescribed vertices

A set `S` of points of the real line which meets every compact set in finitely many points need not
itself be the vertex set of a triangulation of the line (it may be empty, or bounded), but it is
contained in the vertex set of a locally finite one: enumerate the points of `S`, together with the
integers, increasingly by `ℤ`, take them as the vertices and the closed intervals between
consecutive points as the edges, and assemble these cells with the relative subdivision lemma
`Geometry.SimplicialComplex.exists_subdivision`. The same holds in every finite-dimensional real
normed space of dimension at most one
(`TauCeti.exists_simplicialComplex_space_eq_univ_subset_vertices`); in dimension zero the single
point is the only vertex.

With the vertices chosen to contain the frontier of a set `B`, every open simplex of such a
triangulation lies inside or outside `B`
(`Geometry.SimplicialComplex.intrinsicInterior_subset_or_subset_compl_of_frontier_subset_vertices`).
This is how the subsets of the line with discrete frontier, such as its semianalytic subsets, are
triangulated compatibly.

## Main results

* `TauCeti.exists_simplicialComplex_space_eq_univ_subset_vertices`: a real normed space of
  dimension at most one has a locally finite triangulation whose vertices contain any prescribed
  set meeting every compact set in finitely many points.
-/

public section

open Set Geometry

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The triangulation of the line with vertices a bi-infinite increasing sequence -/

section Cells

variable {p : ℤ → ℝ}

/-- The cells of the triangulation of the line with vertices `p k`: the points `p k` and the
closed intervals between consecutive points. -/
private def lineCell (p : ℤ → ℝ) : ℤ ⊕ ℤ → Set ℝ :=
  Sum.elim (fun k => {p k}) fun k => Icc (p k) (p (k + 1))

private theorem intrinsicInterior_lineCell (hp : StrictMono p) :
    ∀ i, intrinsicInterior ℝ (lineCell p i) =
      Sum.elim (fun k => {p k}) (fun k => Ioo (p k) (p (k + 1))) i
  | .inl _ => intrinsicInterior_singleton _
  | .inr k => intrinsicInterior_Icc (hp (lt_add_one k))

private theorem locallyFinite_lineCell (hp : StrictMono p) (habove : ∀ x, ∃ k, x < p k)
    (hbelow : ∀ x, ∃ k, p k < x) : LocallyFinite (lineCell p) := by
  intro x
  obtain ⟨k₀, hk₀⟩ := hbelow (x - 1)
  obtain ⟨k₁, hk₁⟩ := habove (x + 1)
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
    (((Set.finite_Icc k₀ k₁).image Sum.inl).union
      ((Set.finite_Icc k₀ k₁).image Sum.inr)).subset ?_⟩
  rintro (k | k) ⟨y, hyP, hy⟩
  · obtain rfl : y = p k := hyP
    exact .inl ⟨k, ⟨(hp.lt_iff_lt.1 (hk₀.trans hy.1)).le,
      (hp.lt_iff_lt.1 (hy.2.trans hk₁)).le⟩, rfl⟩
  · refine .inr ⟨k, ⟨?_, (hp.lt_iff_lt.1 ((hyP.1.trans_lt hy.2).trans hk₁)).le⟩, rfl⟩
    have := hp.lt_iff_lt.1 ((hk₀.trans hy.1).trans_le hyP.2)
    omega

private theorem pairwise_disjoint_intrinsicInterior_lineCell (hp : StrictMono p) :
    Pairwise fun i j =>
      Disjoint (intrinsicInterior ℝ (lineCell p i)) (intrinsicInterior ℝ (lineCell p j)) := by
  rintro (j | j) (k | k) hjk <;>
    simp only [intrinsicInterior_lineCell hp, Sum.elim_inl, Sum.elim_inr]
  · exact disjoint_singleton.2 (hp.injective.ne fun h => hjk (h ▸ rfl))
  · refine disjoint_singleton_left.2 fun h => ?_
    have h₁ := hp.lt_iff_lt.1 h.1
    have h₂ := hp.lt_iff_lt.1 h.2
    omega
  · refine disjoint_singleton_right.2 fun h => ?_
    have h₁ := hp.lt_iff_lt.1 h.1
    have h₂ := hp.lt_iff_lt.1 h.2
    omega
  · have hjk' : j ≠ k := fun h => hjk (h ▸ rfl)
    rcases hjk'.lt_or_gt with h | h
    · exact disjoint_left.2 fun y hy hy' =>
        (hy.2.trans_le (hp.monotone (Int.add_one_le_iff.2 h))).not_gt hy'.1
    · exact disjoint_left.2 fun y hy hy' =>
        (hy'.2.trans_le (hp.monotone (Int.add_one_le_iff.2 h))).not_gt hy.1

private theorem intrinsicFrontier_lineCell_subset (hp : StrictMono p) :
    ∀ i, intrinsicFrontier ℝ (lineCell p i) ⊆
      ⋃ (j) (_ : j ≠ i ∧ lineCell p j ⊆ lineCell p i), lineCell p j
  | .inl k => by simp [lineCell]
  | .inr k => by
    have hk : p k < p (k + 1) := hp (lt_add_one k)
    simp only [lineCell, Sum.elim_inr]
    rw [← isClosed_Icc.sdiff_intrinsicInterior, intrinsicInterior_Icc hk, Icc_sdiff_Ioo_same hk.le]
    rintro y (rfl | rfl)
    · exact mem_iUnion₂.2 ⟨.inl k, ⟨Sum.inl_ne_inr,
        singleton_subset_iff.2 (left_mem_Icc.2 hk.le)⟩, rfl⟩
    · exact mem_iUnion₂.2 ⟨.inl (k + 1), ⟨Sum.inl_ne_inr,
        singleton_subset_iff.2 (right_mem_Icc.2 hk.le)⟩, rfl⟩

private theorem iUnion_lineCell (hp : StrictMono p) (habove : ∀ x, ∃ k, x < p k)
    (hbelow : ∀ x, ∃ k, p k < x) : ⋃ i, lineCell p i = univ := by
  refine eq_univ_of_forall fun x => ?_
  -- `x` lies between the last point `p k ≤ x` and the next one.
  obtain ⟨k₀, hk₀⟩ := hbelow x
  obtain ⟨k₁, hk₁⟩ := habove x
  obtain ⟨k, hk, hkmax⟩ := Int.exists_greatest_of_bdd (P := fun k => p k ≤ x)
    ⟨k₁, fun z hz => (hp.lt_iff_lt.1 (hz.trans_lt hk₁)).le⟩ ⟨k₀, hk₀.le⟩
  exact mem_iUnion.2 ⟨.inr k, hk, not_lt.1 fun h => (lt_add_one k).not_ge (hkmax _ h.le)⟩

/-- The real line has a locally finite triangulation whose vertices are the terms of a strictly
increasing sequence `p : ℤ → ℝ` unbounded in both directions, with an edge between consecutive
terms. -/
private theorem exists_simplicialComplex_real_of_strictMono (hp : StrictMono p)
    (habove : ∀ x, ∃ k, x < p k) (hbelow : ∀ x, ∃ k, p k < x) :
    ∃ K : SimplicialComplex ℝ ℝ, K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s : Set ℝ)) ∧ range p ⊆ K.vertices := by
  have hq : ∀ i, Sum.elim p (fun k => (p k + p (k + 1)) / 2) i ∈ intrinsicInterior ℝ (lineCell p i)
    | .inl k => by simp [intrinsicInterior_lineCell hp]
    | .inr k => by
      simp only [intrinsicInterior_lineCell hp, Sum.elim_inr, mem_Ioo]
      constructor <;> linarith [hp (lt_add_one k)]
  obtain ⟨K, hKs, hKP, -, hKlf⟩ := SimplicialComplex.exists_subdivision (lineCell p)
    (fun | .inl _ => isCompact_singleton | .inr _ => isCompact_Icc)
    (fun | .inl _ => convex_singleton _ | .inr _ => convex_Icc _ _) _ hq
    (locallyFinite_lineCell hp habove hbelow) (pairwise_disjoint_intrinsicInterior_lineCell hp)
    (intrinsicFrontier_lineCell_subset hp)
  refine ⟨K, hKs.trans (iUnion_lineCell hp habove hbelow), hKlf, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact SimplicialComplex.mem_space_restrict_singleton.1 ((hKP (.inl k)).1.symm ▸ rfl)

end Cells

/-- The real line has a locally finite triangulation whose vertices contain any prescribed set
meeting every compact set in finitely many points. -/
private theorem exists_simplicialComplex_real {S : Set ℝ}
    (hS : ∀ C, IsCompact C → (S ∩ C).Finite) :
    ∃ K : SimplicialComplex ℝ ℝ, K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s : Set ℝ)) ∧ S ⊆ K.vertices := by
  -- Enumerate the prescribed points together with the integers increasingly by `ℤ`.
  set T := S ∪ range ((↑) : ℤ → ℝ)
  have hTint (k : ℤ) : (k : ℝ) ∈ T := .inr ⟨k, rfl⟩
  have hTfin (a b : ℝ) : (T ∩ Icc a b).Finite := by
    rw [union_inter_distrib_right]
    refine (hS _ isCompact_Icc).union (((Set.finite_Icc ⌊a⌋ ⌈b⌉).image ((↑) : ℤ → ℝ)).subset ?_)
    rintro _ ⟨⟨k, rfl⟩, ha, hb⟩
    exact ⟨k, ⟨Int.cast_le.1 ((Int.floor_le a).trans ha), Int.cast_le.1 (hb.trans (Int.le_ceil b))⟩,
      rfl⟩
  let _ : LocallyFiniteOrder T := LocallyFiniteOrder.ofFiniteIcc fun a b =>
    ((hTfin a b).preimage Subtype.val_injective.injOn).subset fun t ht => ⟨t.property, ht⟩
  let _ : SuccOrder T := LinearLocallyFiniteOrder.succOrder T
  let _ : PredOrder T := LinearLocallyFiniteOrder.predOrder T
  have _ : NoMaxOrder T := ⟨fun t => ⟨⟨_, hTint (⌈(t : ℝ)⌉ + 1)⟩, by
    rw [← Subtype.coe_lt_coe, Subtype.coe_mk]
    push_cast
    linarith [Int.le_ceil (t : ℝ)]⟩⟩
  have _ : NoMinOrder T := ⟨fun t => ⟨⟨_, hTint (⌊(t : ℝ)⌋ - 1)⟩, by
    rw [← Subtype.coe_lt_coe, Subtype.coe_mk]
    push_cast
    linarith [Int.floor_le (t : ℝ)]⟩⟩
  have _ : Nonempty T := ⟨⟨_, hTint 0⟩⟩
  let e : T ≃o ℤ := orderIsoIntOfLinearSuccPredArch
  have hTp {t : ℝ} (ht : t ∈ T) : ∃ k, (e.symm k : ℝ) = t := ⟨e ⟨t, ht⟩, by simp⟩
  obtain ⟨K, hKs, hKlf, hKv⟩ := exists_simplicialComplex_real_of_strictMono
    (p := fun k => (e.symm k : ℝ)) (fun j k h => e.symm.strictMono h)
    (fun x => (hTp (hTint (⌈x⌉ + 1))).imp fun k hk => by
      rw [hk]; push_cast; linarith [Int.le_ceil x])
    (fun x => (hTp (hTint (⌊x⌋ - 1))).imp fun k hk => by
      rw [hk]; push_cast; linarith [Int.floor_le x])
  exact ⟨K, hKs, hKlf, fun x hx => hKv ((hTp (.inl hx)).imp fun _ => id)⟩

/-- **Triangulations of the line with prescribed vertices.** A real normed space `E` of dimension
at most one has a locally finite triangulation, a geometric simplicial complex with underlying
space `E`, whose vertices contain any prescribed set `S` meeting every compact set in finitely many
points. -/
theorem exists_simplicialComplex_space_eq_univ_subset_vertices [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E ≤ 1) {S : Set E} (hS : ∀ C, IsCompact C → (S ∩ C).Finite) :
    ∃ K : SimplicialComplex ℝ E, K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s : Set E)) ∧ S ⊆ K.vertices := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hE with h | h
  · -- In dimension zero, the single point is the only vertex.
    have h0 (x : E) : x = 0 := finrank_zero_iff_forall_zero.1 h x
    obtain ⟨K, hKs, hKP, -, hKlf⟩ := SimplicialComplex.exists_subdivision
      (fun _ : Unit => ({0} : Set E))
      (fun _ => isCompact_singleton) (fun _ => convex_singleton _) (fun _ => 0)
      (fun _ => by simp) (locallyFinite_of_finite _) (Subsingleton.pairwise)
      (fun _ => by simp)
    refine ⟨K, eq_univ_of_forall fun x => ?_, hKlf, fun x _ => ?_⟩
    · simp [hKs, h0 x]
    · rw [h0 x]
      exact SimplicialComplex.mem_space_restrict_singleton.1 ((hKP ()).1.symm ▸ rfl)
  · -- In dimension one, transport a triangulation of the real line by a linear isomorphism.
    let e : ℝ ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [h, Module.finrank_self])
    obtain ⟨K, hKs, hKlf, hKS⟩ := exists_simplicialComplex_real (S := e ⁻¹' S) fun C hC =>
      ((hS _ (hC.image e.continuous)).preimage e.injective.injOn).subset
        fun x hx => ⟨hx.1, x, hx.2, rfl⟩
    let K' := K.map e e.injective.injOn fun _ _ =>
      ⟨(e : ℝ →L[ℝ] E).toLinearMap.toAffineMap, fun _ _ => rfl⟩
    refine ⟨K', ?_, ?_, fun y hy => ?_⟩
    · rw [SimplicialComplex.space_map, hKs, image_univ_of_surjective e.surjective]
    · intro y
      obtain ⟨V, hV, hVfin⟩ := hKlf (e.symm y)
      refine ⟨e.symm ⁻¹' V, e.symm.continuous.continuousAt.preimage_mem_nhds hV,
        (hVfin.image fun s : K.faces =>
          (⟨s.val.image e, SimplicialComplex.image_mem_map_faces s.property⟩ : K'.faces)).subset ?_⟩
      rintro ⟨t, ht⟩ ⟨z, hzt, hzV⟩
      obtain ⟨s, hs, hst⟩ := SimplicialComplex.mem_map_faces.1 ht
      have hst' : s.image e = t := Finset.coe_injective (by rw [Finset.coe_image, hst])
      subst hst'
      have himg : e '' convexHull ℝ (s : Set ℝ) = convexHull ℝ (e '' s) :=
        (e : ℝ →ₗ[ℝ] E).image_convexHull s
      simp only [Finset.coe_image, ← himg] at hzt
      obtain ⟨w, hw, rfl⟩ := hzt
      exact ⟨⟨s, hs⟩, ⟨w, hw, by simpa using hzV⟩, rfl⟩
    · have hface := SimplicialComplex.image_mem_map_faces (f := e) (hf := e.injective.injOn)
        (haff := fun _ _ => ⟨(e : ℝ →L[ℝ] E).toLinearMap.toAffineMap, fun _ _ => rfl⟩)
        (hKS (show e.symm y ∈ e ⁻¹' S by simpa using hy))
      rw [SimplicialComplex.mem_vertices]
      simpa only [Finset.image_singleton, e.apply_symm_apply] using hface

end TauCeti
