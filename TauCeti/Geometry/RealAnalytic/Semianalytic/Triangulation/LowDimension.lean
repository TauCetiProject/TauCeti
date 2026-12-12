/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAnalytic.Semianalytic.PartiallySemialgebraic
import TauCeti.Analysis.Analytic.Submanifold.Affine
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Analysis.Convex.SimplicialComplex.Line
import TauCeti.Geometry.RealAnalytic.Semianalytic.Real.Basic

/-!
# Łojasiewicz's triangulation theorem in dimension at most one

Łojasiewicz's triangulation theorem in affine space says that for a locally finite family `(B ν)`
of semianalytic subsets of `ℝⁿ` there are a locally finite simplicial complex `K` with `|K| = ℝⁿ`
and a homeomorphism `τ` of `ℝⁿ` with property (A) (its graph `{(y, x) | y = τ x}` is partially
semialgebraic, with the target as base) mapping every open simplex of `K` analytically
isomorphically onto an analytic submanifold of the same dimension, contained in or disjoint from
each `B ν`. It is proved by induction on `n`, and the dimensions `0` and `1` are handled directly.
This file proves these two cases.

In dimension at most one no homeomorphism is needed. A semianalytic subset of the line has
discrete frontier (`TauCeti.IsSemianalytic.finite_frontier_inter`), so the frontiers of a locally
finite family of semianalytic sets form a set meeting every compact set in finitely many points.
A locally finite triangulation of the line having all these points as vertices
(`TauCeti.exists_simplicialComplex_space_eq_univ_subset_vertices`) is then compatible with every
member of the family: an open simplex is a vertex or an open interval missing all the frontiers
(`TauCeti.exists_simplicialComplex_forall_subset_or_subset_compl_of_finrank_le_one`). With the
identity as `τ`, the open simplices are open intervals or points of `ℝⁿ`, which are analytic
submanifolds, and the graph of the identity is partially semialgebraic
(`TauCeti.exists_affine_semianalytic_triangulation_of_le_one`).

## Main results

* `TauCeti.exists_simplicialComplex_forall_subset_or_subset_compl_of_finrank_le_one`: a locally
  finite family of semianalytic subsets of a real normed space of dimension at most one has a
  compatible locally finite triangulation.
* `TauCeti.exists_affine_semianalytic_triangulation_of_le_one`: Łojasiewicz's triangulation
  theorem in `ℝⁿ` for `n ≤ 1`.

## References

* S. Łojasiewicz, *Triangulation of semi-analytic sets*, Annali della Scuola Normale Superiore di
  Pisa (3) 18 (1964), 449–474, §3, Theorem 1, and §4.
-/

public section

open Set Geometry

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Compatible triangulations in dimension at most one.** A locally finite family `B` of
semianalytic subsets of a real normed space `E` of dimension at most one has a compatible locally
finite triangulation: a geometric simplicial complex with underlying space `E` each of whose open
simplices lies in `B ν` or in its complement, for every `ν`. -/
theorem exists_simplicialComplex_forall_subset_or_subset_compl_of_finrank_le_one
    (hE : Module.finrank ℝ E ≤ 1) {ι : Type*} {B : ι → Set E} (hB : ∀ ν, IsSemianalytic (B ν))
    (hlf : LocallyFinite B) :
    ∃ K : SimplicialComplex ℝ E, K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s : Set E)) ∧
      ∀ s ∈ K.faces, ∀ ν, intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ B ν ∨
        intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ⊆ (B ν)ᶜ := by
  -- Every frontier point of every member becomes a vertex.
  have hS (C : Set E) (hC : IsCompact C) : ((⋃ ν, frontier (B ν)) ∩ C).Finite := by
    refine ((hlf.closure.finite_nonempty_inter_compact hC).biUnion fun ν _ =>
      (hB ν).finite_frontier_inter_of_finrank_le_one hE hC).subset ?_
    rintro x ⟨hx, hxC⟩
    obtain ⟨ν, hν⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨ν, ⟨x, frontier_subset_closure hν, hxC⟩, hν, hxC⟩
  obtain ⟨K, hKs, hKlf, hKS⟩ := exists_simplicialComplex_space_eq_univ_subset_vertices hE hS
  exact ⟨K, hKs, hKlf, fun s hs ν =>
    SimplicialComplex.intrinsicInterior_subset_or_subset_compl_of_frontier_subset_vertices
      ((subset_iUnion (fun ν => frontier (B ν)) ν).trans hKS) hs⟩

/-- **Łojasiewicz's triangulation theorem in dimension at most one.** For `n ≤ 1` and a locally
finite family `B` of semianalytic subsets of `ℝⁿ`, there are a locally finite simplicial complex
`K` in `ℝⁿ` with `|K| = ℝⁿ` and a homeomorphism `τ` of `ℝⁿ` whose graph `{(y, x) | y = τ x}`,
with base the target and fibre the source, is partially semialgebraic, such that `τ` maps every
open simplex of `K` analytically isomorphically onto an analytic submanifold of the same dimension,
contained in or disjoint from each `B ν`. The identity serves as `τ`. -/
theorem exists_affine_semianalytic_triangulation_of_le_one {n : ℕ} (hn : n ≤ 1) {ι : Type*}
    (B : ι → Set (Fin n → ℝ)) (hB : ∀ ν, IsSemianalytic (B ν)) (hlf : LocallyFinite B) :
    ∃ (K : SimplicialComplex ℝ (Fin n → ℝ)) (τ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)),
      K.space = univ ∧
      LocallyFinite (fun s : K.faces => convexHull ℝ (s : Set (Fin n → ℝ))) ∧
      IsPartiallySemialgebraic {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = τ p.2} ∧
      ∀ s ∈ K.faces,
        IsAnalyticSubmanifold (s.card - 1)
            (τ '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) ∧
          AnalyticOnSubmanifold (s.card - 1) τ
            (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) ∧
          AnalyticOnSubmanifold (s.card - 1) τ.symm
            (τ '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) ∧
          ∀ ν, τ '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ⊆ B ν ∨
            τ '' intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ⊆ (B ν)ᶜ := by
  obtain ⟨K, hKs, hKlf, hKB⟩ :=
    exists_simplicialComplex_forall_subset_or_subset_compl_of_finrank_le_one
      (Module.finrank_fin_fun ℝ ▸ hn) hB hlf
  refine ⟨K, Homeomorph.refl _, hKs, hKlf, ?_, fun s hs => ?_⟩
  · have h : {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 = Homeomorph.refl _ p.2} = univ.graphOn id := by
      ext ⟨x, y⟩
      simp
    rw [h]
    exact isSemianalytic_univ.isPartiallySemialgebraic_graphOn analyticOnNhd_id
  · -- The open simplex of `s` is an analytic submanifold of dimension `card s - 1`.
    have hσ : IsAnalyticSubmanifold (s.card - 1)
        (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ)))) := by
      have : Nonempty s := (K.nonempty_of_mem_faces hs).to_subtype
      simpa using (K.indep hs).isAnalyticSubmanifold_intrinsicInterior_convexHull
    simp only [Homeomorph.refl_symm, Homeomorph.refl_apply, id_eq, image_id']
    exact ⟨hσ, analyticOnNhd_id.analyticOnSubmanifold hσ, analyticOnNhd_id.analyticOnSubmanifold hσ,
      hKB s hs⟩

end TauCeti
