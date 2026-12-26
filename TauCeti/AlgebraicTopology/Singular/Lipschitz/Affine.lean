/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.FullSimplex
public import TauCeti.AlgebraicTopology.Singular.Subdivision.Subcomplex

/-!
# Affine restrictions of Lipschitz singular simplices

A continuous simplex that is Lipschitz in Euclidean barycentric coordinates remains Lipschitz
after precomposition by the affine map determined by any finite tuple of simplex points.
-/

public section

open CategoryTheory Convexity Set
open scoped Simplicial

namespace TauCeti.TopCat

open _root_.TopCat

variable {Y : Type*} [PseudoEMetricSpace Y] {m n : ℕ}

/-- The affine restriction of a native Lipschitz singular simplex to the tuple of points `v`. -/
noncomputable def lipschitzSimplexCompAffine
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    (lipschitzSingularSubcomplex Y).obj (.op ⦋m⦌) := by
  let e := (of Y).toSSetObjEquiv (.op ⦋m⦌)
  let f := ((of Y).toSSetObjEquiv (.op ⦋n⦌) σ.val).comp
    (StdSimplex.continuousAffineMapMk v)
  refine ⟨e.symm f, (mem_lipschitzSingularSubcomplex_iff Y _).2 ?_⟩
  rw [e.apply_symm_apply]
  have h := (mem_lipschitzSingularSubcomplex_iff Y _).1 σ.property
  have hf : ⇑f = fun x ↦
      ((of Y).toSSetObjEquiv (.op ⦋n⦌) σ.val) (StdSimplex.affineMapMk v x) := by
    funext x
    simp only [f, ContinuousMap.comp_apply, StdSimplex.continuousAffineMapMk_apply]
  rw [hf]
  exact h.comp_affineMapMk v

/-- Forgetting the affine restriction to an ordinary simplex gives the corresponding composite. -/
@[simp]
theorem toSSetObjEquiv_lipschitzSimplexCompAffine
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    (of Y).toSSetObjEquiv (.op ⦋m⦌) (lipschitzSimplexCompAffine σ v).val =
      ((of Y).toSSetObjEquiv (.op ⦋n⦌) σ.val).comp (StdSimplex.continuousAffineMapMk v) := by
  unfold lipschitzSimplexCompAffine
  exact Equiv.apply_symm_apply _ _

/-- Affine restrictions of a simplex in full simplex coordinates are obtained by its affine
coordinate map. -/
theorem simplexOnFull_lipschitzSimplexCompAffine
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) (t : fullSimplex m) :
    simplexOnFull (lipschitzSimplexCompAffine σ v) t =
      simplexOnFull σ ⟨coordinateAffineMap v t,
        mapsTo_coordinateAffineMap v t.property⟩ := by
  have h : fullSimplexEquivStdSimplex n
      ⟨coordinateAffineMap v t, mapsTo_coordinateAffineMap v t.property⟩ =
        StdSimplex.affineMapMk v (fullSimplexEquivStdSimplex m t) :=
    (fullSimplexEquivStdSimplex n).eq_symm_apply.1 (Subtype.ext (coordinateAffineMap_apply v t))
  rw [simplexOnFull_apply, simplexOnFull_apply, h, toSSetObjEquiv_lipschitzSimplexCompAffine,
    ContinuousMap.comp_apply, StdSimplex.continuousAffineMapMk_apply]

/-- Restricting to an affine piece cannot add points to the simplex image. -/
theorem range_simplexOnFull_lipschitzSimplexCompAffine_subset
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1))) :
    range (simplexOnFull (lipschitzSimplexCompAffine σ v)) ⊆ range (simplexOnFull σ) :=
  range_subset_range_iff_exists_comp.2
    ⟨(mapsTo_coordinateAffineMap v).restrict, funext (simplexOnFull_lipschitzSimplexCompAffine σ v)⟩

/-- The affine restriction to the vertices of the standard simplex is the simplex itself. -/
@[simp]
theorem lipschitzSimplexCompAffine_single (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌)) :
    lipschitzSimplexCompAffine σ StdSimplex.single = σ := by
  apply Subtype.ext
  apply ((of Y).toSSetObjEquiv (.op ⦋n⦌)).injective
  rw [toSSetObjEquiv_lipschitzSimplexCompAffine]
  ext t
  simp [StdSimplex.affineMapMk_apply]

/-- An affine restriction of an affine restriction is the restriction to the composite tuple of
vertices. -/
@[simp]
theorem lipschitzSimplexCompAffine_lipschitzSimplexCompAffine {k : ℕ}
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 1) → StdSimplex ℝ (Fin (n + 1)))
    (w : Fin (k + 1) → StdSimplex ℝ (Fin (m + 1))) :
    lipschitzSimplexCompAffine (lipschitzSimplexCompAffine σ v) w =
      lipschitzSimplexCompAffine σ (StdSimplex.affineMapMk v ∘ w) := by
  apply Subtype.ext
  apply ((of Y).toSSetObjEquiv (.op ⦋k⦌)).injective
  rw [toSSetObjEquiv_lipschitzSimplexCompAffine, toSSetObjEquiv_lipschitzSimplexCompAffine,
    toSSetObjEquiv_lipschitzSimplexCompAffine]
  ext t
  simp [← StdSimplex.comp_affineMapMk]

/-- A face of an affine restriction is the affine restriction to the remaining vertices. -/
-- Not a simp lemma: `Subfunctor.toFunctor_obj` rewrites the types inside the left-hand side first,
-- so the `simpNF` linter rejects it.
theorem δ_lipschitzSimplexCompAffine
    (σ : (lipschitzSingularSubcomplex Y).obj (.op ⦋n⦌))
    (v : Fin (m + 2) → StdSimplex ℝ (Fin (n + 1))) (i : Fin (m + 2)) :
    (lipschitzSingularSubcomplex Y).toSSet.δ i (lipschitzSimplexCompAffine σ v) =
      lipschitzSimplexCompAffine σ (v ∘ i.succAbove) := by
  apply Subtype.ext
  rw [lipschitzSingularSubcomplex_δ_val]
  apply ((of Y).toSSetObjEquiv (.op ⦋m⦌)).injective
  rw [toSSetObjEquiv_lipschitzSimplexCompAffine]
  ext t
  rw [_root_.TopCat.toSSetObjEquiv_δ_apply, toSSetObjEquiv_lipschitzSimplexCompAffine]
  simp [StdSimplex.affineMapMk_apply]

/-- Barycentric subdivision and its prism restrict to the Lipschitz singular subcomplex. -/
instance isAffineStable_lipschitzSingularSubcomplex :
    (lipschitzSingularSubcomplex Y).IsAffineStable where
  comp_affineMapMk_mem hσ v := (lipschitzSimplexCompAffine ⟨_, hσ⟩ v).property

end TauCeti.TopCat
