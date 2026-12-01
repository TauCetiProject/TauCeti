/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Chain
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Subdivision and simplicial approximation on singular homology

Let `K` be a simplicial complex with linearly ordered vertices and `b : |sd K| ≃ₜ |K|` the
canonical homeomorphism from the realization of its barycentric subdivision, which sends the
vertex of `sd K` standing for a face to the barycenter of that face. On ordered chains the
subdivision operator `Sd : C(K) → C(sd K)` and the last-vertex map `λ : sd K → K` satisfy
`λ_# ∘ Sd = 1` (`TauCeti.subdivisionChainMap_comp_orderedSimplicialChainComplexMap`). This file
identifies what they do on singular homology, through the identification of ordered simplicial
homology with singular homology of the realization
(`TauCeti.orderedSimplicialHomologyIsoSingularHomology`):

* the last-vertex map is a simplicial approximation of `b`
  (`AbstractSimplicialComplex.isSimplicialApproximation_lastVertexMap`): a point of `|sd K|`
  whose support is a chain of faces `τ₁ ⊂ ⋯ ⊂ τₖ` is sent by `b` to a point with support the
  largest face `τₖ`, and the last-vertex map sends every `τᵢ` to a vertex of `τₖ`. So `λ_#`
  induces `b_*`;
* consequently `Sd` induces `(b⁻¹)_*`
  (`TauCeti.subdivisionChainMap_orderedSimplicialHomologyIsoSingularHomology_hom_naturality`).

Both follow from a general statement. Let `S : C(K) → C(L)` be a chain map with a simplicial
left inverse `λ : L → K`, `λ_# ∘ S = 1`, and let `λ` be a simplicial approximation of a
homeomorphism `h : |L| ≃ₜ |K|`. Then `S` induces `(h⁻¹)_*`
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm`),
and for a simplicial approximation `a : L → M` of `φ ∘ h`, where `φ : |K| → |M|` is continuous,
the chain map `a_# ∘ S` induces `φ_*`
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.`
`orderedSimplicialHomologyIsoSingularHomology_hom_naturality_comp`).
Only the strict identity `λ_# ∘ S = 1` is used, not the chain homotopy `S ∘ λ_# ≃ 1`: the
homeomorphism `h` supplies the inverse on homology. The hypotheses are preserved by composition
(`PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation.comp`,
`TauCeti.orderedSimplicialChainComplexMap_comp`), so they also hold for an iterated subdivision
`sd^r K`, with its vertices ordered at every level, `S` the composite of the subdivision
operators, `λ` the composite of the last-vertex maps and `h` that of the subdivision
homeomorphisms.

This is the chain-level computation of the action of a continuous map on homology used in the
proof of the Lefschetz fixed point theorem: for a continuous map `φ : |K| → |K|` and a
simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`, the finite chain endomorphism
`a_# ∘ Sd^r` of `C(K)` induces `φ_*`.

## Main definitions

* `AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`: the canonical
  homeomorphism `|sd K| ≃ₜ |K|`, on the barycentric subdivision with ordered vertices.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press 2002, Section 2.C, proof of
  Theorem 2C.3, pp. 179–180.
* J. R. Munkres, *Elements of Algebraic Topology*, Addison–Wesley 1984, §17 (the subdivision
  operator and the last-vertex map on homology) and §22 (the Lefschetz fixed-point theorem).
-/

public section

noncomputable section

open CategoryTheory TauCeti

universe u

namespace AbstractSimplicialComplex

variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α)

/-- The ordered barycentric subdivision has the same faces as the barycentric subdivision: the
simplicial isomorphism sending a vertex to the face of `K` it stands for. -/
private def orderedBarycentricSubdivisionRelabel :
    PreAbstractSimplicialComplex.SimplicialMap
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex where
  toFun := ofSubdivisionVertex K
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex, mem_orderedBarycentricSubdivision_iff] at hs
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.2
      ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    simpa only [subdivisionFace_def] using hs.2 p hp q hq

private theorem orderedBarycentricSubdivisionRelabel_apply
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    orderedBarycentricSubdivisionRelabel K p = ofSubdivisionVertex K p :=
  (rfl)

/-- The inverse of `orderedBarycentricSubdivisionRelabel`: a face of `K`, as a vertex of the
ordered barycentric subdivision. -/
private def orderedBarycentricSubdivisionRelabelInv :
    PreAbstractSimplicialComplex.SimplicialMap
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        K.toPreAbstractSimplicialComplex).toPreAbstractSimplicialComplex
      (orderedBarycentricSubdivision K).toPreAbstractSimplicialComplex where
  toFun := toLinearExtension
  map_face' s hs := by
    rw [mem_toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'] at hs
    refine (mem_orderedBarycentricSubdivision_iff K).2 ⟨hs.1.image _, ?_⟩
    simp only [Finset.mem_image]
    rintro _ ⟨σ, hσ, rfl⟩ _ ⟨τ, hτ, rfl⟩
    simpa only [subdivisionFace_toLinearExtension] using hs.2 σ hσ τ hτ

open Classical in
/-- The canonical homeomorphism `|sd K| ≃ₜ |K|`, on the barycentric subdivision with its vertices
ordered by a linear extension of inclusion
(`AbstractSimplicialComplex.orderedBarycentricSubdivision`).
The two subdivisions have the same faces and differ only in the order of their vertices, so their
realizations are identified, and this is followed by
`AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph`, which sends the vertex
standing for a face to the barycenter of that face. -/
def orderedBarycentricSubdivisionRealizationHomeomorph :
    Realization (orderedBarycentricSubdivision K) ≃ₜ Realization K :=
  ((orderedBarycentricSubdivisionRelabel K).realizationHomeomorph
    (orderedBarycentricSubdivisionRelabelInv K)
    (DFunLike.ext _ _ fun p ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact toLinearExtension_ofSubdivisionVertex K p)
    (DFunLike.ext _ _ fun τ ↦ by
      rw [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
        PreAbstractSimplicialComplex.SimplicialMap.id_apply]
      exact ofSubdivisionVertex_toLinearExtension K τ)).trans
    (barycentricSubdivisionRealizationHomeomorph K)

/-- The canonical homeomorphism `|sd K| ≃ₜ |K|` sends the vertex of `sd K` standing for a face of
`K` to the barycenter of that face. -/
theorem orderedBarycentricSubdivisionRealizationHomeomorph_vertex
    (p : LinearExtension (TauCeti.SetLike.Face K.toPreAbstractSimplicialComplex)) :
    (orderedBarycentricSubdivisionRealizationHomeomorph K
        (vertex (orderedBarycentricSubdivision K) p) : α →₀ ℝ) =
      faceBarycenter K (ofSubdivisionVertex K p) := by
  classical
  rw [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex,
    barycentricSubdivisionRealizationHomeomorph_apply, orderedBarycentricSubdivisionRelabel_apply,
    barycentricSubdivisionRealizationMap_vertex]

/-- A vertex `v` of `K` carries positive weight in the image in `|K|` of a point `x` of `|sd K|`
exactly when it lies in one of the faces of `K` carrying positive weight in `x`. -/
theorem mem_support_orderedBarycentricSubdivisionRealizationHomeomorph
    (x : Realization (orderedBarycentricSubdivision K)) {v : α} :
    v ∈ (orderedBarycentricSubdivisionRealizationHomeomorph K x : α →₀ ℝ).support ↔
      ∃ p ∈ x.val.support, v ∈ subdivisionFace K p := by
  classical
  rw [orderedBarycentricSubdivisionRealizationHomeomorph, Homeomorph.trans_apply,
    barycentricSubdivisionRealizationHomeomorph_apply,
    mem_support_barycentricSubdivisionRealizationMap,
    PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap,
    Finset.exists_mem_image]
  simp only [orderedBarycentricSubdivisionRelabel_apply, subdivisionFace_def]

/-- **The last-vertex map is a simplicial approximation of the subdivision homeomorphism.** A point
of `|sd K|` in the open simplex of a chain of faces `τ₁ ⊂ ⋯ ⊂ τₖ` of `K` is sent by
`b : |sd K| ≃ₜ |K|` into the open simplex of `τₖ`, and the last-vertex map sends every `τᵢ` to a
vertex of `τₖ`. -/
theorem isSimplicialApproximation_lastVertexMap :
    (lastVertexMap K).IsSimplicialApproximation
      (orderedBarycentricSubdivisionRealizationHomeomorph K) := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.isSimplicialApproximation_iff]
  rintro x _ hv
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hv
  exact (mem_support_orderedBarycentricSubdivisionRealizationHomeomorph K x).2
    ⟨p, hp, by rw [lastVertexMap_apply]; exact Finset.max'_mem _ _⟩

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

variable {ι κ μ : Type u} [LinearOrder ι] [LinearOrder κ] [LinearOrder μ]
  {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
  {M : AbstractSimplicialComplex μ} (R : Type u) [Ring R]
  {S : orderedSimplicialChainComplex K R ⟶ orderedSimplicialChainComplex L R}
  {l : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex}
  {h : AbstractSimplicialComplex.Realization L ≃ₜ AbstractSimplicialComplex.Realization K}

/-- **A section of a simplicial approximation of a homeomorphism induces the inverse.** Let
`l : L → K` be a simplicial approximation of a homeomorphism `h : |L| ≃ₜ |K|` and
`S : C(K) → C(L)` a chain map with `l_# ∘ S = 1`. Under the identification of ordered simplicial
homology with singular homology, `S` induces `(h⁻¹)_*`. -/
@[reassoc]
theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm
    (hl : l.IsSimplicialApproximation h) (hS : S ≫ orderedSimplicialChainComplexMap R l = 𝟙 _)
    (n : ℕ) :
    HomologicalComplex.homologyMap S n ≫ (orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (TopCat.ofHom (h.symm : C(_, _))) := by
  -- `l` induces `h_*`, and `h_*` is inverted by `(h⁻¹)_*`, so the identification for `L` is
  -- `l_*` followed by the identification for `K` and `(h⁻¹)_*`.
  have hL : (orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R l) n ≫
        (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).map (TopCat.ofHom (h.symm : C(_, _))) := by
    rw [hl.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_assoc
      (φ := (h : C(_, _))) R n, ← Functor.map_comp, ← TopCat.ofHom_comp,
      Homeomorph.symm_comp_toContinuousMap, TopCat.ofHom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [hL, ← HomologicalComplex.homologyMap_comp_assoc, hS, HomologicalComplex.homologyMap_id,
    Category.id_comp]

/-- **Simplicial approximations after subdivision compute homology.** Let `l : L → K` be a
simplicial approximation of a homeomorphism `h : |L| ≃ₜ |K|`, `S : C(K) → C(L)` a chain map with
`l_# ∘ S = 1`, and `a : L → M` a simplicial approximation of `φ ∘ h` for a continuous map
`φ : |K| → |M|`. Under the identification of ordered simplicial homology with singular homology,
the chain map `a_# ∘ S` induces `φ_*`. -/
@[reassoc]
theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality_comp
    (hl : l.IsSimplicialApproximation h) (hS : S ≫ orderedSimplicialChainComplexMap R l = 𝟙 _)
    {a : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex}
    {φ : C(AbstractSimplicialComplex.Realization K, AbstractSimplicialComplex.Realization M)}
    (ha : a.IsSimplicialApproximation (φ.comp h)) (n : ℕ) :
    HomologicalComplex.homologyMap (S ≫ orderedSimplicialChainComplexMap R a) n ≫
        (orderedSimplicialHomologyIsoSingularHomology M R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map (TopCat.ofHom φ) := by
  rw [HomologicalComplex.homologyMap_comp, Category.assoc,
    ha.orderedSimplicialHomologyIsoSingularHomology_hom_naturality R n,
    hl.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm_assoc R hS n,
    ← Functor.map_comp, ← TopCat.ofHom_comp, ContinuousMap.comp_assoc,
    Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id]

end PreAbstractSimplicialComplex.SimplicialMap.IsSimplicialApproximation

namespace TauCeti

open _root_.AbstractSimplicialComplex _root_.PreAbstractSimplicialComplex.SimplicialMap

variable {α : Type u} [LinearOrder α] (K : AbstractSimplicialComplex α) (R : Type u) [Ring R]

/-- **The subdivision chain map induces the inverse of the subdivision homeomorphism.** Under the
identification of ordered simplicial homology with singular homology, the barycentric subdivision
operator `Sd : C(K) → C(sd K)` induces `(b⁻¹)_*` for the canonical homeomorphism
`b : |sd K| ≃ₜ |K|`. -/
@[reassoc]
theorem subdivisionChainMap_orderedSimplicialHomologyIsoSingularHomology_hom_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (subdivisionChainMap R (strictMono_subdivisionBarycenter K)
        (insert_subdivisionBarycenter_mem_orderedBarycentricSubdivision K)) n ≫
        (orderedSimplicialHomologyIsoSingularHomology (orderedBarycentricSubdivision K) R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map
            (TopCat.ofHom ((orderedBarycentricSubdivisionRealizationHomeomorph K).symm :
              C(_, _))) :=
  IsSimplicialApproximation.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm R
    (isSimplicialApproximation_lastVertexMap K)
    (subdivisionChainMap_comp_orderedSimplicialChainComplexMap R _ _ (lastVertexMap K) fun τ ↦ by
      rw [lastVertexMap_subdivisionBarycenter]; exact Finset.max'_mem _ _) n

end TauCeti
