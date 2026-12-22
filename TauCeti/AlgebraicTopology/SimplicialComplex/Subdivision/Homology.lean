/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Iterated.Ordered

/-!
# Subdivision and simplicial approximation on singular homology

Let `K` be a simplicial complex with linearly ordered vertices and `b : |sd K| ≃ₜ |K|` the
canonical homeomorphism from the realization of its barycentric subdivision
(`AbstractSimplicialComplex.orderedBarycentricSubdivisionRealizationHomeomorph`), which sends the
vertex of `sd K` standing for a face to the barycenter of that face. On ordered chains the
subdivision operator `Sd : C(K) → C(sd K)` and the last-vertex map `λ : sd K → K` satisfy
`λ_# ∘ Sd = 1` (`TauCeti.subdivisionChainMap_comp_orderedSimplicialChainComplexMap`). This file
identifies what they do on singular homology, through the identification of ordered simplicial
homology with singular homology of the realization
(`TauCeti.orderedSimplicialHomologyIsoSingularHomology`):

* the last-vertex map is a simplicial approximation of `b`
  (`AbstractSimplicialComplex.isSimplicialApproximation_lastVertexMap`, in
  `TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.LastVertex.Approximation`), so `λ_#`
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
`TauCeti.orderedSimplicialChainComplexMap_comp`), so they also hold for the ordered iterated
subdivision `sd^r K` (`AbstractSimplicialComplex.orderedIteratedBarycentricSubdivision`), with `S`
the composite `Sd^r` of the subdivision operators, `λ` the composite of the last-vertex maps and
`h` that of the subdivision homeomorphisms: `Sd^r` induces `(b_r⁻¹)_*`
(`TauCeti.`
`iteratedSubdivisionHomotopyEquiv_hom_orderedSimplicialHomologyIsoSingularHomology_hom_naturality`).

This is the chain-level computation of the action of a continuous map on homology used in the
proof of the Lefschetz fixed point theorem: for a continuous map `φ : |K| → |K|` and a
simplicial approximation `a : sd^r K → K` of `φ ∘ b_r`, the finite chain endomorphism
`a_# ∘ Sd^r` of `C(K)` induces `φ_*`.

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
          (ModuleCat.of R R)).map (TopCat.ofHom h.symm.toContinuousMap) := by
  -- `l` induces `h_*`, and `h_*` is inverted by `(h⁻¹)_*`, so the identification for `L` is
  -- `l_*` followed by the identification for `K` and `(h⁻¹)_*`.
  have hL : (orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R l) n ≫
        (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
          ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
            (ModuleCat.of R R)).map (TopCat.ofHom h.symm.toContinuousMap) := by
    rw [hl.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_assoc
      (φ := h.toContinuousMap) R n, ← Functor.map_comp, ← TopCat.ofHom_comp,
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
    (ha : a.IsSimplicialApproximation (φ.comp h.toContinuousMap)) (n : ℕ) :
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
            (TopCat.ofHom
              (orderedBarycentricSubdivisionRealizationHomeomorph K).symm.toContinuousMap) :=
  IsSimplicialApproximation.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm R
    (isSimplicialApproximation_lastVertexMap K)
    (subdivisionChainMap_comp_orderedSimplicialChainComplexMap_lastVertexMap K R) n

/-- **The iterated subdivision chain map induces the inverse of the iterated subdivision
homeomorphism.** Under the identification of ordered simplicial homology with singular homology,
the iterated subdivision operator `Sd^r : C(K) → C(sd^r K)` induces `(b_r⁻¹)_*` for the canonical
homeomorphism `b_r : |sd^r K| ≃ₜ |K|`. -/
@[reassoc]
theorem
    iteratedSubdivisionHomotopyEquiv_hom_orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    (r n : ℕ) :
    HomologicalComplex.homologyMap (iteratedSubdivisionHomotopyEquiv K R r).hom n ≫
        (orderedSimplicialHomologyIsoSingularHomology
          (K.orderedIteratedBarycentricSubdivision r).2 R n).hom =
      (orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) n).obj
          (ModuleCat.of R R)).map
            (TopCat.ofHom (Homeomorph.toContinuousMap
              (K.orderedIteratedBarycentricSubdivisionRealizationHomeomorph r).symm)) :=
  IsSimplicialApproximation.orderedSimplicialHomologyIsoSingularHomology_hom_naturality_symm R
    (n := n) (isSimplicialApproximation_iteratedLastVertexMap K r) <|
    iteratedSubdivisionHomotopyEquiv_hom_comp_orderedSimplicialChainComplexMap_iteratedLastVertexMap
      K R r

end TauCeti
