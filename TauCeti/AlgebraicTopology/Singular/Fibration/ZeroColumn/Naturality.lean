/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Fibration.ZeroColumn.LocalCoefficients
public import TauCeti.AlgebraicTopology.Singular.Fibration.Naturality

/-!
# Naturality of the zero column of the Serre second page

For a map over a fixed relative CW base, the map on `E²_{0,q}` is the change of coefficients
on relative `H₀` induced by the maps on fibre homology. We compute both maps on the summands
over the vertices before passing to the quotient by transport along the edges.

We use the description of the projection from the first page in
`homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom`.
See Serre, *Homologie singulière des espaces fibrés. Applications*, Chapter II, and Hatcher,
*Spectral Sequences in Algebraic Topology*, Theorem 1.3.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology Topology.RelCWComplex

namespace TauCeti.TopCat

variable {E E' B : _root_.TopCat.{u}} [T2Space B] (C : Set B) {D : Set B} [RelCWComplex C D]
  {p : E ⟶ B} {f : E ⟶ E'} {p' : E' ⟶ B} (R : Type u) [Ring R]
  (hp : serreFibrations p) (hp' : serreFibrations p') (hf : f ≫ p' = p)

/-- Restricting a map over the base to a vertex fibre commutes with inclusion into the
relative homology of the preimages of the first two skeleta. -/
@[reassoc]
lemma fiberHomologyToPreimageSkeletonZero_naturality (q : ℕ) (y : skeletonObj C 1) :
    fiberHomologyToPreimageSkeletonZero p C R q y.property ≫
        TopPair.singularHomologyMap
          (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C 0))
          (ModuleCat.of R R) q =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).map (f.preimageMap hf {y.val}) ≫
          fiberHomologyToPreimageSkeletonZero p' C R q y.property := by
  let g := TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C 0)
  have h : fiberToPreimageSkeletonZero p C y.property ≫ TopPair.Hom.fst g =
      f.preimageMap hf {y.val} ≫ fiberToPreimageSkeletonZero p' C y.property := by
    ext x
    apply Subtype.ext
    dsimp only [g]
    rw [TopCat.Hom.preimagePairMap_fst]
    exact (TopCat.Hom.coe_preimageMap_apply f hf _ _).trans
      ((congrArg f (coe_fiberToPreimageSkeletonZero_apply y.property x)).trans
        ((coe_fiberToPreimageSkeletonZero_apply y.property _).trans
          (TopCat.Hom.coe_preimageMap_apply f hf _ x)).symm)
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj (ModuleCat.of R R)
  have hmap := congrArg H.map h
  rw [Functor.map_comp, Functor.map_comp] at hmap
  rw [fiberHomologyToPreimageSkeletonZero_def, fiberHomologyToPreimageSkeletonZero_def]
  -- The ambient homology in the pair projection agrees with H.obj only after unfolding
  -- TopPair.toSSetPair, so use unification to reassociate.
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (TopPair.singularHomologyπ_naturality g
    (ModuleCat.of R R) q).symm).trans ?_
  exact (reassoc_of% hmap) _

-- Pulling the system back to the skeleton gives the same coefficient at y as at its
-- image in C. Compose by unification across this identification and the relative chain group.
@[reassoc]
private lemma fiberHomologyToTwistedZeroChains_projection (q : ℕ) (y : skeletonObj C 1) :
    fiberHomologyToTwistedZeroChains C R hp q y ≫
      cokernel.π (twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) 0) ≫
      (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv ≫
      (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0).hom =
    (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (.mk (y : B))).inv ≫
      LocalCoefficientSystem.ιTwistedHomology₀ (serreFiberLocalSystemOn C R hp q)
        (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y) ≫
      (complexBasePair C).twistedHomologyπ (serreFiberLocalSystemOn C R hp q) 0 := by
  rw [fiberHomologyToTwistedZeroChains_def, twistedZeroCellChain_def]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (ιTwistedHomology₀_comp_twistedCellularSingularHomologyIso_hom C _ y)))

-- At a vertex the pullback along the skeleton inclusion evaluates at the underlying point
-- of B. Under the fibre identifications the coefficient map is induced by the restriction of f.
@[reassoc]
private lemma inv_comp_serreFiberLocalSystemOnMap_app (q : ℕ) (y : skeletonObj C 1) :
    (serreFiberLocalSystemObjIso hp (ModuleCat.of R R) q (.mk (y : B))).inv ≫
        (serreFiberLocalSystemOnMap C R hp hp' hf q).app
          (.mk (Set.inclusion (skeletonLT C ((1 : ℕ) : ℕ∞)).subset_complex y)) =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).map (f.preimageMap hf {y.val}) ≫
        (serreFiberLocalSystemObjIso hp' (ModuleCat.of R R) q (.mk (y : B))).inv := by
  exact (Iso.inv_comp_eq ..).mpr (serreFiberLocalSystemOnMap_app C R hp hp' hf q _)

-- On each vertex summand both maps give the class of the image in the target fibre.
private lemma zeroColumnProjection_naturality (q : ℕ) :
    TopPair.singularHomologyMap
        (TopCat.Hom.preimagePairMap f hf (skeletonLT_subset_skeletonLT_succ C 0))
        (ModuleCat.of R R) q ≫
      (serreZeroChainsIso C R hp' q).hom ≫
      cokernel.π (twistedCellularDifferential C (serreFiberLocalSystemOn C R hp' q) 0) ≫
      (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp' q)).inv ≫
      (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp' q) 0).hom =
    (serreZeroChainsIso C R hp q).hom ≫
      cokernel.π (twistedCellularDifferential C (serreFiberLocalSystemOn C R hp q) 0) ≫
      (twistedCellularChainComplexHomologyZeroIso C (serreFiberLocalSystemOn C R hp q)).inv ≫
      (twistedCellularSingularHomologyIso C (serreFiberLocalSystemOn C R hp q) 0).hom ≫
      (complexBasePair C).twistedHomologyCoefficientMap
        (serreFiberLocalSystemOnMap C R hp hp' hf q) 0 := by
  refine (isColimitCofanFiberHomologyToPreimageSkeletonZero C R hp q).hom_ext fun ⟨k⟩ ↦ ?_
  dsimp only [Cofan.mk_ι_app]
  rw [fiberHomologyToPreimageSkeletonZero_naturality_assoc C R hf q (zeroCellCenter C k)]
  simp only [fiberHomologyToPreimageSkeletonZero_comp_serreZeroChainsIso_hom_assoc,
    fiberHomologyToTwistedZeroChains_projection, fiberHomologyToTwistedZeroChains_projection_assoc]
  -- The source of the vertex class is the pullback fibre, so reassociate by unification.
  symm
  refine (congrArg (_ ≫ ·) (Category.assoc ..)).trans ?_
  rw [TopPair.twistedHomologyπ_comp_twistedHomologyCoefficientMap]
  refine (congrArg (_ ≫ ·)
    (LocalCoefficientSystem.ιTwistedHomology₀_coefficientMap_assoc ..)).trans ?_
  exact (Category.assoc ..).symm.trans
    ((inv_comp_serreFiberLocalSystemOnMap_app_assoc C R hp hp' hf q (zeroCellCenter C k) _).trans
      (Category.assoc ..))

/-- In every fibre degree the zero column of the Serre second page is natural for maps over
the base, with coefficients changing by the maps on fibre homology. -/
@[reassoc]
theorem serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom_naturality
    (q : ℕ) (pq : ℤ × ℤ) (hb : pq.2 = -1) (ha : pq.1 + pq.2 = -q) :
    ((serreSpectralSequenceMapOver C R hf).hom 3).f pq ≫
        (serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp' q pq hb ha).hom =
      (serreSpectralSequenceSecondPageXZeroIsoTwistedHomology C R hp q pq hb ha).hom ≫
        (complexBasePair C).twistedHomologyCoefficientMap
          (serreFiberLocalSystemOnMap C R hp hp' hf q) 0 := by
  -- Test on classes of first-page cycles, as in the bottom-row argument of
  -- serreSpectralSequenceSecondPageXIsoTwistedCellularHomology_hom_naturality.
  rw [← cancel_epi (((serreSpectralSequence C p R).page 2).homologyπ pq ≫
    ((serreSpectralSequence C p R).iso 2 3 pq rfl le_rfl).hom), Category.assoc, Category.assoc,
    ← (serreSpectralSequenceMapOver C R hf).comm_assoc 2 3 pq rfl le_rfl,
    HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom,
    homologyπ_comp_serreSpectralSequenceSecondPageXZeroIsoTwistedHomology_hom_assoc,
    HomologicalComplex.cyclesMap_i_assoc,
    serreSpectralSequenceMapOver_f_comp_firstPageXIso_hom_comp_eqToHom_assoc C R hf 0 q pq
      (by lia) ha, zeroColumnProjection_naturality C R hp hp' hf]

end TauCeti.TopCat
