/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.Geometry.Convex.ConvexSpace.Barycenter

/-!
# Realization of the subdivided standard simplex

The realization of Mathlib's subdivided standard simplex is canonically homeomorphic
to the topological standard simplex. The comparison sends a nonempty face to its
barycentre and interpolates affinely on chains of faces, allowing repeated faces.

The construction composes `SSet.stdSimplex.sdIso`, the comparison between poset nerves
and order complexes, and the abstract barycentric subdivision homeomorphism.
The conventions agree with Jardine, *Simplicial approximation* (2004), and
Rourke--Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite Convexity PartialOrder
open scoped Simplicial
open AbstractSimplicialComplex TauCeti.SetLike

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

private def faceOrderIso (n : ℕ) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) ≃o
      Face
        (⊤ : AbstractSimplicialComplex
          (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex where
  toFun s := ⟨s.finset, s.nonempty⟩
  invFun s := ⟨s.val, s.property, fun i j => le_total i j⟩
  left_inv s := by ext; rfl
  right_inv s := by rfl
  map_rel_iff' := Iff.rfl

private def nerveFaceIso (n : ℕ) :
    SimplexCategory.sd.obj ⦋n⦌ ≅
      nerve (Face
        (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex) :=
  PartOrd.nerveFunctor.mapIso (PartOrd.Iso.mk
    (α := PartOrd.of (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))))
    (β := PartOrd.of (Face
      (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex))
    (faceOrderIso n))

/-- Realizing the subdivision of a standard simplex gives its topological standard
simplex, with each face-vertex placed at the barycentre of that face. -/
def sdRealizationHomeomorph (n : ℕ) :
    toTop.obj (sd.obj (Δ[n] : SSet.{u})) ≃ₜ StdSimplex ℝ (Fin (n + 1)) :=
  (TopCat.homeoOfIso (toTop.mapIso
    (stdSimplex.sdIso.app ⦋n⦌ ≪≫ nerveFaceIso n))).trans
    ((orderComplexRealizationHomeomorph
      (Face
        (⊤ : AbstractSimplicialComplex
          (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex)).trans
      ((barycentricSubdivisionRealizationHomeomorph
        (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))).trans
        (realizationTopHomeomorphStdSimplex.trans
          (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ Fin (n + 1)).stdSimplexHomeomorph)))

private lemma sdRealizationHomeomorph_weights {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (sdRealizationHomeomorph n
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s) w)).weights =
        Finsupp.mapDomain ULift.down
          (Finsupp.linearCombination ℝ
            (faceBarycenter (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))
              (w.weights.mapDomain (fun i => faceOrderIso n (s.obj i)))) := by
  simp only [sdRealizationHomeomorph, Homeomorph.trans_apply, TopCat.homeoOfIso_apply,
    Functor.mapIso_hom, Iso.trans_hom, Functor.map_comp, TopCat.comp_app,
    toTop_map_toTopObjMk]
  erw [Iso.inv_hom_id_app_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply, orderComplexRealizationHomeomorph_apply,
    Equiv.coe_stdSimplexHomeomorph, StdSimplex.weights_map]
  congr 1
  ext a
  erw [realizationTopHomeomorphStdSimplex_apply,
    barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination,
    orderComplexRealizationMap_toTopObjMk, StdSimplex.weights_map]
  -- The nerve map applies the face-poset isomorphism to each vertex.
  rfl

/-- On a chain of faces, the comparison is the affine simplex whose vertices are
the face barycentres. Repeated faces and zero weights are permitted. -/
@[simp]
theorem sdRealizationHomeomorph_toTopObjMk {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (dsimp% only [Functor.comp_obj] sdRealizationHomeomorph n
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s) w)) =
        StdSimplex.affineMapMk (fun i =>
          (StdSimplex.subBarycenter (s.obj i).finset (s.obj i).nonempty).map ULift.down) w := by
  classical
  have hb (t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
      faceBarycenter (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))
        (faceOrderIso n t) = (StdSimplex.subBarycenter t.finset t.nonempty).weights := by
    ext a
    simp [faceBarycenter_apply, faceOrderIso, StdSimplex.weights_subBarycenter,
      Finsupp.single_apply, Finset.sum_ite_eq']
  apply StdSimplex.ext
  rw [sdRealizationHomeomorph_weights, Finsupp.linearCombination_mapDomain]
  rw [← Finsupp.lmapDomain_apply ℝ ℝ ULift.down,
    Finsupp.apply_linearCombination ℝ (Finsupp.lmapDomain ℝ ℝ ULift.down)]
  ext a
  simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype, hb]

/-- A subdivision vertex represents the barycentre of its nonempty face. -/
@[simp]
theorem sdRealizationHomeomorph_sdVertex {n : ℕ}
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdRealizationHomeomorph n (toTopObjMk (sdVertex n s) (StdSimplex.single 0)) =
      (StdSimplex.subBarycenter s.finset s.nonempty).map ULift.down := by
  rw [s.sdVertex_def]
  erw [sdRealizationHomeomorph_toTopObjMk, StdSimplex.affineMapMk_single]
  rfl

private lemma barycenter_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (hf : Function.Injective f)
    (t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    (StdSimplex.subBarycenter (K := ℝ) (t.map (SimplexCategory.toPartOrd.map f).hom).finset
      (t.map (SimplexCategory.toPartOrd.map f).hom).nonempty).map ULift.down =
        ((StdSimplex.subBarycenter t.finset t.nonempty).map ULift.down).map f := by
  classical
  have hf' : Function.Injective (SimplexCategory.toPartOrd.map f).hom := by
    intro a b h
    exact ULift.ext (hf (congrArg ULift.down h))
  -- The chain functor uses the finite image under the lifted simplex operator.
  change (StdSimplex.subBarycenter
    (t.finset.image (SimplexCategory.toPartOrd.map f).hom) _).map ULift.down = _
  erw [← StdSimplex.map_subBarycenter_of_injOn hf'.injOn t.nonempty,
    ← StdSimplex.map_comp, ← StdSimplex.map_comp]
  -- Both vertex functions apply f to the underlying, unlifted vertex.
  rfl

private lemma naturality_chain {n m d : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (hf : Function.Injective f)
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    sdRealizationHomeomorph m (toTop.map (sd.map (_root_.SSet.stdSimplex.map f))
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s) w)) =
        (sdRealizationHomeomorph n
          (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s) w)).map f := by
  have h : (sd.map (_root_.SSet.stdSimplex.map f)).app (op ⦋d⦌)
      ((stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋d⦌) s) =
        (stdSimplex.sdIso.inv.app ⦋m⦌).app (op ⦋d⦌)
          ((SimplexCategory.sd.map f).app (op ⦋d⦌) s) :=
    (congrArg (fun g => g.app (op ⦋d⦌) s) (stdSimplex.sdIso.inv.naturality f)).symm
  erw [toTop_map_toTopObjMk, h, sdRealizationHomeomorph_toTopObjMk,
    sdRealizationHomeomorph_toTopObjMk]
  have ha : (StdSimplex.affineMap (R := ℝ) f).comp (StdSimplex.affineMapMk (fun i =>
      (StdSimplex.subBarycenter (s.obj i).finset (s.obj i).nonempty).map ULift.down)) =
      StdSimplex.affineMapMk (fun i =>
        (StdSimplex.subBarycenter (((SimplexCategory.sd.map f).app (op ⦋d⦌) s).obj i).finset
          (((SimplexCategory.sd.map f).app (op ⦋d⦌) s).obj i).nonempty).map ULift.down) := by
    apply StdSimplex.affineMap_ext
    intro i
    erw [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
      StdSimplex.affineMapMk_single, StdSimplex.affineMapMk_single]
    exact (barycenter_map f hf (s.obj i)).symm
  exact (congrArg (fun g => g w) ha).symm

/-- Barycentric realization commutes with injective simplex operators. -/
theorem sdRealizationHomeomorph_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (hf : Function.Injective f) (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomeomorph m (toTop.map (sd.map (_root_.SSet.stdSimplex.map f)) x) =
      (sdRealizationHomeomorph n x).map f := by
  let g : toTop.obj (sd.obj (Δ[n] : SSet.{u})) →
      toTop.obj (Δ[m] : SSet.{u}) := fun y =>
    (SimplexCategory.toTopHomeo ⦋m⦌).symm
      (sdRealizationHomeomorph m (toTop.map (sd.map (_root_.SSet.stdSimplex.map f)) y))
  let h : toTop.obj (sd.obj (Δ[n] : SSet.{u})) →
      toTop.obj (Δ[m] : SSet.{u}) := fun y =>
    (SimplexCategory.toTopHomeo ⦋m⦌).symm ((sdRealizationHomeomorph n y).map f)
  have heq : TopCat.ofHom ⟨g, by fun_prop⟩ = TopCat.ofHom ⟨h, by fun_prop⟩ := by
    apply toTop_hom_ext
    intro d s w
    obtain ⟨s, rfl⟩ := ((stdSimplex.sdIso.app ⦋n⦌).symm.app (op ⦋d⦌)).toEquiv.surjective s
    exact congrArg (SimplexCategory.toTopHomeo ⦋m⦌).symm (naturality_chain f hf s w)
  exact (SimplexCategory.toTopHomeo ⦋m⦌).symm.injective (ConcreteCategory.congr_hom heq x)

/-- Restriction to a facet agrees with the barycentric comparison for that facet. -/
theorem sdRealizationHomeomorph_face {n : ℕ} (i : Fin (n + 2))
    (x : toTop.obj (sd.obj (Δ[n] : SSet.{u}))) :
    sdRealizationHomeomorph (n + 1)
      (toTop.map (sd.map (_root_.SSet.stdSimplex.map (SimplexCategory.δ i))) x) =
        (sdRealizationHomeomorph n x).map i.succAbove :=
  sdRealizationHomeomorph_naturality (SimplexCategory.δ i) i.succAbove_right_injective x

/-- The vertex for the full edge of the subdivided interval is its midpoint. -/
theorem sdRealizationHomeomorph_edge_midpoint :
    sdRealizationHomeomorph.{u} 1 (toTopObjMk
      (sdVertex 1 ⟨Finset.univ, Finset.univ_nonempty, fun i j => le_total i j⟩)
      (StdSimplex.single 0)) = (StdSimplex.barycenter : StdSimplex ℝ (Fin 2)) := by
  rw [sdRealizationHomeomorph_sdVertex]
  have hi : Function.Injective (ULift.down : ULift.{u} (Fin 2) → Fin 2) :=
    Equiv.ulift.injective
  erw [StdSimplex.map_subBarycenter_of_injOn hi.injOn]
  congr 1

end TauCeti.SSet.stdSimplex
