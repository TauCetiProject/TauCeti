/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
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

private lemma nerveFaceIso_obj {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (i : Fin (d + 1)) :
    (((nerveFaceIso n).hom.app (op ⦋d⦌) s).obj i) = faceOrderIso n (s.obj i) := rfl

private lemma realizationIso_chain {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    TopCat.homeoOfIso (toTop.mapIso (stdSimplex.sdIso.app ⦋n⦌ ≪≫ nerveFaceIso n))
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋d⦌) s) w) =
        toTopObjMk ((nerveFaceIso n).hom.app (op ⦋d⦌) s) w := by
  simp only [TopCat.homeoOfIso_apply, Functor.mapIso_hom, Iso.trans_hom,
    Functor.map_comp, TopCat.comp_app, toTop_map_toTopObjMk]
  exact congrArg (fun t => toTopObjMk ((nerveFaceIso n).hom.app (op ⦋d⦌) t) w)
    (Iso.inv_hom_id_app_apply (stdSimplex.sdIso.app ⦋n⦌) (op ⦋d⦌) s)

private lemma orderComplex_chain_weights {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (orderComplexRealizationHomeomorph
      (Face (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))
        (toTopObjMk ((nerveFaceIso n).hom.app (op ⦋d⦌) s) w)).val =
      w.weights.mapDomain (fun i => faceOrderIso n (s.obj i)) := by
  rw [orderComplexRealizationHomeomorph_apply]
  exact (orderComplexRealizationMap_toTopObjMk _ w).trans (by
    rw [StdSimplex.weights_map]
    exact congrArg (fun v => Finsupp.mapDomain v w.weights) (funext (nerveFaceIso_obj s)))

private lemma subdivision_weights {n : ℕ}
    (x : Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex)) :
    (realizationTopHomeomorphStdSimplex
      (barycentricSubdivisionRealizationHomeomorph
        (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))) x)).weights =
      Finsupp.linearCombination ℝ
        (faceBarycenter (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1))))) x.val := by
  ext a
  simp only [realizationTopHomeomorphStdSimplex_apply,
    barycentricSubdivisionRealizationHomeomorph_apply,
    barycentricSubdivisionRealizationMap_val,
    barycentricSubdivisionLinearMap_eq_linearCombination]

private lemma sdRealizationHomeomorph_weights {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (sdRealizationHomeomorph n
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s) w)).weights =
        Finsupp.mapDomain ULift.down
          (Finsupp.linearCombination ℝ
            (faceBarycenter (⊤ : AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))))
              (w.weights.mapDomain (fun i => faceOrderIso n (s.obj i)))) := by
  rw [sdRealizationHomeomorph]
  -- The middle composition identifies subdivision with the order complex of faces.
  -- Extended rewriting matches their definitionally equal realization topologies.
  erw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.trans_apply,
    Homeomorph.trans_apply]
  rw [realizationIso_chain, Equiv.coe_stdSimplexHomeomorph, StdSimplex.weights_map]
  erw [subdivision_weights, orderComplex_chain_weights]
  rw [Equiv.ulift_apply]

/-- On a chain of faces, the comparison is the affine simplex whose vertices are
the face barycentres. Repeated faces and zero weights are permitted. -/
@[simp]
theorem sdRealizationHomeomorph_toTopObjMk {n d : ℕ}
    (s : Fin (d + 1) ⥤ NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))
    (w : StdSimplex ℝ (Fin (d + 1))) :
    (dsimp% only [Functor.comp_obj] sdRealizationHomeomorph n
      (toTopObjMk ((stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋d⦌) s) w)) =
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

/-- The realized point of a subdivision vertex is represented by the constant
zero-dimensional chain on its face and the unique standard-simplex point. -/
lemma toTopPoint_sdVertex {n : ℕ}
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    toTopPoint (sdVertex n s) =
      (dsimp% only [Functor.comp_obj] toTopObjMk
        ((stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (C := NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) s))
        (StdSimplex.single 0)) := by
  rw [toTopPoint_eq_toTopObjMk _ (StdSimplex.single 0), s.sdVertex_def]
  -- Identify the nerve's categorical face type with its concrete finite-chain type here.
  rfl

/-- A subdivision vertex represents the barycentre of its nonempty face. -/
@[simp]
theorem sdRealizationHomeomorph_sdVertex {n : ℕ}
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdRealizationHomeomorph n (toTopPoint (sdVertex n s)) =
      (StdSimplex.subBarycenter s.finset s.nonempty).map ULift.down := by
  rw [toTopPoint_sdVertex, sdRealizationHomeomorph_toTopObjMk,
    StdSimplex.affineMapMk_single]
  simp only [ComposableArrows.mk₀_obj]

private lemma barycenter_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (hf : Function.Injective f)
    (t : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    (StdSimplex.subBarycenter (K := ℝ) (t.map (SimplexCategory.toPartOrd.map f).hom).finset
      (t.map (SimplexCategory.toPartOrd.map f).hom).nonempty).map ULift.down =
        ((StdSimplex.subBarycenter t.finset t.nonempty).map ULift.down).map f := by
  classical
  have hf' : Function.Injective (SimplexCategory.toPartOrd.map f).hom := by
    intro a b h
    exact ULift.ext (hf (congrArg ULift.down h))
  have hfin : (t.map (SimplexCategory.toPartOrd.map f).hom).finset =
      t.finset.image (SimplexCategory.toPartOrd.map f).hom := rfl
  simp only [hfin]
  -- Extended rewriting identifies the categorical vertex types `toPartOrd.obj`
  -- with their concrete lifted finite types.
  erw [← StdSimplex.map_subBarycenter_of_injOn hf'.injOn t.nonempty,
    ← StdSimplex.map_comp, ← StdSimplex.map_comp]
  exact congrArg (fun g => (StdSimplex.subBarycenter t.finset t.nonempty).map g)
    (funext fun i => congrArg ULift.down (SimplexCategory.toPartOrd_map_apply f i.down))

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
  -- Work with the concrete simplex objects, rather than composite-functor wrappers.
  dsimp only [Functor.comp_obj]
  rw [toTop_map_toTopObjMk, h]
  rw [sdRealizationHomeomorph_toTopObjMk
    ((SimplexCategory.sd.map f).app (op ⦋d⦌) s) w,
    sdRealizationHomeomorph_toTopObjMk s w]
  have ha : (StdSimplex.affineMap (R := ℝ) f).comp (StdSimplex.affineMapMk (fun i =>
      (StdSimplex.subBarycenter (s.obj i).finset (s.obj i).nonempty).map ULift.down)) =
      StdSimplex.affineMapMk (fun i =>
        (StdSimplex.subBarycenter (((SimplexCategory.sd.map f).app (op ⦋d⦌) s).obj i).finset
          (((SimplexCategory.sd.map f).app (op ⦋d⦌) s).obj i).nonempty).map ULift.down) := by
    rw [StdSimplex.comp_affineMapMk]
    congr 1
    funext i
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

/-- The vertex for the full face of a subdivided simplex maps to its barycentre. -/
theorem sdRealizationHomeomorph_sdVertex_univ {n : ℕ} :
    sdRealizationHomeomorph.{u} n (toTopObjMk
      (sdVertex n ⟨Finset.univ, Finset.univ_nonempty, fun i j => le_total i j⟩)
      (StdSimplex.single 0)) = (StdSimplex.barycenter : StdSimplex ℝ (Fin (n + 1))) := by
  rw [← toTopPoint_eq_toTopObjMk, sdRealizationHomeomorph_sdVertex]
  simpa only [StdSimplex.barycenter,
    Finset.image_univ_of_surjective (f := ULift.down)
      (Equiv.ulift : ULift.{u} (Fin (n + 1)) ≃ Fin (n + 1)).surjective] using
    (StdSimplex.map_subBarycenter_of_injOn (K := ℝ)
      (f := (ULift.down : ULift.{u} (Fin (n + 1)) → Fin (n + 1)))
      Equiv.ulift.injective.injOn Finset.univ_nonempty)

end TauCeti.SSet.stdSimplex
