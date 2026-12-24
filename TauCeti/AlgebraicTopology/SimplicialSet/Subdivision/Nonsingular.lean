/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Preorder
import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex.Face
import TauCeti.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Subdivision of nonsingular simplicial sets

A simplicial set is nonsingular when each of its nondegenerate simplices is embedded
(`SSet.Nonsingular`). This file proves that Mathlib's subdivision `SSet.sd` preserves
nonsingular simplicial sets, so that the iterates `TauCeti.SSet.sdIter r` of a nonsingular
simplicial set are nonsingular as well, and that it preserves all monomorphisms. The first
allows the barycentric comparison of a nonsingular simplicial set with its subdivision to be
iterated; the second makes the iterated subdivision of a simplicial pair a simplicial pair.

A simplicial set `X` is the colimit of its simplices, and subdivision preserves this colimit.
On the subdivision of a simplex `σ : Δ[n] ⟶ X`, a chain of faces of `Δ[n]` is sent to the
chain of their images in the lattice of subcomplexes of `X` (`SSet.sdFaceOrderHom`).
These maps glue to `SSet.sdToNerveSubcomplex X : sd X ⟶ nerve X.Subcomplex`. Every simplex
of `sd X` is a chain of faces of a nondegenerate simplex whose largest face is that whole
simplex (`SSet.exists_last_eq_univ_and_sd_map_yonedaEquiv_symm_eq`), and the largest face of its
image recovers the simplex. When `X` is nonsingular, distinct faces of an embedded simplex have
distinct images, so the map is a monomorphism (`SSet.mono_sdToNerveSubcomplex`). Nerves of partial
orders are nonsingular, hence so is `sd X` (`SSet.nonsingular_sd`).

The map to the nerve is natural (`SSet.sdToNerveSubcomplex_naturality`), so subdivision preserves
the boundary inclusions `∂Δ[n] ⟶ Δ[n]` as monomorphisms. These generate all monomorphisms
under lifting properties, and `sd` has the right adjoint `SSet.ex`, so subdivision preserves every
monomorphism (`SSet.preservesMonomorphisms_sd`).

## Main results

* `SSet.nonsingular_sd`, `SSet.nonsingular_sdIter`: subdivision and its iterates preserve
  nonsingular simplicial sets.
* `SSet.preservesMonomorphisms_sd`, `SSet.preservesMonomorphisms_sdIter`: subdivision and its
  iterates preserve monomorphisms of arbitrary simplicial sets.
* `SSet.mono_sdToNerveSubcomplex`: the subdivision of a nonsingular simplicial set embeds in
  the nerve of its lattice of subcomplexes.

## References

* J. F. Jardine, *Simplicial approximation*, Theory Appl. Categ. 12 (2004), 34–72.
* V. Fjellbo and J. Rognes, *Exponentials of non-singular simplicial sets*.
-/

public noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial PartialOrder

namespace SSet

open stdSimplex in
/-- The faces of a simplex `σ : Δ[n] ⟶ X` spanned by the nonempty chains of vertices of `Δ[n]`,
as subcomplexes of `X`. -/
def sdFaceOrderHom {X : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o X.Subcomplex where
  toFun c := (face (c.finset.map Equiv.ulift.toEmbedding)).image σ
  monotone' _ _ h := Subcomplex.image_monotone σ
    ((face_le_face_iff _ _).2 (Finset.map_subset_map.2 h))

section sdFaceOrderHom

open stdSimplex

variable {X : SSet.{u}}

/-- The face spanned by a chain of vertices, pushed forward along the simplex. -/
lemma sdFaceOrderHom_apply {n : ℕ} (σ : Δ[n] ⟶ X)
    (c : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdFaceOrderHom σ c = (face (c.finset.map Equiv.ulift.toEmbedding)).image σ := (rfl)

/-- The chain of all vertices spans the image of the simplex. -/
@[simp]
lemma sdFaceOrderHom_univ {n : ℕ} (σ : Δ[n] ⟶ X) :
    sdFaceOrderHom σ ⟨Finset.univ, Finset.univ_nonempty, fun a b ↦ le_total a b⟩ =
      Subcomplex.range σ := by
  rw [sdFaceOrderHom_apply, Finset.map_univ_equiv, face_univ, Subcomplex.image_top]

/-- The faces of an embedded simplex are distinct. -/
lemma sdFaceOrderHom_injective {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ] :
    Function.Injective (sdFaceOrderHom σ) := by
  intro c d h
  simp only [sdFaceOrderHom_apply] at h
  have h' := Subcomplex.image_injective σ h
  have h₁ := (face_le_face_iff _ _).1 h'.le
  have h₂ := (face_le_face_iff _ _).1 h'.ge
  rw [Finset.map_subset_map] at h₁ h₂
  exact NonemptyFiniteChains.ext (le_antisymm h₁ h₂)

/-- The faces of a simplex composed with a map of simplicial sets are the images of its faces. -/
lemma sdFaceOrderHom_comp {Y : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X) (f : X ⟶ Y)
    (c : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdFaceOrderHom (σ ≫ f) c = (sdFaceOrderHom σ c).image f := by
  rw [sdFaceOrderHom_apply, sdFaceOrderHom_apply, Subcomplex.image_comp]

/-- The faces of a simplex precomposed with a map of standard simplices are the faces spanned
by the image chains. -/
lemma sdFaceOrderHom_stdSimplex_map_comp {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : Δ[m] ⟶ X) (c : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdFaceOrderHom (stdSimplex.map f ≫ σ) c =
      sdFaceOrderHom σ (c.map (SimplexCategory.toPartOrd.map f).hom) := by
  rw [sdFaceOrderHom_apply, sdFaceOrderHom_apply, Subcomplex.image_comp, image_face]
  classical
  congr 2
  simp only [NonemptyFiniteChains.map, Finset.map_eq_image, Finset.image_image]
  exact Finset.image_congr fun a _ ↦
    congrArg ULift.down (SimplexCategory.toPartOrd_map_apply.{u} f a.down).symm

end sdFaceOrderHom

/-- The map from the subdivision of `Δ[n]`, in nerve coordinates, to the nerve of the
subcomplexes of `X`, sending a chain of faces to the chain of their images under `σ`. -/
def sdFaceNerveMap {X : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X) :
    (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) ⟶ nerve X.Subcomplex :=
  nerveMap (sdFaceOrderHom σ).monotone.functor

section sdFaceNerveMap

variable {X : SSet.{u}}

/-- The `i`-th vertex of the image of a chain of faces is the image of its `i`-th face. -/
@[simp]
lemma sdFaceNerveMap_app_obj {n k : ℕ} (σ : Δ[n] ⟶ X)
    (c : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌) (i : Fin (k + 1)) :
    ((sdFaceNerveMap σ).app _ c).obj i = sdFaceOrderHom σ (c.obj i) := (rfl)

/-- Composing a simplex with a map of simplicial sets takes images of its faces. -/
@[reassoc]
lemma sdFaceNerveMap_comp {Y : SSet.{u}} {n : ℕ} (σ : Δ[n] ⟶ X) (f : X ⟶ Y) :
    sdFaceNerveMap (σ ≫ f) =
      sdFaceNerveMap σ ≫ nerveMap (Subcomplex.image_monotone f).functor := by
  ext ⟨k⟩ : 1
  induction k using SimplexCategory.rec with | _ k
  apply ConcreteCategory.hom_ext
  intro c
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine nerve.ext_of_isThin (funext fun i ↦ ?_)
  rw [nerveMap_app_obj, sdFaceNerveMap_app_obj, sdFaceNerveMap_app_obj, Monotone.functor_obj]
  exact sdFaceOrderHom_comp σ f (c.obj i)

/-- The face maps of a simplex and of its precomposition with a map of standard simplices are
compatible with subdivision. -/
@[reassoc]
lemma sd_map_stdSimplex_map_comp_sdFaceNerveMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : Δ[m] ⟶ X) :
    sd.map (stdSimplex.map f) ≫ stdSimplex.sdIso.hom.app ⦋m⦌ ≫ sdFaceNerveMap σ =
      stdSimplex.sdIso.hom.app ⦋n⦌ ≫ sdFaceNerveMap (stdSimplex.map f ≫ σ) := by
  have h := stdSimplex.sdIso.{u}.hom.naturality f
  dsimp only [Functor.comp_map] at h
  rw [← Category.assoc, h, Category.assoc]
  congr 1
  ext ⟨k⟩ : 1
  induction k using SimplexCategory.rec with | _ k
  apply ConcreteCategory.hom_ext
  intro c
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine nerve.ext_of_isThin (funext fun i ↦ ?_)
  rw [sdFaceNerveMap_app_obj, sdFaceNerveMap_app_obj, SimplexCategory.sd_map_app_obj]
  exact (sdFaceOrderHom_stdSimplex_map_comp f σ (c.obj i)).symm

end sdFaceNerveMap

variable (X : SSet.{u})

/-- The cocone on the subdivided simplices of a simplicial set sending a chain of faces to the
chain of their images. -/
private def sdToNerveSubcomplexCocone :
    Cocone ((CostructuredArrow.proj stdSimplex X ⋙ stdSimplex) ⋙ sd) where
  pt := nerve X.Subcomplex
  ι :=
    { app j := stdSimplex.sdIso.hom.app j.left ≫ sdFaceNerveMap (n := j.left.len) j.hom
      naturality {i j} f := by
        have h := sd_map_stdSimplex_map_comp_sdFaceNerveMap (n := i.left.len) (m := j.left.len)
          f.left j.hom
        rw [CostructuredArrow.w f] at h
        exact h.trans (Category.comp_id _).symm }

/-- The map from the subdivision of a simplicial set to the nerve of its subcomplexes, sending a
chain of faces of a simplex to the chain of their images. -/
def sdToNerveSubcomplex : sd.obj X ⟶ nerve X.Subcomplex :=
  (isColimitOfPreserves sd (denseAtUliftYoneda X)).desc (sdToNerveSubcomplexCocone X)

variable {X}

/-- On the subdivision of a simplex, the map to the nerve of subcomplexes takes images of
faces. -/
@[reassoc]
lemma sd_map_comp_sdToNerveSubcomplex {n : ℕ} (σ : Δ[n] ⟶ X) :
    sd.map σ ≫ sdToNerveSubcomplex X =
      stdSimplex.sdIso.hom.app ⦋n⦌ ≫ sdFaceNerveMap σ := by
  -- The leg of the subdivided colimit cocone at `σ` is `sd.map (𝟙 _ ≫ σ)`.
  refine (congrArg (· ≫ _) (congrArg sd.map (Category.id_comp σ).symm)).trans ?_
  exact (isColimitOfPreserves sd (denseAtUliftYoneda X)).fac (sdToNerveSubcomplexCocone X)
    (CostructuredArrow.mk (S := stdSimplex) (Y := ⦋n⦌) σ)

/-- The map to the nerve of subcomplexes on a chain of faces of a simplex. -/
@[simp]
lemma sdToNerveSubcomplex_app_sd_map {n k : ℕ} (σ : Δ[n] ⟶ X)
    (c : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌) :
    dsimp% (sdToNerveSubcomplex X).app _
      ((sd.map σ).app _ ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ c)) = (sdFaceNerveMap σ).app _ c := by
  have h : stdSimplex.sdIso.inv.app ⦋n⦌ ≫ sd.map σ ≫ sdToNerveSubcomplex X = sdFaceNerveMap σ := by
    rw [sd_map_comp_sdToNerveSubcomplex, Iso.inv_hom_id_app_assoc]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋k⦌)) c

/-- The map from the subdivision of a nonsingular simplicial set to the nerve of its
subcomplexes is a monomorphism: the largest face of a chain recovers the nondegenerate simplex
carrying it, and the faces of an embedded simplex have distinct images. -/
instance mono_sdToNerveSubcomplex [X.Nonsingular] : Mono (sdToNerveSubcomplex X) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨k⟩
  induction k using SimplexCategory.rec with | _ k
  rw [mono_iff_injective]
  intro a b hab
  obtain ⟨s, c, hc, rfl⟩ := exists_last_eq_univ_and_sd_map_yonedaEquiv_symm_eq X a
  obtain ⟨t, d, hd, rfl⟩ := exists_last_eq_univ_and_sd_map_yonedaEquiv_symm_eq X b
  rw [sdToNerveSubcomplex_app_sd_map, sdToNerveSubcomplex_app_sd_map] at hab
  have hlast (s : X.N) (c : (SimplexCategory.sd.obj ⦋s.dim⦌ : SSet.{u}) _⦋k⦌)
      (hc : ∀ a : ULift.{u} (Fin (s.dim + 1)), a ∈ (c.obj (Fin.last k)).finset) :
      ((sdFaceNerveMap (yonedaEquiv.symm s.simplex)).app _ c).obj (Fin.last k) =
        s.subcomplex := by
    rw [sdFaceNerveMap_app_obj, show c.obj (Fin.last k) =
      (⟨Finset.univ, Finset.univ_nonempty, fun a b ↦ le_total a b⟩ :
        NonemptyFiniteChains (ULift.{u} (Fin (s.dim + 1)))) from
      NonemptyFiniteChains.ext (Finset.eq_univ_of_forall (α := ULift.{u} (Fin (s.dim + 1))) hc),
      sdFaceOrderHom_univ, Subcomplex.range_eq_ofSimplex,
      Equiv.apply_symm_apply]
  have hst : s = t := N.subcomplex_injective ((hlast s c hc).symm.trans
    ((congrArg (fun z ↦ z.obj (Fin.last k)) hab).trans (hlast t d hd)))
  subst hst
  have := Nonsingular.mono' _ s.nonDegenerate
  obtain rfl : c = d := nerve.ext_of_isThin (funext fun i ↦ by
    have hi := congrArg (fun z ↦ z.obj i) hab
    simp only [sdFaceNerveMap_app_obj] at hi
    exact sdFaceOrderHom_injective _ hi)
  rfl

/-- The subdivision of a nonsingular simplicial set is nonsingular. -/
instance nonsingular_sd [X.Nonsingular] : (sd.obj X).Nonsingular :=
  .of_mono (sdToNerveSubcomplex X)

/-- Every iterated subdivision of a nonsingular simplicial set is nonsingular. -/
instance nonsingular_sdIter [X.Nonsingular] (r : ℕ) :
    ((TauCeti.SSet.sdIter r).obj X).Nonsingular := by
  induction r with
  | zero => exact inferInstanceAs X.Nonsingular
  | succ r ih => exact inferInstanceAs (sd.obj ((TauCeti.SSet.sdIter r).obj X)).Nonsingular

/-- The map to the nerve of subcomplexes is natural. -/
@[reassoc]
lemma sdToNerveSubcomplex_naturality {Y Z : SSet.{u}} (f : Y ⟶ Z) :
    sd.map f ≫ sdToNerveSubcomplex Z =
      sdToNerveSubcomplex Y ≫ nerveMap (Subcomplex.image_monotone f).functor := by
  refine (isColimitOfPreserves sd (denseAtUliftYoneda Y)).hom_ext fun j ↦ ?_
  dsimp
  rw [Category.id_comp, ← Functor.map_comp_assoc]
  refine (sd_map_comp_sdToNerveSubcomplex (n := j.left.len) (j.hom ≫ f)).trans
    (.trans ?_ (sd_map_comp_sdToNerveSubcomplex_assoc (n := j.left.len) j.hom _).symm)
  exact congrArg (stdSimplex.sdIso.hom.app ⦋j.left.len⦌ ≫ ·)
    (sdFaceNerveMap_comp (n := j.left.len) j.hom f)

/-- Subdivision preserves the boundary inclusions as monomorphisms. This is the case from which
`preservesMonomorphisms_sd` follows. -/
private lemma mono_sd_map_boundary_ι (n : ℕ) : Mono (sd.map (boundary.{u} n).ι) := by
  have := nerve.mono_nerveMap_of_injective (Subcomplex.image_monotone (boundary.{u} n).ι)
    (Subcomplex.image_injective _)
  have := Nonsingular.of_mono (boundary.{u} n).ι
  exact mono_of_mono_fac (sdToNerveSubcomplex_naturality (boundary.{u} n).ι)

open modelCategoryQuillen MorphismProperty in
/-- Subdivision preserves monomorphisms. -/
instance preservesMonomorphisms_sd : sd.{u}.PreservesMonomorphisms where
  preserves {Y Z} f _ := by
    -- Monomorphisms are the maps lifting against the maps `p` that boundary inclusions lift
    -- against. The right adjoint `ex` preserves such `p`, as standard simplices are nonsingular.
    have h : I.rlp.llp (sd.map f) := fun U V p hp ↦ by
      have hex : (monomorphisms SSet.{u}).rlp (ex.map p) := by
        rw [rlp_monomorphisms]
        rintro _ _ _ ⟨n⟩
        have := mono_sd_map_boundary_ι.{u} n
        rw [← rlp_monomorphisms] at hp
        rw [← sdExAdjunction.hasLiftingProperty_iff]
        exact hp _ (monomorphisms.infer_property _)
      rw [sdExAdjunction.hasLiftingProperty_iff]
      exact hex _ (monomorphisms.infer_property f)
    rwa [llp_rlp_I] at h

/-- Every iterated subdivision preserves monomorphisms. -/
instance preservesMonomorphisms_sdIter (r : ℕ) :
    (TauCeti.SSet.sdIter.{u} r).PreservesMonomorphisms := by
  induction r with
  | zero => exact inferInstanceAs (𝟭 SSet.{u}).PreservesMonomorphisms
  | succ r ih => exact inferInstanceAs (TauCeti.SSet.sdIter r ⋙ sd).PreservesMonomorphisms

end SSet
