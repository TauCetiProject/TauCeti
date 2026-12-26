/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialSet.Colimits
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite
import Mathlib.Data.Finset.Preimage

/-!
# The last-vertex map of a simplicial set

The last-vertex map sends a chain of nonempty faces of a standard simplex to the
simplex of their largest vertices. It extends to arbitrary simplicial sets through
the left Kan extension defining Mathlib's subdivision functor. Its naturality
allows subdivision and last-vertex precomposition to be used on simplicial pairs.

The construction uses `SSet.stdSimplex.sdIso` and `SSet.stdSimplex.isoNerve` to
retain Mathlib's subdivision and standard-simplex conventions.

`TauCeti.SSet.lastVertexIter` gives the iterated maps. Naturality supplies face,
degeneracy and subcomplex restriction squares. Original vertices are fixed, and
the new vertex of the subdivided interval maps to its last endpoint.

Subdivision and its iterates preserve finite simplicial sets and every dimension
bound. Thus repeatedly subdividing a finite simplicial pair retains finite sources
for the simplexwise extension and approximation arguments.

Every simplex of a subdivision is carried by a chain of faces whose largest face is a whole
simplex: on a standard simplex by restricting to the largest face of the chain
(`SSet.exists_last_eq_univ_and_sd_map_eq`), and on an arbitrary simplicial set by a nondegenerate
simplex (`SSet.exists_last_eq_univ_and_sd_map_yonedaEquiv_symm_eq`).

## References

* J. F. Jardine, *Simplicial approximation*, Theory and Applications of Categories
  12 (2004), 34–72.
-/

public section

universe u

open CategoryTheory CategoryTheory.Functor Opposite Simplicial
open PartialOrder

namespace SimplexCategory

/-- The monotone map sending a nonempty face of a simplex to its largest vertex. -/
noncomputable def lastVertexOrderHom (n : SimplexCategory) :
    NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) →o
      ULift.{u} (Fin (n.len + 1)) where
  toFun s := s.finset.max' s.nonempty
  monotone' _ _ h := Finset.max'_subset _ h

@[simp]
lemma lastVertexOrderHom_apply (n : SimplexCategory)
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) :
    lastVertexOrderHom n s = s.finset.max' s.nonempty := (rfl)

/-- A face has last vertex at most `i` exactly when every vertex of the face is at most `i`. -/
lemma lastVertexOrderHom_le_iff (n : SimplexCategory)
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) (i : ULift.{u} (Fin (n.len + 1))) :
    lastVertexOrderHom n s ≤ i ↔ ∀ j ∈ s.finset, j ≤ i := by
  rw [lastVertexOrderHom_apply, Finset.max'_le_iff]

/-- The order map sending each vertex to the nonempty initial segment ending there. -/
noncomputable def initialSegment (n : SimplexCategory) : ULift.{u} (Fin (n.len + 1)) →o
    NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) where
  toFun i :=
    { finset := Finset.univ.filter (· ≤ i)
      nonempty := ⟨i, by simp⟩
      comparable a b := le_total _ _ }
  monotone' i j hij := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.trans hij⟩

/-- The vertices of the initial segment ending at `i` are exactly the vertices at most `i`. -/
@[simp]
lemma mem_initialSegment_iff (n : SimplexCategory) (i j : ULift.{u} (Fin (n.len + 1))) :
    j ∈ (initialSegment n i).finset ↔ j ≤ i := by
  -- The underlying finite set of this chain is the filter defining the order map.
  change j ∈ Finset.univ.filter (fun k ↦ k ≤ i) ↔ j ≤ i
  simp

/-- Initial segments give a section of the last-vertex order map. -/
@[simp↓]
lemma lastVertexOrderHom_initialSegment (n : SimplexCategory)
    (i : ULift.{u} (Fin (n.len + 1))) : lastVertexOrderHom n (initialSegment n i) = i := by
  refine le_antisymm ((lastVertexOrderHom_le_iff n _ _).2 fun j hj ↦
    (mem_initialSegment_iff n i j).1 hj) ?_
  exact (lastVertexOrderHom_le_iff n (initialSegment n i) _).1 le_rfl i
    ((mem_initialSegment_iff n i i).2 le_rfl)

/-- Every nonempty face is contained in the initial segment ending at its maximum. -/
noncomputable def enlargement (n : SimplexCategory) :
    𝟭 _ ⟶ (lastVertexOrderHom.{u} n).monotone.functor ⋙
      (initialSegment n).monotone.functor where
  app s := homOfLE (show s ≤ initialSegment n (lastVertexOrderHom n s) from by
    intro i hi
    exact (mem_initialSegment_iff n _ i).2 ((lastVertexOrderHom_le_iff n s _).1 le_rfl i hi))

/-- Subdivision acts on each vertex of a chain by taking the image of the face. -/
@[simp]
lemma sd_map_app_obj {n m : SimplexCategory} (f : n ⟶ m) {d : SimplexCategoryᵒᵖ}
    (x : (sd.{u}.obj n).obj d) (k : Fin (d.unop.len + 1)) :
    ((sd.map f).app d x).obj k = (x.obj k).map (toPartOrd.map f).hom := (rfl)

/-- Taking the last vertex commutes with every simplex operator, including surjections. -/
lemma Hom.lastVertexOrderHom_map {n m : SimplexCategory} (f : n ⟶ m)
    (s : NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1)))) :
    lastVertexOrderHom m (s.map (toPartOrd.map f).hom) =
      toPartOrd.map f (lastVertexOrderHom n s) := by
  classical
  -- Align finite-image equality with the decidable equality used by the maximum theorem.
  let : DecidableEq (ULift.{u} (Fin (m.len + 1))) := LinearOrder.toDecidableEq
  let g : ULift.{u} (Fin (n.len + 1)) →o ULift.{u} (Fin (m.len + 1)) :=
    { toFun := fun x ↦ ULift.up (f x.down)
      monotone' := fun _ _ h ↦ f.toOrderHom.monotone h }
  have hmap : (s.map (toPartOrd.map f).hom).finset = s.finset.image g := by
    exact Finset.ext fun x ↦
      (NonemptyFiniteChains.mem_map_iff s (toPartOrd.map f).hom x).trans
        (@Finset.mem_image _ _ this (⇑g) s.finset x).symm
  rw [lastVertexOrderHom_apply]
  calc
    _ = (s.finset.image g).max' (s.nonempty.image g) := by
      congr 1
    _ = _ := Finset.max'_image g.monotone s.finset (s.nonempty.image g)

/-- The `i`-th vertex of the image of a chain of faces under a simplex operator is the image of its
`i`-th face. -/
@[simp]
lemma sd_map_app_obj {n m k : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (c : (sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌)
    (i : Fin (k + 1)) :
    ((sd.map f).app _ c).obj i =
      NonemptyFiniteChains.map (X := ULift.{u} (Fin (n + 1))) (Y := ULift.{u} (Fin (m + 1)))
        (c.obj i) (toPartOrd.map f).hom := (rfl)

private lemma sdLastVertexApp_apply (n : SimplexCategory) {d : ℕ}
    (s : (sd.obj n : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (nerveMap (lastVertexOrderHom n).monotone.functor ≫
      (SSet.stdSimplex.isoNerve n.len).inv).app _ s i =
      (lastVertexOrderHom n (s.obj i)).down := by
  dsimp only [NatTrans.comp_app]
  -- Evaluation of the nerve map is postcomposition with the maximum functor.
  exact SSet.stdSimplex.isoNerve_inv_app_apply
    ((nerveMap (lastVertexOrderHom n).monotone.functor).app _ s) i

end SimplexCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- The last-vertex map on the subdivisions of standard simplices. -/
noncomputable def sdLastVertex : sd.{u} ⟶ SSet.stdSimplex.{u} where
  app n := nerveMap (lastVertexOrderHom n).monotone.functor ≫
    (SSet.stdSimplex.isoNerve n.len).inv
  naturality {n m} f := by
    ext d s
    induction n using SimplexCategory.rec with | _ n
    induction m using SimplexCategory.rec with | _ m
    induction d using Opposite.rec with | _ d
    induction d using SimplexCategory.rec with | _ d
    apply SSet.stdSimplex.ext
    intro i
    -- Normalize the standard-simplex action and bundled chain types before using
    -- the coordinate formula; rewriting inside those dependent wrappers is ill-typed.
    change (nerveMap (lastVertexOrderHom ⦋m⦌).monotone.functor ≫
        (SSet.stdSimplex.isoNerve m).inv).app _ ((sd.map f).app _ s) i =
      f ((nerveMap (lastVertexOrderHom ⦋n⦌).monotone.functor ≫
        (SSet.stdSimplex.isoNerve n).inv).app _ s i)
    erw [sdLastVertexApp_apply ⦋m⦌, sdLastVertexApp_apply ⦋n⦌]
    exact congrArg (fun x : ULift.{u} (Fin (m + 1)) ↦ x.down)
      (f.lastVertexOrderHom_map (s.obj i))

end TauCeti.SimplexCategory

namespace SimplexCategory

open TauCeti.SimplexCategory

/-- In the nerve model of the standard simplex the comparison takes maxima of faces. -/
@[reassoc (attr := simp)]
lemma sdLastVertex_app_comp_isoNerve_hom (n : SimplexCategory) :
    sdLastVertex.{u}.app n ≫ (SSet.stdSimplex.isoNerve n.len).hom =
      nerveMap (lastVertexOrderHom n).monotone.functor := by
  -- In the nerve model the component of the comparison ends with the inverse isomorphism.
  change (nerveMap (lastVertexOrderHom.{u} n).monotone.functor ≫
    (SSet.stdSimplex.isoNerve n.len).inv) ≫ (SSet.stdSimplex.isoNerve n.len).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SimplexCategory

namespace TauCeti.SimplexCategory

open _root_.SimplexCategory

/-- The i-th vertex of the image is the maximum of the i-th face in the input chain. -/
@[simp]
lemma sdLastVertex_app_apply {n d : ℕ}
    (s : (sd.obj ⦋n⦌ : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (sdLastVertex.app ⦋n⦌).app _ s i =
      (lastVertexOrderHom ⦋n⦌ (s.obj i)).down := by
  exact sdLastVertexApp_apply ⦋n⦌ s i

end TauCeti.SimplexCategory

namespace TauCeti.SSet

open _root_.SSet

/-- The natural last-vertex map from subdivision to the original simplicial set. -/
noncomputable def lastVertex : sd.{u} ⟶ 𝟭 SSet.{u} :=
  sd.descOfIsLeftKanExtension stdSimplex.sdIso.inv _
    (SimplexCategory.sdLastVertex ≫ (Functor.rightUnitor stdSimplex).inv)

end TauCeti.SSet

namespace SimplexCategory

open SSet TauCeti.SSet

/-- The last-vertex map restricts along the Kan-extension unit to the map on faces. -/
@[reassoc (attr := simp)]
lemma sdIso_inv_lastVertex (n : SimplexCategory) :
    stdSimplex.sdIso.{u}.inv.app n ≫ lastVertex.app (stdSimplex.obj n) =
      TauCeti.SimplexCategory.sdLastVertex.{u}.app n := by
  simpa only [lastVertex, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Category.comp_id] using
    _root_.SSet.sd.descOfIsLeftKanExtension_fac_app stdSimplex.sdIso.inv _
      (TauCeti.SimplexCategory.sdLastVertex.{u} ≫ (Functor.rightUnitor stdSimplex).inv) n

end SimplexCategory

namespace TauCeti.SSet

open _root_.SSet

/-- On a standard simplex, the last-vertex map is the nerve of the maximum map. -/
lemma lastVertex_stdSimplex (n : ℕ) :
    lastVertex.app (Δ[n] : SSet.{u}) = stdSimplex.sdIso.hom.app ⦋n⦌ ≫
      SimplexCategory.sdLastVertex.app ⦋n⦌ := by
  exact ((stdSimplex.sdIso.app ⦋n⦌).inv_comp_eq).mp
    (SimplexCategory.sdIso_inv_lastVertex ⦋n⦌)

/-- For any simplex x, including a degenerate one, its subdivided representing map
sends a chain of standard faces to the image under x of the simplex of their maxima. -/
@[reassoc]
lemma sdIso_inv_sd_map_lastVertex {X : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) :
    stdSimplex.sdIso.inv.app ⦋n⦌ ≫ sd.map (yonedaEquiv.symm x) ≫ lastVertex.app X =
      SimplexCategory.sdLastVertex.app ⦋n⦌ ≫ yonedaEquiv.symm x := by
  rw [lastVertex.naturality, _root_.SimplexCategory.sdIso_inv_lastVertex_assoc, Functor.id_map]

/-- On an arbitrary simplex x, a chain maps to `X.map f.op x`, where f is the
simplex operator whose i-th value is the maximum of the i-th face, as computed by
`TauCeti.SimplexCategory.sdLastVertex_app_apply`. -/
@[simp]
lemma sdIso_inv_sd_map_lastVertex_apply {X : SSet.{u}} {n d : ℕ} (x : X _⦋n⦌)
    (s : (_root_.SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋d⦌) :
    dsimp% (lastVertex.app X).app _ ((sd.map (yonedaEquiv.symm x)).app _
      ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s)) =
        X.map (stdSimplex.objEquiv ((SimplexCategory.sdLastVertex.app ⦋n⦌).app _ s)).op x := by
  have h := congrArg (fun f : _root_.SimplexCategory.sd.obj ⦋n⦌ ⟶ X ↦
    f.app (op ⦋d⦌) s) (sdIso_inv_sd_map_lastVertex x)
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply,
    _root_.SSet.yonedaEquiv_symm_app] using h

/-- In nerve coordinates, the image simplex lists the largest vertices of its faces. -/
@[simp]
lemma lastVertex_stdSimplex_apply {n d : ℕ}
    (s : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    (dsimp% (lastVertex.app Δ[n]).app _ ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ s)) i =
      (SimplexCategory.lastVertexOrderHom ⦋n⦌ (s.obj i)).down := by
  have h := congrArg (fun f : SimplexCategory.sd.obj ⦋n⦌ ⟶ Δ[n] ↦
    f.app (op ⦋d⦌) s) (_root_.SimplexCategory.sdIso_inv_lastVertex.{u} ⦋n⦌)
  simpa only [NatTrans.comp_app, types_comp_apply, SimplexCategory.sdLastVertex_app_apply]
    using congrArg (fun t : Δ[n] _⦋d⦌ ↦ t i) h

/-- The iterated subdivision functor, with the newest subdivision applied last.
The recursion is exposed so its object types compute in iterated-map signatures. -/
@[expose] noncomputable def sdIter : ℕ → SSet.{u} ⥤ SSet.{u}
  | 0 => 𝟭 _
  | r + 1 => sdIter r ⋙ sd

@[simp]
lemma sdIter_zero : sdIter.{u} 0 = 𝟭 SSet := (rfl)

/-- At depth zero, iterated subdivision does not change a map. -/
lemma sdIter_zero_map {X Y : SSet.{u}} (f : X ⟶ Y) : (sdIter 0).map f = f := (rfl)

@[simp]
lemma sdIter_succ (r : ℕ) : sdIter.{u} (r + 1) = sdIter r ⋙ sd := (rfl)

/-- The iterated last-vertex map, removing the newest subdivision first. -/
noncomputable def lastVertexIter : (r : ℕ) → sdIter.{u} r ⟶ 𝟭 SSet
  | 0 => 𝟙 _
  | r + 1 => whiskerLeft (sdIter r) lastVertex ≫
      (Functor.rightUnitor (sdIter r)).hom ≫ lastVertexIter r

end TauCeti.SSet

namespace SSet

open TauCeti.SSet

/-- At depth zero, the iterated last-vertex map is the identity. -/
@[simp]
lemma lastVertexIter_zero_app (X : SSet.{u}) : (lastVertexIter 0).app X = 𝟙 X := (rfl)

/-- Remove the outermost subdivision before applying the previous iterate. -/
@[simp]
lemma lastVertexIter_succ_app (X : SSet.{u}) (r : ℕ) :
    (lastVertexIter (r + 1)).app X =
      lastVertex.app ((sdIter r).obj X) ≫ (lastVertexIter r).app X := by
  dsimp only [lastVertexIter, NatTrans.comp_app, whiskerLeft_app,
    Functor.rightUnitor_hom_app]
  exact congrArg (lastVertex.app ((sdIter r).obj X) ≫ ·) (Category.id_comp _)

end SSet

namespace TauCeti.SSet

open _root_.SSet

/-- Split an iterated subdivision into two successive refinement depths. -/
noncomputable def sdIterAddIso (r : ℕ) : (s : ℕ) →
    sdIter.{u} (r + s) ≅ sdIter r ⋙ sdIter s
  | 0 => (Functor.rightUnitor (sdIter r)).symm
  | s + 1 => isoWhiskerRight (sdIterAddIso r s) sd ≪≫
      Functor.associator (sdIter r) (sdIter s) sd

end TauCeti.SSet

namespace SSet

open TauCeti.SSet

/-- At zero additional depth, the refinement comparison is the identity. -/
@[simp]
lemma sdIterAddIso_zero_hom_app (X : SSet.{u}) (r : ℕ) :
    (sdIterAddIso r 0).hom.app X = 𝟙 ((sdIter r).obj X) := (rfl)

/-- At successor depth, subdivision carries the preceding comparison. -/
@[simp]
lemma sdIterAddIso_succ_hom_app (X : SSet.{u}) (r s : ℕ) :
    (sdIterAddIso r (s + 1)).hom.app X = sd.map ((sdIterAddIso r s).hom.app X) := by
  dsimp only [sdIterAddIso, Iso.trans_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app, Functor.associator_hom_app]
  exact Category.comp_id _

/-- Collapsing two successive refinements agrees with collapsing their total depth. -/
@[reassoc]
lemma sdIterAddIso_hom_app_lastVertexIter (X : SSet.{u}) (r s : ℕ) :
    (sdIterAddIso r s).hom.app X ≫
      (lastVertexIter s).app ((sdIter r).obj X) ≫ (lastVertexIter r).app X =
        (lastVertexIter (r + s)).app X := by
  induction s with
  | zero =>
    dsimp only [Nat.add_zero, sdIter, Functor.id_obj, Functor.comp_obj]
    simp only [sdIterAddIso_zero_hom_app, lastVertexIter_zero_app, Category.id_comp]
  | succ s ih =>
    dsimp only [Nat.add_succ, sdIter, Functor.comp_obj]
    rw [sdIterAddIso_succ_hom_app, lastVertexIter_succ_app, lastVertexIter_succ_app]
    simp only [Functor.comp_obj] at *
    rw [← Category.assoc, ← Category.assoc, lastVertex.naturality]
    simpa only [Functor.id_map, Category.assoc] using
      congrArg (lastVertex.app ((sdIter (r + s)).obj X) ≫ ·) ih

end SSet

namespace TauCeti.SSet.stdSimplex

open _root_.SSet

/-- Face coordinates for the vertices of a subdivided standard simplex. -/
noncomputable def sdVertex (n : ℕ) :
    NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) ≃ (sd.obj Δ[n]) _⦋0⦌ :=
  nerveEquiv.symm.trans ((stdSimplex.sdIso.app ⦋n⦌).symm.app (op ⦋0⦌)).toEquiv

/-- Recover the nonempty face represented by a subdivision vertex. -/
lemma sdVertex_symm_apply (n : ℕ) (x : (sd.obj (Δ[n] : SSet.{u})) _⦋0⦌) :
    (sdVertex n).symm x =
      nerveEquiv ((stdSimplex.sdIso.hom.app ⦋n⦌).app (op ⦋0⦌) x) := (rfl)

end TauCeti.SSet.stdSimplex

namespace SSet

open TauCeti.SSet PartialOrder

/-- Subdivision of a standard simplex has no nondegenerate simplices above
the dimension of the original simplex. -/
instance hasDimensionLT_sd_stdSimplex (n : ℕ) :
    (sd.obj (Δ[n] : SSet.{u})).HasDimensionLT (n + 1) := by
  classical
  let P := NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))
  let r : P → Fin (n + 1) := fun s ↦ ⟨s.finset.card - 1, by
    have := Finset.card_le_univ s.finset
    simp only [Fintype.card_ulift, Fintype.card_fin] at this
    have := Finset.card_pos.mpr s.nonempty
    omega⟩
  have hr : StrictMono r := by
    intro s t hst
    have hcard := Finset.card_lt_card ((NonemptyFiniteChains.lt_iff s t).mp hst)
    have := Finset.card_pos.mpr s.nonempty
    exact Fin.mk_lt_mk.mpr (by omega)
  have := PartialOrder.hasDimensionLT_nerve_of_strictMono P r hr
  exact (hasDimensionLT_iff_of_iso (stdSimplex.sdIso.app ⦋n⦌) (n + 1)).mpr this

/-- Subdivision of a standard simplex is a finite simplicial set. -/
instance finite_sd_stdSimplex (n : ℕ) : (sd.obj (Δ[n] : SSet.{u})).Finite := by
  have : Finite (NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :=
    Finite.of_injective NonemptyFiniteChains.finset (fun _ _ h ↦
      NonemptyFiniteChains.ext h)
  have : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}).Finite :=
    inferInstanceAs (nerve (NonemptyFiniteChains (ULift.{u} (Fin (n + 1))))).Finite
  exact finite_of_iso (stdSimplex.sdIso.app ⦋n⦌).symm

/-- Subdivision preserves every dimension bound, including dimension `< 0`
for the empty simplicial set. -/
instance hasDimensionLT_sd (X : SSet.{u}) (d : ℕ) [X.HasDimensionLT d] :
    (sd.obj X).HasDimensionLT d := by
  rw [← hasDimensionLT_subcomplex_top_iff,
    ← iSup_range_map_yonedaEquiv_symm_eq_top X sd, hasDimensionLT_iSup_iff]
  intro s
  have hdim := X.dim_lt_of_nonDegenerate ⟨s.simplex, s.nonDegenerate⟩ d
  have := hasDimensionLT_of_le (sd.obj (Δ[s.dim] : SSet.{u})) (s.dim + 1) d
    (by omega)
  infer_instance

/-- Subdivision of a finite simplicial set is finite. -/
instance finite_sd (X : SSet.{u}) [X.Finite] : (sd.obj X).Finite := by
  rw [← finite_subcomplex_top_iff,
    ← iSup_range_map_yonedaEquiv_symm_eq_top X sd, finite_iSup_iff]
  intro s
  infer_instance

/-- Iterated subdivision preserves the dimension bound of its source. -/
instance hasDimensionLT_sdIter (X : SSet.{u}) (d r : ℕ) [X.HasDimensionLT d] :
    ((sdIter r).obj X).HasDimensionLT d := by
  induction r with
  | zero => exact inferInstanceAs (X.HasDimensionLT d)
  | succ r ih => exact inferInstanceAs ((sd.obj ((sdIter r).obj X)).HasDimensionLT d)

/-- Every finite iteration of subdivision of a finite simplicial set is finite. -/
instance finite_sdIter (X : SSet.{u}) (r : ℕ) [X.Finite] :
    ((sdIter r).obj X).Finite := by
  induction r with
  | zero => exact inferInstanceAs X.Finite
  | succ r ih => exact inferInstanceAs (sd.obj ((sdIter r).obj X)).Finite

/-- Every chain of faces of `Δ[n]` is the image of a chain of faces of a face of `Δ[n]`, namely
of the largest face in the chain, whose largest face is the whole face. -/
lemma exists_last_eq_univ_and_sd_map_eq {n k : ℕ}
    (c : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌) :
    ∃ (d : ℕ) (f : ⦋d⦌ ⟶ ⦋n⦌) (_ : Mono f)
      (c' : (SimplexCategory.sd.obj ⦋d⦌ : SSet.{u}) _⦋k⦌),
      (∀ a : ULift.{u} (Fin (d + 1)), a ∈ (c'.obj (Fin.last k)).finset) ∧
        (SimplexCategory.sd.map f).app _ c' = c := by
  classical
  let F : Fin (k + 1) → Finset (ULift.{u} (Fin (n + 1))) := fun i ↦ (c.obj i).finset
  have hF : Monotone F := fun i j hij ↦ (c.map (homOfLE hij)).le
  let S : Finset (Fin (n + 1)) := (F (Fin.last k)).map Equiv.ulift.toEmbedding
  have hS : S.card = S.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ((c.obj (Fin.last k)).nonempty.map))).symm
  let e := S.orderEmbOfFin hS
  let g : ULift.{u} (Fin (S.card - 1 + 1)) → ULift.{u} (Fin (n + 1)) := fun a ↦ ⟨e a.down⟩
  have hg : Function.Injective g := fun a b h ↦ ULift.ext (e.injective (congrArg ULift.down h))
  have hmem (i : Fin (k + 1)) (x : ULift.{u} (Fin (n + 1))) (hx : x ∈ F i) :
      x ∈ Set.range g := by
    have hx' : x.down ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S hS]
      exact Finset.mem_map_equiv.2 (hF (Fin.le_last i) hx)
    obtain ⟨a, ha⟩ := hx'
    exact ⟨⟨a⟩, ULift.ext ha⟩
  let c'' : Fin (k + 1) →o NonemptyFiniteChains (ULift.{u} (Fin (S.card - 1 + 1))) :=
    { toFun i :=
        { finset := (F i).preimage g hg.injOn
          nonempty := by
            obtain ⟨x, hx⟩ := (c.obj i).nonempty
            obtain ⟨a, rfl⟩ := hmem i x hx
            exact ⟨a, Finset.mem_preimage.2 hx⟩
          comparable a b := le_total a b }
      monotone' _ _ hij := Finset.monotone_preimage hg (hF hij) }
  refine ⟨S.card - 1, SimplexCategory.mkHom e.toOrderHom,
    SimplexCategory.mono_iff_injective.2 e.injective, c''.monotone.functor, ?_, ?_⟩
  · -- The vertices of the last chain are the preimage finset it is built from.
    refine fun a ↦ show a ∈ (F (Fin.last k)).preimage g hg.injOn from
      Finset.mem_preimage.2 ?_
    exact Finset.mem_map_equiv.1 (Finset.orderEmbOfFin_mem S hS a.down)
  · apply nerve.ext_of_isThin
    funext i
    -- The simplex operator given by `e` acts on lifted vertices as `g`.
    have h (x) : (∃ a ∈ (F i).preimage g hg.injOn, g a = x) ↔ x ∈ F i := by
      rw [← Finset.mem_image, Finset.image_preimage, Finset.filter_true_of_mem (hmem i)]
    refine (SimplexCategory.sd_map_app_obj _ _ i).trans ?_
    exact NonemptyFiniteChains.ext (Finset.ext fun x ↦
      (NonemptyFiniteChains.mem_map_iff _ _ x).trans (h x))

/-- Every simplex of the subdivision of a simplicial set is the image of a chain of faces of a
nondegenerate simplex whose largest face is the whole simplex. -/
lemma exists_last_eq_univ_and_sd_map_yonedaEquiv_symm_eq (X : SSet.{u}) {k : ℕ}
    (a : (sd.obj X) _⦋k⦌) :
    ∃ (s : X.N) (c : (SimplexCategory.sd.obj ⦋s.dim⦌ : SSet.{u}) _⦋k⦌),
      (∀ a : ULift.{u} (Fin (s.dim + 1)), a ∈ (c.obj (Fin.last k)).finset) ∧
        (sd.map (yonedaEquiv.symm s.simplex)).app _
          ((stdSimplex.sdIso.inv.app ⦋s.dim⦌).app _ c) = a := by
  have ha : a ∈ (⊤ : (sd.obj X).Subcomplex).obj _ := trivial
  rw [← iSup_range_map_yonedaEquiv_symm_eq_top X sd, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
  obtain ⟨s, y, rfl⟩ := ha
  obtain ⟨d, f, _, c, hc, hfc⟩ :=
    exists_last_eq_univ_and_sd_map_eq ((stdSimplex.sdIso.hom.app ⦋s.dim⦌).app _ y)
  -- The face carrying the chain degenerates from a nondegenerate simplex `t` along `π`.
  let x : X _⦋d⦌ := yonedaEquiv (stdSimplex.map f ≫ yonedaEquiv.symm s.simplex)
  let t := (S.mk x).toN
  let π : ⦋d⦌ ⟶ ⦋t.dim⦌ := (S.mk x).toNπ
  have hπ : yonedaEquiv.symm x = stdSimplex.map π ≫ yonedaEquiv.symm t.simplex := by
    rw [yonedaEquiv_symm_naturality_left, S.map_toNπ_op_apply]
  have hx : stdSimplex.map f ≫ yonedaEquiv.symm s.simplex =
      stdSimplex.map π ≫ yonedaEquiv.symm t.simplex :=
    (yonedaEquiv.symm_apply_apply _).symm.trans hπ
  refine ⟨t, (SimplexCategory.sd.map π).app _ c, fun b ↦ ?_, ?_⟩
  · obtain ⟨b', hb'⟩ := SimplexCategory.epi_iff_surjective.1
      (inferInstance : Epi (S.mk x).toNπ) b.down
    rw [SimplexCategory.sd_map_app_obj]
    exact (NonemptyFiniteChains.mem_map_iff _ _ b).2
      ⟨⟨b'⟩, hc ⟨b'⟩, (SimplexCategory.toPartOrd_map_apply π b').trans (ULift.ext hb')⟩
  · -- Both composites send a chain of faces to its image in `sd X`, by naturality of `sdIso`.
    have key {m : ℕ} (g : ⦋d⦌ ⟶ ⦋m⦌) (σ : Δ[m] ⟶ X) :
        SimplexCategory.sd.map g ≫ stdSimplex.sdIso.inv.app ⦋m⦌ ≫ sd.map σ =
          stdSimplex.sdIso.inv.app ⦋d⦌ ≫ sd.map (stdSimplex.map g ≫ σ) := by
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      exact stdSimplex.sdIso.inv.naturality g
    have h := (key π _).trans ((congrArg (fun φ ↦ _ ≫ sd.map φ) hx.symm).trans (key f _).symm)
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋k⦌)) c).trans ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hfc]
    congr 1
    exact congrArg (fun φ ↦ φ.app (op ⦋k⦌) y) (stdSimplex.sdIso.app ⦋s.dim⦌).hom_inv_id

end SSet

namespace PartialOrder.NonemptyFiniteChains

open SSet TauCeti.SSet.stdSimplex TauCeti.SSet

lemma sdVertex_def {n : ℕ} (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdVertex n s = (stdSimplex.sdIso.inv.app ⦋n⦌).app (op ⦋0⦌)
      (ComposableArrows.mk₀ s) := (rfl)

/-- The vertex corresponding to a face maps to its largest vertex. -/
@[simp]
lemma lastVertex_sdVertex {n : ℕ} (s : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    dsimp% (lastVertex.app Δ[n]).app _ (sdVertex n s) =
      stdSimplex.const n (SimplexCategory.lastVertexOrderHom ⦋n⦌ s).down (op ⦋0⦌) := by
  rw [s.sdVertex_def]
  apply stdSimplex.obj₀Equiv.injective
  exact lastVertex_stdSimplex_apply (ComposableArrows.mk₀ s) 0

end PartialOrder.NonemptyFiniteChains

namespace TauCeti.SSet

open _root_.SSet

/-- Every vertex of an arbitrary simplicial set is fixed after subdivision of its
representing zero-simplex, regardless of the choice of subdivided vertex. -/
@[simp]
lemma lastVertex_sd_map_vertex {X : SSet.{u}} (x : X _⦋0⦌)
    (v : (sd.obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    dsimp% (lastVertex.app X).app _ ((sd.map (const x)).app _ v) = x := by
  obtain ⟨s, rfl⟩ := (stdSimplex.sdVertex 0).surjective v
  rw [← yonedaEquiv_symm_zero, s.sdVertex_def]
  have hcomp := sdIso_inv_sd_map_lastVertex_apply x (ComposableArrows.mk₀ s)
  refine hcomp.trans ?_
  have h : _root_.SSet.stdSimplex.objEquiv
      ((SimplexCategory.sdLastVertex.app ⦋0⦌).app (op ⦋0⦌)
        (ComposableArrows.mk₀ s)) = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [h, op_id, X.map_id]
  exact CategoryTheory.id_apply _

end TauCeti.SSet

namespace TauCeti.SSet.stdSimplex

open _root_.SSet
open PartialOrder.NonemptyFiniteChains

/-- Original vertices are fixed by the last-vertex map, in every dimension. -/
example {n : ℕ} (a : Fin (n + 1)) :
    dsimp% (lastVertex.app Δ[n]).app _
        (sdVertex n ⟨{ULift.up a}, Finset.singleton_nonempty _, fun i j ↦ le_total i j⟩) =
      stdSimplex.const n a (op ⦋0⦌) := by
  rw [lastVertex_sdVertex, SimplexCategory.lastVertexOrderHom_apply]
  simp

/-- The new vertex of the subdivided interval maps to the last endpoint. -/
example :
    (lastVertex.{u}.app Δ[1]).app _
        (sdVertex 1 ⟨{ULift.up (0 : Fin 2), ULift.up 1}, Finset.insert_nonempty _ _,
          fun i j ↦ le_total i j⟩) = stdSimplex.const 1 1 (op ⦋0⦌) := by
  have hmax : ({ULift.up (0 : Fin 2), ULift.up 1} : Finset (ULift.{u} (Fin 2))).max'
      (Finset.insert_nonempty _ _) = ULift.up 1 := by
    apply (Finset.max'_eq_iff _ _ _).mpr
    simp
  rw [lastVertex_sdVertex, SimplexCategory.lastVertexOrderHom_apply]
  exact congrArg (fun v : ULift.{u} (Fin 2) ↦ stdSimplex.const 1 v.down (op ⦋0⦌)) hmax

end TauCeti.SSet.stdSimplex
