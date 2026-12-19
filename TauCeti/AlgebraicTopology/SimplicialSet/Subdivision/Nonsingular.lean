/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Subdivision
public import TauCeti.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.NonsingularColimit

/-!
# Subdivision of nonsingular simplicial sets

A simplicial set is nonsingular when each of its nondegenerate simplices is embedded
(`SSet.Nonsingular`). This file proves that Mathlib's subdivision `SSet.sd` preserves
nonsingular simplicial sets, and monomorphisms into them, so that the iterates
`TauCeti.SSet.sdIter r` of a nonsingular simplicial set are nonsingular as well. This is
what allows the barycentric comparison of a nonsingular simplicial set with its subdivision
to be iterated.

A nonsingular simplicial set `X` is the colimit of the standard simplices of its
nondegenerate simplices (`SSet.isColimitCoconeN'`), and subdivision preserves this colimit.
On the subdivision of a simplex `σ : Δ[n] ⟶ X`, a chain of faces of `Δ[n]` is sent to the
chain of their images in the lattice of subcomplexes of `X` (`SSet.sdFaceOrderHom`).
These maps glue to `SSet.sdToNerveSubcomplex X : sd X ⟶ nerve X.Subcomplex`. Every simplex
of `sd X` is a chain of faces of a nondegenerate simplex whose largest face is that whole
simplex (`SSet.exists_sd_map_yonedaEquiv_symm_eq`); the largest face of its image recovers the
simplex, and distinct faces of an embedded simplex have distinct images, so the map is a
monomorphism (`SSet.mono_sdToNerveSubcomplex`). Nerves of partial orders are nonsingular,
hence so is `sd X` (`SSet.nonsingular_sd`).

## Main results

* `SSet.nonsingular_sd`, `SSet.nonsingular_sdIter`: subdivision and its iterates preserve
  nonsingular simplicial sets.
* `SSet.mono_sd_map`, `SSet.mono_sdIter_map`: subdivision and its iterates preserve
  monomorphisms into nonsingular simplicial sets.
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

namespace stdSimplex

/-- A map of standard simplices carries the face spanned by `S` onto the face spanned by the
image of `S`. -/
lemma face_image_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (S : Finset (Fin (n + 1))) :
    (face.{u} S).image (stdSimplex.map f) = face (S.image f) := by
  classical
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ k
  simp only [Subcomplex.image_obj, Set.mem_image, mem_face_iff, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨y i, hy i, rfl⟩
  · intro hx
    -- Lift each vertex of `x` to the least vertex of `S` above it; this lift is monotone.
    have hne (i : Fin (k + 1)) : (S.filter (fun a ↦ f a = x i)).Nonempty := by
      obtain ⟨a, ha, h⟩ := hx i
      exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
    let y (i : Fin (k + 1)) : Fin (n + 1) := (S.filter (fun a ↦ f a = x i)).min' (hne i)
    have hy (i : Fin (k + 1)) : y i ∈ S ∧ f (y i) = x i :=
      Finset.mem_filter.1 (Finset.min'_mem _ _)
    refine ⟨objMk ⟨y, fun i j hij ↦ ?_⟩, fun i ↦ (hy i).1, ?_⟩
    · by_contra h
      have hle : x j ≤ x i := by
        rw [← (hy i).2, ← (hy j).2]
        exact f.toOrderHom.monotone (not_le.1 h).le
      have heq : x i = x j := le_antisymm ((objEquiv x).toOrderHom.monotone hij) hle
      exact h (le_of_eq (by simp only [y, heq]))
    · apply stdSimplex.ext
      intro i
      exact (hy i).2

/-- The standard simplex functor preserves monomorphisms. -/
instance mono_map {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) [Mono f] : Mono (stdSimplex.{u}.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro a b h
  apply objEquiv.injective
  rw [← cancel_mono f]
  exact objEquiv.symm.injective h

end stdSimplex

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
lemma sdFaceOrderHom_univ {n : ℕ} (σ : Δ[n] ⟶ X) :
    sdFaceOrderHom σ ⟨Finset.univ, Finset.univ_nonempty, fun a b ↦ le_total a b⟩ =
      Subcomplex.range σ := by
  rw [sdFaceOrderHom_apply, ← Subcomplex.image_top]
  congr 1
  convert face_univ.{u} n
  ext a
  simp

/-- The faces of an embedded simplex are distinct. -/
lemma sdFaceOrderHom_injective {n : ℕ} (σ : Δ[n] ⟶ X) [Mono σ] :
    Function.Injective (sdFaceOrderHom σ) := by
  intro c d h
  simp only [sdFaceOrderHom_apply] at h
  have h₁ := (Subcomplex.image_le_image_iff σ).1 h.le
  have h₂ := (Subcomplex.image_le_image_iff σ).1 h.ge
  rw [face_le_face_iff, Finset.map_subset_map] at h₁ h₂
  exact NonemptyFiniteChains.ext (le_antisymm h₁ h₂)

/-- The faces of a simplex precomposed with a map of standard simplices are the faces spanned
by the image chains. -/
lemma sdFaceOrderHom_stdSimplex_map_comp {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : Δ[m] ⟶ X) (c : NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))) :
    sdFaceOrderHom (stdSimplex.map f ≫ σ) c =
      sdFaceOrderHom σ (c.map (SimplexCategory.toPartOrd.map f).hom) := by
  rw [sdFaceOrderHom_apply, sdFaceOrderHom_apply, Subcomplex.image_comp, face_image_map]
  congr 2
  ext a
  rw [Finset.mem_image, Finset.mem_map_equiv]
  refine Iff.trans ?_
    (NonemptyFiniteChains.mem_map_iff c (SimplexCategory.toPartOrd.map f).hom _).symm
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [Finset.mem_map_equiv] at hb
    exact ⟨_, hb, rfl⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨b.down, Finset.mem_map_equiv.2 hb, ?_⟩
    rw [← Equiv.ulift.symm.apply_eq_iff_eq, ← h]
    rfl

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

/-- The face maps of a simplex and of its precomposition with a map of standard simplices are
compatible with subdivision. -/
private lemma sd_map_stdSimplex_map_sdFaceNerveMap {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (σ : Δ[m] ⟶ X) :
    sd.map (stdSimplex.map f) ≫ stdSimplex.sdIso.hom.app ⦋m⦌ ≫ sdFaceNerveMap σ =
      stdSimplex.sdIso.hom.app ⦋n⦌ ≫ sdFaceNerveMap (stdSimplex.map f ≫ σ) := by
  have h := stdSimplex.sdIso.{u}.hom.naturality f
  dsimp only [Functor.comp_map] at h
  rw [← Category.assoc, h, Category.assoc]
  congr 1
  ext ⟨k⟩ c : 4
  induction k using SimplexCategory.rec with | _ k
  apply nerve.ext_of_isThin
  funext i
  exact (sdFaceOrderHom_stdSimplex_map_comp f σ (c.obj i)).symm

end sdFaceNerveMap

/-- Every chain of faces of `Δ[n]` is the image of a chain of faces of a face of `Δ[n]`, namely
of the largest face in the chain, whose largest face is the whole face. -/
lemma exists_sd_map_eq_of_last_eq_univ {n k : ℕ}
    (c : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌) :
    ∃ (d : ℕ) (f : ⦋d⦌ ⟶ ⦋n⦌) (_ : Mono f)
      (c' : (SimplexCategory.sd.obj ⦋d⦌ : SSet.{u}) _⦋k⦌),
      (∀ a : ULift.{u} (Fin (d + 1)), a ∈ (c'.obj (Fin.last k)).finset) ∧
        (SimplexCategory.sd.map f).app _ c' = c := by
  classical
  let F : Fin (k + 1) → Finset (ULift.{u} (Fin (n + 1))) := fun i ↦ (c.obj i).finset
  have hF {i j : Fin (k + 1)} (hij : i ≤ j) : F i ⊆ F j := (c.map (homOfLE hij)).le
  let S : Finset (Fin (n + 1)) := (F (Fin.last k)).map Equiv.ulift.toEmbedding
  have hS : S.card = S.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ((c.obj (Fin.last k)).nonempty.map))).symm
  let e := S.orderEmbOfFin hS
  let g : ULift.{u} (Fin (S.card - 1 + 1)) → ULift.{u} (Fin (n + 1)) := fun a ↦ ⟨e a.down⟩
  have hg : Function.Injective g := fun a b h ↦ ULift.ext (e.injective (congrArg ULift.down h))
  have hmem (i : Fin (k + 1)) {x : ULift.{u} (Fin (n + 1))} (hx : x ∈ F i) : ∃ a, g a = x := by
    have hx' : x.down ∈ S := Finset.mem_map_equiv.2 (hF (Fin.le_last i) hx)
    have hx'' : x.down ∈ Set.range e := by rwa [Finset.range_orderEmbOfFin S hS]
    obtain ⟨a, ha⟩ := hx''
    exact ⟨⟨a⟩, ULift.ext ha⟩
  let c'' : Fin (k + 1) →o NonemptyFiniteChains (ULift.{u} (Fin (S.card - 1 + 1))) :=
    { toFun i :=
        { finset := (F i).preimage g hg.injOn
          nonempty := by
            obtain ⟨x, hx⟩ := (c.obj i).nonempty
            obtain ⟨a, rfl⟩ := hmem i hx
            exact ⟨a, Finset.mem_preimage.2 hx⟩
          comparable a b := le_total a b }
      monotone' i j hij a ha := by
        -- Unfold the chain structure to the preimage finsets it is built from.
        have ha' : g a ∈ F i :=
          Finset.mem_preimage.1 (show a ∈ (F i).preimage g hg.injOn from ha)
        change a ∈ (F j).preimage g hg.injOn
        exact Finset.mem_preimage.2 (hF hij ha') }
  refine ⟨S.card - 1, SimplexCategory.mkHom e.toOrderHom,
    SimplexCategory.mono_iff_injective.2 e.injective, c''.monotone.functor, ?_, ?_⟩
  · -- The vertices of the last chain are the preimage finset it is built from.
    refine fun a ↦ show a ∈ (F (Fin.last k)).preimage g hg.injOn from
      Finset.mem_preimage.2 ?_
    have ha : e a.down ∈ S := Finset.orderEmbOfFin_mem S hS a.down
    exact Finset.mem_map_equiv.1 ha
  · apply nerve.ext_of_isThin
    funext i
    refine NonemptyFiniteChains.ext (Finset.ext fun x ↦ ?_)
    refine (NonemptyFiniteChains.mem_map_iff _ _ x).trans ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact (Finset.mem_preimage (f := g) (s := F i) (hf := hg.injOn)).1 ha
    · obtain ⟨a, rfl⟩ := hmem i hx
      exact ⟨a, (Finset.mem_preimage (f := g) (s := F i) (hf := hg.injOn)).2 hx, rfl⟩

variable (X : SSet.{u}) [X.Nonsingular]

/-- The cocone on the subdivided nondegenerate simplices of a nonsingular simplicial set
sending a chain of faces to the chain of their images. -/
private def sdToNerveSubcomplexCocone : Cocone (X.functorN' ⋙ sd) where
  pt := nerve X.Subcomplex
  ι :=
    { app s := stdSimplex.sdIso.hom.app ⦋s.dim⦌ ≫ sdFaceNerveMap (yonedaEquiv.symm s.simplex)
      naturality {s t} f := by
        have h := sd_map_stdSimplex_map_sdFaceNerveMap (N.monoOfLE (leOfHom f))
          (yonedaEquiv.symm t.simplex)
        rw [N.stdSimplex_map_monoOfLE_yonedaEquiv_symm_simplex] at h
        exact h.trans (Category.comp_id _).symm }

/-- The map from the subdivision of a nonsingular simplicial set to the nerve of its
subcomplexes, sending a chain of faces of a simplex to the chain of their images. -/
def sdToNerveSubcomplex : sd.obj X ⟶ nerve X.Subcomplex :=
  (isColimitOfPreserves sd X.isColimitCoconeN').desc (sdToNerveSubcomplexCocone X)

variable {X}

/-- On the subdivision of a simplex, the map to the nerve of subcomplexes takes images of
faces. -/
@[reassoc]
lemma sd_map_sdToNerveSubcomplex {n : ℕ} (σ : Δ[n] ⟶ X) :
    sd.map σ ≫ sdToNerveSubcomplex X =
      stdSimplex.sdIso.hom.app ⦋n⦌ ≫ sdFaceNerveMap σ := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective σ
  -- Factor the simplex through the nondegenerate simplex it degenerates from.
  let s := (S.mk x).toN
  have hx : yonedaEquiv.symm x =
      stdSimplex.map (S.mk x).toNπ ≫ yonedaEquiv.symm s.simplex := by
    rw [yonedaEquiv_symm_naturality_left, S.map_toNπ_op_apply]
  have hs : sd.map (yonedaEquiv.symm s.simplex) ≫ sdToNerveSubcomplex X =
      stdSimplex.sdIso.hom.app ⦋s.dim⦌ ≫ sdFaceNerveMap (yonedaEquiv.symm s.simplex) :=
    (isColimitOfPreserves sd X.isColimitCoconeN').fac (sdToNerveSubcomplexCocone X) s
  rw [hx, sd.map_comp, Category.assoc, hs]
  exact sd_map_stdSimplex_map_sdFaceNerveMap _ _

variable (X) in
/-- Every simplex of the subdivision of a nonsingular simplicial set is the image of a chain of
faces of a nondegenerate simplex whose largest face is the whole simplex. -/
lemma exists_sd_map_yonedaEquiv_symm_eq {k : ℕ} (a : (sd.obj X) _⦋k⦌) :
    ∃ (s : X.N) (c : (SimplexCategory.sd.obj ⦋s.dim⦌ : SSet.{u}) _⦋k⦌),
      (∀ a : ULift.{u} (Fin (s.dim + 1)), a ∈ (c.obj (Fin.last k)).finset) ∧
        (sd.map (yonedaEquiv.symm s.simplex)).app _
          ((stdSimplex.sdIso.inv.app ⦋s.dim⦌).app _ c) = a := by
  have ha : a ∈ (⊤ : (sd.obj X).Subcomplex).obj _ := trivial
  rw [← iSup_range_map_yonedaEquiv_symm_eq_top X sd, Subfunctor.iSup_obj, Set.mem_iUnion] at ha
  obtain ⟨s, y, rfl⟩ := ha
  obtain ⟨d, f, _, c, hc, hfc⟩ :=
    exists_sd_map_eq_of_last_eq_univ ((stdSimplex.sdIso.hom.app ⦋s.dim⦌).app _ y)
  have := Nonsingular.mono' _ s.nonDegenerate
  have hx : Mono (yonedaEquiv.symm (yonedaEquiv (stdSimplex.map f ≫
      yonedaEquiv.symm s.simplex))) := by
    rw [Equiv.symm_apply_apply]
    infer_instance
  refine ⟨N.mk (yonedaEquiv (stdSimplex.map f ≫ yonedaEquiv.symm s.simplex))
    (mem_nonDegenerate_of_mono _), c, hc, ?_⟩
  have key : stdSimplex.sdIso.inv.app ⦋d⦌ ≫ sd.map (stdSimplex.map f ≫
      yonedaEquiv.symm s.simplex) = SimplexCategory.sd.map f ≫
        stdSimplex.sdIso.inv.app ⦋s.dim⦌ ≫ sd.map (yonedaEquiv.symm s.simplex) := by
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (stdSimplex.sdIso.inv.naturality f).symm
  -- The dimension and simplex of `N.mk` are the given ones by definition.
  change (stdSimplex.sdIso.inv.app ⦋d⦌ ≫ sd.map (yonedaEquiv.symm (yonedaEquiv
    (stdSimplex.map f ≫ yonedaEquiv.symm s.simplex)))).app (op ⦋k⦌) c = _
  rw [Equiv.symm_apply_apply, key, NatTrans.comp_app, NatTrans.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hfc]
  congr 1
  exact congrArg (fun φ ↦ φ.app (op ⦋k⦌) y) (stdSimplex.sdIso.app ⦋s.dim⦌).hom_inv_id

/-- The map to the nerve of subcomplexes on a chain of faces of a simplex. -/
lemma sdToNerveSubcomplex_app_sd_map {n k : ℕ} (σ : Δ[n] ⟶ X)
    (c : (SimplexCategory.sd.obj ⦋n⦌ : SSet.{u}) _⦋k⦌) :
    (sdToNerveSubcomplex X).app _ ((sd.map σ).app _ ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ c)) =
      (sdFaceNerveMap σ).app _ c := by
  have h := congrArg (fun φ ↦ φ.app (op ⦋k⦌) ((stdSimplex.sdIso.inv.app ⦋n⦌).app _ c))
    (sd_map_sdToNerveSubcomplex σ)
  dsimp only [NatTrans.comp_app] at h
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (g := (stdSimplex.sdIso.hom.app ⦋n⦌).app _),
    ← NatTrans.comp_app, Iso.inv_hom_id_app] at h
  exact h

/-- The map from the subdivision of a nonsingular simplicial set to the nerve of its
subcomplexes is a monomorphism: the largest face of a chain recovers the nondegenerate simplex
carrying it, and the faces of an embedded simplex have distinct images. -/
instance mono_sdToNerveSubcomplex : Mono (sdToNerveSubcomplex X) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨k⟩
  induction k using SimplexCategory.rec with | _ k
  rw [mono_iff_injective]
  intro a b hab
  obtain ⟨s, c, hc, rfl⟩ := exists_sd_map_yonedaEquiv_symm_eq X a
  obtain ⟨t, d, hd, rfl⟩ := exists_sd_map_yonedaEquiv_symm_eq X b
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
  obtain rfl : c = d := nerve.ext_of_isThin (funext fun i ↦
    sdFaceOrderHom_injective _ (congrArg (fun z ↦ z.obj i) hab))
  rfl

/-- The subdivision of a nonsingular simplicial set is nonsingular. -/
instance nonsingular_sd : (sd.obj X).Nonsingular :=
  .of_mono (sdToNerveSubcomplex X)

/-- Every iterated subdivision of a nonsingular simplicial set is nonsingular. -/
instance nonsingular_sdIter (r : ℕ) : ((TauCeti.SSet.sdIter r).obj X).Nonsingular := by
  induction r with
  | zero => exact inferInstanceAs X.Nonsingular
  | succ r ih => exact inferInstanceAs (sd.obj ((TauCeti.SSet.sdIter r).obj X)).Nonsingular

/-- Taking images along a map of simplicial sets, as a monotone map of subcomplex lattices. -/
@[expose, simps]
def Subcomplex.imageOrderHom {X Y : SSet.{u}} (f : X ⟶ Y) : X.Subcomplex →o Y.Subcomplex :=
  ⟨fun A ↦ A.image f, Subcomplex.image_monotone f⟩

section Mono

variable {Y Z : SSet.{u}} (f : Y ⟶ Z)

/-- The map to the nerve of subcomplexes is natural. -/
lemma sd_map_comp_sdToNerveSubcomplex [Y.Nonsingular] [Z.Nonsingular] :
    sd.map f ≫ sdToNerveSubcomplex Z =
      sdToNerveSubcomplex Y ≫ nerveMap (Subcomplex.imageOrderHom f).monotone.functor := by
  refine (isColimitOfPreserves sd Y.isColimitCoconeN').hom_ext fun s ↦ ?_
  -- The legs of the subdivided colimit cocone are the subdivided simplices.
  change sd.map (yonedaEquiv.symm s.simplex) ≫ _ = sd.map (yonedaEquiv.symm s.simplex) ≫ _
  rw [← Category.assoc, ← sd.map_comp, sd_map_sdToNerveSubcomplex, ← Category.assoc,
    sd_map_sdToNerveSubcomplex, Category.assoc]
  congr 1
  ext ⟨k⟩ c : 4
  apply nerve.ext_of_isThin
  funext i
  exact Subcomplex.image_comp _ _ _

variable [Z.Nonsingular] [Mono f]

/-- Subdivision preserves monomorphisms into nonsingular simplicial sets. -/
instance mono_sd_map : Mono (sd.map f) := by
  have := Nonsingular.of_mono f
  have : Mono (nerveMap (Subcomplex.imageOrderHom f).monotone.functor) := by
    rw [NatTrans.mono_iff_mono_app]
    intro k
    rw [mono_iff_injective]
    intro a b h
    apply nerve.ext_of_isThin
    funext i
    have h' := congrArg (fun z ↦ z.obj i) h
    exact le_antisymm ((Subcomplex.image_le_image_iff f).1 h'.le)
      ((Subcomplex.image_le_image_iff f).1 h'.ge)
  have h := sd_map_comp_sdToNerveSubcomplex f
  have : Mono (sd.map f ≫ sdToNerveSubcomplex Z) := by rw [h]; infer_instance
  exact mono_of_mono _ (sdToNerveSubcomplex Z)

/-- Iterated subdivision preserves monomorphisms into nonsingular simplicial sets. -/
instance mono_sdIter_map (r : ℕ) : Mono ((TauCeti.SSet.sdIter r).map f) := by
  induction r with
  | zero => exact inferInstanceAs (Mono f)
  | succ r ih => exact inferInstanceAs (Mono (sd.map ((TauCeti.SSet.sdIter r).map f)))

end Mono

end SSet
