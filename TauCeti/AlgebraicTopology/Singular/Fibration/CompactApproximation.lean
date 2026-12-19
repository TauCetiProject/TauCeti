/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Singular.DirectedUnion
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.Topology.Category.TopCat.ClosedEmbedding
public import TauCeti.Topology.Category.TopCat.Compact
public import TauCeti.Topology.Category.TopCat.Pullback
public import TauCeti.Topology.Homotopy.HomotopyGroup.CompactApproximation
public import TauCeti.Topology.Homotopy.SerreFibration.WeakHomotopyEquivalence

/-!
# Singular homology of a fibration over an approximated space

Let `F` be a sequence of spaces with a cocone `gₙ : Fₙ → X`, for instance the distance cuts `𝓛ⁿM`
of a Riemannian manifold `M`, mapped into its free loop space `X = 𝓛M` by the closed broken
geodesics `geoⁿ`, and let `p : E → X` be a Serre fibration. Its restrictions to the stages are the
base changes `Eₙ = Fₙ ×_X E` of `p` along the legs, which form a cocone over the base change of the
sequence with apex `E` (`CategoryTheory.Limits.Cocone.pullback`). This file shows that the singular
homology of the total space is the colimit of the singular homologies of these restrictions,

`Hₘ(E; V) = colimₙ Hₘ(Fₙ ×_X E; V)`,

with coefficients in any module, as soon as the map `colim Fₙ → X` from the colimit of the sequence
in `TopCat` is a weak homotopy equivalence and the maps from the stages to the colimit are
embeddings of `T1` spaces
(`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`). This holds when the stages are
`T1` spaces, the maps of the sequence are closed embeddings, and the cocone approximates `X`
coherently on compact sets
(`TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox`), which is the case
of the broken-geodesic approximation of the free loop space.

The proof does not approximate `E` on compact sets directly: the coherent approximation of `X`
controls the homotopies only pointwise, not continuously over a compact family, so they cannot be
lifted to `E` along `p`. Instead the base change `E_∞ = colim Fₙ ×_X E` of `p` along the weak
homotopy equivalence `colim Fₙ → X` is used.

* Its projection to `E` is a weak homotopy equivalence, since `p` is a Serre fibration
  (`TauCeti.TopCat.isWeakHomotopyEquivalence_pullbackSnd`), hence an isomorphism on singular
  homology.
* It is the directed union of the subspaces `Eₙ`, in the sense that every compact subset lies in
  one of them: a compact subset of `E_∞` projects to a compact subset of the colimit, which lies
  in a single stage `Fₙ` (`TauCeti.TopCat.exists_lift_of_compactSpace`), and so the compact subset
  lies in `Eₙ`. So `Hₘ(E_∞; V)` is the colimit of the `Hₘ(Eₙ; V)`, as singular homology has
  compact supports (`TauCeti.isColimitMapCoconeSingularHomology`).

The composite `Eₙ → E_∞ → E` is the projection `Eₙ → E`, which gives the statement.

For the free loop space this is the topological half of the direct-limit form of the fibration
theorem of Barraud, Damian, Humilière and Oancea (Proposition 13.2.3 of their book). There the DG
Morse homology of `𝓛M` with coefficients in the chains on the fibre of `p` is defined as a colimit
over the finite-dimensional approximations, and the fibration theorem on each approximation
identifies its term with the homology of the restriction of `p` to that stage.

**Path components of the stages.** A model of the homology of a stage with local coefficients at a
base point `bₙ`, such as a Brown model, sees only the path component of `bₙ`, and the stages
approximating the contractible free loops need not be path connected. So the same holds with each
restriction `Fₙ ×_X E` replaced by its part over the path component of `bₙ`
(`TauCeti.pathComponentPullbackFunctor`), for base points compatible with the maps of the sequence,
as soon as `X` is path connected
(`TauCeti.isColimitMapCoconeSingularHomologyPathComponentPullbackCocone`). These parts do not
absorb every compact subset of `E_∞`, but they absorb every compact path-connected one, which
suffices since the images of singular simplices are path connected
(`TauCeti.isColimitMapCoconeSingularHomologyOfIsPathConnected`): the colimit is path connected, so
a path in it from a point of a stage to the base point lies in a later stage.

## Main results

* `TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsColimit`: the singular homology of the
  total space of a Serre fibration over the apex of a cocone whose map from the colimit is a weak
  homotopy equivalence is the colimit of the singular homologies of its restrictions to the stages.
* `TauCeti.isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox`: the same for a
  sequence of closed embeddings of `T1` spaces with a cocone approximating its apex coherently on
  compact sets.
* `TauCeti.isColimitMapCoconeSingularHomologyPathComponentPullbackCocone`: over a path-connected
  apex, the same with the parts of the restrictions over the path components of compatible base
  points.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §13.2 (Proposition 13.2.3).
* M. Abouzaid, *Symplectic cohomology and Viterbo's theorem*, in *Free loop spaces in geometry
  and topology*, IRMA Lect. Math. Theor. Phys. 24 (2015), §11.2, Proposition 11.2.4.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Topology

universe u

namespace TauCeti

variable {A : Type u} [Ring A] (M : ModuleCat.{u} A) (n : ℕ)

section Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c) (d : Cocone F) {E : TopCat.{u}}
  (p : E ⟶ d.pt)

/-- The base change `E_∞ = colim Fₙ ×_X E` of `p : E ⟶ X` along the map `colim Fₙ → X` induced by a
cocone `d` with apex `X`, as the apex of a cocone over the base changes `Fₙ ×_X E` of `p` along the
legs of `d`, with the legs `(x, e) ↦ (c.ι.app n x, e)`. -/
private def pullbackDescCocone : Cocone (d.pullbackFunctor p) where
  pt := TopCat.of {x : c.pt × E // hc.desc d x.1 = p x.2}
  ι :=
    { app k := (⟨by simp⟩ : CommSq (𝟙 E) p p (𝟙 d.pt)).pullbackMapOfCompEq
        (h := d.ι.app k) (h' := hc.desc d) (c.ι.app k) (by simp)
      naturality _ _ _ := by simp [Cocone.pullbackFunctor] }

variable [∀ k, T1Space (F.obj k)] (hι : ∀ k, IsEmbedding (c.ι.app k))
include hι

/-- Every compact subset of the base change `colim Fₙ ×_X E` lies in a single stage
`Fₙ ×_X E`. -/
private lemma exists_subset_range_pullbackDescCocone_ι_app
    (K : Set (pullbackDescCocone hc d p).pt) (hK : IsCompact K) :
    ∃ k, K ⊆ Set.range ((pullbackDescCocone hc d p).ι.app k) := by
  have := isCompact_iff_compactSpace.1 hK
  -- The projection of `K` to the colimit lifts to a stage `k`.
  obtain ⟨k, g, hg⟩ := TopCat.exists_lift_of_compactSpace hc hι
    (⟨fun x : K ↦ x.val.val.1, by fun_prop⟩ : C(K, c.pt))
  have hg' (x : K) : c.ι.app k (g x) = x.val.val.1 := ContinuousMap.congr_fun hg x
  refine ⟨k, fun x hx ↦ ⟨⟨(g ⟨x, hx⟩, x.val.2), ?_⟩,
    Subtype.ext ((CommSq.coe_pullbackMapOfCompEq_apply _ _ _ _).trans
      (Prod.ext (hg' ⟨x, hx⟩) rfl))⟩⟩
  -- The lift lies over the same point of `X` as the point of `E`.
  exact (ConcreteCategory.congr_hom (hc.fac d k) (g ⟨x, hx⟩)).symm.trans
    ((congrArg (hc.desc d) (hg' ⟨x, hx⟩)).trans x.property)

/-- The base change `colim Fₙ ×_X E` has the colimit of the singular homologies of the stages
`Fₙ ×_X E` as its singular homology. -/
private def isColimitMapCoconeSingularHomologyPullbackDescCocone :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone
      (pullbackDescCocone hc d p)) :=
  isColimitMapCoconeSingularHomology M n _
    (fun k ↦ IsEmbedding.subtypeVal.of_comp_iff.1 <| by
      -- The legs `(x, e) ↦ (c.ι.app k x, e)` are restrictions of the embeddings `c.ι.app k × id`.
      have : Subtype.val ∘ (pullbackDescCocone hc d p).ι.app k =
          Prod.map (c.ι.app k) id ∘ Subtype.val :=
        funext (CommSq.coe_pullbackMapOfCompEq_apply _ _ _)
      exact this ▸ ((hι k).prodMap .id).comp .subtypeVal)
    (exists_subset_range_pullbackDescCocone_ι_app hc d p hι)

variable {p} in
/-- **Singular homology of a fibration over a space weakly equivalent to a sequential colimit.**
Let `F` be a sequence of `T1` spaces with a colimit `c` whose maps from the stages are embeddings,
and `d` a cocone over `F` such that the induced map `colim Fₙ → X` to its apex is a weak homotopy
equivalence. Then for every Serre fibration `p : E ⟶ X`, the singular homology of `E`, with
coefficients in a module, is the colimit of the singular homologies of the restrictions
`Fₙ ×_X E` of `p` to the stages. -/
def isColimitMapCoconeSingularHomologyPullbackOfIsColimit
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone (d.pullback p)) :=
  -- The projection `colim Fₙ ×_X E → E` is a weak homotopy equivalence, as the base change of a
  -- weak homotopy equivalence along a Serre fibration.
  have hq : IsIso (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map
      (TopCat.pullbackSnd (hc.desc d) p)) :=
    (TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hd).isIso_singularHomologyMap M n
  -- The leg `Fₙ ×_X E → colim Fₙ ×_X E` followed by the projection is the projection.
  IsColimit.ofIsoColimit (isColimitMapCoconeSingularHomologyPullbackDescCocone M n hc d p hι)
    (Cocone.ext (@asIso _ _ _ _ _ hq) fun k ↦
      (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map_comp _ _).symm.trans
        (congrArg _ ((CommSq.pullbackMapOfCompEq_comp_pullbackSnd _ _ _).trans
          (Category.comp_id _) :
          (pullbackDescCocone hc d p).ι.app k ≫ TopCat.pullbackSnd (hc.desc d) p =
            (d.pullback p).ι.app k)))

end Sequential

section PathComponent

variable {F : ℕ ⥤ TopCat.{u}} (d : Cocone F) {E : TopCat.{u}} (p : E ⟶ d.pt) {b : ∀ k, F.obj k}
  (hb : ∀ k, F.map (homOfLE (k.le_add_right 1)) (b k) = b (k + 1))

include hb in
/-- The maps of the base changes `Fₖ ×_X E` send the part over the path component of `bₖ` to the
part over the path component of `bₖ₊₁`. -/
lemma mapsTo_pullbackFunctor_map_preimage_pathComponent (k : ℕ) :
    Set.MapsTo ((d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)))
      ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k))
      ((TopCat.pullbackFst (d.ι.app (k + 1)) p).hom ⁻¹' pathComponent (b (k + 1))) := by
  intro z hz
  have key : (TopCat.pullbackFst (d.ι.app (k + 1)) p).hom
      ((d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)) z) =
        F.map (homOfLE (k.le_add_right 1)) ((TopCat.pullbackFst (d.ι.app k) p).hom z) :=
    congrArg Prod.fst (Cocone.coe_pullbackFunctor_map_apply d p _ z)
  refine Set.mem_preimage.2 ?_
  rw [key, mem_pathComponent_iff, ← hb k]
  exact (mem_pathComponent_iff.1 hz).map (F.map (homOfLE (k.le_add_right 1))).hom.continuous

/-- **The parts of the base changes over the path components of the base points.** For a cocone
`d` over a sequence `F` of spaces with apex `X`, base points `bₖ ∈ Fₖ` compatible with the maps of
the sequence and a map `p : E ⟶ X`, the part of the base change `Fₖ ×_X E` of `p` along the leg
`dₖ` lying over the path component of `bₖ`. The maps of the base changes
(`CategoryTheory.Limits.Cocone.pullbackFunctor`) restrict to these parts. -/
@[expose] def pathComponentPullbackFunctor : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun k ↦
      TopCat.of ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k)))
    fun k ↦ TopCat.ofHom
      ⟨(mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k).restrict _ _ _,
        ((d.pullbackFunctor p).map _).hom.continuous.restrict
          (mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k)⟩

/-- The objects of `TauCeti.pathComponentPullbackFunctor` are the parts of the base changes over
the path components of the base points. -/
@[simp]
lemma pathComponentPullbackFunctor_obj (k : ℕ) :
    (pathComponentPullbackFunctor d p hb).obj k =
      TopCat.of ((TopCat.pullbackFst (d.ι.app k) p).hom ⁻¹' pathComponent (b k)) :=
  (rfl)

/-- The successor maps of `TauCeti.pathComponentPullbackFunctor` are the restrictions of the maps
of the base changes. -/
lemma coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply (k : ℕ)
    (z : (pathComponentPullbackFunctor d p hb).obj k) :
    ((pathComponentPullbackFunctor d p hb).map (homOfLE (k.le_add_right 1)) z).val =
      (d.pullbackFunctor p).map (homOfLE (k.le_add_right 1)) z.val := by
  unfold pathComponentPullbackFunctor
  rw [Functor.ofSequence_map_homOfLE_succ]
  exact Set.MapsTo.val_restrict_apply (mapsTo_pullbackFunctor_map_preimage_pathComponent d p hb k) z

/-- The successor maps of `TauCeti.pathComponentPullbackFunctor` act on the points of the stages
by the maps of the sequence. -/
private lemma pathComponentPullbackFunctor_map_homOfLE_succ_apply_fst (k : ℕ)
    (z : (pathComponentPullbackFunctor d p hb).obj k) :
    ((pathComponentPullbackFunctor d p hb).map (homOfLE (k.le_add_right 1)) z).val.val.fst =
      F.map (homOfLE (k.le_add_right 1)) z.val.val.fst := by
  rw [coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply,
    Cocone.coe_pullbackFunctor_map_apply]

/-- The successor maps of `TauCeti.pathComponentPullbackFunctor` fix the points of the total
space. -/
private lemma pathComponentPullbackFunctor_map_homOfLE_succ_apply_snd (k : ℕ)
    (z : (pathComponentPullbackFunctor d p hb).obj k) :
    ((pathComponentPullbackFunctor d p hb).map (homOfLE (k.le_add_right 1)) z).val.val.snd =
      z.val.val.snd := by
  rw [coe_pathComponentPullbackFunctor_map_homOfLE_succ_apply,
    Cocone.coe_pullbackFunctor_map_apply]

/-- **The restriction of `p` to the parts over the path components of the base points.** The
projections `(y, e) ↦ e` of the parts of the base changes `Fₖ ×_X E` over the path components of
the base points form a cocone with apex `E` over `TauCeti.pathComponentPullbackFunctor`. -/
@[expose] def pathComponentPullbackCocone : Cocone (pathComponentPullbackFunctor d p hb) where
  pt := E
  ι := NatTrans.ofSequence (fun k ↦ TopCat.ofHom ⟨fun z ↦ z.val.val.snd, by fun_prop⟩) fun k ↦ by
    ext z
    exact pathComponentPullbackFunctor_map_homOfLE_succ_apply_snd d p hb k z

/-- The apex of `TauCeti.pathComponentPullbackCocone` is the total space `E`. -/
@[simp]
lemma pathComponentPullbackCocone_pt : (pathComponentPullbackCocone d p hb).pt = E :=
  (rfl)

/-- The legs of `TauCeti.pathComponentPullbackCocone` are the projections to `E`. Not `@[simp]`:
the type of the leg's codomain is rewritten by `CategoryTheory.Functor.const_obj_obj` first. -/
lemma pathComponentPullbackCocone_ι_app_apply (k : ℕ)
    (z : (pathComponentPullbackFunctor d p hb).obj k) :
    (pathComponentPullbackCocone d p hb).ι.app k z = z.val.val.snd :=
  (rfl)

variable {c : Cocone F} (hc : IsColimit c)

/-- The parts over the path components of the base points of the base changes along the legs of
the colimit, as a cocone with apex the base change `colim Fₙ ×_X E` of `p`, with the legs
`(y, e) ↦ (c.ι.app k y, e)`. -/
private def pathComponentPullbackDescCocone : Cocone (pathComponentPullbackFunctor d p hb) where
  pt := TopCat.of {x : c.pt × E // hc.desc d x.fst = p x.snd}
  ι := NatTrans.ofSequence (fun k ↦ TopCat.ofHom ⟨fun z ↦ ⟨(c.ι.app k z.val.val.fst, z.val.val.snd),
      (ConcreteCategory.congr_hom (hc.fac d k) z.val.val.fst).trans z.val.property⟩,
      by fun_prop⟩) fun k ↦ by
    ext z
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (congrArg (c.ι.app (k + 1)) (pathComponentPullbackFunctor_map_homOfLE_succ_apply_fst
        d p hb k z)).trans (ConcreteCategory.congr_hom (c.w _) z.val.val.fst)
    · exact pathComponentPullbackFunctor_map_homOfLE_succ_apply_snd d p hb k z

private lemma coe_pathComponentPullbackDescCocone_ι_app_apply (k : ℕ)
    (z : (pathComponentPullbackFunctor d p hb).obj k) :
    ((pathComponentPullbackDescCocone d p hb hc).ι.app k z).val =
      (c.ι.app k z.val.val.fst, z.val.val.snd) :=
  (rfl)

variable [∀ k, T1Space (F.obj k)] (hι : ∀ k, IsEmbedding (c.ι.app k))

include hι in
/-- Every compact path-connected subset of the base change `colim Fₙ ×_X E` lies in the part of a
single stage `Fₖ ×_X E` over the path component of `bₖ`, when the colimit is path connected. -/
private lemma exists_subset_range_pathComponentPullbackDescCocone_ι_app [PathConnectedSpace c.pt]
    (K : Set (pathComponentPullbackDescCocone d p hb hc).pt) (hK : IsCompact K)
    (hK' : IsPathConnected K) :
    ∃ k, K ⊆ Set.range ((pathComponentPullbackDescCocone d p hb hc).ι.app k) := by
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨x₀, hx₀⟩ := hK'.nonempty
  -- The projection of `K` to the colimit lifts to a stage `j`.
  obtain ⟨j, g, hg⟩ := TopCat.exists_lift_of_compactSpace hc hι
    (⟨fun x : K ↦ x.val.val.fst, by fun_prop⟩ : C(K, c.pt))
  -- The lift of `x₀` is joined to the base point in a later stage `k`, hence so is all of `K`.
  obtain ⟨k, hjk, hk⟩ := TopCat.exists_map_mem_pathComponent hc hι hb (g ⟨x₀, hx₀⟩)
  let g' := (F.map (homOfLE hjk)).hom.comp g
  have hg' (x : K) : c.ι.app k (g' x) = x.val.val.fst :=
    (ConcreteCategory.congr_hom (c.w (homOfLE hjk)) (g x)).trans (ContinuousMap.congr_fun hg x)
  have hmem (x : K) : g' x ∈ pathComponent (b k) :=
    mem_pathComponent_iff.2 ((mem_pathComponent_iff.1 hk).trans
      (((hK'.joinedIn x₀ hx₀ x x.property).joined_subtype).map g'.continuous))
  refine ⟨k, fun x hx ↦ ⟨⟨⟨(g' ⟨x, hx⟩, x.val.snd), ?_⟩, hmem ⟨x, hx⟩⟩, ?_⟩⟩
  · -- The point `g' x` of `Fₖ` lies over the same point of `X` as the point of `E`.
    exact (ConcreteCategory.congr_hom (hc.fac d k) (g' ⟨x, hx⟩)).symm.trans
      ((congrArg (hc.desc d) (hg' ⟨x, hx⟩)).trans x.property)
  · exact Subtype.ext ((coe_pathComponentPullbackDescCocone_ι_app_apply d p hb hc k _).trans
      (Prod.ext (hg' ⟨x, hx⟩) rfl))

variable {p} in
/-- **Singular homology of a fibration from the parts over path components.** Let `F` be a
sequence of `T1` spaces with a colimit `c` whose maps from the stages are embeddings, `d` a cocone
over `F` with path-connected apex `X` such that the induced map `colim Fₙ → X` is a weak homotopy
equivalence, and `bₖ ∈ Fₖ` base points compatible with the maps of the sequence. Then for every
Serre fibration `p : E ⟶ X`, the singular homology of `E`, with coefficients in a module, is the
colimit of the singular homologies of the parts of the restrictions `Fₖ ×_X E` of `p` over the path
components of the base points. The stages need not be path connected. -/
def isColimitMapCoconeSingularHomologyPathComponentPullbackCocone
    (hd : (hc.desc d).hom.IsWeakHomotopyEquivalence) [PathConnectedSpace d.pt]
    (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone
      (pathComponentPullbackCocone d p hb)) :=
  have : PathConnectedSpace c.pt := hd.pathConnectedSpace_iff.2 inferInstance
  -- The projection `colim Fₙ ×_X E → E` is a weak homotopy equivalence, as the base change of a
  -- weak homotopy equivalence along a Serre fibration.
  have hq : IsIso (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map
      (TopCat.pullbackSnd (hc.desc d) p)) :=
    (TopCat.isWeakHomotopyEquivalence_pullbackSnd hp hd).isIso_singularHomologyMap M n
  -- The legs `(y, e) ↦ (c.ι.app k y, e)` are restrictions of the embeddings `c.ι.app k × id`.
  have hemb (k : ℕ) : IsEmbedding ((pathComponentPullbackDescCocone d p hb hc).ι.app k) :=
    IsEmbedding.subtypeVal.of_comp_iff.1 <| by
      have : Subtype.val ∘ (pathComponentPullbackDescCocone d p hb hc).ι.app k =
          Prod.map (c.ι.app k) id ∘ Subtype.val ∘ Subtype.val :=
        funext (coe_pathComponentPullbackDescCocone_ι_app_apply d p hb hc k)
      exact this ▸ ((hι k).prodMap .id).comp (IsEmbedding.subtypeVal.comp .subtypeVal)
  IsColimit.ofIsoColimit (isColimitMapCoconeSingularHomologyOfIsPathConnected M n _ hemb
      (exists_subset_range_pathComponentPullbackDescCocone_ι_app d p hb hc hι))
    (Cocone.ext (@asIso _ _ _ _ _ hq) fun k ↦
      (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).map_comp _ _).symm.trans
        (congrArg _ (TopCat.hom_ext (ContinuousMap.ext fun z ↦
          congrArg Prod.snd (coe_pathComponentPullbackDescCocone_ι_app_apply d p hb hc k z)))))

end PathComponent

/-- **Singular homology of a fibration over a coherently approximated space.** Let `F` be a
sequence of `T1` spaces whose maps are closed embeddings, and `d` a cocone over `F` which
approximates its apex `X` coherently on compact sets, such as the closed broken geodesics in the
free loop space. Then for every Serre fibration `p : E ⟶ X`, the singular homology of `E`, with
coefficients in a module, is the colimit of the singular homologies of the restrictions
`Fₙ ×_X E` of `p` to the stages. -/
def isColimitMapCoconeSingularHomologyPullbackOfIsCoherentCompactApprox {F : ℕ ⥤ TopCat.{u}}
    [∀ k, T1Space (F.obj k)] (hF : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE k.le_succ)))
    {d : Cocone F} (hd : d.IsCoherentCompactApprox) {E : TopCat.{u}} {p : E ⟶ d.pt}
    (hp : TopCat.serreFibrations p) :
    IsColimit (((singularHomologyFunctor (ModuleCat.{u} A) n).obj M).mapCocone (d.pullback p)) :=
  have hι (k : ℕ) : IsEmbedding ((colimit.cocone F).ι.app k) :=
    (TopCat.isClosedEmbedding_ι_of_isColimit_of_succ hF (colimit.isColimit F) k).isEmbedding
  isColimitMapCoconeSingularHomologyPullbackOfIsColimit M n (colimit.isColimit F) d hι
    (TopCat.isWeakHomotopyEquivalence_desc_of_isColimit (colimit.isColimit F) hι hd) hp

end TauCeti
