/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice

/-!
# Relative slices and coslices of inner and trivial fibrations

The relative slice map of an inner fibration along a monomorphism is a right fibration
(`SSet.slice.rightFibration_restrictionMap`, HTT Proposition 2.1.2.1); dually, the relative
coslice map is a left fibration (`SSet.coslice.leftFibration_restrictionMap`). Along a left
anodyne extension the relative slice map is a trivial fibration (`SSet.slice.rlp_restrictionMap`),
and along a right anodyne extension so is the relative coslice map
(`SSet.coslice.rlp_restrictionMap`).

For a trivial fibration, both relative maps along a subcomplex are trivial fibrations
(`SSet.slice.rlp_restrictionMap_of_rlp_monomorphisms` and
`SSet.coslice.rlp_restrictionMap_of_rlp_monomorphisms`). They lift families of cones and
cocones while prescribing the family over the restricted diagram. In particular,
`SSet.coslice.rlp_monomorphisms_lift` lifts families of cocones under a fixed diagram
with a prescribed apex map in the source. The empty-diagram comparison is dual to the
point-specific slice argument from `Quasicategory/FullyFaithful.lean` for
`SSet.rightMappingSpace.rlp_map`. The join description of slices and coslices is from
HTT §1.2.9.

Through the universal properties of slices and coslices, lifting problems, ranging over all
diagrams, correspond to extension problems along the pushout-join of `j : A ⟶ B` and
`i : L ⟶ K`. For a fixed slice diagram `σ : K ⟶ X`, the map `A ⋆ K ⟶ X` must restrict to `σ`
on `K`; for a fixed coslice diagram `τ : B ⟶ X`, the map `B ⋆ L ⟶ X` must restrict to `τ` on `B`.
The join horn filtration makes the pushout-join of a right horn and a boundary, or a boundary
and a left horn, inner anodyne. Reduction to boundaries proves the generating-horn cases;
the lifting correspondence then gives the relative fibration instances and the general
anodyne cases.

The reduction to boundary inclusions and inner anodyne pushout-joins follows the proof of
Mathlib's `SSet.innerFibration_pullbackObjObjπ` by Jack McKoen and Joël Riou, with slices and
coslices playing the role of the internal hom.

## References

* J. Lurie, *Higher Topos Theory*, Lemma 2.1.2.3 and Proposition 2.1.2.1.
-/

public section

open CategoryTheory Limits MorphismProperty Simplicial

universe u

namespace SSet

variable {A B K L X S : SSet.{u}}

/-! ### Relative slices and coslices of inner and trivial fibrations -/

namespace coslice

/-- If `p` lifts against the union-join of a subcomplex with every boundary, its relative
coslice map along that subcomplex lifts against every monomorphism. -/
theorem hasLiftingProperty_restrictionMap_of_unionJoin (Λ : K.Subcomplex) (p : X ⟶ S)
    (h : ∀ n, HasLiftingProperty (Subcomplex.unionJoin Λ ∂Δ[n]).ι p)
    (τ : K ⟶ X) (j : A ⟶ B) [Mono j] :
    HasLiftingProperty j (restrictionMap Λ.ι p τ) := by
  suffices (monomorphisms SSet.{u}).rlp (restrictionMap Λ.ι p τ) from
    this j (monomorphisms.infer_property j)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  have := h n
  exact (forall_hasLiftingProperty_restrictionMap_iff_of_isPushout Λ.ι ∂Δ[n].ι p
    (Subcomplex.unionJoin.isPushout _ _) (Subcomplex.unionJoin.ι₁_ι _ _)
    (Subcomplex.unionJoin.ι₂_ι _ _)).2 inferInstance τ

end coslice

namespace slice

/-- If `p` lifts against the union-join of every boundary with a subcomplex, its relative
slice map along that subcomplex lifts against every monomorphism. -/
theorem hasLiftingProperty_restrictionMap_of_unionJoin (Λ : K.Subcomplex) (p : X ⟶ S)
    (h : ∀ n, HasLiftingProperty (Subcomplex.unionJoin ∂Δ[n] Λ).ι p)
    (σ : K ⟶ X) (j : A ⟶ B) [Mono j] :
    HasLiftingProperty j (restrictionMap Λ.ι p σ) := by
  suffices (monomorphisms SSet.{u}).rlp (restrictionMap Λ.ι p σ) from
    this j (monomorphisms.infer_property j)
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  have := h n
  exact (forall_hasLiftingProperty_restrictionMap_iff_of_isPushout ∂Δ[n].ι Λ.ι p
    (Subcomplex.unionJoin.isPushout _ _) (Subcomplex.unionJoin.ι₁_ι _ _)
    (Subcomplex.unionJoin.ι₂_ι _ _)).2 inferInstance σ

/-- **The relative slice map of an inner fibration is a right fibration** (HTT
Proposition 2.1.2.1): for an inner fibration `p : X ⟶ S`, a monomorphism `i : L ⟶ K` and a
diagram `σ : K ⟶ X`, the map `X_{/σ} ⟶ X_{/i ≫ σ} ×_{S_{/i ≫ σ ≫ p}} S_{/σ ≫ p}` is a right
fibration. -/
instance rightFibration_restrictionMap (p : X ⟶ S) [InnerFibration p] (i : L ⟶ K) [Mono i]
    (σ : K ⟶ X) : RightFibration (restrictionMap i p σ) :=
  (rightFibration_iff_hasLiftingProperty _).2 fun _ _ hk ↦
    (forall_hasLiftingProperty_restrictionMap_iff _ i p).2
      (fun τ ↦ coslice.hasLiftingProperty_restrictionMap_of_unionJoin _ p
        (fun n ↦ join.innerAnodyneExtensions_unionJoin_horn_boundary n hk p
          (mem_innerFibrations p)) τ i) σ

end slice

namespace coslice

/-- **The relative coslice map of an inner fibration is a left fibration**, dually to HTT
Proposition 2.1.2.1: for an inner fibration `p : X ⟶ S`, a monomorphism `i : L ⟶ K` and a
diagram `τ : K ⟶ X`, the map `X_{τ/} ⟶ X_{i ≫ τ/} ×_{S_{i ≫ τ ≫ p/}} S_{τ ≫ p/}` is a left
fibration. -/
instance leftFibration_restrictionMap (p : X ⟶ S) [InnerFibration p] (i : L ⟶ K) [Mono i]
    (τ : K ⟶ X) : LeftFibration (restrictionMap i p τ) :=
  (leftFibration_iff_hasLiftingProperty _).2 fun _ _ hk ↦
    (slice.forall_hasLiftingProperty_restrictionMap_iff i _ p).1
      (fun σ ↦ slice.hasLiftingProperty_restrictionMap_of_unionJoin _ p
        (fun n ↦ join.innerAnodyneExtensions_unionJoin_boundary_horn n hk p
          (mem_innerFibrations p)) σ i) τ

end coslice

namespace slice

/-- The relative slice map of an inner fibration along a left anodyne extension is a trivial
fibration. -/
lemma rlp_restrictionMap (i : L ⟶ K) (hi : leftAnodyneExtensions i) (p : X ⟶ S)
    [InnerFibration p] (σ : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap i p σ) := by
  intro A B j hj
  have : Mono j := hj
  exact (forall_hasLiftingProperty_restrictionMap_iff j i p).2
    (fun τ ↦ hi.hasLiftingProperty (coslice.restrictionMap j p τ)) σ

/-- The relative slice map of a trivial fibration along any subcomplex is a trivial
fibration. -/
lemma rlp_restrictionMap_of_rlp_monomorphisms (Λ : K.Subcomplex) {p : X ⟶ S}
    (hp : (monomorphisms SSet.{u}).rlp p) (σ : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap Λ.ι p σ) := by
  intro A B j hj
  have : Mono j := hj
  exact hasLiftingProperty_restrictionMap_of_unionJoin Λ p
    (fun n ↦ hp _ (monomorphisms.infer_property _)) σ j

end slice

namespace coslice

/-- The relative coslice map of an inner fibration along a right anodyne extension is a trivial
fibration. -/
lemma rlp_restrictionMap (i : L ⟶ K) (hi : rightAnodyneExtensions i) (p : X ⟶ S)
    [InnerFibration p] (τ : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap i p τ) := by
  intro A B j hj
  have : Mono j := hj
  exact (slice.forall_hasLiftingProperty_restrictionMap_iff i j p).1
    (fun σ ↦ hi.hasLiftingProperty (slice.restrictionMap j p σ)) τ

/-- The relative coslice map of a trivial fibration along any subcomplex is a trivial
fibration. -/
lemma rlp_restrictionMap_of_rlp_monomorphisms (Λ : K.Subcomplex) {p : X ⟶ S}
    (hp : (monomorphisms SSet.{u}).rlp p) (τ : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap Λ.ι p τ) := by
  intro A B j hj
  have : Mono j := hj
  exact hasLiftingProperty_restrictionMap_of_unionJoin Λ p
    (fun n ↦ hp _ (monomorphisms.infer_property _)) τ j

/-- For a trivial fibration `p : X ⟶ Y`, the relative coslice map
`X_{a/} ⟶ X ×_Y Y_{(a ≫ p)/}` is a trivial fibration. It lifts a cocone in `Y` with
its apex diagram already prescribed in `X`. -/
lemma rlp_monomorphisms_lift {Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) (a : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift (π a) (map (q := a ≫ p) (𝟙 K) p (Category.id_comp _)) (map_π _ _ _).symm) := by
  let j := (⊥ : K.Subcomplex).ι
  let m := map (p := j ≫ a) (q := j ≫ a ≫ p) (𝟙 _) p (Category.id_comp _)
  let r := map (p := a ≫ p) (q := j ≫ a ≫ p) j (𝟙 Y) (by simp)
  have := isIso_π (p := j ≫ a) Subcomplex.not_nonempty_bot
  have := isIso_π (p := j ≫ a ≫ p) Subcomplex.not_nonempty_bot
  have hs : IsPullback (pullback.fst m r ≫ π (j ≫ a)) (pullback.snd m r) p (π (a ≫ p)) := by
    rw [← Category.comp_id (π (a ≫ p)), ← map_π j (𝟙 Y) (q := j ≫ a ≫ p) (by simp)]
    exact (IsPullback.of_hasPullback m r).paste_horiz (.of_horiz_isIso ⟨(map_π _ _ _).symm⟩)
  have heq : restrictionMap j p a ≫ hs.isoPullback.hom =
      pullback.lift (π a) (map (q := a ≫ p) (𝟙 K) p (Category.id_comp _))
        (map_π _ _ _).symm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      calc
        _ = restrictionMap j p a ≫ pullback.fst m r ≫ π (j ≫ a) := by
          rw [Category.assoc, hs.isoPullback_hom_fst]
        _ = _ := (restrictionMap_fst_assoc j p a _).trans
          ((map_π _ _ _).trans (Category.comp_id _))
    · rw [Category.assoc, hs.isoPullback_hom_snd, pullback.lift_snd]
      exact restrictionMap_snd j p a
  rw [← heq]
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_restrictionMap_of_rlp_monomorphisms ⊥ hp a) (rlp_of_isIso _ _)

end coslice

end SSet
