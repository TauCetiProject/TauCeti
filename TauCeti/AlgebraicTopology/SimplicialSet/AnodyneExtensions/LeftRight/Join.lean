/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.IteratedSlice
import TauCeti.AlgebraicTopology.SimplicialSet.Factorization

/-!
# One-sided anodyne pushout-joins

The pushout-join of a monomorphism and a Kan-anodyne extension is right anodyne;
with the Kan-anodyne extension in the first variable it is left anodyne. The statements
`SSet.join.rightAnodyneExtensions_of_isPushout` and
`SSet.join.leftAnodyneExtensions_of_isPushout` apply to any chosen pushout, and
`SSet.join.rightAnodyneExtensions_unionJoin_ι` and its left counterpart apply to subcomplexes.

The generating pushout-joins are horns: a boundary joined with a horn has missing face
strictly after the first vertex, and a horn joined with a boundary has missing face strictly
before the last vertex. The existing slice lifting correspondence extends these calculations
from boundaries to all monomorphisms and from horns to Kan-anodyne extensions. Equivalently,
the relative coslice of a right fibration along a monomorphism is a Kan fibration, as is the
relative slice of a left fibration.

If the inclusion of a vertex of `K` is Kan-anodyne, then `A ⋆ K ⟶ B ⋆ K` is right anodyne for
every monomorphism `A ⟶ B` (`SSet.join.rightAnodyneExtensions_map_id`): it is a pushout of
`A ⋆ Δ[0] ⟶ B ⋆ Δ[0]`, followed by a pushout-join. The join of a simplicial set having such a
vertex with a monomorphism is left anodyne (`SSet.join.leftAnodyneExtensions_map_id`).
For `K = Δ[0]` and a boundary inclusion, the first is the horn inclusion
`Λ[n + 1, n + 1] ⟶ Δ[n + 1]` opposite to the last vertex.

This is the Kan-anodyne-input case of Joyal's pushout-join lemma, used to compare cocones
when the indexing simplicial set is assembled by pushouts. The lifting argument follows the
boundary reduction in Mathlib’s `SSet.fibration_pullbackObjObjπ`, by Jack McKoen and Joël Riou,
with slices and coslices replacing the internal hom.

Consequently, for a left fibration `p` and an anodyne extension `j`, the relative coslice map of
`p` along `j` is a trivial fibration (`SSet.coslice.rlp_restrictionMap_of_anodyneExtensions`).
Through the iterated coslices of `SSet.coslice.iteratedIso`, cocones under a map `c : K ⋆ L ⟶ Y`
whose restriction to `K` has a trivial fibration of cocones are, up to a trivial fibration, pairs
of cocones under the two restrictions with a common cone point
(`SSet.coslice.rlp_lift_map_inl_map_inr`, HTT §4.2.3).

For a right fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of slices
`X_{/σ} ⟶ S_{/σ ≫ p}` is a right fibration (`SSet.slice.rightFibration_map_id`). Through the
universal property of the slice, the join `i ⋆ K` of a right anodyne extension `i` with any
simplicial set `K` is therefore right anodyne
(`SSet.join.rightAnodyneExtensions_map_id_of_rightAnodyneExtensions`). The inclusion of the last
vertex `Δ[0] ⟶ A ⋆ Δ[0]` is right anodyne too (`SSet.join.rightAnodyneExtensions_inr`), and so is
the inclusion of the last vertex of a standard simplex (`SSet.rightAnodyneExtensions_last`; for
`Δ[1]`, in terms of the face map, `SSet.rightAnodyneExtensions.δ_one_zero`). The
dual statements concern coslices, left anodyne extensions and the first vertex.

## References

* J. Lurie, *Higher Topos Theory*, §2.1.2, §2.1.3, and §4.2.3, Lemmas 4.2.3.5 and 4.2.3.6 and
  their duals.
-/

public section

universe u

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial

namespace SSet

open modelCategoryQuillen

namespace join

/-- The pushout-join of a boundary with any positive-dimensional horn is right anodyne. -/
lemma rightAnodyneExtensions_unionJoin_boundary_horn (n : ℕ) {m : ℕ} [NeZero m]
    (j : Fin (m + 1)) :
    rightAnodyneExtensions (Subcomplex.unionJoin ∂Δ[n] Λ[m, j]).ι := by
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso n m)
    (preimage_unionJoin_boundary_horn n (NeZero.ne m) j)).2 ?_
  exact rightAnodyneExtensions.horn_ι
    (Fin.lt_def.2 (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_zero]; omega))

/-- The pushout-join of any positive-dimensional horn with a boundary is left anodyne. -/
lemma leftAnodyneExtensions_unionJoin_horn_boundary (m : ℕ) {n : ℕ} [NeZero n]
    (i : Fin (n + 1)) :
    leftAnodyneExtensions (Subcomplex.unionJoin Λ[n, i] ∂Δ[m]).ι := by
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso n m)
    (preimage_unionJoin_horn_boundary m (NeZero.ne n) i)).2 ?_
  exact leftAnodyneExtensions.horn_ι
    (Fin.lt_def.2 (by simp only [Fin.val_castLE, Fin.val_last]; omega))

end join

variable {A B K L X S P : SSet.{u}}

namespace slice

/-- The relative slice of a left fibration along a monomorphism is a Kan fibration. -/
instance fibration_restrictionMap_of_leftFibration (i : L ⟶ K) [Mono i] (p : X ⟶ S)
    [LeftFibration p] (σ : K ⟶ X) : Fibration (restrictionMap i p σ) := by
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, iSup_iff] at h
  obtain ⟨m, ⟨k⟩⟩ := h
  apply (forall_hasLiftingProperty_restrictionMap_iff _ i p).2 ?_ σ
  intro τ
  exact coslice.hasLiftingProperty_restrictionMap_of_unionJoin _ p
    (fun n ↦ (join.leftAnodyneExtensions_unionJoin_horn_boundary n k).hasLiftingProperty p) τ i

end slice

namespace coslice

/-- The relative coslice of a right fibration along a monomorphism is a Kan fibration. -/
instance fibration_restrictionMap_of_rightFibration (j : A ⟶ B) [Mono j] (p : X ⟶ S)
    [RightFibration p] (τ : B ⟶ X) : Fibration (restrictionMap j p τ) := by
  rw [fibration_iff]
  intro _ _ _ h
  simp only [J, iSup_iff] at h
  obtain ⟨m, ⟨k⟩⟩ := h
  apply (slice.forall_hasLiftingProperty_restrictionMap_iff j Λ[m + 1, k].ι p).1 ?_ τ
  intro σ
  exact slice.hasLiftingProperty_restrictionMap_of_unionJoin _ p
    (fun n ↦ (join.rightAnodyneExtensions_unionJoin_boundary_horn n k).hasLiftingProperty p) σ j

end coslice

namespace join

variable {j : A ⟶ B} {i : L ⟶ K} {f : join A K ⟶ P} {g : join B L ⟶ P}
  {u : P ⟶ join B K}

/-- The pushout-join of a monomorphism with a Kan-anodyne extension is right anodyne,
for any chosen pushout of `A ⋆ K ← A ⋆ L → B ⋆ L`. -/
lemma rightAnodyneExtensions_of_isPushout [Mono j] (hi : anodyneExtensions i)
    (h : IsPushout (map (𝟙 A) i) (map j (𝟙 L)) f g)
    (hf : f ≫ u = map j (𝟙 K)) (hg : g ≫ u = map (𝟙 B) i) :
    rightAnodyneExtensions u := by
  rw [rightAnodyneExtensions_eq_llp]
  intro X S p hp
  have : RightFibration p := ⟨hp⟩
  apply (coslice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout j i p h hf hg).1
  intro τ
  exact hi _ (mem_fibrations (coslice.restrictionMap j p τ))

/-- The pushout-join of a Kan-anodyne extension with a monomorphism is left anodyne,
for any chosen pushout of `A ⋆ K ← A ⋆ L → B ⋆ L`. -/
lemma leftAnodyneExtensions_of_isPushout (hj : anodyneExtensions j) [Mono i]
    (h : IsPushout (map (𝟙 A) i) (map j (𝟙 L)) f g)
    (hf : f ≫ u = map j (𝟙 K)) (hg : g ≫ u = map (𝟙 B) i) :
    leftAnodyneExtensions u := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  apply (slice.forall_hasLiftingProperty_restrictionMap_iff_of_isPushout j i p h hf hg).1
  intro σ
  exact hj _ (mem_fibrations (slice.restrictionMap i p σ))

/-- The union-join inclusion of two subcomplexes is right anodyne if the second inclusion
is Kan-anodyne. -/
lemma rightAnodyneExtensions_unionJoin_ι (A₀ : A.Subcomplex) (B₀ : B.Subcomplex)
    (hB : anodyneExtensions B₀.ι) : rightAnodyneExtensions (A₀.unionJoin B₀).ι :=
  rightAnodyneExtensions_of_isPushout hB (Subcomplex.unionJoin.isPushout A₀ B₀)
    (Subcomplex.unionJoin.ι₁_ι A₀ B₀) (Subcomplex.unionJoin.ι₂_ι A₀ B₀)

/-- The union-join inclusion of two subcomplexes is left anodyne if the first inclusion
is Kan-anodyne. -/
lemma leftAnodyneExtensions_unionJoin_ι (A₀ : A.Subcomplex) (B₀ : B.Subcomplex)
    (hA : anodyneExtensions A₀.ι) : leftAnodyneExtensions (A₀.unionJoin B₀).ι :=
  leftAnodyneExtensions_of_isPushout hA (Subcomplex.unionJoin.isPushout A₀ B₀)
    (Subcomplex.unionJoin.ι₁_ι A₀ B₀) (Subcomplex.unionJoin.ι₂_ι A₀ B₀)

/-! ### Joins with a simplicial set having an anodyne vertex -/

/-- The join `j ⋆ Δ[0]` of a monomorphism with a point is right anodyne. -/
lemma rightAnodyneExtensions_map_id_stdSimplex_zero (j : A ⟶ B) [Mono j] :
    rightAnodyneExtensions (map j (𝟙 Δ[0])) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro X S p hp
  have : RightFibration p := ⟨hp⟩
  exact (slice.forall_hasLiftingProperty_map_id_iff j p).1 fun x ↦
    slice.rlp_map_of_rightFibration p x _ j (monomorphisms.infer_property j)

/-- The join `Δ[0] ⋆ i` of a point with a monomorphism is left anodyne. -/
lemma leftAnodyneExtensions_map_id_stdSimplex_zero (i : L ⟶ K) [Mono i] :
    leftAnodyneExtensions (map (𝟙 Δ[0]) i) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  exact (coslice.forall_hasLiftingProperty_map_id_iff i p).1 fun x ↦
    coslice.rlp_map_of_leftFibration p x _ i (monomorphisms.infer_property i)

/-- For a Kan-anodyne extension `i : L ⟶ K`, if `j ⋆ L` is right anodyne, then so is `j ⋆ K`. -/
lemma rightAnodyneExtensions_map_id_of_anodyneExtensions (hi : anodyneExtensions i)
    (h : rightAnodyneExtensions (map j (𝟙 L))) : rightAnodyneExtensions (map j (𝟙 K)) := by
  -- `j` is a monomorphism, being the restriction of the monomorphism `j ⋆ L`.
  have : Mono (map j (𝟙 L)) :=
    anodyneExtensions_le_monomorphisms _ (rightAnodyneExtensions_le_anodyneExtensions _ h)
  have : Mono (j ≫ inl B L) := by rw [← inl_map j (𝟙 L)]; infer_instance
  have : Mono j := mono_of_mono j (inl B L)
  -- `j ⋆ K` is a pushout of `j ⋆ L`, followed by the pushout-join of `j` and `i`.
  have hpush := IsPushout.of_hasPushout (map (𝟙 A) i) (map j (𝟙 L))
  have hw : map (𝟙 A) i ≫ map j (𝟙 K) = map j (𝟙 L) ≫ map (𝟙 B) i := by
    simp [← map_comp]
  rw [← hpush.inl_desc _ _ hw]
  exact rightAnodyneExtensions.comp_mem _ _ (rightAnodyneExtensions.of_isPushout hpush h)
    (rightAnodyneExtensions_of_isPushout hi hpush (hpush.inl_desc _ _ hw) (hpush.inr_desc _ _ hw))

/-- For a Kan-anodyne extension `j : A ⟶ B`, if `A ⋆ i` is left anodyne, then so is `B ⋆ i`. -/
lemma leftAnodyneExtensions_map_id_of_anodyneExtensions (hj : anodyneExtensions j)
    (h : leftAnodyneExtensions (map (𝟙 A) i)) : leftAnodyneExtensions (map (𝟙 B) i) := by
  -- `i` is a monomorphism, being the restriction of the monomorphism `A ⋆ i`.
  have : Mono (map (𝟙 A) i) :=
    anodyneExtensions_le_monomorphisms _ (leftAnodyneExtensions_le_anodyneExtensions _ h)
  have : Mono (i ≫ inr A K) := by rw [← inr_map (𝟙 A) i]; infer_instance
  have : Mono i := mono_of_mono i (inr A K)
  -- `B ⋆ i` is a pushout of `A ⋆ i`, followed by the pushout-join of `j` and `i`.
  have hpush := IsPushout.of_hasPushout (map (𝟙 A) i) (map j (𝟙 L))
  have hw : map (𝟙 A) i ≫ map j (𝟙 K) = map j (𝟙 L) ≫ map (𝟙 B) i := by
    simp [← map_comp]
  rw [← hpush.inr_desc _ _ hw]
  exact leftAnodyneExtensions.comp_mem _ _ (leftAnodyneExtensions.of_isPushout hpush.flip h)
    (leftAnodyneExtensions_of_isPushout hj hpush (hpush.inl_desc _ _ hw) (hpush.inr_desc _ _ hw))

/-- **The join of a monomorphism with a simplicial set having an anodyne vertex is right
anodyne**: if the inclusion of a vertex `x` of `K` is a Kan-anodyne extension, then
`A ⋆ K ⟶ B ⋆ K` is right anodyne for every monomorphism `j : A ⟶ B`. -/
theorem rightAnodyneExtensions_map_id (j : A ⟶ B) [Mono j] {x : Δ[0] ⟶ K}
    (hx : anodyneExtensions x) : rightAnodyneExtensions (map j (𝟙 K)) :=
  rightAnodyneExtensions_map_id_of_anodyneExtensions hx
    (rightAnodyneExtensions_map_id_stdSimplex_zero j)

/-- **The join of a simplicial set having an anodyne vertex with a monomorphism is left
anodyne**: if the inclusion of a vertex `x` of `A` is a Kan-anodyne extension, then
`A ⋆ L ⟶ A ⋆ K` is left anodyne for every monomorphism `i : L ⟶ K`. -/
theorem leftAnodyneExtensions_map_id (i : L ⟶ K) [Mono i] {x : Δ[0] ⟶ A}
    (hx : anodyneExtensions x) : leftAnodyneExtensions (map (𝟙 A) i) :=
  leftAnodyneExtensions_map_id_of_anodyneExtensions hx
    (leftAnodyneExtensions_map_id_stdSimplex_zero i)

/-- For the vertex of `Δ[0]` and a boundary inclusion, `SSet.join.rightAnodyneExtensions_map_id`
gives the horn inclusion opposite to the last vertex. -/
example (n : ℕ) : rightAnodyneExtensions (horn.{u} (n + 0 + 1) (Fin.last _)).ι := by
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso n 0)
    (preimage_range_map_boundary_ι_id n)).1 ?_
  rw [← MorphismProperty.cancel_left_of_respectsIso rightAnodyneExtensions
    (Subcomplex.toRange (map ∂Δ[n].ι (𝟙 Δ[0]))), Subcomplex.toRange_ι]
  exact rightAnodyneExtensions_map_id _ (.of_isIso (𝟙 Δ[0]))

/-- For the vertex of `Δ[0]` and a boundary inclusion, `SSet.join.leftAnodyneExtensions_map_id`
gives the horn inclusion opposite to the first vertex. -/
example (n : ℕ) : leftAnodyneExtensions (horn.{u} (0 + n + 1) 0).ι := by
  refine (Subcomplex.morphismProperty_ι_iff_of_preimage_eq _ (stdSimplexIso 0 n)
    (preimage_range_map_id_boundary_ι n)).1 ?_
  rw [← MorphismProperty.cancel_left_of_respectsIso leftAnodyneExtensions
    (Subcomplex.toRange (map (𝟙 Δ[0]) ∂Δ[n].ι)), Subcomplex.toRange_ι]
  exact leftAnodyneExtensions_map_id _ (.of_isIso (𝟙 Δ[0]))

end join

namespace coslice

variable {Y : SSet.{u}}

/-- For a left fibration `p : X ⟶ S`, an anodyne extension `j : A ⟶ B` and a diagram
`τ : B ⟶ X`, the relative coslice map `X_{τ/} ⟶ X_{j ≫ τ/} ×_{S_{j ≫ τ ≫ p/}} S_{τ ≫ p/}` is a
trivial fibration: the pushout-join of `j` with a monomorphism is left anodyne. -/
lemma rlp_restrictionMap_of_anodyneExtensions {j : A ⟶ B} (hj : anodyneExtensions j)
    (p : X ⟶ S) [LeftFibration p] (τ : B ⟶ X) :
    (monomorphisms SSet.{u}).rlp (restrictionMap j p τ) := by
  intro M N i hi
  have : Mono i := hi
  have hw : join.map (𝟙 A) i ≫ join.map j (𝟙 N) = join.map j (𝟙 M) ≫ join.map (𝟙 B) i := by
    simp [← join.map_comp]
  exact (forall_hasLiftingProperty_restrictionMap_iff_of_isPushout j i p
      (IsPushout.of_hasPushout _ _) (pushout.inl_desc _ _ hw) (pushout.inr_desc _ _ hw)).2
    ((join.leftAnodyneExtensions_of_isPushout hj (IsPushout.of_hasPushout _ _)
      (pushout.inl_desc _ _ hw) (pushout.inr_desc _ _ hw)).hasLiftingProperty p) τ

/-- **Join lifting** (HTT, §4.2.3). Let `p : K ⟶ Y` be a diagram whose cocones form a trivial
fibration over `Y`, such as an initial vertex, and let `c : K ⋆ L ⟶ Y` restrict to `p` on `K` and to
`y` on `L`. Then restricting cocones under `c` to pairs of cocones under `p` and under `y` with the
same cone point is a trivial fibration. -/
lemma rlp_lift_map_inl_map_inr {p : K ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp (π p))
    {y : L ⟶ Y} (c : K.join L ⟶ Y) (hl : join.inl K L ≫ c = p) (hr : join.inr K L ≫ c = y) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift (map (join.inl K L) (𝟙 Y) (by rw [Category.comp_id, hl]))
        (map (join.inr K L) (𝟙 Y) (by rw [Category.comp_id, hr])) (by rw [map_π, map_π]) :
          coslice c ⟶ pullback (π p) (π y)) := by
  -- Write `c` as the cocone under `p` given by a map `q : L ⟶ Y_{p/}`, so that `y = q ≫ π p`.
  obtain ⟨q, rfl⟩ : ∃ q : L ⟶ coslice p, (homEquiv q).val = c := ⟨homEquiv.symm ⟨c, hl⟩, by simp⟩
  obtain rfl : q ≫ π p = y := by rw [comp_π, hr]
  rw [← cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp (iteratedIso q).hom]
  convert rlp_monomorphisms_lift hp q using 1
  apply pullback.hom_ext
  · simp [iteratedIso_hom_map_inl]
  · simp [iteratedIso_hom_map_inr]

end coslice

/-! ### Joins with one-sided anodyne extensions -/

namespace slice

/-- For a right fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of slices
`X_{/σ} ⟶ S_{/σ ≫ p}` is a right fibration. -/
instance rightFibration_map_id (p : X ⟶ S) [RightFibration p] (σ : K ⟶ X) {τ : K ⟶ S}
    (h : 𝟙 K ≫ σ ≫ p = τ) : RightFibration (map (𝟙 K) p h) := by
  obtain rfl : σ ≫ p = τ := by simpa using h
  -- The relative slice map along `∅ ⟶ K`, followed by a base change of `p`.
  let j := (⊥ : K.Subcomplex).ι
  have := isIso_π (j ≫ σ) Subcomplex.not_nonempty_bot
  have := isIso_π (j ≫ σ ≫ p) Subcomplex.not_nonempty_bot
  have : RightFibration (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) :=
    RightFibration.of_isPullback (f := π _) (g := π _) (.of_horiz_isIso ⟨(map_π _ _ _).symm⟩)
  have : RightFibration (pullback.snd (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      slice (j ≫ σ) ⟶ slice (j ≫ σ ≫ p)) (map (p := σ ≫ p) j (𝟙 S) (by simp))) :=
    RightFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have e : restrictionMap j p σ ≫ pullback.snd _ _ = map (𝟙 K) p h := restrictionMap_snd j p σ
  rw [← e]
  infer_instance

end slice

namespace coslice

/-- For a left fibration `p : X ⟶ S` and a diagram `σ : K ⟶ X`, the map of coslices
`X_{σ/} ⟶ S_{σ ≫ p/}` is a left fibration. -/
instance leftFibration_map_id (p : X ⟶ S) [LeftFibration p] (σ : K ⟶ X) {τ : K ⟶ S}
    (h : 𝟙 K ≫ σ ≫ p = τ) : LeftFibration (map (𝟙 K) p h) := by
  obtain rfl : σ ≫ p = τ := by simpa using h
  let j := (⊥ : K.Subcomplex).ι
  have := isIso_π (p := j ≫ σ) Subcomplex.not_nonempty_bot
  have := isIso_π (p := j ≫ σ ≫ p) Subcomplex.not_nonempty_bot
  have : LeftFibration (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      coslice (j ≫ σ) ⟶ coslice (j ≫ σ ≫ p)) :=
    LeftFibration.of_isPullback (f := π _) (g := π _) (.of_horiz_isIso ⟨(map_π _ _ _).symm⟩)
  have : LeftFibration (pullback.snd (map (q := j ≫ σ ≫ p) (𝟙 _) p (by simp) :
      coslice (j ≫ σ) ⟶ coslice (j ≫ σ ≫ p)) (map (p := σ ≫ p) j (𝟙 S) (by simp))) :=
    LeftFibration.of_isPullback (IsPullback.of_hasPullback _ _)
  have e : restrictionMap j p σ ≫ pullback.snd _ _ = map (𝟙 K) p h := restrictionMap_snd j p σ
  rw [← e]
  infer_instance

end coslice

namespace join

/-- The join `i ⋆ K` of a right anodyne extension `i` with a simplicial set `K` is right anodyne.
-/
lemma rightAnodyneExtensions_map_id_of_rightAnodyneExtensions {i : A ⟶ B}
    (hi : rightAnodyneExtensions i) (K : SSet.{u}) :
    rightAnodyneExtensions (map i (𝟙 K)) := by
  rw [rightAnodyneExtensions_eq_llp]
  intro X S p hp
  have : RightFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  -- The square is a lifting problem for `i` against the map of slices over the restriction of `a`.
  have hσ : 𝟙 K ≫ (inr A K ≫ a) ≫ p = inr B K ≫ b := by
    rw [Category.id_comp, Category.assoc, sq.w, inr_map_assoc, Category.id_comp]
  have := hi.hasLiftingProperty (slice.map (𝟙 K) p hσ)
  have sq' : CommSq (slice.homEquiv.symm ⟨a, rfl⟩) i (slice.map (𝟙 K) p hσ)
      (slice.homEquiv.symm ⟨b, rfl⟩) := ⟨slice.hom_ext (by
    rw [slice.homEquiv_comp_map_coe, slice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, map_id, Category.id_comp, sq.w])⟩
  refine ⟨⟨⟨(slice.homEquiv sq'.lift).val, ?_, ?_⟩⟩⟩
  · rw [← slice.homEquiv_comp_coe, sq'.fac_left, Equiv.apply_symm_apply]
  · have := congrArg (fun F ↦ (slice.homEquiv F).val) sq'.fac_right
    rwa [slice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

/-- The join `K ⋆ i` of a left anodyne extension `i` with a simplicial set `K` is left anodyne. -/
lemma leftAnodyneExtensions_map_id_of_leftAnodyneExtensions {i : A ⟶ B}
    (hi : leftAnodyneExtensions i) (K : SSet.{u}) :
    leftAnodyneExtensions (map (𝟙 K) i) := by
  rw [leftAnodyneExtensions_eq_llp]
  intro X S p hp
  have : LeftFibration p := ⟨hp⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hσ : 𝟙 K ≫ (inl K A ≫ a) ≫ p = inl K B ≫ b := by
    rw [Category.id_comp, Category.assoc, sq.w, inl_map_assoc, Category.id_comp]
  have := hi.hasLiftingProperty (coslice.map (𝟙 K) p hσ)
  have sq' : CommSq (coslice.homEquiv.symm ⟨a, rfl⟩) i (coslice.map (𝟙 K) p hσ)
      (coslice.homEquiv.symm ⟨b, rfl⟩) := ⟨coslice.hom_ext (by
    rw [coslice.homEquiv_comp_map_coe, coslice.homEquiv_comp_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, map_id, Category.id_comp, sq.w])⟩
  refine ⟨⟨⟨(coslice.homEquiv sq'.lift).val, ?_, ?_⟩⟩⟩
  · rw [← coslice.homEquiv_comp_coe, sq'.fac_left, Equiv.apply_symm_apply]
  · have := congrArg (fun F ↦ (coslice.homEquiv F).val) sq'.fac_right
    rwa [coslice.homEquiv_comp_map_coe, Equiv.apply_symm_apply, map_id, Category.id_comp] at this

/-- The inclusion of the last vertex into a cocone `A ⋆ Δ[0]` is right anodyne. -/
lemma rightAnodyneExtensions_inr (A : SSet.{u}) : rightAnodyneExtensions (inr A Δ[0]) := by
  -- `Δ[0] ≅ ∅ ⋆ Δ[0]`, followed by the join of `∅ ⟶ A` with `Δ[0]`.
  have := isIso_inr (L := Δ[0]) (Subcomplex.not_nonempty_bot (X := A))
  rw [← Category.id_comp (inr A Δ[0]), ← inr_map (⊥ : A.Subcomplex).ι (𝟙 Δ[0])]
  rw [cancel_left_of_respectsIso rightAnodyneExtensions.{u}]
  exact rightAnodyneExtensions_map_id_stdSimplex_zero _

/-- The inclusion of the first vertex into a cone `Δ[0] ⋆ A` is left anodyne. -/
lemma leftAnodyneExtensions_inl (A : SSet.{u}) : leftAnodyneExtensions (inl Δ[0] A) := by
  -- `Δ[0] ≅ Δ[0] ⋆ ∅`, followed by the join of `Δ[0]` with `∅ ⟶ A`.
  have := isIso_inl (K := Δ[0]) (Subcomplex.not_nonempty_bot (X := A))
  rw [← Category.id_comp (inl Δ[0] A), ← inl_map (𝟙 Δ[0]) (⊥ : A.Subcomplex).ι]
  rw [cancel_left_of_respectsIso leftAnodyneExtensions.{u}]
  exact leftAnodyneExtensions_map_id_stdSimplex_zero _

end join

/-- The inclusion of the last vertex of `Δ[n + 1]` is right anodyne. -/
lemma rightAnodyneExtensions_last (n : ℕ) : rightAnodyneExtensions.{u}
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _))) := by
  have e : join.inr Δ[n] Δ[0] ≫ (join.stdSimplexIso n 0).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)) := by
    apply yonedaEquiv.injective
    refine stdSimplex.ext _ _ fun t ↦ ?_
    refine (join.yonedaEquiv_inr_comp_stdSimplexIso_hom (n := n) (m := 0) t).trans ?_
    rw [stdSimplex.yonedaEquiv_map_apply]
    fin_cases t
    rfl
  rw [← e, cancel_right_of_respectsIso rightAnodyneExtensions.{u}]
  exact join.rightAnodyneExtensions_inr _

/-- The inclusion of the vertex `1` of `Δ[1]`, the face opposite to the vertex `0`, is right
anodyne. -/
lemma rightAnodyneExtensions.δ_one_zero :
    rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
  rw [CosimplicialObject.δ, SimplexCategory.δ_zero_eq_const]
  exact rightAnodyneExtensions_last.{u} 0

/-- The inclusion of the first vertex of `Δ[n + 1]` is left anodyne. -/
lemma leftAnodyneExtensions_zero (n : ℕ) : leftAnodyneExtensions.{u}
    (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0)) := by
  rw [← join.inl_comp_coneIso_hom, cancel_right_of_respectsIso leftAnodyneExtensions.{u}]
  exact join.leftAnodyneExtensions_inl _

end SSet
