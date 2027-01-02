/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Space

/-!
# Broken orbits inside a larger flow

Let `ψ` be a flow on `Y` with a function `g : Y → ℝ`, and `φ` a flow on `X` with a function
`f : X → ℝ`. Let `e : Y → X` be an embedding that commutes with the flows, such that `f ∘ e` is `g`
plus a constant and every broken orbit of `φ` between two points of the image of `e` stays in this
image. Then the broken orbits of `ψ` from `p` to `q` are those of `φ` from `e p` to `e q`. The
spaces of their records are homeomorphic
(`Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceHomeomorph`), even if `φ` is recorded on more levels
than `ψ`, as long as the additional levels do not lie between two values of `f` on the image of
`e`.

If broken orbits of `φ` between points of the image may leave the image, taking images is still an
embedding of the spaces of broken orbits (`Flow.IsLevelEmbedding.brokenOrbitSpaceMap`), compatible
with concatenation, but it need not be surjective. This is the case for one member of a family of
flows inside the flow of the whole family, when the members share the rest points.

The example to have in mind is a flow with two invariant pieces, on which it is known beforehand,
and with orbits running from the first piece to the second. The broken orbits from a rest point
`e₀ p` of the first piece to a rest point `e₁ q` of the second one break at the rest points of
either piece. Accordingly there are two kinds of concatenation maps
(`Flow.IsBrokenOrbitEmbedding.concatLeft` and `Flow.IsBrokenOrbitEmbedding.concatRight`), in which
one factor is a space of broken orbits of a piece. They satisfy the associativity relations assumed
of the composition maps of a continuation chain system (`TauCeti.ContinuationChainSystem`).

## Main definitions

* `Flow.IsLevelEmbedding`: the embeddings of flows that preserve the function and its levels, and
  `Flow.IsLevelEmbedding.brokenOrbitSpaceMap`: the image of a broken orbit.
* `Flow.IsBrokenOrbitEmbedding`: those for which the broken orbits between points of the image stay
  in the image.
* `Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceHomeomorph`: the homeomorphism of the spaces of
  broken orbits.
* `Flow.IsBrokenOrbitEmbedding.concatLeft`, `Flow.IsBrokenOrbitEmbedding.concatRight`: the
  concatenation maps with a broken orbit of `ψ` in front and at the end.

## Main results

* `Flow.IsLevelEmbedding.isEmbedding_brokenOrbitSpaceMap`,
  `Flow.IsLevelEmbedding.brokenOrbitSpaceMap_concat`: taking images is an embedding of the spaces of
  broken orbits, and compatible with concatenation.
* `Flow.IsLevelEmbedding.brokenOrbitSpaceMap_mem_brokenOrbitSpaceBoundary_iff`: the image of a
  broken orbit is unbroken exactly when the broken orbit is.
* `Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceHomeomorph_concat`: the homeomorphisms are
  compatible with concatenation.
* `Flow.IsBrokenOrbitEmbedding.isEmbedding_concatLeft`,
  `Flow.IsBrokenOrbitEmbedding.isEmbedding_concatRight`: the two kinds of concatenation maps are
  embeddings, and closed embeddings under the hypotheses of
  `Flow.isClosedEmbedding_brokenOrbitSpaceConcat`.
* `concatLeft_concat`, `concatRight_concatLeft`, `concatRight_concatRight`, in the namespace
  `Flow.IsBrokenOrbitEmbedding`: the associativity relations.
* `brokenOrbitSpaceMap_concatLeft`, `brokenOrbitSpaceMap_concatRight`, in the same namespace: images
  under a further embedding are compatible with the two kinds of concatenation maps.
* `brokenOrbitSpaceBoundary_eq_iUnion_range_concatLeft_union`, in the same namespace: the boundary
  of the space of broken orbits from a point of one embedded flow to a point of another one is the
  union of the images of the two kinds of concatenation maps.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapters 3 and 11 (broken trajectories, and those of an interpolation between two functions).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 5 and 6 (the composition
  maps of spaces of continuation trajectories).
-/

public section

open Filter Function Set Topology TauCeti

namespace Flow

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **An embedding of flows that preserves the levels.** The embedding `e : Y → X` commutes with the
flows `ψ` and `φ`, and `f ∘ e = g + a`. The levels `d` of `g` become, after adding `a`, the levels
`c ∘ j` of `f`, and no other level of `c` lies between two values of `f` on the image of `e`. -/
structure IsLevelEmbedding (ψ : _root_.Flow ℝ Y) (g : Y → ℝ) (d : κ → ℝ)
    (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (e : Y → X) (j : κ → ι) (a : ℝ) : Prop where
  /-- The map `e` is an embedding. -/
  isEmbedding : IsEmbedding e
  /-- The map `e` commutes with the flows. -/
  map_flow : ∀ t y, e (ψ t y) = φ t (e y)
  /-- The functions agree up to the constant `a`. -/
  apply_eq : ∀ y, f (e y) = g y + a
  /-- Different levels of `g` are different levels of `f`. -/
  injective_levelIndex : Injective j
  /-- The levels agree up to the constant `a`. -/
  level_eq : ∀ k, c (j k) = d k + a
  /-- The levels of `f` between two values on the image of `e` come from levels of `g`. -/
  mem_range_of_level_mem_Ioo : ∀ {i p q}, c i ∈ Ioo (f (e q)) (f (e p)) → i ∈ range j

/-- **An embedding of flows that carries broken orbits to broken orbits, with their records.** The
embedding `e : Y → X` commutes with the flows `ψ` and `φ` and preserves the levels
(`Flow.IsLevelEmbedding`), and every broken orbit of `φ` between points of the image of `e` consists
of points of this image. -/
structure IsBrokenOrbitEmbedding (ψ : _root_.Flow ℝ Y) (g : Y → ℝ) (d : κ → ℝ)
    (φ : _root_.Flow ℝ X) (f : X → ℝ) (c : ι → ℝ) (e : Y → X) (j : κ → ι) (a : ℝ) : Prop
    extends IsLevelEmbedding ψ g d φ f c e j a where
  /-- Broken orbits between two points of the image of `e` stay in this image. -/
  mem_range_of_isBrokenOrbit : ∀ {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X},
    IsBrokenOrbit φ y z → y 0 ∈ range e → y (Fin.last k) ∈ range e →
      (∀ i, y i ∈ range e) ∧ ∀ i, z i ∈ range e

namespace IsLevelEmbedding

variable {ψ : _root_.Flow ℝ Y} {g : Y → ℝ} {d : κ → ℝ} {φ : _root_.Flow ℝ X} {f : X → ℝ}
  {c : ι → ℝ} {e : Y → X} {j : κ → ι} {a : ℝ} {p q r : Y} {p' q' : X}

/-! ### Properties inherited by the embedded flow -/

/-- The image of a point is a rest point exactly when the point is. -/
theorem forall_flow_apply_eq_iff (h : IsLevelEmbedding ψ g d φ f c e j a) {y : Y} :
    (∀ t, φ t (e y) = e y) ↔ ∀ t, ψ t y = y :=
  forall_congr' fun t ↦ by rw [← h.map_flow, h.isEmbedding.injective.eq_iff]

/-- The function `g` decreases strictly along the orbits of `ψ` that are not rest points if `f` does
along those of `φ`. -/
theorem apply_flow_lt (h : IsLevelEmbedding ψ g d φ f c e j a)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (y : Y) (t : ℝ) (ht : 0 < t)
    (hy : ψ t y ≠ y) : g (ψ t y) < g y := by
  simpa only [← h.map_flow, h.apply_eq, add_lt_add_iff_right] using
    hlt (e y) t ht (by rwa [← h.map_flow, h.isEmbedding.injective.ne_iff])

/-- The function `g` is continuous if `f` is. -/
theorem continuous_of_continuous (h : IsLevelEmbedding ψ g d φ f c e j a)
    (hf : Continuous f) : Continuous g :=
  ((hf.comp h.isEmbedding.continuous).sub continuous_const).congr fun y ↦
    sub_eq_of_eq_add (h.apply_eq y)

/-- No level of `g` is equal to `g y` if no level of `f` is equal to `f (e y)`. -/
theorem level_ne (h : IsLevelEmbedding ψ g d φ f c e j a) (hr : ∀ i, c i ≠ f (e r)) (k : κ) :
    d k ≠ g r := fun hk ↦
  hr (j k) (by rw [h.level_eq, h.apply_eq, hk])

/-- A point lies on an orbit of `ψ` from `p` to `q` exactly when its image lies on an orbit of `φ`
from `e p` to `e q`. -/
theorem apply_mem_unstableSet_inter_stableSet_iff (h : IsLevelEmbedding ψ g d φ f c e j a)
    {y : Y} : e y ∈ φ.unstableSet (e p) ∩ φ.stableSet (e q) ↔
      y ∈ ψ.unstableSet p ∩ ψ.stableSet q :=
  and_congr (h.isEmbedding.isInducing.map_mem_unstableSet_iff h.map_flow)
    (h.isEmbedding.isInducing.map_mem_stableSet_iff h.map_flow)

/-- The levels of `g` between `g q` and `g p` are those of `f` between the values at the images. -/
private noncomputable def levelEquiv (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') : d ⁻¹' Ioo (g q) (g p) ≃ c ⁻¹' Ioo (f q') (f p') :=
  .ofBijective (fun k ↦ ⟨j k, by
      rw [mem_preimage, h.level_eq, ← hp, ← hq, h.apply_eq, h.apply_eq]
      exact ⟨(add_lt_add_iff_right a).2 k.property.1, (add_lt_add_iff_right a).2 k.property.2⟩⟩)
    ⟨fun _ _ hk ↦ Subtype.ext (h.injective_levelIndex (congrArg Subtype.val hk)), fun ⟨i, hi⟩ ↦ by
      subst hp hq
      obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
      exact ⟨⟨k, by simpa [h.level_eq, h.apply_eq] using hi⟩, rfl⟩⟩

/-- The level of `f` that corresponds to the level `k` of `g` is `j k`. -/
private theorem coe_levelEquiv (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') (k : d ⁻¹' Ioo (g q) (g p)) : (h.levelEquiv hp hq k).val = j k :=
  rfl

/-- The level of `g` that corresponds to the level `j k` of `f` is `k`. -/
private theorem levelEquiv_symm_apply (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') {k : κ} (hk : j k ∈ c ⁻¹' Ioo (f q') (f p')) :
    (h.levelEquiv hp hq).symm ⟨j k, hk⟩ =
      ⟨k, by simpa [← hp, ← hq, h.level_eq, h.apply_eq] using hk⟩ :=
  (h.levelEquiv hp hq).symm_apply_eq.2 rfl

/-! ### The map of the spaces of broken orbits -/

/-- The map from families of points of `Y` on the levels of `g` to families of points of `X` on the
levels of `f`. -/
private noncomputable def mapRecord (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') (w : d ⁻¹' Ioo (g q) (g p) → Y) (i : c ⁻¹' Ioo (f q') (f p')) : X :=
  e (w ((h.levelEquiv hp hq).symm i))

private theorem isEmbedding_mapRecord (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') : IsEmbedding (h.mapRecord hp hq) :=
  (IsEmbedding.piMap fun _ ↦ h.isEmbedding).comp
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Y) (h.levelEquiv hp hq).symm).symm.isEmbedding

/-- The image of a family of points on a broken orbit of `ψ` lies on a broken orbit of `φ`. -/
private theorem mapRecord_mem_brokenOrbitSpace (h : IsLevelEmbedding ψ g d φ f c e j a)
    (hp : e p = p') (hq : e q = q') {w : d ⁻¹' Ioo (g q) (g p) → Y}
    (hw : w ∈ brokenOrbitSpace ψ g d p q) :
    h.mapRecord hp hq w ∈ brokenOrbitSpace φ f c p' q' := by
  obtain ⟨hpq, k, y, z, hb, rfl, rfl, hrec⟩ := mem_brokenOrbitSpace.1 hw
  refine mem_brokenOrbitSpace.2 ⟨hp ▸ hq ▸ h.isEmbedding.injective.ne hpq, k, e ∘ y, e ∘ z,
    ⟨fun i ↦ h.isEmbedding.injective.ne (hb.ne i),
      fun i ↦ h.apply_mem_unstableSet_inter_stableSet_iff.2 (hb.rel i)⟩, hp, hq, fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (h.levelEquiv hp hq).surjective i
  obtain ⟨hk, i, t, ht⟩ := hrec k
  simp only [mapRecord, Equiv.symm_apply_apply, coe_levelEquiv, h.apply_eq, h.level_eq, hk,
    true_and]
  exact ⟨i, t, by rw [comp_apply, ← h.map_flow, ht]⟩

/-- **The image of a broken orbit** of `ψ` from `p` to `q`, as a broken orbit of `φ` from
`p' = e p` to `q' = e q`. The ends of the image are given by equations, so that the map applies to
ends that are images without being so by definition. -/
noncomputable def brokenOrbitSpaceMap (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') : C(brokenOrbitSpace ψ g d p q, brokenOrbitSpace φ f c p' q') where
  toFun w := ⟨h.mapRecord hp hq w.val, h.mapRecord_mem_brokenOrbitSpace hp hq w.property⟩
  continuous_toFun := ((h.isEmbedding_mapRecord hp hq).continuous.comp
    continuous_subtypeVal).subtype_mk _

/-- The image of a broken orbit passes on the level `j k` of `f` through the image of the point on
the level `k` of `g`. -/
@[simp]
theorem coe_brokenOrbitSpaceMap_apply (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') (w : brokenOrbitSpace ψ g d p q) {k : κ}
    (hk : j k ∈ c ⁻¹' Ioo (f q') (f p')) :
    (h.brokenOrbitSpaceMap hp hq w).val ⟨j k, hk⟩ =
      e (w.val ⟨k, by simpa [← hp, ← hq, h.level_eq, h.apply_eq] using hk⟩) :=
  congrArg (fun i ↦ e (w.val i)) (h.levelEquiv_symm_apply hp hq hk)

/-- The map of the spaces of broken orbits is an embedding. -/
theorem isEmbedding_brokenOrbitSpaceMap (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') : IsEmbedding (h.brokenOrbitSpaceMap hp hq) :=
  .of_comp (map_continuous _) continuous_subtypeVal
    ((h.isEmbedding_mapRecord hp hq).comp IsEmbedding.subtypeVal)

/-- **The image of the map of the spaces of broken orbits** contains the records `w` of the broken
orbits of `φ` that consist of points of the image of `e`. -/
theorem mem_range_brokenOrbitSpaceMap (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p')
    (hq : e q = q') {w : brokenOrbitSpace φ f c p' q'} {k : ℕ} {y : Fin (k + 1) → X}
    {z : Fin k → X} (hb : IsBrokenOrbit φ y z) (hy0 : y 0 = p') (hyl : y (Fin.last k) = q')
    (hrec : ∀ i, ∃ j t, φ t (z j) = w.val i) (hy : ∀ i, y i ∈ range e) (hz : ∀ i, z i ∈ range e) :
    w ∈ range (h.brokenOrbitSpaceMap hp hq) := by
  -- The points of the broken orbit of `φ` and of its record come from points of `Y`.
  choose y' hy' using hy
  choose z' hz' using hz
  obtain rfl : e ∘ y' = y := funext hy'
  obtain rfl : e ∘ z' = z := funext hz'
  obtain ⟨hpq, _, _, _, -, -, -, hval⟩ := mem_brokenOrbitSpace.1 w.property
  choose i t ht using fun k ↦ hrec (h.levelEquiv hp hq k)
  refine ⟨⟨fun k ↦ ψ (t k) (z' (i k)), mem_brokenOrbitSpace.2
    ⟨ne_of_apply_ne e (hp ▸ hq ▸ hpq), k, y', z', ⟨fun i ↦ ne_of_apply_ne e (hb.ne i),
      fun i ↦ h.apply_mem_unstableSet_inter_stableSet_iff.1 (hb.rel i)⟩,
    h.isEmbedding.injective (hy0.trans hp.symm), h.isEmbedding.injective (hyl.trans hq.symm),
    fun k ↦ ⟨?_, i k, t k, rfl⟩⟩⟩, ?_⟩
  · have hk := (hval (h.levelEquiv hp hq k)).1
    rwa [← ht, comp_apply, ← h.map_flow, h.apply_eq, h.coe_levelEquiv, h.level_eq,
      add_left_inj] at hk
  · refine Subtype.ext (funext fun i ↦ ?_)
    obtain ⟨k, rfl⟩ := (h.levelEquiv hp hq).surjective i
    exact (congrArg (fun k ↦ e (ψ (t k) (z' (i k))))
      ((h.levelEquiv hp hq).symm_apply_apply k)).trans ((h.map_flow _ _).trans (ht k))

/-- **The image of a broken orbit is unbroken exactly when the broken orbit is**, if there is a
level between the values at its ends: an orbit of `φ` through a point of the image of `e` stays in
this image. -/
theorem brokenOrbitSpaceMap_mem_brokenOrbitSpaceBoundary_iff
    (h : IsLevelEmbedding ψ g d φ f c e j a) (hp : e p = p') (hq : e q = q')
    (hlev : (d ⁻¹' Ioo (g q) (g p)).Nonempty) {w : brokenOrbitSpace ψ g d p q} :
    h.brokenOrbitSpaceMap hp hq w ∈ brokenOrbitSpaceBoundary φ f c p' q' ↔
      w ∈ brokenOrbitSpaceBoundary ψ g d p q := by
  have hval k : (h.brokenOrbitSpaceMap hp hq w).val (h.levelEquiv hp hq k) = e (w.val k) :=
    congrArg (fun k ↦ e (w.val k)) ((h.levelEquiv hp hq).symm_apply_apply k)
  obtain ⟨hpq, _, _, _, -, -, -, hw⟩ := mem_brokenOrbitSpace.1 w.property
  obtain ⟨hpq', _, _, _, -, -, -, hw'⟩ :=
    mem_brokenOrbitSpace.1 (h.brokenOrbitSpaceMap hp hq w).property
  rw [mem_brokenOrbitSpaceBoundary, mem_brokenOrbitSpaceBoundary, not_iff_not, mem_orbitRecords,
    mem_orbitRecords, and_iff_right hpq, and_iff_right hpq']
  constructor
  · rintro ⟨x, hx, hrec⟩
    obtain ⟨k, hk⟩ := hlev
    obtain ⟨-, t, ht⟩ := hrec (h.levelEquiv hp hq ⟨k, hk⟩)
    obtain ⟨y, rfl⟩ : x ∈ range e :=
      ⟨ψ (-t) (w.val ⟨k, hk⟩), by rw [h.map_flow, ← hval, ← ht, φ.map_neg_apply_map]⟩
    refine ⟨y, h.apply_mem_unstableSet_inter_stableSet_iff.1 (hp ▸ hq ▸ hx), fun k ↦
      ⟨(hw k).1, ?_⟩⟩
    obtain ⟨-, t, ht⟩ := hrec (h.levelEquiv hp hq k)
    exact ⟨t, h.isEmbedding.injective (by rw [h.map_flow, ht, hval])⟩
  · rintro ⟨y, hy, hrec⟩
    refine ⟨e y, hp ▸ hq ▸ h.apply_mem_unstableSet_inter_stableSet_iff.2 hy, fun i ↦
      ⟨(hw' i).1, ?_⟩⟩
    obtain ⟨k, rfl⟩ := (h.levelEquiv hp hq).surjective i
    obtain ⟨-, t, ht⟩ := hrec k
    exact ⟨t, by rw [← h.map_flow, ht, hval]⟩

/-- **Taking images is compatible with concatenation** at a point `r` and at its image `r'`. -/
theorem brokenOrbitSpaceMap_concat [T1Space X] [T1Space Y]
    (h : IsLevelEmbedding ψ g d φ f c e j a)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f) {r' : X}
    (hp : e p = p') (hq : e q = q') (hr : e r = r') (hcr : ∀ i, c i ≠ f r')
    (u : brokenOrbitSpace ψ g d p r) (v : brokenOrbitSpace ψ g d r q) :
    h.brokenOrbitSpaceMap hp hq (brokenOrbitSpaceConcat (h.apply_flow_lt hlt)
        (h.continuous_of_continuous hf) (h.level_ne (hr ▸ hcr)) (u, v)) =
      brokenOrbitSpaceConcat hlt hf hcr
        (h.brokenOrbitSpaceMap hp hr u, h.brokenOrbitSpaceMap hr hq v) := by
  subst hp hq hr
  refine Subtype.ext (funext fun ⟨i, hi⟩ ↦ ?_)
  obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
  rw [coe_brokenOrbitSpaceMap_apply, coe_brokenOrbitSpaceConcat_apply,
    coe_brokenOrbitSpaceConcat_apply]
  rcases lt_or_gt_of_ne (hcr (j k)) with hk | hk
  · have hk' : d k < g r := by rwa [h.level_eq, h.apply_eq, add_lt_add_iff_right] at hk
    rw [concatLevelRecords_of_gt _ _ _ hk', concatLevelRecords_of_gt _ _ _ hk,
      coe_brokenOrbitSpaceMap_apply]
  · have hk' : g r < d k := by rwa [h.level_eq, h.apply_eq, add_lt_add_iff_right] at hk
    rw [concatLevelRecords_of_lt _ _ _ hk', concatLevelRecords_of_lt _ _ _ hk,
      coe_brokenOrbitSpaceMap_apply]

end IsLevelEmbedding

namespace IsBrokenOrbitEmbedding

variable {ψ : _root_.Flow ℝ Y} {g : Y → ℝ} {d : κ → ℝ} {φ : _root_.Flow ℝ X} {f : X → ℝ}
  {c : ι → ℝ} {e : Y → X} {j : κ → ι} {a : ℝ} {p q r r' : Y}

/-! ### The homeomorphism of the spaces of broken orbits -/

/-- Every broken orbit of `φ` between points of the image of `e` is the image of a broken orbit of
`ψ`. -/
private theorem surjective_brokenOrbitSpaceMap (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) :
    Surjective (h.brokenOrbitSpaceMap (p := p) (q := q) rfl rfl) := by
  intro w
  obtain ⟨-, k, y, z, hb, hy0, hyl, hrec⟩ := mem_brokenOrbitSpace.1 w.property
  obtain ⟨hy, hz⟩ := h.mem_range_of_isBrokenOrbit hb (hy0 ▸ mem_range_self p)
    (hyl ▸ mem_range_self q)
  exact h.mem_range_brokenOrbitSpaceMap rfl rfl hb hy0 hyl (fun i ↦ (hrec i).2) hy hz

/-- **The broken orbits of the embedded flow are those of the larger flow between points of the
image**: the spaces of their records are homeomorphic. -/
noncomputable def brokenOrbitSpaceHomeomorph (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (p q : Y) : brokenOrbitSpace ψ g d p q ≃ₜ brokenOrbitSpace φ f c (e p) (e q) :=
  (h.isEmbedding_brokenOrbitSpaceMap rfl rfl).toHomeomorphOfSurjective
    h.surjective_brokenOrbitSpaceMap

/-- The homeomorphism of the spaces of broken orbits takes images. -/
theorem brokenOrbitSpaceHomeomorph_apply (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (w : brokenOrbitSpace ψ g d p q) :
    h.brokenOrbitSpaceHomeomorph p q w = h.brokenOrbitSpaceMap rfl rfl w :=
  IsEmbedding.toHomeomorphOfSurjective_apply _ _ w

/-- The homeomorphism maps the point of a record on the level `k` of `g` by `e`, to a point on the
level `j k` of `f`. -/
@[simp]
theorem coe_brokenOrbitSpaceHomeomorph_apply (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (w : brokenOrbitSpace ψ g d p q) {k : κ} (hk : j k ∈ c ⁻¹' Ioo (f (e q)) (f (e p))) :
    (h.brokenOrbitSpaceHomeomorph p q w).val ⟨j k, hk⟩ =
      e (w.val ⟨k, by simpa [h.level_eq, h.apply_eq] using hk⟩) := by
  rw [brokenOrbitSpaceHomeomorph_apply, IsLevelEmbedding.coe_brokenOrbitSpaceMap_apply]

section Concat

variable [T1Space X] (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
  (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)

/-- **The homeomorphisms are compatible with concatenation.** -/
theorem brokenOrbitSpaceHomeomorph_concat [T1Space Y] (hr : ∀ i, c i ≠ f (e r))
    (u : brokenOrbitSpace ψ g d p r) (v : brokenOrbitSpace ψ g d r q) :
    h.brokenOrbitSpaceHomeomorph p q (brokenOrbitSpaceConcat (h.apply_flow_lt hlt)
        (h.continuous_of_continuous hf) (h.level_ne hr) (u, v)) =
      brokenOrbitSpaceConcat hlt hf hr
        (h.brokenOrbitSpaceHomeomorph p r u, h.brokenOrbitSpaceHomeomorph r q v) := by
  simp only [brokenOrbitSpaceHomeomorph_apply]
  exact h.brokenOrbitSpaceMap_concat hlt hf rfl rfl rfl hr u v

/-! ### Concatenation with a broken orbit of the embedded flow -/

/-- **Concatenation with a broken orbit of `ψ` in front**: a broken orbit of `ψ` from `p` to `r`,
followed by a broken orbit of `φ` from `e r` to `x`, is a broken orbit of `φ` from `e p` to `x`. -/
noncomputable def concatLeft (hr : ∀ i, c i ≠ f (e r)) (p : Y) (x : X) :
    C(brokenOrbitSpace ψ g d p r × brokenOrbitSpace φ f c (e r) x,
      brokenOrbitSpace φ f c (e p) x) :=
  (brokenOrbitSpaceConcat hlt hf hr).comp
    (ContinuousMap.prodMap ⟨_, (h.brokenOrbitSpaceHomeomorph p r).continuous⟩ (.id _))

/-- **Concatenation with a broken orbit of `ψ` at the end**: a broken orbit of `φ` from `x` to
`e r`, followed by a broken orbit of `ψ` from `r` to `q`, is a broken orbit of `φ` from `x` to
`e q`. -/
noncomputable def concatRight (hr : ∀ i, c i ≠ f (e r)) (x : X) (q : Y) :
    C(brokenOrbitSpace φ f c x (e r) × brokenOrbitSpace ψ g d r q,
      brokenOrbitSpace φ f c x (e q)) :=
  (brokenOrbitSpaceConcat hlt hf hr).comp
    (ContinuousMap.prodMap (.id _) ⟨_, (h.brokenOrbitSpaceHomeomorph r q).continuous⟩)

/-- A concatenation with a broken orbit of `ψ` in front is the concatenation of its image. -/
@[simp]
theorem concatLeft_apply (hr : ∀ i, c i ≠ f (e r)) {x : X}
    (w : brokenOrbitSpace ψ g d p r × brokenOrbitSpace φ f c (e r) x) :
    h.concatLeft hlt hf hr p x w =
      brokenOrbitSpaceConcat hlt hf hr (h.brokenOrbitSpaceHomeomorph p r w.1, w.2) :=
  (rfl)

/-- A concatenation with a broken orbit of `ψ` at the end is the concatenation of its image. -/
@[simp]
theorem concatRight_apply (hr : ∀ i, c i ≠ f (e r)) {x : X}
    (w : brokenOrbitSpace φ f c x (e r) × brokenOrbitSpace ψ g d r q) :
    h.concatRight hlt hf hr x q w =
      brokenOrbitSpaceConcat hlt hf hr (w.1, h.brokenOrbitSpaceHomeomorph r q w.2) :=
  (rfl)

/-- Concatenation with a broken orbit of `ψ` in front is an embedding. -/
theorem isEmbedding_concatLeft (hr : ∀ i, c i ≠ f (e r)) (p : Y) (x : X) :
    IsEmbedding (h.concatLeft hlt hf hr p x) :=
  (isEmbedding_brokenOrbitSpaceConcat hlt hf hr).comp
    ((h.brokenOrbitSpaceHomeomorph p r).prodCongr (.refl _)).isEmbedding

/-- Concatenation with a broken orbit of `ψ` at the end is an embedding. -/
theorem isEmbedding_concatRight (hr : ∀ i, c i ≠ f (e r)) (x : X) (q : Y) :
    IsEmbedding (h.concatRight hlt hf hr x q) :=
  (isEmbedding_brokenOrbitSpaceConcat hlt hf hr).comp
    ((Homeomorph.refl _).prodCongr (h.brokenOrbitSpaceHomeomorph r q)).isEmbedding

/-- The concatenations with a broken orbit of `ψ` in front are those of `φ` at the point `e r`. -/
theorem range_concatLeft (hr : ∀ i, c i ≠ f (e r)) (p : Y) (x : X) :
    range (h.concatLeft hlt hf hr p x) = range (brokenOrbitSpaceConcat (c := c) hlt hf hr) :=
  ((h.brokenOrbitSpaceHomeomorph p r).surjective.prodMap surjective_id).range_comp
    (brokenOrbitSpaceConcat hlt hf hr)

/-- The concatenations with a broken orbit of `ψ` at the end are those of `φ` at the point
`e r`. -/
theorem range_concatRight (hr : ∀ i, c i ≠ f (e r)) (x : X) (q : Y) :
    range (h.concatRight hlt hf hr x q) = range (brokenOrbitSpaceConcat (c := c) hlt hf hr) :=
  (surjective_id.prodMap (h.brokenOrbitSpaceHomeomorph r q).surjective).range_comp
    (brokenOrbitSpaceConcat hlt hf hr)

/-- **Associativity in front**: concatenating two broken orbits of `ψ` and then one of `φ`. -/
theorem concatLeft_concat [T1Space Y] (hr : ∀ i, c i ≠ f (e r))
    (hr' : ∀ i, c i ≠ f (e r')) {x : X}
    (u : brokenOrbitSpace ψ g d p r) (v : brokenOrbitSpace ψ g d r r')
    (w : brokenOrbitSpace φ f c (e r') x) :
    h.concatLeft hlt hf hr' p x (brokenOrbitSpaceConcat (h.apply_flow_lt hlt)
        (h.continuous_of_continuous hf) (h.level_ne hr) (u, v), w) =
      h.concatLeft hlt hf hr p x (u, h.concatLeft hlt hf hr' r x (v, w)) := by
  simp only [concatLeft_apply, brokenOrbitSpaceHomeomorph_concat h hlt hf hr]
  exact brokenOrbitSpaceConcat_assoc hlt hf hr hr' _ _ _

/-- **Associativity at the end**: concatenating a broken orbit of `φ` and then two of `ψ`. -/
theorem concatRight_concatRight [T1Space Y] (hr : ∀ i, c i ≠ f (e r))
    (hr' : ∀ i, c i ≠ f (e r')) {x : X}
    (u : brokenOrbitSpace φ f c x (e r)) (v : brokenOrbitSpace ψ g d r r')
    (w : brokenOrbitSpace ψ g d r' q) :
    h.concatRight hlt hf hr' x q (h.concatRight hlt hf hr x r' (u, v), w) =
      h.concatRight hlt hf hr x q (u, brokenOrbitSpaceConcat (h.apply_flow_lt hlt)
        (h.continuous_of_continuous hf) (h.level_ne hr') (v, w)) := by
  simp only [concatRight_apply, brokenOrbitSpaceHomeomorph_concat h hlt hf hr']
  exact brokenOrbitSpaceConcat_assoc hlt hf hr hr' _ _ _

/-- **Associativity in the middle**: concatenating a broken orbit of one embedded flow, one of `φ`,
and one of a second embedded flow. -/
theorem concatRight_concatLeft {Z μ : Type*} [TopologicalSpace Z] {χ : _root_.Flow ℝ Z}
    {g' : Z → ℝ} {d' : μ → ℝ} {e' : Z → X} {j' : μ → ι} {a' : ℝ}
    (h' : IsBrokenOrbitEmbedding χ g' d' φ f c e' j' a') (hr : ∀ i, c i ≠ f (e r)) {s s' : Z}
    (hs : ∀ i, c i ≠ f (e' s)) (u : brokenOrbitSpace ψ g d p r)
    (v : brokenOrbitSpace φ f c (e r) (e' s)) (w : brokenOrbitSpace χ g' d' s s') :
    h'.concatRight hlt hf hs (e p) s' (h.concatLeft hlt hf hr p (e' s) (u, v), w) =
      h.concatLeft hlt hf hr p (e' s') (u, h'.concatRight hlt hf hs (e r) s' (v, w)) := by
  simp only [concatLeft_apply, concatRight_apply]
  exact brokenOrbitSpaceConcat_assoc hlt hf hr hs _ _ _

/-! ### Images under a further embedding -/

section Map

variable {Z μ : Type*} [TopologicalSpace Z] [T1Space Z] {χ : _root_.Flow ℝ Z} {f' : Z → ℝ}
  {c' : μ → ℝ} {e₁ : X → Z} {j₁ : ι → μ} {a₁ : ℝ} {e' : Y → Z} {j' : κ → μ} {a' : ℝ}
  (h₁ : IsLevelEmbedding φ f c χ f' c' e₁ j₁ a₁)
  (h' : IsBrokenOrbitEmbedding ψ g d χ f' c' e' j' a')
  (he : ∀ y, e₁ (e y) = e' y) (hj : ∀ k, j₁ (j k) = j' k)
  (hlt' : ∀ z t, 0 < t → χ t z ≠ z → f' (χ t z) < f' z) (hf' : Continuous f')

include hj in
omit [T1Space X] [T1Space Z] in
/-- The image under `e₁` of the image under `e` of a broken orbit is its image under `e₁ ∘ e`. -/
theorem brokenOrbitSpaceMap_brokenOrbitSpaceHomeomorph (w : brokenOrbitSpace ψ g d p q) :
    h₁.brokenOrbitSpaceMap (he p) (he q) (h.brokenOrbitSpaceHomeomorph p q w) =
      h'.brokenOrbitSpaceHomeomorph p q w := by
  refine Subtype.ext (funext fun ⟨i, hi⟩ ↦ ?_)
  obtain ⟨k, rfl⟩ := h'.mem_range_of_level_mem_Ioo hi
  rw [coe_brokenOrbitSpaceHomeomorph_apply]
  simp only [← hj] at hi ⊢
  rw [IsLevelEmbedding.coe_brokenOrbitSpaceMap_apply, coe_brokenOrbitSpaceHomeomorph_apply, he]

include hj in
/-- **Taking images is compatible with concatenation in front.** Let the embedding `e'` of `ψ` be
the composite of the embeddings `e` and `e₁`. The image under `e₁` of a concatenation with a broken
orbit of `ψ` in front is the concatenation of the same broken orbit of `ψ` with the image. -/
theorem brokenOrbitSpaceMap_concatLeft (hr : ∀ i, c' i ≠ f' (e' r)) {x : X} {x' : Z}
    (hx : e₁ x = x') (u : brokenOrbitSpace ψ g d p r)
    (v : brokenOrbitSpace φ f c (e r) x) :
    h₁.brokenOrbitSpaceMap (he p) hx (h.concatLeft (h₁.apply_flow_lt hlt')
        (h₁.continuous_of_continuous hf') (h₁.level_ne (he r ▸ hr)) p x (u, v)) =
      h'.concatLeft hlt' hf' hr p x' (u, h₁.brokenOrbitSpaceMap (he r) hx v) := by
  rw [concatLeft_apply, concatLeft_apply,
    h₁.brokenOrbitSpaceMap_concat hlt' hf' (he p) hx (he r) hr,
    h.brokenOrbitSpaceMap_brokenOrbitSpaceHomeomorph h₁ h' he hj]

include hj in
/-- **Taking images is compatible with concatenation at the end.** Let the embedding `e'` of `ψ` be
the composite of the embeddings `e` and `e₁`. The image under `e₁` of a concatenation with a broken
orbit of `ψ` at the end is the concatenation of the image with the same broken orbit of `ψ`. -/
theorem brokenOrbitSpaceMap_concatRight (hr : ∀ i, c' i ≠ f' (e' r)) {x : X} {x' : Z}
    (hx : e₁ x = x') (u : brokenOrbitSpace φ f c x (e r))
    (v : brokenOrbitSpace ψ g d r q) :
    h₁.brokenOrbitSpaceMap hx (he q) (h.concatRight (h₁.apply_flow_lt hlt')
        (h₁.continuous_of_continuous hf') (h₁.level_ne (he r ▸ hr)) x q (u, v)) =
      h'.concatRight hlt' hf' hr x' q (h₁.brokenOrbitSpaceMap hx (he r) u, v) := by
  rw [concatRight_apply, concatRight_apply,
    h₁.brokenOrbitSpaceMap_concat hlt' hf' hx (he q) (he r) hr,
    h.brokenOrbitSpaceMap_brokenOrbitSpaceHomeomorph h₁ h' he hj]

end Map

end Concat

section Boundary

/-! ### The boundary between two embedded flows -/

variable [T2Space X] (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
  (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)

/-- **The boundary between two embedded flows is the union of two kinds of product faces.** Let the
rest points of `φ` lie in the images of two embedded flows `ψ` and `χ`, and let the levels avoid and
separate the values of `f` at them. The broken orbits of `φ` from a point of the first image to a
point of the second one that are not single orbits are the concatenations with a broken orbit of `ψ`
in front and those with a broken orbit of `χ` at the end. -/
theorem brokenOrbitSpaceBoundary_eq_iUnion_range_concatLeft_union {Z μ : Type*}
    [TopologicalSpace Z] {χ : _root_.Flow ℝ Z} {g' : Z → ℝ} {d' : μ → ℝ} {e' : Z → X} {j' : μ → ι}
    {a' : ℝ} (h' : IsBrokenOrbitEmbedding χ g' d' φ f c e' j' a')
    (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x)
    (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
    (hrest : ∀ x, (∀ t, φ t x = x) → x ∈ range e ∨ x ∈ range e') (p : Y) (q : Z) :
    brokenOrbitSpaceBoundary φ f c (e p) (e' q) =
      (⋃ r : {r | ∀ t, ψ t r = r}, range (h.concatLeft hlt hf
        (hc _ (h.forall_flow_apply_eq_iff.2 r.property)) p (e' q))) ∪
        ⋃ r : {r | ∀ t, χ t r = r}, range (h'.concatRight hlt hf
          (hc _ (h'.forall_flow_apply_eq_iff.2 r.property)) (e p) q) := by
  simp only [brokenOrbitSpaceBoundary_eq_iUnion_range_concat hlt hf hc hsep, range_concatLeft,
    range_concatRight]
  refine subset_antisymm (iUnion_subset fun ⟨x, hx⟩ ↦ ?_)
    (union_subset (iUnion_subset fun r ↦ ?_) (iUnion_subset fun r ↦ ?_))
  · rcases hrest x hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · refine subset_union_of_subset_left ?_ _
      exact subset_iUnion_of_subset ⟨r, h.forall_flow_apply_eq_iff.1 hx⟩ subset_rfl
    · refine subset_union_of_subset_right ?_ _
      exact subset_iUnion_of_subset ⟨r, h'.forall_flow_apply_eq_iff.1 hx⟩ subset_rfl
  · exact subset_iUnion_of_subset ⟨_, h.forall_flow_apply_eq_iff.2 r.property⟩ subset_rfl
  · exact subset_iUnion_of_subset ⟨_, h'.forall_flow_apply_eq_iff.2 r.property⟩ subset_rfl

end Boundary

section Compact

variable [T2Space X] [CompactSpace X] [FirstCountableTopology X] [Countable ι]
  (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
  (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (hf : Continuous f)
  (hc : ∀ x, (∀ t, φ t x = x) → ∀ i, c i ≠ f x) (hfin : {x | ∀ t, φ t x = x}.Finite)

include hc hfin

/-- Concatenation with a broken orbit of `ψ` in front is a closed embedding. -/
theorem isClosedEmbedding_concatLeft (hr : ∀ i, c i ≠ f (e r)) (p : Y) (x : X) :
    IsClosedEmbedding (h.concatLeft hlt hf hr p x) :=
  (isClosedEmbedding_brokenOrbitSpaceConcat hlt hf hc hfin hr).comp
    ((h.brokenOrbitSpaceHomeomorph p r).prodCongr (.refl _)).isClosedEmbedding

/-- Concatenation with a broken orbit of `ψ` at the end is a closed embedding. -/
theorem isClosedEmbedding_concatRight (hr : ∀ i, c i ≠ f (e r)) (x : X) (q : Y) :
    IsClosedEmbedding (h.concatRight hlt hf hr x q) :=
  (isClosedEmbedding_brokenOrbitSpaceConcat hlt hf hc hfin hr).comp
    ((Homeomorph.refl _).prodCongr (h.brokenOrbitSpaceHomeomorph r q)).isClosedEmbedding

end Compact

end IsBrokenOrbitEmbedding

end Flow
