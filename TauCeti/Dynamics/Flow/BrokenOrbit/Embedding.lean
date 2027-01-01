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

The example to have in mind is a flow with two invariant pieces, on which it is known beforehand,
and with orbits running from the first piece to the second. The broken orbits from a rest point
`e₀ p` of the first piece to a rest point `e₁ q` of the second one break at the rest points of
either piece. Accordingly there are two kinds of concatenation maps
(`Flow.IsBrokenOrbitEmbedding.concatLeft` and `Flow.IsBrokenOrbitEmbedding.concatRight`), in which
one factor is a space of broken orbits of a piece. They satisfy the associativity relations assumed
of the composition maps of a continuation chain system (`TauCeti.ContinuationChainSystem`).

## Main definitions

* `Flow.IsBrokenOrbitEmbedding`: the embeddings of flows described above.
* `Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceHomeomorph`: the homeomorphism of the spaces of
  broken orbits.
* `Flow.IsBrokenOrbitEmbedding.concatLeft`, `Flow.IsBrokenOrbitEmbedding.concatRight`: the
  concatenation maps with a broken orbit of `ψ` in front and at the end.

## Main results

* `Flow.IsBrokenOrbitEmbedding.brokenOrbitSpaceHomeomorph_concat`: the homeomorphisms are
  compatible with concatenation.
* `Flow.IsBrokenOrbitEmbedding.isEmbedding_concatLeft`,
  `Flow.IsBrokenOrbitEmbedding.isEmbedding_concatRight`: the two kinds of concatenation maps are
  embeddings, and closed embeddings under the hypotheses of
  `Flow.isClosedEmbedding_brokenOrbitSpaceConcat`.
* `concatLeft_concat`, `concatRight_concatLeft`, `concatRight_concatRight`, in the namespace
  `Flow.IsBrokenOrbitEmbedding`: the associativity relations.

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

/-- **An embedding of flows that carries broken orbits to broken orbits, with their records.** The
embedding `e : Y → X` commutes with the flows `ψ` and `φ`, and `f ∘ e = g + a`. The levels `d` of
`g` become, after adding `a`, the levels `c ∘ j` of `f`, and no other level of `c` lies between two
values of `f` on the image of `e`. Every broken orbit of `φ` between points of the image of `e`
consists of points of this image. -/
structure IsBrokenOrbitEmbedding (ψ : _root_.Flow ℝ Y) (g : Y → ℝ) (d : κ → ℝ)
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
  /-- Broken orbits between two points of the image of `e` stay in this image. -/
  mem_range_of_isBrokenOrbit : ∀ {k : ℕ} {y : Fin (k + 1) → X} {z : Fin k → X},
    IsBrokenOrbit φ y z → y 0 ∈ range e → y (Fin.last k) ∈ range e →
      (∀ i, y i ∈ range e) ∧ ∀ i, z i ∈ range e

namespace IsBrokenOrbitEmbedding

variable {ψ : _root_.Flow ℝ Y} {g : Y → ℝ} {d : κ → ℝ} {φ : _root_.Flow ℝ X} {f : X → ℝ}
  {c : ι → ℝ} {e : Y → X} {j : κ → ι} {a : ℝ} {p q r r' : Y}

/-! ### Properties inherited by the embedded flow -/

/-- The image of a point is a rest point exactly when the point is. -/
theorem forall_flow_apply_eq_iff (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) {y : Y} :
    (∀ t, φ t (e y) = e y) ↔ ∀ t, ψ t y = y :=
  forall_congr' fun t ↦ by rw [← h.map_flow, h.isEmbedding.injective.eq_iff]

/-- The function `g` decreases strictly along the orbits of `ψ` that are not rest points if `f` does
along those of `φ`. -/
theorem apply_flow_lt (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (hlt : ∀ x t, 0 < t → φ t x ≠ x → f (φ t x) < f x) (y : Y) (t : ℝ) (ht : 0 < t)
    (hy : ψ t y ≠ y) : g (ψ t y) < g y := by
  simpa only [← h.map_flow, h.apply_eq, add_lt_add_iff_right] using
    hlt (e y) t ht (by rwa [← h.map_flow, h.isEmbedding.injective.ne_iff])

/-- The function `g` is continuous if `f` is. -/
theorem continuous_of_continuous (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (hf : Continuous f) : Continuous g :=
  ((hf.comp h.isEmbedding.continuous).sub continuous_const).congr fun y ↦
    sub_eq_of_eq_add (h.apply_eq y)

/-- No level of `g` is equal to `g y` if no level of `f` is equal to `f (e y)`. -/
theorem level_ne (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) (hr : ∀ i, c i ≠ f (e r)) (k : κ) :
    d k ≠ g r := fun hk ↦
  hr (j k) (by rw [h.level_eq, h.apply_eq, hk])

/-- The levels of `g` separate its values at the rest points of `ψ` if those of `f` separate its
values at the rest points of `φ`. -/
theorem exists_level_mem_Ioo (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (hsep : ∀ x y, (∀ t, φ t x = x) → (∀ t, φ t y = y) → f x < f y → ∃ i, c i ∈ Ioo (f x) (f y))
    (x y : Y) (hx : ∀ t, ψ t x = x) (hy : ∀ t, ψ t y = y) (hxy : g x < g y) :
    ∃ k, d k ∈ Ioo (g x) (g y) := by
  obtain ⟨i, hi⟩ := hsep (e x) (e y) (h.forall_flow_apply_eq_iff.2 hx)
    (h.forall_flow_apply_eq_iff.2 hy) (by simpa only [h.apply_eq, add_lt_add_iff_right] using hxy)
  obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
  exact ⟨k, by simpa only [h.level_eq, h.apply_eq, mem_Ioo, add_lt_add_iff_right] using hi⟩

/-- The flow `ψ` has finitely many rest points if `φ` does. -/
theorem finite_setOf_forall_flow_eq (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (hfin : {x | ∀ t, φ t x = x}.Finite) : {y | ∀ t, ψ t y = y}.Finite :=
  (hfin.preimage h.isEmbedding.injective.injOn).subset fun _ hy ↦
    h.forall_flow_apply_eq_iff.2 hy

/-- A point lies on an orbit of `ψ` from `p` to `q` exactly when its image lies on an orbit of `φ`
from `e p` to `e q`. -/
theorem apply_mem_unstableSet_inter_stableSet_iff (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    {y : Y} : e y ∈ φ.unstableSet (e p) ∩ φ.stableSet (e q) ↔
      y ∈ ψ.unstableSet p ∩ ψ.stableSet q :=
  and_congr (h.isEmbedding.isInducing.map_mem_unstableSet_iff h.map_flow)
    (h.isEmbedding.isInducing.map_mem_stableSet_iff h.map_flow)

/-- The levels of `g` between `g q` and `g p` are those of `f` between `f (e q)` and `f (e p)`. -/
private noncomputable def levelEquiv (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) (p q : Y) :
    d ⁻¹' Ioo (g q) (g p) ≃ c ⁻¹' Ioo (f (e q)) (f (e p)) :=
  .ofBijective (fun k ↦ ⟨j k, by
      rw [mem_preimage, h.level_eq, h.apply_eq, h.apply_eq]
      exact ⟨(add_lt_add_iff_right a).2 k.property.1, (add_lt_add_iff_right a).2 k.property.2⟩⟩)
    ⟨fun _ _ hk ↦ Subtype.ext (h.injective_levelIndex (congrArg Subtype.val hk)), fun ⟨i, hi⟩ ↦ by
      obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
      exact ⟨⟨k, by simpa [h.level_eq, h.apply_eq] using hi⟩, rfl⟩⟩

/-- The level of `f` that corresponds to the level `k` of `g` is `j k`. -/
private theorem coe_levelEquiv (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (k : d ⁻¹' Ioo (g q) (g p)) : (h.levelEquiv p q k).val = j k :=
  rfl

/-- The level of `g` that corresponds to the level `j k` of `f` is `k`. -/
private theorem levelEquiv_symm_apply (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) {k : κ}
    (hk : j k ∈ c ⁻¹' Ioo (f (e q)) (f (e p))) :
    (h.levelEquiv p q).symm ⟨j k, hk⟩ = ⟨k, by simpa [h.level_eq, h.apply_eq] using hk⟩ :=
  (h.levelEquiv p q).symm_apply_eq.2 rfl

/-! ### The homeomorphism of the spaces of broken orbits -/

/-- The map from families of points of `Y` on the levels of `g` to families of points of `X` on the
levels of `f`. -/
private noncomputable def mapRecord (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) (p q : Y)
    (w : d ⁻¹' Ioo (g q) (g p) → Y) (i : c ⁻¹' Ioo (f (e q)) (f (e p))) : X :=
  e (w ((h.levelEquiv p q).symm i))

private theorem isEmbedding_mapRecord (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a) (p q : Y) :
    IsEmbedding (h.mapRecord p q) :=
  (IsEmbedding.piMap fun _ ↦ h.isEmbedding).comp
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Y) (h.levelEquiv p q).symm).symm.isEmbedding

/-- The families of points on a broken orbit of `ψ` correspond to those on a broken orbit of
`φ`. -/
private theorem image_mapRecord_brokenOrbitSpace (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (p q : Y) : h.mapRecord p q '' brokenOrbitSpace ψ g d p q =
      brokenOrbitSpace φ f c (e p) (e q) := by
  refine subset_antisymm (image_subset_iff.2 fun w hw ↦ ?_) fun w hw ↦ ?_
  · obtain ⟨hpq, k, y, z, hb, rfl, rfl, hrec⟩ := mem_brokenOrbitSpace.1 hw
    refine mem_brokenOrbitSpace.2 ⟨h.isEmbedding.injective.ne hpq, k, e ∘ y, e ∘ z,
      ⟨fun i ↦ h.isEmbedding.injective.ne (hb.ne i),
        fun i ↦ h.apply_mem_unstableSet_inter_stableSet_iff.2 (hb.rel i)⟩, rfl, rfl, fun i ↦ ?_⟩
    obtain ⟨k, rfl⟩ := (h.levelEquiv _ _).surjective i
    obtain ⟨hk, i, t, ht⟩ := hrec k
    simp only [mapRecord, Equiv.symm_apply_apply, coe_levelEquiv, h.apply_eq, h.level_eq, hk,
      true_and]
    exact ⟨i, t, by rw [comp_apply, ← h.map_flow, ht]⟩
  · obtain ⟨hpq, k, y, z, hb, hy0, hyl, hrec⟩ := mem_brokenOrbitSpace.1 hw
    obtain ⟨hy, hz⟩ := h.mem_range_of_isBrokenOrbit hb (hy0 ▸ mem_range_self p)
      (hyl ▸ mem_range_self q)
    -- The points of the broken orbit of `φ` and of its record come from points of `Y`.
    choose y' hy' using hy
    choose z' hz' using hz
    obtain rfl : e ∘ y' = y := funext hy'
    obtain rfl : e ∘ z' = z := funext hz'
    choose hval i t ht using fun k ↦ hrec (h.levelEquiv p q k)
    refine ⟨fun k ↦ ψ (t k) (z' (i k)), mem_brokenOrbitSpace.2 ⟨ne_of_apply_ne e hpq, k, y', z',
      ⟨fun i ↦ ne_of_apply_ne e (hb.ne i),
        fun i ↦ h.apply_mem_unstableSet_inter_stableSet_iff.1 (hb.rel i)⟩,
      h.isEmbedding.injective hy0, h.isEmbedding.injective hyl, fun k ↦ ⟨?_, i k, t k, rfl⟩⟩, ?_⟩
    · have hk := hval k
      rwa [← ht, comp_apply, ← h.map_flow, h.apply_eq, coe_levelEquiv, h.level_eq,
        add_left_inj] at hk
    · refine funext fun i ↦ ?_
      obtain ⟨k, rfl⟩ := (h.levelEquiv p q).surjective i
      simp only [mapRecord, Equiv.symm_apply_apply, h.map_flow]
      exact ht k

/-- **The broken orbits of the embedded flow are those of the larger flow between points of the
image**: the spaces of their records are homeomorphic. -/
noncomputable def brokenOrbitSpaceHomeomorph (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (p q : Y) : brokenOrbitSpace ψ g d p q ≃ₜ brokenOrbitSpace φ f c (e p) (e q) :=
  ((h.isEmbedding_mapRecord p q).homeomorphImage _).trans
    (.setCongr (h.image_mapRecord_brokenOrbitSpace p q))

/-- The homeomorphism maps a record by `mapRecord`. This holds by unfolding
`Topology.IsEmbedding.homeomorphImage` and `Homeomorph.setCongr`, which restrict the map
`mapRecord` to the space of broken orbits. -/
private theorem coe_brokenOrbitSpaceHomeomorph (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (w : brokenOrbitSpace ψ g d p q) :
    (h.brokenOrbitSpaceHomeomorph p q w).val = h.mapRecord p q w.val :=
  rfl

/-- The homeomorphism maps the point of a record on the level `k` of `g` by `e`, to a point on the
level `j k` of `f`. -/
@[simp]
theorem coe_brokenOrbitSpaceHomeomorph_apply (h : IsBrokenOrbitEmbedding ψ g d φ f c e j a)
    (w : brokenOrbitSpace ψ g d p q) {k : κ} (hk : j k ∈ c ⁻¹' Ioo (f (e q)) (f (e p))) :
    (h.brokenOrbitSpaceHomeomorph p q w).val ⟨j k, hk⟩ =
      e (w.val ⟨k, by simpa [h.level_eq, h.apply_eq] using hk⟩) := by
  rw [coe_brokenOrbitSpaceHomeomorph, mapRecord, levelEquiv_symm_apply]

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
  refine Subtype.ext (funext fun ⟨i, hi⟩ ↦ ?_)
  obtain ⟨k, rfl⟩ := h.mem_range_of_level_mem_Ioo hi
  rw [coe_brokenOrbitSpaceHomeomorph_apply, coe_brokenOrbitSpaceConcat_apply,
    coe_brokenOrbitSpaceConcat_apply]
  rcases lt_or_gt_of_ne (hr (j k)) with hk | hk
  · have hk' : d k < g r := by rwa [h.level_eq, h.apply_eq, add_lt_add_iff_right] at hk
    rw [concatLevelRecords_of_gt _ _ _ hk', concatLevelRecords_of_gt _ _ _ hk,
      coe_brokenOrbitSpaceHomeomorph_apply]
  · have hk' : g r < d k := by rwa [h.level_eq, h.apply_eq, add_lt_add_iff_right] at hk
    rw [concatLevelRecords_of_lt _ _ _ hk', concatLevelRecords_of_lt _ _ _ hk,
      coe_brokenOrbitSpaceHomeomorph_apply]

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

end Concat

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
