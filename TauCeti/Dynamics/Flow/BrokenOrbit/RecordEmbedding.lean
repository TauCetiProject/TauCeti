/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.BrokenOrbit.Chain
import TauCeti.Topology.Homeomorph.IsEmbedding
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Transport of records of chains of orbits along embeddings

Let `φ` be a flow on `X` and `φ'` a flow on `X'`, each with a relation `R a b x`, read as "the orbit
of `x` runs from the end `a` to the end `b`", a function on the space, and a function on the ends,
as in `TauCeti.Dynamics.Flow.BrokenOrbit.Chain`. Let `e : X → X'` be an embedding and `a : Y → Y'`
an injective map of the ends which preserve the functions. Suppose that `e` carries the orbits of
`φ` onto orbits of `φ'`, possibly run at a different speed, and that the orbits of `φ'` between two
ends are exactly the images of those of `φ` (`Flow.IsRecordEmbedding`). Then applying `e` to the
points of a record carries the space of records of chains of orbits of `φ` from `p` to `q`
homeomorphically onto the one of chains of orbits of `φ'` from `a p` to `a q`
(`Flow.IsRecordEmbedding.brokenRecordsHomeomorph`). The homeomorphism matches the boundaries, and it
is compatible with the concatenation of records.

The embedding `e` need not be surjective. The example in mind is a space `X` of points and a space
`X'` of maps on the cylinder: if all solutions of the Floer equation of an autonomous Hamiltonian
are independent of the time, they are the images of the orbits of a flow on the manifold under the
embedding that sends a point to its orbit, read as a map on the cylinder. There the
ends `Y` are points and the ends `Y'` are loops, and `a` sends a point to the constant loop.

The ends of the target are given by equations `a p = p'` and `a q = q'`, so that the homeomorphism
applies to ends `p'` and `q'` that are images of `p` and `q` without being so by definition.

## Main definitions

* `Flow.IsRecordEmbedding`: an embedding of flows with ends which carries the orbits between ends
  of the source onto the orbits between ends of the target.
* `Flow.IsRecordEmbedding.mapRecord`: the image of a family of points indexed by the levels.
* `Flow.IsRecordEmbedding.brokenRecordsHomeomorph`: the homeomorphism of the spaces of records.

## Main results

* `Flow.IsRecordEmbedding.image_mapRecord_brokenRecords`,
  `Flow.IsRecordEmbedding.image_mapRecord_unbrokenRecords`: the records of chains, and those of
  single orbits, of the target are the images of those of the source.
* `Flow.IsRecordEmbedding.brokenRecordsHomeomorph_mem_brokenRecordsBoundary_iff`: the homeomorphism
  matches the boundaries.
* `Flow.IsRecordEmbedding.mapRecord_concatLevelRecords`,
  `Flow.IsRecordEmbedding.brokenRecordsHomeomorph_brokenRecordsComp`: taking images commutes with
  the concatenation of records, and the homeomorphisms commute with the composition maps.
-/

public section

open Function Set Topology TauCeti

namespace Flow

variable {X X' Y Y' ι : Type*} [TopologicalSpace X] [TopologicalSpace X']

/-- **Embeddings of flows with ends.** The embedding `e : X → X'` and the injective map `a : Y → Y'`
of the ends carry the orbits of `φ`, the function `f`, the function `A` on the ends and the relation
`R` to those of `φ'`, `f'`, `A'` and `R'`, and every orbit of `φ'` between two ends is the image of
an orbit of `φ` between two ends. The time along the orbits need not be preserved. -/
structure IsRecordEmbedding (φ : _root_.Flow ℝ X) (f : X → ℝ) (A : Y → ℝ) (R : Y → Y → X → Prop)
    (φ' : _root_.Flow ℝ X') (f' : X' → ℝ) (A' : Y' → ℝ) (R' : Y' → Y' → X' → Prop)
    (a : Y → Y') (e : X → X') : Prop where
  /-- The map of the spaces is an embedding. -/
  isEmbedding : IsEmbedding e
  /-- The map of the ends is injective. -/
  end_injective : Injective a
  /-- The embedding carries the orbit of a point onto the orbit of its image. -/
  exists_flow_eq_iff : ∀ {x x'}, (∃ t, φ' t (e x) = x') ↔ ∃ t, e (φ t x) = x'
  /-- The embedding preserves the functions on the spaces. -/
  apply_eq : ∀ x, f' (e x) = f x
  /-- The map of the ends preserves the functions on the ends. -/
  end_eq : ∀ y, A' (a y) = A y
  /-- The embedding carries orbits between ends to orbits between their images. -/
  rel : ∀ {y z x}, R y z x → R' (a y) (a z) (e x)
  /-- Every orbit between two ends of the target comes from the source. -/
  exists_of_rel : ∀ {y' z' x'}, R' y' z' x' → ∃ y z x, R y z x ∧ a y = y' ∧ a z = z' ∧ e x = x'

namespace IsRecordEmbedding

variable {φ : _root_.Flow ℝ X} {f : X → ℝ} {A : Y → ℝ} {R : Y → Y → X → Prop}
  {φ' : _root_.Flow ℝ X'} {f' : X' → ℝ} {A' : Y' → ℝ} {R' : Y' → Y' → X' → Prop}
  {a : Y → Y'} {e : X → X'} (h : IsRecordEmbedding φ f A R φ' f' A' R' a e)
  {c : ι → ℝ} {p q r : Y} {p' q' r' : Y'}

include h

/-! ### Chains of orbits -/

/-- The image of a chain of orbits is a chain of orbits. -/
theorem isOrbitChain_comp {k : ℕ} {y : Fin (k + 1) → Y} {z : Fin k → X}
    (hyz : IsOrbitChain R y z) : IsOrbitChain R' (a ∘ y) (e ∘ z) where
  ne j := h.end_injective.ne (hyz.ne j)
  rel j := h.rel (hyz.rel j)

/-- A chain with at least one orbit in the target is the image of a chain in the source. -/
theorem exists_isOrbitChain_comp_eq {k : ℕ} (hk : k ≠ 0) {y' : Fin (k + 1) → Y'} {z' : Fin k → X'}
    (hyz : IsOrbitChain R' y' z') :
    ∃ (y : Fin (k + 1) → Y) (z : Fin k → X), IsOrbitChain R y z ∧ a ∘ y = y' ∧ e ∘ z = z' := by
  have hmem (j) : y' j ∈ range a := hyz.mem (P := range a) (fun hR ↦ by
    obtain ⟨y, z, -, -, rfl, rfl, -⟩ := h.exists_of_rel hR
    exact ⟨mem_range_self y, mem_range_self z⟩) hk j
  choose y hy using hmem
  choose u v z hR hu hv hz using fun j ↦ h.exists_of_rel (hyz.rel j)
  refine ⟨y, z, ⟨fun j hj ↦ hyz.ne j ?_, fun j ↦ ?_⟩, funext hy, funext hz⟩
  · rw [← hy, ← hy, hj]
  · rw [h.end_injective ((hy j.castSucc).trans (hu j).symm),
      h.end_injective ((hy j.succ).trans (hv j).symm)]
    exact hR j

/-! ### Images of families on the levels -/

/-- The levels between two ends of the source are those between their images. -/
theorem preimage_Ioo_eq (hp : a p = p') (hq : a q = q') :
    c ⁻¹' Ioo (A' q') (A' p') = c ⁻¹' Ioo (A q) (A p) := by
  rw [← hp, ← hq, h.end_eq, h.end_eq]

/-- **The image of a family of points indexed by the levels** between two ends, as a family indexed
by the levels between the images of the ends. -/
def mapRecord (hp : a p = p') (hq : a q = q') (w : c ⁻¹' Ioo (A q) (A p) → X) :
    c ⁻¹' Ioo (A' q') (A' p') → X' :=
  fun i ↦ e (w ⟨i, (h.preimage_Ioo_eq hp hq).subset i.property⟩)

/-- The image of a family of points, on a level. -/
@[simp]
theorem mapRecord_apply (hp : a p = p') (hq : a q = q') (w : c ⁻¹' Ioo (A q) (A p) → X)
    (i : c ⁻¹' Ioo (A' q') (A' p')) :
    h.mapRecord hp hq w i = e (w ⟨i, (h.preimage_Ioo_eq hp hq).subset i.property⟩) :=
  (rfl)

/-- Taking images of families of points is an embedding. -/
theorem isEmbedding_mapRecord (hp : a p = p') (hq : a q = q') :
    IsEmbedding (h.mapRecord (c := c) hp hq) := by
  have key {s s' : Set ι} (hs : s' = s) :
      IsEmbedding fun (w : s → X) (i : s') ↦ e (w ⟨i, hs.subset i.property⟩) := by
    subst hs
    exact IsEmbedding.piMap fun _ ↦ h.isEmbedding
  exact key (h.preimage_Ioo_eq hp hq)

/-- **Taking images commutes with the concatenation of records** at an end and at its image. -/
theorem mapRecord_concatLevelRecords (hp : a p = p') (hq : a q = q') (hr : a r = r')
    (hcr : ∀ i, c i ≠ A r) (u : c ⁻¹' Ioo (A r) (A p) → X) (v : c ⁻¹' Ioo (A q) (A r) → X) :
    h.mapRecord hp hq (concatLevelRecords c hcr u v) =
      concatLevelRecords c (fun i ↦ by rw [← hr, h.end_eq]; exact hcr i)
        (h.mapRecord hp hr u) (h.mapRecord hr hq v) := by
  have hr' : A r = A' r' := by rw [← hr, h.end_eq]
  funext i
  rcases lt_or_gt_of_ne (hcr i) with hi | hi
  · rw [mapRecord_apply, concatLevelRecords_of_gt hcr u v hi,
      concatLevelRecords_of_gt _ _ _ (hi.trans_eq hr'), mapRecord_apply]
  · rw [mapRecord_apply, concatLevelRecords_of_lt hcr u v hi,
      concatLevelRecords_of_lt _ _ _ (hr'.symm.trans_lt hi), mapRecord_apply]

/-! ### Images of records -/

/-- A family of points on the levels which lie on the orbits of the images of the points `z j` is
the image of a family of points on the levels which lie on the orbits of the `z j`. -/
private theorem exists_mapRecord_eq (hp : a p = p') (hq : a q = q') {κ : Type*} {z : κ → X}
    {w' : c ⁻¹' Ioo (A' q') (A' p') → X'}
    (hw' : ∀ i, f' (w' i) = c i ∧ ∃ j t, φ' t (e (z j)) = w' i) :
    ∃ w : c ⁻¹' Ioo (A q) (A p) → X, h.mapRecord hp hq w = w' ∧
      ∀ i, f (w i) = c i ∧ ∃ j t, φ t (z j) = w i := by
  choose hf j t ht using fun i ↦ (hw' i).imp_right (Exists.imp fun _ ↦ h.exists_flow_eq_iff.1)
  have hlev := h.preimage_Ioo_eq (c := c) hp hq
  refine ⟨fun i ↦ φ (t ⟨i, hlev.superset i.property⟩) (z (j ⟨i, hlev.superset i.property⟩)),
    funext fun i ↦ (h.mapRecord_apply hp hq _ i).trans (ht i), fun i ↦ ⟨?_, _, _, rfl⟩⟩
  rw [← h.apply_eq, ht, hf]

/-- **The records of chains of orbits of the target are the images of those of the source.** -/
theorem image_mapRecord_brokenRecords (hp : a p = p') (hq : a q = q') :
    h.mapRecord hp hq '' brokenRecords φ f A R c p q = brokenRecords φ' f' A' R' c p' q' := by
  subst hp hq
  refine Subset.antisymm ?_ fun w' hw' ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hpq, k, y, z, hyz, rfl, rfl, hw⟩ := mem_brokenRecords.1 hw
    refine mem_brokenRecords.2 ⟨h.end_injective.ne hpq, k, _, _, h.isOrbitChain_comp hyz, rfl, rfl,
      fun i ↦ ?_⟩
    obtain ⟨hf, j, t, ht⟩ := hw ⟨i, (h.preimage_Ioo_eq rfl rfl).subset i.property⟩
    exact ⟨(h.apply_eq _).trans hf, j, h.exists_flow_eq_iff.2 ⟨t, congrArg e ht⟩⟩
  · obtain ⟨hpq, k, y', z', hyz', h0, hl, hw⟩ := mem_brokenRecords.1 hw'
    obtain ⟨y, z, hyz, rfl, rfl⟩ := h.exists_isOrbitChain_comp_eq
      (by rintro rfl; exact hpq (h0.symm.trans hl)) hyz'
    obtain ⟨w, rfl, hzw⟩ := h.exists_mapRecord_eq rfl rfl hw
    exact ⟨w, mem_brokenRecords.2 ⟨ne_of_apply_ne a hpq, k, y, z, hyz, h.end_injective h0,
      h.end_injective hl, hzw⟩, rfl⟩

/-- **The records of single orbits of the target are the images of those of the source.** -/
theorem image_mapRecord_unbrokenRecords (hp : a p = p') (hq : a q = q') :
    h.mapRecord hp hq '' unbrokenRecords φ f A R c p q = unbrokenRecords φ' f' A' R' c p' q' := by
  subst hp hq
  refine Subset.antisymm ?_ fun w' hw' ↦ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hpq, x, hx, hw⟩ := mem_unbrokenRecords.1 hw
    refine mem_unbrokenRecords.2 ⟨h.end_injective.ne hpq, e x, h.rel hx, fun i ↦ ?_⟩
    obtain ⟨hf, t, ht⟩ := hw ⟨i, (h.preimage_Ioo_eq rfl rfl).subset i.property⟩
    exact ⟨(h.apply_eq _).trans hf, h.exists_flow_eq_iff.2 ⟨t, congrArg e ht⟩⟩
  · obtain ⟨hpq, x', hx', hw⟩ := mem_unbrokenRecords.1 hw'
    obtain ⟨y, z, x, hx, hy, hz, rfl⟩ := h.exists_of_rel hx'
    obtain rfl := h.end_injective hy
    obtain rfl := h.end_injective hz
    obtain ⟨w, rfl, hxw⟩ := h.exists_mapRecord_eq rfl rfl (z := fun _ : Unit ↦ x)
      fun i ↦ (hw i).imp_right fun ht ↦ ⟨(), ht⟩
    exact ⟨w, mem_unbrokenRecords.2 ⟨ne_of_apply_ne a hpq, x, hx,
      fun i ↦ (hxw i).imp_right (exists_const Unit).1⟩, rfl⟩

/-- The image of a family of points records a chain of orbits exactly when the family does. -/
@[simp]
theorem mapRecord_mem_brokenRecords_iff (hp : a p = p') (hq : a q = q')
    {w : c ⁻¹' Ioo (A q) (A p) → X} :
    h.mapRecord hp hq w ∈ brokenRecords φ' f' A' R' c p' q' ↔ w ∈ brokenRecords φ f A R c p q := by
  rw [← h.image_mapRecord_brokenRecords hp hq,
    (h.isEmbedding_mapRecord hp hq).injective.mem_set_image]

/-- The image of a family of points records a single orbit exactly when the family does. -/
@[simp]
theorem mapRecord_mem_unbrokenRecords_iff (hp : a p = p') (hq : a q = q')
    {w : c ⁻¹' Ioo (A q) (A p) → X} :
    h.mapRecord hp hq w ∈ unbrokenRecords φ' f' A' R' c p' q' ↔
      w ∈ unbrokenRecords φ f A R c p q := by
  rw [← h.image_mapRecord_unbrokenRecords hp hq,
    (h.isEmbedding_mapRecord hp hq).injective.mem_set_image]

/-! ### The homeomorphism of the spaces of records -/

variable (c) in
/-- **The homeomorphism of the spaces of records of chains of orbits**: taking images is a
homeomorphism from the space of records of chains of orbits from `p` to `q` onto the space of
records of chains of orbits from `a p` to `a q`. -/
noncomputable def brokenRecordsHomeomorph (hp : a p = p') (hq : a q = q') :
    brokenRecords φ f A R c p q ≃ₜ brokenRecords φ' f' A' R' c p' q' :=
  ((h.isEmbedding_mapRecord hp hq).homeomorphImage _).trans
    (.setCongr (h.image_mapRecord_brokenRecords hp hq))

/-- The homeomorphism of the spaces of records takes images of records. -/
@[simp]
theorem coe_brokenRecordsHomeomorph_apply (hp : a p = p') (hq : a q = q')
    (w : brokenRecords φ f A R c p q) :
    (h.brokenRecordsHomeomorph c hp hq w : c ⁻¹' Ioo (A' q') (A' p') → X') =
      h.mapRecord hp hq w := by
  rw [brokenRecordsHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.homeomorphImage_apply_coe]

/-- The image of the record given by the inverse homeomorphism is the original record. -/
@[simp]
theorem mapRecord_brokenRecordsHomeomorph_symm (hp : a p = p') (hq : a q = q')
    (w : brokenRecords φ' f' A' R' c p' q') :
    h.mapRecord hp hq ((h.brokenRecordsHomeomorph c hp hq).symm w).val = w.val := by
  rw [← coe_brokenRecordsHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- **The homeomorphisms of the spaces of records commute with the composition maps** at an end and
at its image. -/
theorem brokenRecordsHomeomorph_brokenRecordsComp (hp : a p = p') (hq : a q = q') (hr : a r = r')
    (hcr : ∀ i, c i ≠ A r) (hlt : A r ∈ Ioo (A q) (A p)) (u : brokenRecords φ f A R c p r)
    (v : brokenRecords φ f A R c r q) :
    h.brokenRecordsHomeomorph c hp hq (brokenRecordsComp φ f R hcr hlt (u, v)) =
      brokenRecordsComp φ' f' R' (fun i ↦ by rw [← hr, h.end_eq]; exact hcr i)
        (by rw [← hp, ← hq, ← hr, h.end_eq, h.end_eq, h.end_eq]; exact hlt)
        (h.brokenRecordsHomeomorph c hp hr u, h.brokenRecordsHomeomorph c hr hq v) :=
  Subtype.ext <| by
    rw [coe_brokenRecordsHomeomorph_apply, coe_brokenRecordsComp_apply,
      h.mapRecord_concatLevelRecords hp hq hr, coe_brokenRecordsComp_apply,
      coe_brokenRecordsHomeomorph_apply, coe_brokenRecordsHomeomorph_apply]

/-- **The homeomorphism of the spaces of records matches the boundaries.** -/
theorem brokenRecordsHomeomorph_mem_brokenRecordsBoundary_iff (hp : a p = p') (hq : a q = q')
    {w : brokenRecords φ f A R c p q} :
    h.brokenRecordsHomeomorph c hp hq w ∈ brokenRecordsBoundary φ' f' A' R' c p' q' ↔
      w ∈ brokenRecordsBoundary φ f A R c p q := by
  rw [mem_brokenRecordsBoundary, mem_brokenRecordsBoundary, coe_brokenRecordsHomeomorph_apply,
    mapRecord_mem_unbrokenRecords_iff]

end IsRecordEmbedding

end Flow
