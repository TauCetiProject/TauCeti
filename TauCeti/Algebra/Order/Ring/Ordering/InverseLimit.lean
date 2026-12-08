/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Topology.Homeomorph.Defs
import TauCeti.Topology.Compactness.InverseSystem
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Orderings of a directed union of subfields

Restriction identifies the Harrison space of a field with the inverse limit of the Harrison
spaces of any directed family of subfields covering it. In particular, a family of closed loci
preserved by restriction has an empty limit exactly when one of its stages is empty. This
allows vanishing conditions on orderings to descend to a stage of a directed union.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998),
  Proposition 7.1.7.
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §6.4.
-/

public section

open Set

namespace TauCeti.OrderingSpace

variable {F ι : Type*} [Field F] {S : ι → Subfield F}

/-- The inverse limit of the spaces of orderings of `S i`, with transition maps given by
restriction along inclusions. Its topology is inherited from the product. -/
abbrev CompatibleFamily (S : ι → Subfield F) :=
  {Q : ∀ i, OrderingSpace (S i) //
    ∀ ⦃i j⦄ (h : S i ≤ S j), comap (Subfield.inclusion h) (Q j) = Q i}

private theorem compatible_mem_cone_iff (Q : CompatibleFamily S) {i j : ι}
    (h : S i ≤ S j) (a : S i) :
    Subfield.inclusion h a ∈ (Q.val j).cone ↔ a ∈ (Q.val i).cone :=
  mem_comap_cone.symm.trans (congrArg (fun P : OrderingSpace (S i) ↦ a ∈ P.cone)
    (Q.property h)).to_iff

private noncomputable def gluedCone (Q : CompatibleFamily S) : Subsemiring F :=
  ⨆ i, (Q.val i).cone.map (S i).subtype

private theorem mem_gluedCone_iff [Nonempty ι] (hS : Directed (· ≤ ·) S)
    (Q : CompatibleFamily S) {a : F} :
    a ∈ gluedCone Q ↔ ∃ i, ∃ x ∈ (Q.val i).cone, (x : F) = a := by
  have hd : Directed (· ≤ ·) (fun i ↦ (Q.val i).cone.map (S i).subtype) := by
    have hl {i j} (h : S i ≤ S j) : (Q.val i).cone.map (S i).subtype ≤
        (Q.val j).cone.map (S j).subtype := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Subfield.inclusion h x, (compatible_mem_cone_iff Q h x).mpr hx, rfl⟩
    intro i j
    obtain ⟨k, hik, hjk⟩ := hS i j
    exact ⟨k, hl hik, hl hjk⟩
  simpa only [gluedCone, Subsemiring.mem_map, Subfield.subtype_apply] using
    Subsemiring.mem_iSup_of_directed hd (x := a)

private theorem coe_mem_gluedCone_iff (hS : Directed (· ≤ ·) S)
    (Q : CompatibleFamily S) {i : ι} (a : S i) :
    (a : F) ∈ gluedCone Q ↔ a ∈ (Q.val i).cone := by
  have : Nonempty ι := ⟨i⟩
  rw [mem_gluedCone_iff hS Q]
  refine ⟨?_, fun ha ↦ ⟨i, a, ha, rfl⟩⟩
  rintro ⟨j, b, hb, hab⟩
  obtain ⟨k, hik, hjk⟩ := hS i j
  have heq : Subfield.inclusion hjk b = Subfield.inclusion hik a := Subtype.ext hab
  exact (compatible_mem_cone_iff Q hik a).mp
    (heq ▸ (compatible_mem_cone_iff Q hjk b).mpr hb)

private theorem isOrdering_gluedCone (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) (Q : CompatibleFamily S) :
    (gluedCone Q).IsOrdering := by
  have hs : (gluedCone Q).IsSpanning := Subsemiring.isSpanning_def.mpr fun a ↦ by
    obtain ⟨i, ha⟩ := hcover a
    let b : S i := ⟨a, ha⟩
    exact (Q.val i).mem_or_neg_mem b |>.imp ((coe_mem_gluedCone_iff hS Q b).mpr)
      ((coe_mem_gluedCone_iff hS Q (-b)).mpr)
  have hne : gluedCone Q ≠ ⊤ := by
    obtain ⟨i, -⟩ := hcover 0
    intro heq
    have hneg : (-1 : F) ∈ gluedCone Q := heq ▸ Subsemiring.mem_top _
    exact (Q.val i).isPreordering.neg_one_notMem
      ((coe_mem_gluedCone_iff hS Q (-1 : S i)).mp hneg)
  exact (Subsemiring.IsPreordering.of_isSpanning hs hne).isOrdering_of_isSpanning hs

private def restrictFamily (S : ι → Subfield F) (P : OrderingSpace F) : CompatibleFamily S :=
  ⟨fun i ↦ comap (S i).subtype P, fun _ j h ↦
    (comap_comp_apply (Subfield.inclusion h) (S j).subtype P).symm⟩

private theorem restrictFamily_bijective (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) : Function.Bijective (restrictFamily S) := by
  refine ⟨?_, ?_⟩
  · intro P Q heq
    apply eq_of_cone_le
    intro a ha
    obtain ⟨i, hi⟩ := hcover a
    have h : comap (S i).subtype P = comap (S i).subtype Q :=
      congrArg (fun R : CompatibleFamily S ↦ R.val i) heq
    have hmem : (⟨a, hi⟩ : S i) ∈ (comap (S i).subtype P).cone := mem_comap_cone.mpr ha
    exact mem_comap_cone.mp (h ▸ hmem)
  · intro Q
    refine ⟨⟨gluedCone Q, isOrdering_gluedCone hS hcover Q⟩, Subtype.ext (funext fun i ↦ ?_)⟩
    apply OrderingSpace.ext
    exact SetLike.ext fun a ↦ mem_comap_cone.trans (coe_mem_gluedCone_iff hS Q a)

/-- Restriction to a directed family of subfields covering `F` is a homeomorphism from the
Harrison space of `F` to the space of compatible families. -/
noncomputable def inverseLimitHomeomorph (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) : OrderingSpace F ≃ₜ CompatibleFamily S :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (restrictFamily S) (restrictFamily_bijective hS hcover))
    ((continuous_pi fun i ↦ (comap (S i).subtype).continuous).subtype_mk _)

@[simp] theorem inverseLimitHomeomorph_apply (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) (P : OrderingSpace F) (i : ι) :
    (inverseLimitHomeomorph hS hcover P).val i = comap (S i).subtype P := (rfl)

@[simp] theorem comap_inverseLimitHomeomorph_symm_apply (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) (Q : CompatibleFamily S) (i : ι) :
    comap (S i).subtype ((inverseLimitHomeomorph hS hcover).symm Q) = Q.val i := by
  rw [← inverseLimitHomeomorph_apply hS hcover, Homeomorph.apply_symm_apply]

/-- For a directed union of subfields and closed subsets of their Harrison spaces preserved by
restriction, there is an ordering meeting all the conditions exactly when each closed subset
is nonempty. -/
theorem nonempty_iInter_preimage_comap_iff (hS : Directed (· ≤ ·) S)
    (hcover : ∀ a : F, ∃ i, a ∈ S i) {Z : ∀ i, Set (OrderingSpace (S i))}
    (hZ : ∀ i, IsClosed (Z i))
    (hmap : ∀ ⦃i j⦄ (h : S i ≤ S j), Set.MapsTo (comap (Subfield.inclusion h)) (Z j) (Z i)) :
    (⋂ i, comap (S i).subtype ⁻¹' Z i).Nonempty ↔ ∀ i, (Z i).Nonempty := by
  refine ⟨fun ⟨P, hP⟩ i ↦ ⟨_, mem_iInter.mp hP i⟩, fun hne ↦ ?_⟩
  let : Preorder ι := Preorder.lift S
  have : IsDirectedOrder ι := ⟨hS⟩
  have : ∀ i, Nonempty (Z i) := fun i ↦ (hne i).to_subtype
  have : ∀ i, CompactSpace (Z i) := fun i ↦ isCompact_iff_compactSpace.mp (hZ i).isCompact
  let f : ∀ ⦃i j : ι⦄, i ≤ j → Z j → Z i :=
    fun _ _ h Q ↦ ⟨comap (Subfield.inclusion h) Q.val, hmap h Q.property⟩
  have : InverseSystem f :=
    { map_self := fun i Q ↦ Subtype.ext (DFunLike.congr_fun (comap_id (F := S i)) Q.val)
      map_map := fun _ _ _ h h' Q ↦ Subtype.ext
        (comap_comp_apply (Subfield.inclusion h) (Subfield.inclusion h') Q.val).symm }
  obtain ⟨Q, hQ⟩ := exists_forall_map_eq_of_compact_t2 f fun _ _ h ↦
    ((comap (Subfield.inclusion h)).continuous.comp continuous_subtypeVal).subtype_mk _
  let R : CompatibleFamily S := ⟨fun i ↦ (Q i).val, fun _ _ h ↦ congrArg Subtype.val (hQ h)⟩
  refine ⟨(inverseLimitHomeomorph hS hcover).symm R, mem_iInter.mpr fun i ↦ ?_⟩
  exact mem_preimage.mpr <| (comap_inverseLimitHomeomorph_symm_apply hS hcover R i).symm ▸
    (Q i).property

end TauCeti.OrderingSpace
