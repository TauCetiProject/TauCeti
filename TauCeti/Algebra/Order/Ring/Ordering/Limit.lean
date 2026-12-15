/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Space
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Algebra.Order.Ring.Ordering.Basic

/-! # The space of orderings of a directed union of subfields

Let a field `F` be the directed union of subfields `S i`. An ordering of `F` restricts to an
ordering of every `S i`, and these restrictions are compatible: restricting the ordering of `S j`
to a smaller `S i` gives the ordering of `S i`. Conversely, a compatible family of orderings of the
`S i` glues to a unique ordering of `F`, whose positive cone is the union of the positive cones of
the family. So the restriction maps identify the space of orderings of `F` with the inverse limit
of the spaces of orderings of the `S i`, and since both sides are compact Hausdorff this is a
homeomorphism.

The inverse limit of nonempty closed subsets of the spaces of orderings of the `S i`, compatible
with restriction, is nonempty, by compactness of the product of the spaces of orderings. Through
the identification this produces an ordering of `F` whose restriction to each `S i` lies in the
prescribed closed subset. Read contrapositively: if no ordering of `F` restricts into every `Z i`,
then some `Z i` is empty. This is how a statement about the orderings of a field is reduced to
the same statement for its finitely generated subfields.

## Main definitions

* `TauCeti.OrderingSpace.inverseLimit S`: the compatible families of orderings of the subfields
  `S i`, the inverse limit of their spaces of orderings along restriction.
* `TauCeti.OrderingSpace.inverseLimitHomeomorph`: for a directed family of subfields covering
  `F`, the homeomorphism between the space of orderings of `F` and this inverse limit, given by
  restriction.

## Main results

* `TauCeti.OrderingSpace.eq_of_forall_comap_subtype_eq`: an ordering of `F` is determined by its
  restrictions to a family of subfields covering `F`.
* `TauCeti.OrderingSpace.exists_forall_comap_subtype_eq`: a compatible family of orderings of a
  directed family of subfields covering `F` is the family of restrictions of an ordering of `F`.
* `TauCeti.OrderingSpace.nonempty_inverseLimit_inter_pi`: the inverse limit of nonempty closed
  subsets, compatible with restriction, is nonempty.
* `TauCeti.OrderingSpace.exists_forall_comap_subtype_mem`: for such subsets, some ordering of `F`
  restricts into each of them.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), §7.1.
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §6.4.
-/

public section

open Set

namespace TauCeti.OrderingSpace

variable {F : Type*} [Field F] {ι : Type*} {S : ι → Subfield F}

/-! ### Restriction between subfields

`Subfield.inclusion` is the identity on underlying elements of `F`, so after unfolding membership
in a restricted cone with `TauCeti.OrderingSpace.mem_comap_cone`, both sides of each of these
equalities test membership of the same element. -/

section Inclusion

/-- Restriction to a subfield of a subfield is restriction along the composite inclusion. -/
private theorem comap_inclusion_comap_inclusion {K₁ K₂ K₃ : Subfield F} (h₁₂ : K₁ ≤ K₂)
    (h₂₃ : K₂ ≤ K₃) (P : OrderingSpace K₃) :
    comap (Subfield.inclusion h₁₂) (comap (Subfield.inclusion h₂₃) P) =
      comap (Subfield.inclusion (h₁₂.trans h₂₃)) P := by
  ext a
  simp only [mem_comap_cone]
  rfl

/-- Restriction along the identity inclusion of a subfield is the identity. -/
private theorem comap_inclusion_rfl {K : Subfield F} (P : OrderingSpace K) :
    comap (Subfield.inclusion le_rfl) P = P := by
  ext a
  simp only [mem_comap_cone]
  rfl

/-- Restricting an ordering of `F` to a subfield and then to a smaller one is restricting it to
the smaller one directly. -/
private theorem comap_inclusion_comap_subtype {K₁ K₂ : Subfield F} (h : K₁ ≤ K₂)
    (P : OrderingSpace F) :
    comap (Subfield.inclusion h) (comap K₂.subtype P) = comap K₁.subtype P := by
  ext a
  simp only [mem_comap_cone]
  rfl

end Inclusion

/-! ### The inverse limit of the spaces of orderings of the subfields -/

variable (S) in
/-- The **inverse limit** of the spaces of orderings of a family of subfields `S i` of `F`: the
families of orderings of the `S i` compatible with restriction, so that whenever `S i ≤ S j`, the
ordering of `S j` restricts to the ordering of `S i`. -/
def inverseLimit : Set (∀ i, OrderingSpace (S i)) :=
  {p | ∀ ⦃i j⦄ (h : S i ≤ S j), comap (Subfield.inclusion h) (p j) = p i}

/-- Unfolds `TauCeti.OrderingSpace.inverseLimit`. -/
@[simp]
theorem mem_inverseLimit {p : ∀ i, OrderingSpace (S i)} :
    p ∈ inverseLimit S ↔
      ∀ ⦃i j⦄ (h : S i ≤ S j), comap (Subfield.inclusion h) (p j) = p i :=
  Iff.rfl

variable (S) in
/-- The inverse limit of the spaces of orderings is closed in their product. -/
theorem isClosed_inverseLimit : IsClosed (inverseLimit S) := by
  simp only [inverseLimit, ofPred_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun h ↦ isClosed_eq
    ((comap (Subfield.inclusion h)).continuous.comp (continuous_apply j)) (continuous_apply i)

/-- The restrictions of an ordering of `F` to the subfields `S i` form a compatible family. -/
theorem comap_subtype_mem_inverseLimit (P : OrderingSpace F) :
    (fun i ↦ comap (S i).subtype P) ∈ inverseLimit S :=
  fun _ _ h ↦ comap_inclusion_comap_subtype h P

/-- An ordering of `F` is determined by its restrictions to a family of subfields covering `F`. -/
theorem eq_of_forall_comap_subtype_eq (hS : ∀ x, ∃ i, x ∈ S i) {P P' : OrderingSpace F}
    (h : ∀ i, comap (S i).subtype P = comap (S i).subtype P') : P = P' := by
  ext x
  obtain ⟨i, hx⟩ := hS x
  have h' := congrArg (fun Q ↦ (⟨x, hx⟩ : S i) ∈ Q.cone) (h i)
  simp only [mem_comap_cone, eq_iff_iff] at h'
  exact h'

/-! ### Gluing a compatible family of orderings -/

section Glue

variable {p : ∀ i, OrderingSpace (S i)}

/-- Along `S i ≤ S j`, the image in `F` of the cone of a compatible family at `i` lies in its
image at `j`. -/
private theorem map_cone_le_map_cone (hp : p ∈ inverseLimit S) {i j : ι} (h : S i ≤ S j) :
    (p i).cone.map (S i).subtype ≤ (p j).cone.map (S j).subtype := by
  rintro _ ⟨a, ha, rfl⟩
  rw [← hp h, SetLike.mem_coe, mem_comap_cone] at ha
  exact ⟨_, ha, rfl⟩

private theorem directed_map_cone (hd : Directed (· ≤ ·) S) (hp : p ∈ inverseLimit S) :
    Directed (· ≤ ·) fun i ↦ (p i).cone.map (S i).subtype := fun i j ↦
  let ⟨k, hik, hjk⟩ := hd i j
  ⟨k, map_cone_le_map_cone hp hik, map_cone_le_map_cone hp hjk⟩

/-- An element of `S i` lies in the union of the cones of a compatible family over a directed
family of subfields exactly when it lies in the cone at `i`. -/
private theorem mem_iSup_map_cone_iff (hd : Directed (· ≤ ·) S) (hp : p ∈ inverseLimit S)
    {i : ι} (a : S i) :
    (a : F) ∈ ⨆ j, (p j).cone.map (S j).subtype ↔ a ∈ (p i).cone := by
  have : Nonempty ι := ⟨i⟩
  rw [Subsemiring.mem_iSup_of_directed (directed_map_cone hd hp)]
  refine ⟨fun ⟨j, b, hb, hba⟩ ↦ ?_, fun ha ↦ ⟨i, a, ha, rfl⟩⟩
  -- Compare `a` and `b` inside a subfield `S k` containing both `S i` and `S j`.
  obtain ⟨k, hik, hjk⟩ := hd i j
  rw [← hp hik, mem_comap_cone]
  rw [← hp hjk, SetLike.mem_coe, mem_comap_cone] at hb
  convert hb using 1
  exact Subtype.ext hba.symm

/-- The union of the cones of a compatible family of orderings of a directed family of subfields
covering `F` is an ordering of `F`. -/
private theorem isOrdering_iSup_map_cone (hd : Directed (· ≤ ·) S) (hS : ∀ x, ∃ i, x ∈ S i)
    (hp : p ∈ inverseLimit S) :
    (⨆ j, (p j).cone.map (S j).subtype).IsOrdering := by
  have hs : (⨆ j, (p j).cone.map (S j).subtype).IsSpanning :=
    Subsemiring.isSpanning_def.mpr fun x ↦ by
      obtain ⟨i, hx⟩ := hS x
      exact ((p i).mem_or_neg_mem ⟨x, hx⟩).imp (mem_iSup_map_cone_iff hd hp _).mpr
        (mem_iSup_map_cone_iff hd hp (-⟨x, hx⟩)).mpr
  have hne : ⨆ j, (p j).cone.map (S j).subtype ≠ ⊤ := fun h ↦ by
    obtain ⟨i, -⟩ := hS 0
    exact (p i).isPreordering.neg_one_notMem <| (mem_iSup_map_cone_iff hd hp (-1)).mp <|
      h ▸ Subsemiring.mem_top _
  exact (Subsemiring.IsPreordering.of_isSpanning hs hne).isOrdering_of_isSpanning hs

/-- **Gluing orderings.** A compatible family of orderings of a directed family of subfields
covering `F` is the family of restrictions of an ordering of `F`. The ordering is unique by
`TauCeti.OrderingSpace.eq_of_forall_comap_subtype_eq`. -/
theorem exists_forall_comap_subtype_eq (hd : Directed (· ≤ ·) S) (hS : ∀ x, ∃ i, x ∈ S i)
    (hp : p ∈ inverseLimit S) : ∃ P : OrderingSpace F, ∀ i, comap (S i).subtype P = p i :=
  ⟨⟨_, isOrdering_iSup_map_cone hd hS hp⟩, fun i ↦ by
    ext a
    rw [mem_comap_cone]
    exact mem_iSup_map_cone_iff hd hp a⟩

end Glue

/-! ### The homeomorphism with the inverse limit -/

/-- **The space of orderings of a directed union is the inverse limit.** For a directed family of
subfields `S i` covering `F`, restriction is a homeomorphism from the space of orderings of `F`
onto the inverse limit of the spaces of orderings of the `S i`. -/
noncomputable def inverseLimitHomeomorph (hd : Directed (· ≤ ·) S) (hS : ∀ x, ∃ i, x ∈ S i) :
    OrderingSpace F ≃ₜ inverseLimit S :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun P ↦ (⟨fun i ↦ comap (S i).subtype P,
        comap_subtype_mem_inverseLimit P⟩ : inverseLimit S))
      ⟨fun _ _ h ↦ eq_of_forall_comap_subtype_eq hS fun i ↦ congrFun (congrArg Subtype.val h) i,
        fun p ↦ (exists_forall_comap_subtype_eq hd hS p.property).imp fun _ hP ↦
          Subtype.ext (funext hP)⟩) <|
    (continuous_pi fun i ↦ (comap (S i).subtype).continuous).subtype_mk _

@[simp]
theorem inverseLimitHomeomorph_apply (hd : Directed (· ≤ ·) S) (hS : ∀ x, ∃ i, x ∈ S i)
    (P : OrderingSpace F) (i : ι) :
    (inverseLimitHomeomorph hd hS P : ∀ i, OrderingSpace (S i)) i = comap (S i).subtype P :=
  (rfl)

/-- The ordering of `F` glued from a compatible family restricts to each member of the family. -/
@[simp]
theorem comap_subtype_inverseLimitHomeomorph_symm (hd : Directed (· ≤ ·) S)
    (hS : ∀ x, ∃ i, x ∈ S i) (p : inverseLimit S) (i : ι) :
    comap (S i).subtype ((inverseLimitHomeomorph hd hS).symm p) =
      (p : ∀ i, OrderingSpace (S i)) i := by
  rw [← inverseLimitHomeomorph_apply hd hS, Homeomorph.apply_symm_apply]

/-! ### Inverse limits of closed subsets -/

/-- **Inverse limits of closed subsets are nonempty.** Let `Z i` be nonempty closed subsets of the
spaces of orderings of a directed family of subfields `S i`, such that restriction from `S j` to
a smaller `S i` maps `Z j` into `Z i`. Then some compatible family of orderings has its member at
each `i` in `Z i`. Equivalently, if the inverse limit of the `Z i` is empty, then some `Z i` is
empty. -/
theorem nonempty_inverseLimit_inter_pi (hd : Directed (· ≤ ·) S)
    (Z : ∀ i, Set (OrderingSpace (S i))) (hZc : ∀ i, IsClosed (Z i)) (hZn : ∀ i, (Z i).Nonempty)
    (hZ : ∀ ⦃i j⦄ (h : S i ≤ S j), MapsTo (comap (Subfield.inclusion h)) (Z j) (Z i)) :
    (inverseLimit S ∩ univ.pi Z).Nonempty := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isEmptyElim, fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩
  -- `T j` consists of the families whose member at `j` lies in `Z j` and whose members below `j`
  -- are the restrictions of that member. These closed sets decrease along the directed family, so
  -- by compactness of the product they have a common point, which lies in the inverse limit.
  let T (j : ι) : Set (∀ i, OrderingSpace (S i)) := (fun p ↦ p j) ⁻¹' Z j ∩
    ⋂ (i) (h : S i ≤ S j), {p | comap (Subfield.inclusion h) (p j) = p i}
  have hmem {j : ι} {p : ∀ i, OrderingSpace (S i)} :
      p ∈ T j ↔ p j ∈ Z j ∧ ∀ i (h : S i ≤ S j), comap (Subfield.inclusion h) (p j) = p i := by
    simp [T]
  have hanti {j k : ι} (hjk : S j ≤ S k) : T k ⊆ T j := fun p hp ↦ by
    obtain ⟨hpk, hp⟩ := hmem.mp hp
    refine hmem.mpr ⟨hp j hjk ▸ hZ hjk hpk, fun i hij ↦ ?_⟩
    rw [← hp j hjk, ← hp i (hij.trans hjk), comap_inclusion_comap_inclusion]
  have hclosed (j : ι) : IsClosed (T j) :=
    ((hZc j).preimage (continuous_apply j)).inter <| isClosed_iInter fun i ↦
      isClosed_iInter fun h ↦ isClosed_eq
        ((comap (Subfield.inclusion h)).continuous.comp (continuous_apply j)) (continuous_apply i)
  have hne (j : ι) : (T j).Nonempty := by
    obtain ⟨z, hz⟩ := hZn j
    refine ⟨fun i ↦ if h : S i ≤ S j then comap (Subfield.inclusion h) z else (hZn i).some,
      hmem.mpr ⟨?_, fun i h ↦ ?_⟩⟩
    · simpa [comap_inclusion_rfl] using hz
    · simp [h, comap_inclusion_rfl]
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun j k ↦ (hd j k).imp fun _ h ↦ ⟨hanti h.1, hanti h.2⟩) hne
    (fun j ↦ (hclosed j).isCompact) hclosed
  have hp' (j : ι) := hmem.mp (mem_iInter.mp hp j)
  exact ⟨p, fun i j h ↦ (hp' j).2 i h, fun i _ ↦ (hp' i).1⟩

/-- **Orderings with prescribed restrictions.** Let `F` be the directed union of subfields `S i`,
and let `Z i` be nonempty closed subsets of the spaces of orderings of the `S i` such that
restriction from `S j` to a smaller `S i` maps `Z j` into `Z i`. Then some ordering of `F`
restricts into `Z i` for every `i`. Contrapositively, if no ordering of `F` does, then some `Z i`
is empty. -/
theorem exists_forall_comap_subtype_mem (hd : Directed (· ≤ ·) S) (hS : ∀ x, ∃ i, x ∈ S i)
    (Z : ∀ i, Set (OrderingSpace (S i))) (hZc : ∀ i, IsClosed (Z i)) (hZn : ∀ i, (Z i).Nonempty)
    (hZ : ∀ ⦃i j⦄ (h : S i ≤ S j), MapsTo (comap (Subfield.inclusion h)) (Z j) (Z i)) :
    ∃ P : OrderingSpace F, ∀ i, comap (S i).subtype P ∈ Z i := by
  obtain ⟨p, hp, hpZ⟩ := nonempty_inverseLimit_inter_pi hd Z hZc hZn hZ
  obtain ⟨P, hP⟩ := exists_forall_comap_subtype_eq hd hS hp
  exact ⟨P, fun i ↦ hP i ▸ hpZ i (mem_univ i)⟩

end TauCeti.OrderingSpace
