/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Sets
public import TauCeti.LinearAlgebra.Basis.NonnegRepr.Facet
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Incidence of dual faces with chambers

A closed dual face determines its normal space and, within each incident chamber,
its set of vanishing coordinates. A facet crossing carries all the faces contained
in that facet to the same geometric faces on the other side. Consequently it permutes
the flags over a fixed face, even when the basis index types vary with the chamber.
-/

public section

namespace Module.Basis

open Submodule

variable {ι κ R M : Type*} [AddCommMonoid M]

/-- The normal space of a dual face is the span of its defining vectors. -/
@[simp] theorem dualCoannihilator_span_dualFace [CommSemiring R] [Preorder R]
    [ZeroLEOneClass R] [Module R M] (b : Basis ι R M) (s : Set ι) :
    (span R (b.dualFace s)).dualCoannihilator = span R (b '' s) := by
  apply le_antisymm
  · intro x hx
    rw [← SetLike.mem_coe, coe_dualCoannihilator_span] at hx
    exact b.mem_span_image_iff_repr_eq_zero.mpr fun i hi ↦ hx _ (b.coord_mem_dualFace hi)
  · refine span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [coe_dualCoannihilator_span]
    exact fun _ hφ ↦ (b.mem_dualFace_iff.mp hφ).1 i hi

section NormalBasis

variable [CommSemiring R] [Preorder R] [ZeroLEOneClass R] [Module R M]
  {V : Submodule R M} (b : Basis ι R V) {s : Set ι} {D : Set (V →ₗ[R] R)}

/-- In the ambient module the selected basis vectors span the image of the normal
space of the face, independently of its presentation. -/
theorem span_range_eq_map_dualCoannihilator_of_dualFace_eq (h : b.dualFace s = D) :
    span R (Set.range ((fun i ↦ (b i : M)) ∘ (Subtype.val : s → ι))) =
      (span R D).dualCoannihilator.map V.subtype := by
  simp [← h, map_span, Set.image_image, Set.range_comp]

/-- The basis of the normal space supplied by a chamber containing the face `D`.
Taking the normal space in `V` first keeps it independent of the chamber. -/
noncomputable def dualFaceNormalBasis (h : b.dualFace s = D) :
    Basis s R ((span R D).dualCoannihilator.map V.subtype) :=
  ofSpanEq (b.linearIndependent_coe_basis.comp _ Subtype.val_injective)
    (b.span_range_eq_map_dualCoannihilator_of_dualFace_eq h)

/-- The normal basis consists of the original vectors at the vanishing indices. -/
@[simp] theorem coe_dualFaceNormalBasis (h : b.dualFace s = D) (i : s) :
    (b.dualFaceNormalBasis h i : M) = b i :=
  coe_ofSpanEq _ _ i

end NormalBasis

variable [Semiring R] [Module R M]

section Matching

variable [PartialOrder R] [IsOrderedRing R] [PosMulStrictMono R] [Nontrivial R]

/-- The matching of indices across a facet identifies all its subfaces simultaneously. -/
theorem exists_equiv_dualFace_eq_of_dualFacet_eq (b : Basis ι R M) (c : Basis κ R M)
    {i : ι} {j : κ} (h : b.dualFacet i = c.dualFacet j) :
    ∃ e : ι ≃ κ, e i = j ∧ ∀ s : Set ι, i ∈ s → b.dualFace s = c.dualFace (e '' s) := by
  obtain ⟨e, he, hm⟩ := b.exists_equiv_of_dualFacet_eq c h
  refine ⟨e, he, fun s hi ↦ ?_⟩
  ext φ
  have hz (hf : φ ∈ b.dualFacet i) (k : ι) : φ (c (e k)) = 0 ↔ φ (b k) = 0 := by
    have hb := b.mem_dualFacet_iff.mp hf
    by_cases hk : k = i
    · rw [hk, he, hb.1, (c.mem_dualFacet_iff.mp (h ▸ hf)).1]
    obtain ⟨hp, hk'⟩ := hm k hk
    rw [hk']
    simp only [map_add, map_smul, hb.1, smul_eq_mul, mul_zero, add_zero]
    refine ⟨fun h₀ ↦ ?_, fun h₀ ↦ by rw [h₀, mul_zero]⟩
    by_contra hn
    exact (mul_pos hp ((hb.2 k).lt_of_ne (Ne.symm hn))).ne' h₀
  rw [mem_dualFace_iff, mem_dualFace_iff, Set.forall_mem_image]
  constructor
  · rintro ⟨hs, hp⟩
    have hf := b.mem_dualFacet_iff.mpr ⟨hs i hi, hp⟩
    exact ⟨fun k hk ↦ (hz hf k).mpr (hs k hk), (c.mem_dualFacet_iff.mp (h ▸ hf)).2⟩
  · rintro ⟨hs, hp⟩
    have hf : φ ∈ b.dualFacet i := by
      rw [h, ← he]
      exact c.mem_dualFacet_iff.mpr ⟨hs hi, hp⟩
    exact ⟨fun k hk ↦ (hz hf k).mp (hs hk), (b.mem_dualFacet_iff.mp hf).2⟩

end Matching

section Flags

variable {P : Type*} {J : P → Type*} [∀ p, Fintype (J p)] [∀ p, DecidableEq (J p)]
  (b : ∀ p, Basis (J p) R M) (D : Set (M →ₗ[R] R))

/-- The chambers presenting the face `D`, each tagged with its free indices. -/
abbrev DualFaceFiber [LE R] :=
  {u : Σ p, Finset (J p) // (b u.1).dualFace ↑(u.2ᶜ) = D}

/-- A given chamber occurs at most once among the presentations of a face. -/
theorem dualFaceFiber_fst_injective [Nontrivial R] [Preorder R] [ZeroLEOneClass R] :
    Function.Injective (fun u : DualFaceFiber b D ↦ u.val.1) := by
  rintro ⟨⟨p, s⟩, hs⟩ ⟨⟨q, t⟩, ht⟩ h
  dsimp only at h
  subst q
  have he : s = t := compl_injective (Finset.coe_injective
    ((b p).dualFace_inj.mp (hs.trans ht.symm)))
  subst t
  rfl

private abbrev FaceFlag [LE R] := Σ u : DualFaceFiber b D, ↥(u.val.2ᶜ)

private def toFlag [LE R] : FaceFlag b D → Σ p, J p :=
  Sigma.map (fun u ↦ u.val.1) (fun _ ↦ Subtype.val)

private theorem toFlag_injective [Nontrivial R] [Preorder R] [ZeroLEOneClass R] :
    Function.Injective (toFlag b D) :=
  (dualFaceFiber_fst_injective b D).sigma_map (fun _ ↦ Subtype.val_injective)

variable [PartialOrder R] [IsOrderedRing R] [PosMulStrictMono R]

-- Every other presentation of the crossed facet also presents the face.
private theorem mem_range_toFlag_of_dualFacet_eq {v w : Σ p, J p}
    (h : (b v.1).dualFacet v.2 = (b w.1).dualFacet w.2) (hv : v ∈ Set.range (toFlag b D)) :
    w ∈ Set.range (toFlag b D) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := hv
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hd : (b w.1).dualFace ↑((∅ : Finset (J w.1))ᶜ) = D := by
      rw [← u.property]
      ext φ
      simp [Subsingleton.elim φ 0]
    exact ⟨⟨⟨⟨w.1, ∅⟩, hd⟩, ⟨w.2, by simp⟩⟩, rfl⟩
  obtain ⟨e, he, hs⟩ := (b u.val.1).exists_equiv_dualFace_eq_of_dualFacet_eq (b w.1) h
  let t := ((u.val.2ᶜ).map e.toEmbedding)ᶜ
  have ht : tᶜ = (u.val.2ᶜ).map e.toEmbedding := compl_compl _
  have hd : (b w.1).dualFace ↑(tᶜ) = D := by
    rw [ht, Finset.coe_map, Equiv.coe_toEmbedding, ← hs _ i.property, u.property]
  have hi : w.2 ∈ tᶜ := by
    rw [ht, ← he]
    exact Finset.mem_map_of_mem _ i.property
  exact ⟨⟨⟨⟨w.1, t⟩, hd⟩, ⟨w.2, hi⟩⟩, rfl⟩

variable [Nontrivial R] (τ : Equiv.Perm (Σ p, J p))

/-- A permutation of flags preserving the crossed facets induces a permutation of the
flags over `D`. These are precisely the flags at incident chambers whose distinguished
vector vanishes under every functional in `D`. -/
noncomputable def dualFacePerm (hf : ∀ u, (b u.1).dualFacet u.2 = (b (τ u).1).dualFacet (τ u).2) :
    Equiv.Perm (Σ u : DualFaceFiber b D, ↥(u.val.2ᶜ)) :=
  (Equiv.ofInjective _ (toFlag_injective b D)).symm.permCongr (τ.subtypeEquiv fun v ↦
    ⟨mem_range_toFlag_of_dualFacet_eq b D (hf v),
      mem_range_toFlag_of_dualFacet_eq b D (hf v).symm⟩)

/-- Forgetting the face recovers the original flag crossing. -/
@[simp] theorem dualFacePerm_apply
    (hf : ∀ u, (b u.1).dualFacet u.2 = (b (τ u).1).dualFacet (τ u).2)
    (w : Σ u : DualFaceFiber b D, ↥(u.val.2ᶜ)) :
    (⟨(dualFacePerm b D τ hf w).1.val.1, (dualFacePerm b D τ hf w).2.val⟩ : Σ p, J p) =
      τ ⟨w.1.val.1, w.2.val⟩ := by
  -- Write the two pairs of projections as the flag map to cancel its inverse on the range.
  change toFlag b D (dualFacePerm b D τ hf w) = τ (toFlag b D w)
  simp [dualFacePerm, Equiv.apply_ofInjective_symm]

end Flags

end Module.Basis
