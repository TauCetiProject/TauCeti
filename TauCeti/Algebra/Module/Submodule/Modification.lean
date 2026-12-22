/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Elementary modifications of a submodule

For a lattice `L` in an ambient module and a submodule `D` of the fibre `L / tL`,
the lower modification is the preimage of `D` in `L`. The upper modification consists
of vectors whose multiples by `t` belong to this preimage. This formulation also works
when multiplication by `t` on the ambient module is only injective or only surjective.

For a simple zero, take `D` to be the kernel of the reduction of the map. For a simple
pole, first multiply the map by `t` and take the kernel of the resulting principal part.
The quotient identifications give the local contributions to the change in degree.

## References

* A. Knizel, *Moduli spaces of q-connections and gap probabilities*, IMRN **2016** (2016).
-/

public section

open scoped Pointwise
open Function

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  (L : Submodule R M) (t : R)

variable (D : Submodule R (QuotSMulTop t L))

/-- The inverse image of the chosen residue submodule under reduction on `L`. -/
def lowerModification : Submodule R M :=
  (D.comap (t • (⊤ : Submodule R L)).mkQ).map L.subtype

/-- The vectors whose multiples by `t` lie in the lower modification. -/
def upperModification : Submodule R M :=
  (L.lowerModification t D).comap (LinearMap.lsmul R M t)

/-- Membership in the lower modification tests the residue of the vector. -/
theorem mem_lowerModification_iff {x : M} :
    x ∈ L.lowerModification t D ↔ ∃ hx : x ∈ L, Quotient.mk (⟨x, hx⟩ : L) ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Membership in the upper modification tests the residue after multiplication by `t`. -/
theorem mem_upperModification_iff {x : M} :
    x ∈ L.upperModification t D ↔ ∃ hx : t • x ∈ L, Quotient.mk (⟨t • x, hx⟩ : L) ∈ D :=
  L.mem_lowerModification_iff t D

/-- The lower modification is contained in the original lattice. -/
theorem lowerModification_le : L.lowerModification t D ≤ L := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

/-- The upper modification contains the original lattice. -/
theorem le_upperModification : L ≤ L.upperModification t D := by
  intro x hx
  refine (L.mem_upperModification_iff t D).mpr ⟨L.smul_mem t hx, ?_⟩
  change (Quotient.mk (t • (⟨x, hx⟩ : L)) : QuotSMulTop t L) ∈ D
  rw [(Quotient.mk_eq_zero _).mpr (smul_mem_pointwise_smul (⟨x, hx⟩ : L) t ⊤ trivial)]
  exact D.zero_mem

/-- For a cyclic residue submodule one may adjoin any divided lift of a generator. -/
theorem upperModification_span_singleton (ht : Injective (t • · : M → M))
    (x : M) (hx : t • x ∈ L) :
    L.upperModification t (R ∙ (Quotient.mk (⟨t • x, hx⟩ : L) : QuotSMulTop t L)) =
      L ⊔ R ∙ x := by
  apply le_antisymm
  · intro y hy
    obtain ⟨hy', hy''⟩ := (L.mem_upperModification_iff t _).mp hy
    obtain ⟨r, hr⟩ := mem_span_singleton.mp hy''
    rw [← Quotient.mk_smul] at hr
    obtain ⟨w, _, hw⟩ := (mem_smul_pointwise_iff_exists _ t _).mp ((Quotient.eq _).mp hr.symm)
    refine mem_sup.mpr ⟨w, w.property, r • x, mem_span_singleton.mpr ⟨r, rfl⟩, ht ?_⟩
    dsimp only
    rw [smul_add, smul_comm t r]
    symm
    exact sub_eq_iff_eq_add.mp (congrArg Subtype.val hw.symm)
  · refine sup_le (L.le_upperModification t _) (span_le.mpr <| Set.singleton_subset_iff.mpr ?_)
    exact (L.mem_upperModification_iff t _).mpr ⟨hx, mem_span_singleton_self _⟩

/-- The residue of `t • x` in the specified submodule of the fibre. -/
def upperModificationResidue : L.upperModification t D →ₗ[R] D :=
  let f := (LinearMap.lsmul R M t).restrict
    (p := L.upperModification t D) (q := L) fun _ hx ↦
      ((L.mem_upperModification_iff t D).mp hx).choose
  (((t • (⊤ : Submodule R L)).mkQ).comp f).codRestrict D fun x ↦
    ((L.mem_upperModification_iff t D).mp x.property).choose_spec

/-- Divisibility of the ambient module by `t` gives all prescribed residues. -/
theorem upperModificationResidue_surjective (ht : Surjective (t • · : M → M)) :
    Surjective (L.upperModificationResidue t D) := by
  rintro ⟨y, hy⟩
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ y
  obtain ⟨x, hx⟩ := ht z
  have hx' : t • x ∈ L := by simpa only [show t • x = (z : M) from hx] using z.property
  have he : (⟨t • x, hx'⟩ : L) = z := Subtype.ext hx
  refine ⟨⟨x, (L.mem_upperModification_iff t D).mpr ⟨hx', by rwa [he]⟩⟩, ?_⟩
  exact Subtype.ext (congrArg Quotient.mk he)

/-- When multiplication by `t` is injective, vanishing residue characterizes the old lattice. -/
theorem ker_upperModificationResidue (ht : Injective (t • · : M → M)) :
    (L.upperModificationResidue t D).ker = L.submoduleOf (L.upperModification t D) := by
  ext x
  let y : L := ⟨t • (x : M), ((L.mem_upperModification_iff t D).mp x.property).choose⟩
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change (Quotient.mk y : QuotSMulTop t L) = 0 ↔ (x : M) ∈ L
  rw [Quotient.mk_eq_zero, mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨z, _, hz⟩
    exact (ht (congrArg Subtype.val hz) : (z : M) = x) ▸ z.property
  · exact fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩

/-- The quotient added by an upper modification is the chosen part of the fibre. -/
noncomputable def upperModificationQuotientEquiv (ht : Bijective (t • · : M → M)) :
    (L.upperModification t D ⧸ L.submoduleOf (L.upperModification t D)) ≃ₗ[R] D :=
  (quotEquivOfEq _ _ (L.ker_upperModificationResidue t D ht.1).symm).trans
    ((L.upperModificationResidue t D).quotKerEquivOfSurjective
      (L.upperModificationResidue_surjective t D ht.2))

/-- The quotient removed by a lower modification is the complementary quotient of the fibre. -/
noncomputable def lowerModificationQuotientEquiv :
    (L ⧸ (L.lowerModification t D).submoduleOf L) ≃ₗ[R] (QuotSMulTop t L ⧸ D) := by
  let f := D.mkQ.comp (t • (⊤ : Submodule R L)).mkQ
  have he : (L.lowerModification t D).submoduleOf L = f.ker := by
    ext x
    rw [mem_submoduleOf, mem_lowerModification_iff, LinearMap.mem_ker]
    simp [f, Quotient.mk_eq_zero]
  exact (quotEquivOfEq _ _ he).trans (f.quotKerEquivOfSurjective
    (D.mkQ_surjective.comp (mkQ_surjective _)))

/-- The upper quotient identification takes a representative to its scaled residue. -/
@[simp] theorem upperModificationQuotientEquiv_mk (ht : Bijective (t • · : M → M))
    (x : L.upperModification t D) :
    L.upperModificationQuotientEquiv t D ht (Quotient.mk x) = L.upperModificationResidue t D x :=
  (rfl)

/-- The lower quotient identification takes a representative to its residue modulo `D`. -/
@[simp] theorem lowerModificationQuotientEquiv_mk (x : L) :
    L.lowerModificationQuotientEquiv t D (Quotient.mk x) =
      Quotient.mk (Quotient.mk x : QuotSMulTop t L) := (rfl)

/-- Every intermediate lattice between `t • L` and `L` is recovered from its image in the fibre. -/
theorem lowerModification_map_mkQ (N : Submodule R M) (hN : N ≤ L) (ht : t • L ≤ N) :
    L.lowerModification t ((N.submoduleOf L).map (t • (⊤ : Submodule R L)).mkQ) = N := by
  unfold lowerModification
  rw [comap_map_mkQ, map_sup, map_subtype_submoduleOf, inf_eq_left.mpr hN, sup_eq_right]
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, _, rfl⟩ := (mem_smul_pointwise_iff_exists _ t _).mp hy
  exact ht (smul_mem_pointwise_smul z.val t L z.property)

/-- Lowering along the image of the old lattice reverses an upper modification. -/
theorem lowerModification_upperModification :
    let U := L.upperModification t D
    U.lowerModification t ((L.submoduleOf U).map (t • (⊤ : Submodule R U)).mkQ) = L := by
  refine lowerModification_map_mkQ _ _ _ (L.le_upperModification t D) ?_
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
  exact ((L.mem_upperModification_iff t D).mp hy).choose

/-- Raising along the image of the scaled old lattice reverses a lower modification. -/
theorem upperModification_lowerModification (ht : Injective (t • · : M → M)) :
    let N := L.lowerModification t D
    N.upperModification t (((t • L).submoduleOf N).map (t • (⊤ : Submodule R N)).mkQ) = L := by
  dsimp only [upperModification]
  have h : t • L ≤ L.lowerModification t D := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx
    exact L.le_upperModification t D hy
  rw [lowerModification_map_mkQ _ _ _ h (smul_mono_right _ (L.lowerModification_le t D))]
  ext x
  rw [mem_comap, LinearMap.lsmul_apply, mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨y, hy, he⟩ ↦ (ht he : y = x) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

variable {P : Type*} [AddCommGroup P] [Module R P] (N : Submodule R P) (f : M →ₗ[R] P)

/-- Lowering along the kernel of the reduced map imposes divisibility of the image by `t`. -/
theorem lowerModification_ker (hf : ∀ x ∈ L, f x ∈ N) :
    L.lowerModification t (QuotSMulTop.map t (f.restrict hf)).ker =
      L ⊓ (t • N).comap f := by
  ext x
  rw [mem_lowerModification_iff, mem_inf, mem_comap, mem_smul_pointwise_iff_exists]
  simp only [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, Quotient.mk_eq_zero,
    mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨hx, y, _, hy⟩
    exact ⟨hx, y, y.property, congrArg Subtype.val hy⟩
  · rintro ⟨hx, y, hy, he⟩
    exact ⟨hx, ⟨y, hy⟩, trivial, Subtype.ext he⟩

/-- When the inverse image has at most a simple pole, raising along the reduced kernel
recovers the entire inverse image. -/
theorem upperModification_ker (hf : ∀ x ∈ L, f x ∈ N)
    (ht : Injective (t • · : P → P)) (h : t • N.comap f ≤ L) :
    L.upperModification t (QuotSMulTop.map t (f.restrict hf)).ker = N.comap f := by
  unfold upperModification
  rw [lowerModification_ker]
  ext x
  rw [mem_comap, LinearMap.lsmul_apply, mem_inf, mem_comap, map_smul,
    mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨_, y, hy, he⟩
    rw [mem_comap, ← (show y = f x from ht he)]
    exact hy
  · exact fun hx ↦ ⟨h (smul_mem_pointwise_smul x t _ hx), f x, hx, rfl⟩

end Submodule
