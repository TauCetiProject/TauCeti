/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.RingTheory.Ideal.Operations

/-!
# Elementary modifications of a submodule

For a lattice `L` in an ambient module and a submodule `D` of the fibre `L / tL`,
the lower modification is the preimage of `D` in `L`. The upper modification consists
of vectors whose multiples by `t` belong to this preimage. This formulation also works
in the presence of parameter torsion. For the upper quotient formula, the lattice must
contain that torsion and every element of the lower modification must be divisible by
`t` in the ambient module.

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

/-- The lower modification as an image of the preimage under reduction. -/
theorem lowerModification_def :
    L.lowerModification t D = (D.comap (t • (⊤ : Submodule R L)).mkQ).map L.subtype := (rfl)

/-- The upper modification as a preimage under multiplication by the parameter. -/
theorem upperModification_def :
    L.upperModification t D = (L.lowerModification t D).comap (LinearMap.lsmul R M t) := (rfl)

/-- Membership in the lower modification tests the residue of the vector. -/
@[simp] theorem mem_lowerModification_iff {x : M} :
    x ∈ L.lowerModification t D ↔ ∃ hx : x ∈ L, Quotient.mk (⟨x, hx⟩ : L) ∈ D := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Membership in the upper modification tests the residue after multiplication by `t`. -/
@[simp] theorem mem_upperModification_iff {x : M} :
    x ∈ L.upperModification t D ↔ ∃ hx : t • x ∈ L, Quotient.mk (⟨t • x, hx⟩ : L) ∈ D :=
  L.mem_lowerModification_iff t D

/-- Enlarging the residue submodule enlarges the lower modification. -/
theorem lowerModification_mono : Monotone (L.lowerModification t) :=
  fun _ _ h ↦ map_mono (comap_mono h)

/-- Enlarging the residue submodule enlarges the upper modification. -/
theorem upperModification_mono : Monotone (L.upperModification t) :=
  fun _ _ h ↦ comap_mono (L.lowerModification_mono t h)

@[simp] theorem lowerModification_top : L.lowerModification t ⊤ = L := by
  rw [lowerModification_def, comap_top, map_subtype_top]

@[simp] theorem lowerModification_bot : L.lowerModification t ⊥ = t • L := by
  rw [lowerModification_def, comap_bot, ker_mkQ, map_pointwise_smul, map_subtype_top]

@[simp] theorem upperModification_top :
    L.upperModification t ⊤ = L.comap (LinearMap.lsmul R M t) := by
  rw [upperModification_def, lowerModification_top]

/-- At the zero residue submodule the only extra vectors come from parameter torsion. -/
@[simp] theorem upperModification_bot :
    L.upperModification t ⊥ = L ⊔ (LinearMap.lsmul R M t).ker := by
  rw [upperModification_def, lowerModification_bot, ← map_lsmul_eq_smul]
  exact comap_map_eq (LinearMap.lsmul R M t) L

/-- The lower modification is contained in the original lattice. -/
theorem lowerModification_le : L.lowerModification t D ≤ L :=
  (L.lowerModification_mono t le_top).trans_eq (L.lowerModification_top t)

theorem smul_le_lowerModification : t • L ≤ L.lowerModification t D :=
  (L.lowerModification_bot t).symm.trans_le (L.lowerModification_mono t bot_le)

/-- The upper modification contains the original lattice. -/
theorem le_upperModification : L ≤ L.upperModification t D := by
  rw [upperModification_def, ← map_le_iff_le_comap, map_lsmul_eq_smul]
  exact L.smul_le_lowerModification t D

theorem smul_upperModification_le : t • L.upperModification t D ≤ L := by
  rw [← map_lsmul_eq_smul, upperModification_def]
  exact (map_comap_le (LinearMap.lsmul R M t) _).trans (L.lowerModification_le t D)

theorem smul_mem_of_mem_upperModification {x : M} (hx : x ∈ L.upperModification t D) :
    t • x ∈ L :=
  L.smul_upperModification_le t D (smul_mem_pointwise_smul x t _ hx)

/-- Reducing a submodule of the lattice and taking its preimage adds the parameter multiple. -/
theorem lowerModification_map_mkQ (S : Submodule R L) :
    L.lowerModification t (S.map (t • (⊤ : Submodule R L)).mkQ) =
      t • L ⊔ S.map L.subtype := by
  rw [lowerModification_def, comap_map_mkQ, map_sup, map_pointwise_smul, map_subtype_top]

/-- For a cyclic residue submodule one may adjoin any divided lift of a generator. -/
theorem upperModification_span_singleton (ht : (LinearMap.lsmul R M t).ker ≤ L)
    (x : M) (hx : t • x ∈ L) :
    L.upperModification t (R ∙ (Quotient.mk (⟨t • x, hx⟩ : L) : QuotSMulTop t L)) =
      L ⊔ R ∙ x := by
  rw [upperModification_def, ← mkQ_apply, ← map_span_singleton, lowerModification_map_mkQ,
    map_subtype_span_singleton, ← map_lsmul_eq_smul]
  have hs : R ∙ (t • x) = (R ∙ x).map (LinearMap.lsmul R M t) := by
    rw [map_span_singleton, LinearMap.lsmul_apply]
  rw [hs, ← map_sup, comap_map_eq_self (ht.trans le_sup_left)]

/-- The residue of `t • x` in the specified submodule of the fibre. -/
noncomputable def upperModificationResidue : L.upperModification t D →ₗ[R] D :=
  let m := ((LinearMap.lsmul R M t).comp (L.upperModification t D).subtype).codRestrict L
    fun x ↦ L.smul_mem_of_mem_upperModification t D x.property
  ((t • (⊤ : Submodule R L)).mkQ.comp m).codRestrict D fun x ↦ by
    obtain ⟨_, hx⟩ := (L.mem_upperModification_iff t D).mp x.property
    exact hx

/-- The scaled residue represented inside the full fibre. -/
@[simp] theorem coe_upperModificationResidue_apply (x : L.upperModification t D) :
    (L.upperModificationResidue t D x : QuotSMulTop t L) =
      Quotient.mk (⟨t • (x : M),
        L.smul_mem_of_mem_upperModification t D x.property⟩ : L) := by rfl

/-- Divisibility of the lower modification in the ambient module gives all residues. -/
theorem upperModificationResidue_surjective
    (hr : L.lowerModification t D ≤ LinearMap.range (LinearMap.lsmul R M t)) :
    Surjective (L.upperModificationResidue t D) := by
  intro y
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hm : z.val ∈ L.lowerModification t D :=
    (L.mem_lowerModification_iff t D).mpr ⟨z.property, hz.symm ▸ y.property⟩
  obtain ⟨x, hx⟩ := hr hm
  refine ⟨⟨x, mem_comap.mpr (hx.symm ▸ hm)⟩, Subtype.ext ?_⟩
  rw [coe_upperModificationResidue_apply, ← hz]
  exact congrArg Quotient.mk (Subtype.ext hx)

/-- If the lattice contains the parameter torsion, it is the kernel of the scaled residue. -/
theorem ker_upperModificationResidue (ht : (LinearMap.lsmul R M t).ker ≤ L) :
    (L.upperModificationResidue t D).ker = L.submoduleOf (L.upperModification t D) := by
  ext x
  have hm (y : L) : y ∈ t • (⊤ : Submodule R L) ↔ y.val ∈ t • L := by
    have e : (t • L).comap L.subtype = t • (⊤ : Submodule R L) := by
      rw [← ideal_span_singleton_smul, ← ideal_span_singleton_smul, comap_subtype_smul]
    rw [← e]
    exact Submodule.mem_comap
  simp only [LinearMap.mem_ker, Subtype.ext_iff, coe_upperModificationResidue_apply,
    ZeroMemClass.coe_zero, Submodule.Quotient.mk_eq_zero, hm, mem_submoduleOf]
  rw [← map_lsmul_eq_smul]
  exact SetLike.ext_iff.mp (comap_map_eq_self ht) (x : M)

/-- The quotient added by an upper modification is the chosen part of the fibre. -/
noncomputable def upperModificationQuotientEquiv
    (ht : (LinearMap.lsmul R M t).ker ≤ L)
    (hr : L.lowerModification t D ≤ LinearMap.range (LinearMap.lsmul R M t)) :
    (L.upperModification t D ⧸ L.submoduleOf (L.upperModification t D)) ≃ₗ[R] D :=
  (quotEquivOfEq _ _ (L.ker_upperModificationResidue t D ht).symm).trans
    ((L.upperModificationResidue t D).quotKerEquivOfSurjective
      (L.upperModificationResidue_surjective t D hr))

/-- The lower modification inside its original lattice is the preimage under reduction. -/
theorem submoduleOf_lowerModification :
    (L.lowerModification t D).submoduleOf L = D.comap (t • (⊤ : Submodule R L)).mkQ := by
  rw [submoduleOf, lowerModification_def]
  exact comap_map_eq_of_injective L.subtype_injective _

/-- Reduction of a lower modification recovers the chosen submodule of the fibre. -/
@[simp] theorem map_mkQ_submoduleOf_lowerModification :
    ((L.lowerModification t D).submoduleOf L).map (t • (⊤ : Submodule R L)).mkQ = D := by
  rw [submoduleOf_lowerModification]
  exact map_comap_eq_of_surjective (mkQ_surjective _) D

/-- The modified lattice determines the submodule used to modify it. -/
theorem lowerModification_injective : Function.Injective (L.lowerModification t) :=
  Function.LeftInverse.injective (g := fun N : Submodule R M ↦
    (N.submoduleOf L).map (t • (⊤ : Submodule R L)).mkQ)
      (L.map_mkQ_submoduleOf_lowerModification t)

/-- The quotient removed by a lower modification is the complementary quotient of the fibre. -/
noncomputable def lowerModificationQuotientEquiv :
    (L ⧸ (L.lowerModification t D).submoduleOf L) ≃ₗ[R] (QuotSMulTop t L ⧸ D) :=
  (quotEquivOfEq _ _ (L.submoduleOf_lowerModification t D)).trans
    ((t • (⊤ : Submodule R L)).mkQ.quotientComapEquivOfSupEqTop D (by simp))

/-- The upper quotient identification takes a representative to its scaled residue. -/
@[simp] theorem upperModificationQuotientEquiv_mk
    (ht : (LinearMap.lsmul R M t).ker ≤ L)
    (hr : L.lowerModification t D ≤ LinearMap.range (LinearMap.lsmul R M t))
    (x : L.upperModification t D) :
    L.upperModificationQuotientEquiv t D ht hr (Quotient.mk x) =
      L.upperModificationResidue t D x := by
  rw [upperModificationQuotientEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The lower quotient identification takes a representative to its residue modulo `D`. -/
@[simp] theorem lowerModificationQuotientEquiv_mk (x : L) :
    L.lowerModificationQuotientEquiv t D (Quotient.mk x) =
      Quotient.mk (Quotient.mk x : QuotSMulTop t L) := by
  rw [lowerModificationQuotientEquiv, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearMap.quotientComapEquivOfSupEqTop_mk, mkQ_apply]

/-- Every intermediate lattice between `t • L` and `L` is recovered from its image in the fibre. -/
theorem lowerModification_map_mkQ_submoduleOf (N : Submodule R M) (hN : N ≤ L) (ht : t • L ≤ N) :
    L.lowerModification t ((N.submoduleOf L).map (t • (⊤ : Submodule R L)).mkQ) = N := by
  rw [lowerModification_map_mkQ, map_subtype_submoduleOf, inf_eq_left.mpr hN, sup_eq_right.mpr ht]

/-- Lowering along the image of the old lattice reverses an upper modification. -/
@[simp] theorem lowerModification_upperModification :
    (L.upperModification t D).lowerModification t
      ((L.submoduleOf (L.upperModification t D)).map
        (t • (⊤ : Submodule R (L.upperModification t D))).mkQ) = L :=
  lowerModification_map_mkQ_submoduleOf _ _ _ (L.le_upperModification t D)
    (L.smul_upperModification_le t D)

/-- Raising along the image of the scaled old lattice reverses a lower modification. -/
@[simp] theorem upperModification_lowerModification (ht : (LinearMap.lsmul R M t).ker ≤ L) :
    (L.lowerModification t D).upperModification t
      (((t • L).submoduleOf (L.lowerModification t D)).map
        (t • (⊤ : Submodule R (L.lowerModification t D))).mkQ) = L := by
  rw [upperModification_def,
    lowerModification_map_mkQ_submoduleOf _ _ _ (L.smul_le_lowerModification t D)
      (smul_mono_right _ (L.lowerModification_le t D)), ← map_lsmul_eq_smul]
  exact comap_map_eq_self ht

variable {P : Type*} [AddCommGroup P] [Module R P] (N : Submodule R P) (f : M →ₗ[R] P)

/-- Lowering along the kernel of the reduced map imposes divisibility of the image by `t`. -/
theorem lowerModification_ker (hf : ∀ x ∈ L, f x ∈ N) :
    L.lowerModification t (QuotSMulTop.map t (f.restrict hf)).ker =
      L ⊓ (t • N).comap f := by
  rw [lowerModification_def, ← LinearMap.ker_comp, QuotSMulTop.map_comp_mkQ, LinearMap.ker_comp]
  simp [LinearMap.comap_restrict]

/-- When the inverse image has at most a simple pole, raising along the reduced kernel
recovers the entire inverse image. -/
theorem upperModification_ker (hf : ∀ x ∈ L, f x ∈ N)
    (ht : (LinearMap.lsmul R P t).ker ≤ N) (h : t • N.comap f ≤ L) :
    L.upperModification t (QuotSMulTop.map t (f.restrict hf)).ker = N.comap f := by
  have he : f.comp (LinearMap.lsmul R M t) = (LinearMap.lsmul R P t).comp f := by
    ext x
    simp
  have hcancel : ((t • N).comap f).comap (LinearMap.lsmul R M t) = N.comap f := by
    rw [← comap_comp, he, comap_comp, ← map_lsmul_eq_smul, comap_map_eq_self ht]
  have hbound : N.comap f ≤ L.comap (LinearMap.lsmul R M t) := by
    rw [← map_le_iff_le_comap, map_lsmul_eq_smul]
    exact h
  rw [upperModification_def, lowerModification_ker, comap_inf, hcancel, inf_eq_right.mpr hbound]

end Submodule
