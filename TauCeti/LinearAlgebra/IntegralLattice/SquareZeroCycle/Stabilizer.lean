/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Group
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Isometries preserving a square-zero cycle up to rotation

Write `K` for the orthogonal complement of the components and `δ` for their sum.
For a nondegenerate ambient lattice, the action on `K` and the rotation together determine
the isometry. Indeed, an element of the joint kernel moves each vector by a multiple of
`δ`, since the radical of `K` is exactly `ℤδ`. Preservation of norms rules out a nonzero
displacement for any vector pairing nontrivially with `δ`, and these vectors span.

* `rotationStabilizer` is the group of isometries rotating the components.
* `cycleOrthogonalAction_prod_rotationHom_injective` gives the faithful action.
* The pointwise stabilizer of `K` embeds in the cyclic group of rotations.
-/

public section

open Submodule

namespace TauCeti.IntegralLattice.SquareZeroCycle
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {L : IntegralLattice V}
  {n : ℕ} [NeZero n] (C : SquareZeroCycle L n)

section Rigidity
variable [L.IsNondegenerate]

/-- Fixing the components and every vector orthogonal to them forces the identity. -/
theorem eq_one_of_fixes_comp_of_fixes_cycleOrthogonal (g : Isometry L L)
    (hc : ∀ i, g.carrierEquiv (C.comp i) = C.comp i)
    (hk : ∀ x ∈ C.cycleOrthogonal, g.carrierEquiv x = x) : g = 1 := by
  have hp (x y : L) (hy : g.carrierEquiv y = y) :
      L.integralForm y (g.carrierEquiv x - x) = 0 := by
    rw [map_sub, sub_eq_zero, ← g.carrierEquiv_map_integralForm y x]
    rw [hy]
  have hfix (x : L) (hx : L.integralForm C.nullClass x ≠ 0) : g.carrierEquiv x = x := by
    have hm : g.carrierEquiv x - x ∈ ℤ ∙ C.nullClass := by
      rw [← C.cycleOrthogonal_inf_orthogonal_eq_span_nullClass]
      exact ⟨(C.mem_cycleOrthogonal_iff _).mpr fun i ↦ hp x _ (hc i),
        LinearMap.BilinForm.mem_orthogonal_iff.mpr fun y hy ↦ hp x y (hk y hy)⟩
    obtain ⟨a, ha⟩ := mem_span_singleton.mp hm
    have he := g.carrierEquiv_map_integralForm x x
    rw [sub_eq_iff_eq_add.mp ha.symm] at he
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      C.integralForm_nullClass_self, L.isSymm_integralForm.eq x C.nullClass] at he
    have ha0 : a = 0 := (mul_eq_zero.mp (show a * L.integralForm C.nullClass x = 0 by
      linarith)).resolve_right hx
    simpa [ha0, sub_eq_zero] using ha.symm
  obtain ⟨e, he⟩ : ∃ e, L.integralForm C.nullClass e ≠ 0 := by
    by_contra! h
    exact C.nullClass_ne_zero (((nondegenerate_integralForm_iff L).mpr L.form_nondegenerate).1 _ h)
  apply Isometry.carrierEquiv_injective
  ext x : 1
  rw [Isometry.carrierEquiv_one_apply]
  by_cases hx : L.integralForm C.nullClass x = 0
  · simpa only [map_add, hfix e he, add_left_inj] using
      hfix (x + e) (by rwa [map_add, hx, zero_add])
  exact hfix x hx

end Rigidity

/-- The subgroup of isometries sending the components to a common cyclic shift. -/
def rotationStabilizer : Subgroup (Isometry L L) where
  carrier := {g | ∃ k : ZMod n, ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)}
  one_mem' := ⟨0, fun i ↦ by simp⟩
  mul_mem' := by
    rintro g h ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, fun i ↦ by rw [Isometry.carrierEquiv_mul_apply, hl, hk, add_assoc, add_comm l]⟩
  inv_mem' := by
    rintro g ⟨k, hk⟩
    refine ⟨-k, fun i ↦ ?_⟩
    rw [Isometry.carrierEquiv_inv, LinearEquiv.symm_apply_eq, hk, neg_add_cancel_right]

/-- Membership amounts to a common shift of the component indices. -/
@[simp] theorem mem_rotationStabilizer_iff (g : Isometry L L) :
    g ∈ C.rotationStabilizer ↔ ∃ k : ZMod n, ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k) :=
  Iff.rfl

/-- The rotation of the components, in the multiplicative copy of `ℤ/n`. -/
noncomputable def rotationHom : C.rotationStabilizer →* Multiplicative (ZMod n) where
  toFun g := .ofAdd g.property.choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    -- Unwrap the multiplicative identity to compare shifts in ZMod.
    change (1 : C.rotationStabilizer).property.choose = 0
    apply C.linearIndependent.injective
    simpa using ((1 : C.rotationStabilizer).property.choose_spec 0).symm
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    -- Multiplication of the wrapped shifts is addition of their representatives.
    change (g * h).property.choose = g.property.choose + h.property.choose
    apply C.linearIndependent.injective
    have H := (g * h).property.choose_spec 0
    -- Subgroup multiplication is definitionally multiplication of the ambient isometries.
    change (g.val * h.val).carrierEquiv (C.comp 0) = _ at H
    rw [Isometry.carrierEquiv_mul_apply, h.property.choose_spec,
      g.property.choose_spec, zero_add, zero_add, add_comm] at H
    exact H.symm

/-- The rotation records the shift on every component. -/
@[simp] theorem carrierEquiv_comp_eq_add_rotationHom (g : C.rotationStabilizer) (i : ZMod n) :
    g.val.carrierEquiv (C.comp i) = C.comp (i + (C.rotationHom g).toAdd) :=
  g.property.choose_spec i

/-- An isometry rotating the components preserves their orthogonal complement. -/
theorem carrierEquiv_mem_cycleOrthogonal (g : C.rotationStabilizer) {x : L}
    (hx : x ∈ C.cycleOrthogonal) : g.val.carrierEquiv x ∈ C.cycleOrthogonal := by
  rw [C.mem_cycleOrthogonal_iff] at hx ⊢
  intro i
  have hi := C.carrierEquiv_comp_eq_add_rotationHom g (i - (C.rotationHom g).toAdd)
  rw [sub_add_cancel] at hi
  rw [← hi, Isometry.carrierEquiv_map_integralForm, hx]

/-- Restriction of a cycle-preserving isometry to the orthogonal complement of the components. -/
noncomputable def cycleOrthogonalAction :
    C.rotationStabilizer →* Isometry (L.restrict C.cycleOrthogonal)
      (L.restrict C.cycleOrthogonal) where
  toFun g := by
    let e := L.restrictCarrierEquiv C.cycleOrthogonal
    let f := g.val.carrierEquiv.ofSubmodules _ _ (by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact C.carrierEquiv_mem_cycleOrthogonal g hx
      · intro x hx
        exact ⟨_, C.carrierEquiv_mem_cycleOrthogonal g⁻¹ hx, by
          simp [Isometry.carrierEquiv_inv]⟩)
    refine Isometry.ofCarrierEquiv (e.symm.trans (f.trans e)) ?_
    intro x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [L.integralForm_restrictCarrierEquiv, L.integralForm_restrictCarrierEquiv]
    exact g.val.carrierEquiv_map_integralForm x y
  map_one' := by
    apply Isometry.carrierEquiv_injective
    ext x : 1
    obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv C.cycleOrthogonal).surjective x
    simp only [OneMemClass.coe_one, Isometry.carrierEquiv_ofCarrierEquiv, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, Isometry.carrierEquiv_one_apply, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext (Isometry.carrierEquiv_one_apply _)
  map_mul' g h := by
    apply Isometry.carrierEquiv_injective
    ext x : 1
    obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv C.cycleOrthogonal).surjective x
    simp only [Subgroup.coe_mul, Isometry.carrierEquiv_ofCarrierEquiv, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, Isometry.carrierEquiv_mul_apply, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext (Isometry.carrierEquiv_mul_apply g.val h.val _)

/-- On the integral carrier the action is the restriction of the ambient isometry. -/
@[simp] theorem cycleOrthogonalAction_apply (g : C.rotationStabilizer) (x : C.cycleOrthogonal) :
    (C.cycleOrthogonalAction g).carrierEquiv (L.restrictCarrierEquiv C.cycleOrthogonal x) =
      L.restrictCarrierEquiv C.cycleOrthogonal
        ⟨g.val.carrierEquiv x, C.carrierEquiv_mem_cycleOrthogonal g x.property⟩ := by
  simp [cycleOrthogonalAction]
  rfl

/-- The kernel consists of the isometries fixing the orthogonal complement pointwise. -/
theorem mem_ker_cycleOrthogonalAction_iff (g : C.rotationStabilizer) :
    g ∈ C.cycleOrthogonalAction.ker ↔ ∀ x ∈ C.cycleOrthogonal, g.val.carrierEquiv x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg x hx
    have h := C.cycleOrthogonalAction_apply g ⟨x, hx⟩
    rw [hg, Isometry.carrierEquiv_one_apply] at h
    exact congrArg Subtype.val ((L.restrictCarrierEquiv _).injective h.symm)
  · intro hg
    apply Isometry.carrierEquiv_injective
    ext x : 1
    obtain ⟨x, rfl⟩ := (L.restrictCarrierEquiv C.cycleOrthogonal).surjective x
    rw [C.cycleOrthogonalAction_apply, Isometry.carrierEquiv_one_apply]
    exact congrArg _ (Subtype.ext (hg x x.property))

variable [L.IsNondegenerate]

/-- An isometry rotating the cycle is determined by its restriction to `K` and its rotation. -/
theorem cycleOrthogonalAction_prod_rotationHom_injective :
    Function.Injective (C.cycleOrthogonalAction.prod C.rotationHom) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro g h
  obtain ⟨hk, hr⟩ := Prod.mk.inj h
  apply Subtype.ext
  apply C.eq_one_of_fixes_comp_of_fixes_cycleOrthogonal
  · intro i
    rw [C.carrierEquiv_comp_eq_add_rotationHom, hr]
    exact congrArg C.comp (add_zero i)
  · exact (C.mem_ker_cycleOrthogonalAction_iff g).mp hk

/-- Rotation embeds the pointwise stabilizer of the orthogonal complement in `ℤ/n`. -/
theorem rotationHom_injective_ker_cycleOrthogonalAction :
    Function.Injective (C.rotationHom.comp C.cycleOrthogonalAction.ker.subtype) := by
  intro g h he
  apply Subtype.ext
  apply C.cycleOrthogonalAction_prod_rotationHom_injective
  exact Prod.ext (g.property.trans h.property.symm) he

/-- The isometries rotating the cycle and fixing its orthogonal complement form a cyclic group. -/
instance isCyclic_ker_cycleOrthogonalAction : IsCyclic C.cycleOrthogonalAction.ker :=
  isCyclic_of_injective _ C.rotationHom_injective_ker_cycleOrthogonalAction

end TauCeti.IntegralLattice.SquareZeroCycle
