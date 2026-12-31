/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.SquareZeroCycle.Quotient
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Restriction
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Isometry
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Isometries preserving a square-zero cycle up to rotation

Write `K` for the orthogonal complement of the components and `δ` for their sum.
For a nondegenerate ambient lattice, the action on `K` and the rotation together determine
the isometry. Indeed, an element of the joint kernel moves each vector by a multiple of
`δ`, since the radical of `K` is exactly `ℤδ`. Preservation of norms rules out a nonzero
displacement for any vector pairing nontrivially with `δ`, and these vectors span.

* `rotationStabilizer` is the group of isometries rotating the components.
* `cycleOrthogonalRestrictHom_prod_rotationHom_injective` gives the faithful action.
* Isometries rotating the components and fixing `K` pointwise embed in the cyclic group
  of rotations by `rotationHom_comp_ker_cycleOrthogonalRestrictHom_subtype_injective`.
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

private theorem shift_unique {g : Isometry L L} {k l : ZMod n}
    (hk : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k))
    (hl : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + l)) : k = l := by
  apply C.linearIndependent.injective
  simpa only [zero_add] using (hk 0).symm.trans (hl 0)

/-- The rotation of the components, in the multiplicative copy of `ℤ/n`. -/
noncomputable def rotationHom : C.rotationStabilizer →* Multiplicative (ZMod n) where
  toFun g := .ofAdd g.property.choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_one]
    refine C.shift_unique (1 : C.rotationStabilizer).property.choose_spec fun i ↦ ?_
    rw [Subgroup.coe_one, Isometry.carrierEquiv_one_apply, add_zero]
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul]
    refine C.shift_unique (g * h).property.choose_spec fun i ↦ ?_
    rw [Subgroup.coe_mul, Isometry.carrierEquiv_mul_apply, h.property.choose_spec,
      g.property.choose_spec, add_assoc, add_comm h.property.choose]

/-- The rotation records the shift on every component. -/
@[simp] theorem carrierEquiv_comp_eq_comp_add_rotationHom (g : C.rotationStabilizer) (i : ZMod n) :
    g.val.carrierEquiv (C.comp i) = C.comp (i + (C.rotationHom g).toAdd) :=
  g.property.choose_spec i

/-- A prescribed rotation is detected by its values on the components. -/
theorem rotationHom_eq_ofAdd_iff (g : C.rotationStabilizer) (k : ZMod n) :
    C.rotationHom g = .ofAdd k ↔ ∀ i, g.val.carrierEquiv (C.comp i) = C.comp (i + k) := by
  constructor
  · intro h i
    rw [C.carrierEquiv_comp_eq_comp_add_rotationHom, h, toAdd_ofAdd]
  · intro h
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    exact C.shift_unique (C.carrierEquiv_comp_eq_comp_add_rotationHom g) h

/-- Package a rotation with its known shift. Keeping the shift as an explicit argument
lets the simplifier recover it without matching inside a proof of subgroup membership. -/
def mkRotation (g : Isometry L L) (k : ZMod n)
    (hk : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) : C.rotationStabilizer :=
  ⟨g, (C.mem_rotationStabilizer_iff g).mpr ⟨k, hk⟩⟩

@[simp] theorem coe_mkRotation (g : Isometry L L) (k : ZMod n)
    (hk : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) :
    (C.mkRotation g k hk).val = g := (rfl)

@[simp] theorem rotationHom_mkRotation (g : Isometry L L) (k : ZMod n)
    (hk : ∀ i, g.carrierEquiv (C.comp i) = C.comp (i + k)) :
    C.rotationHom (C.mkRotation g k hk) = .ofAdd k :=
  (C.rotationHom_eq_ofAdd_iff _ k).mpr hk

/-- An isometry rotating the components fixes the null class. -/
@[simp]
theorem carrierEquiv_nullClass_of_mem_rotationStabilizer (g : C.rotationStabilizer) :
    g.val.carrierEquiv C.nullClass = C.nullClass :=
  C.carrierEquiv_nullClass_of_perm g.val (Equiv.addRight _)
    (C.carrierEquiv_comp_eq_comp_add_rotationHom g)

/-- A rotation preserves the component span and hence its orthogonal complement. -/
theorem rotationStabilizer_le_latticeIsometryStabilizer :
    C.rotationStabilizer ≤ Submodule.latticeIsometryStabilizer C.cycleOrthogonal := by
  intro g hg
  rw [Submodule.mem_latticeIsometryStabilizer_iff, C.cycleOrthogonal_def, g.map_orthogonal,
    C.spanSubmodule_def, Submodule.map_span, ← Set.range_comp]
  obtain ⟨k, hk⟩ := (C.mem_rotationStabilizer_iff _).mp hg
  have he : g.carrierEquiv.toLinearMap ∘ C.comp = C.comp ∘ Equiv.addRight k := funext hk
  rw [he, (Equiv.addRight k).surjective.range_comp]

/-- An isometry rotating the components preserves their orthogonal complement. -/
theorem carrierEquiv_mem_cycleOrthogonal (g : C.rotationStabilizer) {x : L}
    (hx : x ∈ C.cycleOrthogonal) : g.val.carrierEquiv x ∈ C.cycleOrthogonal :=
  ((Submodule.mem_latticeIsometryStabilizer_iff _ _).mp
    (C.rotationStabilizer_le_latticeIsometryStabilizer g.property)).le (Submodule.mem_map_of_mem hx)

/-- Restriction of a cycle-preserving isometry to the orthogonal complement of the components. -/
noncomputable def cycleOrthogonalRestrictHom :
    C.rotationStabilizer →* Isometry (L.restrict C.cycleOrthogonal)
      (L.restrict C.cycleOrthogonal) :=
  (Submodule.latticeIsometryRestrictHom C.cycleOrthogonal).comp
    (Subgroup.inclusion C.rotationStabilizer_le_latticeIsometryStabilizer)

/-- On the integral carrier the action is the restriction of the ambient isometry. -/
@[simp]
theorem cycleOrthogonalRestrictHom_apply (g : C.rotationStabilizer) (x : C.cycleOrthogonal) :
    (C.cycleOrthogonalRestrictHom g).carrierEquiv (L.restrictCarrierEquiv C.cycleOrthogonal x) =
      L.restrictCarrierEquiv C.cycleOrthogonal
        ⟨g.val.carrierEquiv x, C.carrierEquiv_mem_cycleOrthogonal g x.property⟩ := by
  simp only [cycleOrthogonalRestrictHom, MonoidHom.comp_apply,
    Submodule.latticeIsometryRestrictHom_apply,
    Subgroup.coe_inclusion]

/-- The kernel consists of the isometries fixing the orthogonal complement pointwise. -/
theorem mem_ker_cycleOrthogonalRestrictHom_iff (g : C.rotationStabilizer) :
    g ∈ C.cycleOrthogonalRestrictHom.ker ↔ ∀ x ∈ C.cycleOrthogonal, g.val.carrierEquiv x = x := by
  rw [MonoidHom.mem_ker, cycleOrthogonalRestrictHom, MonoidHom.comp_apply,
    ← MonoidHom.mem_ker, Submodule.mem_ker_latticeIsometryRestrictHom_iff, Subgroup.coe_inclusion]

variable [L.IsNondegenerate]

/-- An isometry rotating the cycle is determined by its restriction to `K` and its rotation. -/
theorem cycleOrthogonalRestrictHom_prod_rotationHom_injective :
    Function.Injective (C.cycleOrthogonalRestrictHom.prod C.rotationHom) := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro g h
  rw [MonoidHom.prod_apply, Prod.mk_eq_one] at h
  obtain ⟨hk, hr⟩ := h
  apply Subtype.ext
  apply C.eq_one_of_fixes_comp_of_fixes_cycleOrthogonal
  · intro i
    rw [C.carrierEquiv_comp_eq_comp_add_rotationHom, hr, toAdd_one, add_zero]
  · exact (C.mem_ker_cycleOrthogonalRestrictHom_iff g).mp (MonoidHom.mem_ker.mpr hk)

/-- Rotation embeds the isometries rotating the cycle and fixing its orthogonal complement
pointwise in `ℤ/n`. -/
theorem rotationHom_comp_ker_cycleOrthogonalRestrictHom_subtype_injective :
    Function.Injective (C.rotationHom.comp C.cycleOrthogonalRestrictHom.ker.subtype) := by
  intro g h he
  apply Subtype.ext
  apply C.cycleOrthogonalRestrictHom_prod_rotationHom_injective
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply,
    Subgroup.subtype_apply] at he
  rw [MonoidHom.prod_apply, MonoidHom.prod_apply, Prod.mk.injEq]
  exact ⟨(MonoidHom.mem_ker.mp g.property).trans (MonoidHom.mem_ker.mp h.property).symm, he⟩

/-- The isometries rotating the cycle and fixing its orthogonal complement form a cyclic group. -/
instance isCyclic_ker_cycleOrthogonalRestrictHom : IsCyclic C.cycleOrthogonalRestrictHom.ker :=
  isCyclic_of_injective _ C.rotationHom_comp_ker_cycleOrthogonalRestrictHom_subtype_injective

end TauCeti.IntegralLattice.SquareZeroCycle
