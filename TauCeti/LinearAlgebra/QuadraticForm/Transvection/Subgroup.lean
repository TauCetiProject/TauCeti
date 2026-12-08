/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import TauCeti.LinearAlgebra.QuadraticForm.Transvection.Elementary

/-!
# The root subgroups of Eichler transvections

Let `Q` be a quadratic form with un-halved polar form `B = polar Q`, and let `u` be a singular
vector, `Q u = 0`. The Eichler transvections

`E_{u,w} x = x + B x u • w - B x w • u - (Q w * B x u) • u`,

for `w` orthogonal to `u`, form a subgroup `QuadraticMap.transvectionSubgroup Q hu` of the linear
automorphisms: the **root subgroup** of `u`. It is defined as the image of the homomorphism
`QuadraticMap.transvectionHom`, read inside the linear automorphisms, and it is the family of
subgroups to which Iwasawa's simplicity criterion is applied for the orthogonal groups. This file
records the three properties that the criterion uses.

* The root subgroup is commutative, as the image of a commutative group.
* It depends only on the line of `u`: since `E_{c • u, w} = E_{u, c • w}`
  (`QuadraticMap.transvection_smul_left`), the root subgroups of `u` and of `c • u` coincide
  when `c` is a unit (`QuadraticMap.transvectionSubgroup_smul`).
* An isometry `g` conjugates the root subgroup of `u` onto the root subgroup of `g u`
  (`QuadraticMap.conj_smul_transvectionSubgroup`).

Finally, the elementary orthogonal group is the join of all root subgroups
(`QuadraticMap.elementaryOrthogonalGroup_eq_iSup`).

## Main definitions

* `QuadraticMap.transvectionSubgroup Q hu`: the subgroup of Eichler transvections `E_{u,w}` of a
  singular vector `u`.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

public section

open TauCeti.QuadraticMap
open scoped Pointwise

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {u w : M}

/-- **Rescaling the singular vector** of an Eichler transvection rescales its parameter:
`E_{c • u, w} = E_{u, c • w}`. -/
theorem transvection_smul_left (hu : Q u = 0) (huw : polar Q u w = 0) (c : R) :
    transvection Q (u := c • u) (w := w) (by rw [QuadraticMap.map_smul, hu, smul_zero])
        (by rw [polar_smul_left, huw, smul_zero]) =
      transvection Q (w := c • w) hu (by rw [polar_smul_right, huw, smul_zero]) := by
  ext x
  simp only [transvection_apply, polar_smul_right, QuadraticMap.map_smul, smul_eq_mul]
  module

variable (Q) in
/-- **The root subgroup of a singular vector** `u`: the subgroup of the Eichler transvections
`E_{u,w}`, for all `w` orthogonal to `u`
(`QuadraticMap.mem_transvectionSubgroup_iff`). It is the image of `QuadraticMap.transvectionHom`
inside the linear automorphisms, and it is commutative. -/
noncomputable def transvectionSubgroup (hu : Q u = 0) : Subgroup (M ≃ₗ[R] M) :=
  ((specialOrthogonalGroup Q).subtype.comp
    (AddMonoidHom.toMultiplicativeLeft (transvectionHom Q hu))).range

/-- An automorphism lies in the root subgroup of `u` exactly when it is an Eichler transvection
`E_{u,w}`. -/
theorem mem_transvectionSubgroup_iff (hu : Q u = 0) {g : M ≃ₗ[R] M} :
    g ∈ transvectionSubgroup Q hu ↔ ∃ (w : M) (huw : polar Q u w = 0),
      transvection Q hu huw = g := by
  simp only [transvectionSubgroup, MonoidHom.mem_range, MonoidHom.comp_apply,
    Subgroup.subtype_apply, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨w, hw⟩, hx⟩ := Submodule.Quotient.mk_surjective _ x.toAdd
    have huw : polar Q u w = 0 := by simpa using hw
    exact ⟨w, huw, by rw [← hx, coe_transvectionHom_mk hu huw]⟩
  · rintro ⟨w, huw, rfl⟩
    exact ⟨Multiplicative.ofAdd (Submodule.Quotient.mk ⟨w, by simpa using huw⟩),
      coe_transvectionHom_mk hu huw⟩

/-- Equal singular vectors have the same root subgroup, whatever the proofs of singularity. -/
theorem transvectionSubgroup_congr {u v : M} (h : u = v) (hu : Q u = 0) (hv : Q v = 0) :
    transvectionSubgroup Q hu = transvectionSubgroup Q hv := by
  subst h
  rfl

/-- The Eichler transvection `E_{u,w}` lies in the root subgroup of `u`. -/
@[simp]
theorem transvection_mem_transvectionSubgroup (hu : Q u = 0) (huw : polar Q u w = 0) :
    transvection Q hu huw ∈ transvectionSubgroup Q hu :=
  (mem_transvectionSubgroup_iff hu).mpr ⟨w, huw, rfl⟩

/-- **Root subgroups are commutative**, as images of the commutative group of parameters of
`QuadraticMap.transvectionHom`. -/
instance isMulCommutative_transvectionSubgroup (hu : Q u = 0) :
    IsMulCommutative (transvectionSubgroup Q hu) :=
  Subgroup.range_isMulCommutative _

/-- Root subgroups lie in the elementary orthogonal group. -/
theorem transvectionSubgroup_le_elementaryOrthogonalGroup (hu : Q u = 0) :
    transvectionSubgroup Q hu ≤ elementaryOrthogonalGroup Q := by
  intro g hg
  obtain ⟨w, huw, rfl⟩ := (mem_transvectionSubgroup_iff hu).mp hg
  exact transvection_mem_elementaryOrthogonalGroup hu huw

/-- The root subgroup of the zero vector is trivial. -/
@[simp]
theorem transvectionSubgroup_zero : transvectionSubgroup Q (u := 0) (map_zero Q) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun g hg => ?_
  obtain ⟨w, huw, rfl⟩ := (mem_transvectionSubgroup_iff _).mp hg
  ext x
  simp [transvection_apply]

/-- **The root subgroup depends only on the line of the singular vector**: the root subgroups of
`u` and of a unit multiple `c • u` coincide. -/
theorem transvectionSubgroup_smul (hu : Q u = 0) {c : R} (hc : IsUnit c) :
    transvectionSubgroup Q (u := c • u) (by rw [QuadraticMap.map_smul, hu, smul_zero]) =
      transvectionSubgroup Q hu := by
  obtain ⟨c, rfl⟩ := hc
  ext g
  simp only [mem_transvectionSubgroup_iff]
  constructor
  · rintro ⟨w, hcuw, rfl⟩
    have huw : polar Q u w = 0 := by
      rw [polar_smul_left] at hcuw
      exact c.isUnit.smul_eq_zero.mp hcuw
    exact ⟨(c : R) • w, _, (transvection_smul_left hu huw c).symm⟩
  · rintro ⟨w, huw, rfl⟩
    have huw' : polar Q u ((↑c⁻¹ : R) • w) = 0 := by rw [polar_smul_right, huw, smul_zero]
    refine ⟨(↑c⁻¹ : R) • w, _, (transvection_smul_left hu huw' c).trans ?_⟩
    congr 1
    rw [smul_smul, Units.mul_inv, one_smul]

/-- **Conjugation moves root subgroups along the action**: an isometry `g` conjugates the root
subgroup of `u` onto the root subgroup of `g u`. -/
theorem conj_smul_transvectionSubgroup (hu : Q u = 0) {g : M ≃ₗ[R] M}
    (hg : g ∈ orthogonalGroup Q) :
    MulAut.conj g • transvectionSubgroup Q hu =
      transvectionSubgroup Q (u := g u) (by rw [map_app_of_mem_orthogonalGroup hg, hu]) := by
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, huw, rfl⟩ := (mem_transvectionSubgroup_iff hu).mp hy
    rw [MulAut.smul_def, MulAut.conj_apply, transvection_conj hu huw hg]
    exact transvection_mem_transvectionSubgroup _ _
  · intro hx
    obtain ⟨w, hguw, rfl⟩ := (mem_transvectionSubgroup_iff _).mp hx
    -- Write `w = g (g⁻¹ w)`; then `E_{g u, w}` is the conjugate of `E_{u, g⁻¹ w}`.
    have huw : polar Q u (g.symm w) = 0 := by
      rw [← polar_apply_of_mem_orthogonalGroup hg, g.apply_symm_apply, hguw]
    refine ⟨_, transvection_mem_transvectionSubgroup hu huw, ?_⟩
    rw [MulAut.smul_def, MulAut.conj_apply, transvection_conj hu huw hg]
    congr 1
    exact g.apply_symm_apply w

/-- **The elementary orthogonal group is generated by the root subgroups** of the singular
vectors. -/
theorem elementaryOrthogonalGroup_eq_iSup :
    elementaryOrthogonalGroup Q = ⨆ (u : M) (hu : Q u = 0), transvectionSubgroup Q hu := by
  refine le_antisymm (elementaryOrthogonalGroup_le_iff.mpr fun u w hu huw => ?_)
    (iSup₂_le fun u hu => transvectionSubgroup_le_elementaryOrthogonalGroup hu)
  exact Subgroup.mem_iSup_of_mem u
    (Subgroup.mem_iSup_of_mem hu (transvection_mem_transvectionSubgroup hu huw))

end QuadraticMap
