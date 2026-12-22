/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup

/-!
# Orthochronous isometries of a Lorentzian form

For a real bilinear form `b`, the isometry group `b.isometryGroup` acts on the subsets of `V`.
An isometry `e` maps the time cone of `v` onto the time cone of `e v`. For a Lorentzian form `b`
and a causal `v`, the time cone of `e v` is the time cone of `v` or the time cone of `-v`, so every
isometry maps the time cone of `v` onto itself or onto the time cone of `-v`.

The *orthochronous* isometries are the isometries that map the time cone of `v` onto itself. They
form the stabilizer of this cone, a subgroup of index two of the isometry group. The subgroup is
the same for all causal vectors, so it depends only on the form. The isometry `x ↦ -x` exchanges
the two time cones, so it is not orthochronous.

## Main definitions

* `LinearMap.BilinForm.orthochronousSubgroup b v`: the isometries of `b` that map the time cone
  of `v` onto itself, as the stabilizer of the time cone in `b.isometryGroup`.

## Main statements

* `LinearMap.BilinForm.image_timeCone_of_mem_isometryGroup`: an isometry `e` maps the time cone
  of `v` onto the time cone of `e v`.
* `LinearMap.BilinForm.IsLorentzian.image_timeCone_eq_or_eq_neg`: for a Lorentzian form and a
  `v` with `b v v ≤ 0`, an isometry maps the time cone of `v` onto the time cone of `v` or of `-v`.
* `LinearMap.BilinForm.IsLorentzian.orthochronousSubgroup_eq` and
  `LinearMap.BilinForm.orthochronousSubgroup_neg`: for a Lorentzian form, the orthochronous
  subgroups of all causal vectors are equal.
* `LinearMap.BilinForm.IsLorentzian.orbit_timeCone`: the orbit of the time cone of a `v` with
  `b v v ≤ 0` under the isometry group consists of the time cones of `v` and of `-v`.
* `LinearMap.BilinForm.IsLorentzian.mem_orthochronousSubgroup_iff_apply_neg`: for a timelike
  `v`, an isometry `g` is orthochronous exactly when `b v (g v) < 0`.
* `LinearMap.BilinForm.IsLorentzian.index_orthochronousSubgroup`: the orthochronous isometries
  form a subgroup of index two.
* `LinearMap.BilinForm.neg_notMem_orthochronousSubgroup`: the isometry `x ↦ -x` is not
  orthochronous.
-/

public section

open Set
open scoped Pointwise

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b : LinearMap.BilinForm ℝ V} {v w : V}

/-- **An isometry maps time cones to time cones.** An isometry `e` of a real bilinear form `b`
maps the time cone of `v` onto the time cone of `e v`. -/
theorem image_timeCone_of_mem_isometryGroup {e : V ≃ₗ[ℝ] V} (he : e ∈ b.isometryGroup) (v : V) :
    e '' b.timeCone v = b.timeCone (e v) := by
  ext w
  obtain ⟨u, rfl⟩ := e.surjective w
  rw [e.injective.mem_set_image, mem_timeCone, mem_timeCone, isTimelike_iff, isTimelike_iff,
    mem_isometryGroup_iff.mp he u u, mem_isometryGroup_iff.mp he v u]

/-- For the action of the isometry group on the subsets of `V`, an isometry `g` maps the time
cone of `v` to the time cone of `g v`. -/
theorem smul_timeCone (g : b.isometryGroup) (v : V) :
    g • b.timeCone v = b.timeCone ((g : V ≃ₗ[ℝ] V) v) := by
  rw [← image_timeCone_of_mem_isometryGroup g.property, ← Set.image_smul]
  simp only [Subgroup.smul_def, LinearEquiv.smul_def]

/-- The *orthochronous subgroup* of a real bilinear form `b` for a vector `v`: the isometries of
`b` that map the time cone of `v` onto itself, that is the stabilizer of the time cone of `v` in
the isometry group. For a Lorentzian form and a causal `v` it has index two
(`LinearMap.BilinForm.IsLorentzian.index_orthochronousSubgroup`). -/
def orthochronousSubgroup (b : LinearMap.BilinForm ℝ V) (v : V) : Subgroup b.isometryGroup :=
  MulAction.stabilizer b.isometryGroup (b.timeCone v)

/-- The orthochronous subgroup is the stabilizer of the time cone of `v` in the isometry group. -/
theorem orthochronousSubgroup_eq_stabilizer (b : LinearMap.BilinForm ℝ V) (v : V) :
    b.orthochronousSubgroup v = MulAction.stabilizer b.isometryGroup (b.timeCone v) :=
  (rfl)

/-- An isometry `g` is orthochronous for `v` exactly when it maps the time cone of `v` onto
itself. -/
@[simp]
theorem mem_orthochronousSubgroup_iff {g : b.isometryGroup} :
    g ∈ b.orthochronousSubgroup v ↔ (g : V ≃ₗ[ℝ] V) '' b.timeCone v = b.timeCone v := by
  rw [orthochronousSubgroup_eq_stabilizer, MulAction.mem_stabilizer_iff, smul_timeCone,
    image_timeCone_of_mem_isometryGroup g.property]

/-- An isometry `g` is orthochronous for `v` exactly when the time cone of `g v` is the time cone
of `v`. -/
theorem mem_orthochronousSubgroup_iff_timeCone {g : b.isometryGroup} :
    g ∈ b.orthochronousSubgroup v ↔ b.timeCone ((g : V ≃ₗ[ℝ] V) v) = b.timeCone v := by
  rw [orthochronousSubgroup_eq_stabilizer, MulAction.mem_stabilizer_iff, smul_timeCone]

/-- Two vectors with the same time cone have the same orthochronous subgroup. -/
theorem orthochronousSubgroup_eq_of_timeCone_eq (h : b.timeCone w = b.timeCone v) :
    b.orthochronousSubgroup w = b.orthochronousSubgroup v := by
  ext g
  rw [mem_orthochronousSubgroup_iff, mem_orthochronousSubgroup_iff, h]

/-- The orthochronous subgroup for `-v` is the orthochronous subgroup for `v`: an isometry maps
the time cone of `v` onto itself exactly when it maps the time cone of `-v` onto itself. -/
@[simp]
theorem orthochronousSubgroup_neg (b : LinearMap.BilinForm ℝ V) (v : V) :
    b.orthochronousSubgroup (-v) = b.orthochronousSubgroup v := by
  ext g
  rw [mem_orthochronousSubgroup_iff_timeCone, mem_orthochronousSubgroup_iff_timeCone, map_neg,
    timeCone_neg, timeCone_neg, neg_inj]

/-- **The isometry `x ↦ -x` is not orthochronous.** It maps the time cone of `v` onto the time
cone of `-v`, which is disjoint from it. The hypothesis holds for a timelike `v`
(`LinearMap.BilinForm.mem_timeCone_self`), and for a causal `v` when `b` is Lorentzian
(`LinearMap.BilinForm.IsLorentzian.timeCone_nonempty`). -/
theorem neg_notMem_orthochronousSubgroup (hv : (b.timeCone v).Nonempty) :
    (⟨LinearEquiv.neg ℝ, b.neg_mem_isometryGroup⟩ : b.isometryGroup) ∉
      b.orthochronousSubgroup v := by
  rw [mem_orthochronousSubgroup_iff_timeCone, Subgroup.coe_mk, LinearEquiv.neg_apply]
  exact (timeCone_ne_timeCone_neg hv).symm

namespace IsLorentzian

/-- **The orthochronous subgroup does not depend on the causal vector.** For a Lorentzian form
and causal vectors `v` and `w`, the orthochronous subgroups for `w` and for `v` are equal. -/
theorem orthochronousSubgroup_eq (hb : b.IsLorentzian) (hv : b.IsCausal v) (hw : b.IsCausal w) :
    b.orthochronousSubgroup w = b.orthochronousSubgroup v := by
  rcases hb.timeCone_eq_or_eq_neg hw hv with h | h
  · exact orthochronousSubgroup_eq_of_timeCone_eq h
  · rw [orthochronousSubgroup_eq_of_timeCone_eq h, orthochronousSubgroup_neg]

/-- **An isometry maps a time cone onto itself or onto the opposite cone.** For a Lorentzian form
and a vector `v` with `b v v ≤ 0`, an isometry `e` maps the time cone of `v` onto the time cone of
`v` or onto the time cone of `-v`. -/
theorem image_timeCone_eq_or_eq_neg (hb : b.IsLorentzian) (hv : b v v ≤ 0)
    {e : V ≃ₗ[ℝ] V} (he : e ∈ b.isometryGroup) :
    e '' b.timeCone v = b.timeCone v ∨ e '' b.timeCone v = b.timeCone (-v) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact Or.inl (by rw [image_timeCone_of_mem_isometryGroup he, map_zero])
  replace hv : b.IsCausal v := isCausal_iff.mpr ⟨hv, hv0⟩
  rw [image_timeCone_of_mem_isometryGroup he]
  refine hb.timeCone_eq_or_eq_neg ?_ hv
  rw [isCausal_iff] at hv ⊢
  rw [mem_isometryGroup_iff.mp he]
  exact ⟨hv.1, (map_ne_zero_iff e e.injective).mpr hv.2⟩

/-- **The orthochronous criterion.** For a Lorentzian form and a timelike `v`, an isometry `g` is
orthochronous for `v` exactly when `b v (g v) < 0`. -/
theorem mem_orthochronousSubgroup_iff_apply_neg (hb : b.IsLorentzian) (hv : b.IsTimelike v)
    {g : b.isometryGroup} : g ∈ b.orthochronousSubgroup v ↔ b v ((g : V ≃ₗ[ℝ] V) v) < 0 := by
  have hgv : b.IsTimelike ((g : V ≃ₗ[ℝ] V) v) := by
    rw [isTimelike_iff, isometryGroup_map_app]
    exact isTimelike_iff.mp hv
  rw [mem_orthochronousSubgroup_iff_timeCone, hb.timeCone_eq_timeCone_iff hgv hv,
    hb.isSymm.eq]

/-- **The isometry group exchanges the two time cones.** For a Lorentzian form and a vector `v`
with `b v v ≤ 0`, the orbit of the time cone of `v` under the isometry group consists of the time
cones of `v` and of `-v`. -/
theorem orbit_timeCone (hb : b.IsLorentzian) (hv : b v v ≤ 0) :
    MulAction.orbit b.isometryGroup (b.timeCone v) = {b.timeCone v, b.timeCone (-v)} := by
  ext s
  rw [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    rw [smul_timeCone, ← image_timeCone_of_mem_isometryGroup g.property]
    exact hb.image_timeCone_eq_or_eq_neg hv g.property
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨⟨LinearEquiv.neg ℝ, b.neg_mem_isometryGroup⟩, ?_⟩
      rw [smul_timeCone, Subgroup.coe_mk, LinearEquiv.neg_apply]

/-- **The orthochronous isometries form a subgroup of index two.** For a Lorentzian form and a
causal `v`, the orthochronous subgroup for `v` has index two in the isometry group: it is the
stabilizer of the time cone of `v`, whose orbit consists of two distinct cones. -/
theorem index_orthochronousSubgroup (hb : b.IsLorentzian) (hv : b.IsCausal v) :
    (b.orthochronousSubgroup v).index = 2 := by
  rw [orthochronousSubgroup_eq_stabilizer, MulAction.index_stabilizer,
    hb.orbit_timeCone (isCausal_iff.mp hv).1]
  exact Set.ncard_pair (timeCone_ne_timeCone_neg (hb.timeCone_nonempty hv))

end IsLorentzian

end LinearMap.BilinForm
