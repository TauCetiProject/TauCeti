/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Singular points of a quadratic map

Let `Q` be a quadratic map on a vector space `V` over a field `K`. A point `[v]` of the projective
space `ℙ K V` is **singular** for `Q` when `Q v = 0`. Because `Q (a • v) = (a * a) • Q v`, this
does not depend on the representative `v`. The singular points form the projective quadric of
`Q`. Classically, the orthogonal groups of positive Witt index are studied through their action
on this quadric, and Iwasawa's simplicity criterion is applied to it.

An isometry of `Q` maps singular points to singular points, so the singular points are an
invariant subset for every group of isometries. Since the groups of interest (the orthogonal
group, the special orthogonal group, the elementary orthogonal group) are all subgroups of
`V ≃ₗ[K] V`, the invariant subset is stated for an arbitrary subgroup of the orthogonal group.

**The kernel of the action.** Let `Q` be a quadratic form whose polar form `B = polar Q` is
nondegenerate, and suppose that `Q` vanishes on a plane `⟨e, e'⟩`. Then a linear map `g` that
maps every singular vector into its own line is a scalar
(`QuadraticMap.exists_forall_apply_eq_smul_of_forall_mem_span`). Consequently, in any group of
isometries the elements fixing every singular point are central
(`QuadraticMap.mem_center_of_forall_smul_eq`); this is the hypothesis on the kernel of the action
in Iwasawa's criterion for a central quotient.

The proof has two steps. If `u` and `v` are singular, orthogonal and linearly independent, then
`u + v` is singular, and comparing `g (u + v)` with `g u + g v` shows that `g` has the same
eigenvalue on `u` and on `v`. Any nonzero singular vector is joined to `e` by at most two such
steps (`QuadraticMap.IsTotallyIsotropic.singular_induction`), so `g` has one eigenvalue `a` on all
singular vectors. Finally the singular vectors span: if `B x e ≠ 0`, then
`x - (Q x / B x e) • e` is singular, so `g x = a • x`; and a vector orthogonal to `e` is a
difference of two vectors that are not.

## Main definitions

* `QuadraticMap.singularPoints Q`: the set of singular points of `Q` in `ℙ K V`.
* `QuadraticMap.singularPointsSubMulAction`: the singular points as an invariant subset for a
  subgroup of the orthogonal group of `Q`.
* `QuadraticMap.singularPointsSubMulAction.mk`: the singular point `[v]` of a nonzero singular
  vector `v`, as an element of the invariant subset.

## Main results

* `QuadraticMap.mk_mem_singularPoints_iff`: the point `[v]` is singular exactly when `Q v = 0`.
* `QuadraticMap.smul_mem_singularPoints_iff`: an isometry preserves and reflects singularity of
  points.
* `QuadraticMap.polar_rep_mk_eq_zero_iff`: orthogonality to the chosen representative of the
  point `[w]` is orthogonality to `w`.
* `QuadraticMap.exists_forall_apply_eq_smul_of_forall_mem_span`: a linear map preserving every
  singular line is a scalar.
* `QuadraticMap.mem_center_of_forall_smul_eq`: an element of a group of isometries that fixes
  every singular point is central.

## References

* D. E. Taylor, *The Geometry of the Classical Groups* (1992), Chapter 11.
-/

public section

open TauCeti.QuadraticMap
open scoped LinearAlgebra.Projectivization

namespace QuadraticMap

section Points

variable {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommMonoid N] [Module K N]
  {Q : QuadraticMap K V N}

/-- Whether the chosen representative of the point `[v]` is singular does not depend on the
choice: it is singular exactly when `v` is. -/
theorem map_rep_mk_eq_zero_iff {v : V} (hv : v ≠ 0) :
    Q (Projectivization.mk K v hv).rep = 0 ↔ Q v = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  rw [← ha, Units.smul_def, QuadraticMap.map_smul]
  exact (a.isUnit.mul a.isUnit).smul_eq_zero

variable (Q) in
/-- **The singular points** of a quadratic map `Q`: the points `[v]` of projective space with
`Q v = 0`. Singularity does not depend on the representative `v`
(`QuadraticMap.mk_mem_singularPoints_iff`). -/
def singularPoints : Set (ℙ K V) :=
  {p | Q p.rep = 0}

/-- A point is singular exactly when its chosen representative is a singular vector. -/
theorem mem_singularPoints_iff {p : ℙ K V} : p ∈ Q.singularPoints ↔ Q p.rep = 0 :=
  Iff.rfl

/-- **Singularity of a point is singularity of any representative**: the point `[v]` is singular
exactly when `Q v = 0`. -/
@[simp]
theorem mk_mem_singularPoints_iff {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ Q.singularPoints ↔ Q v = 0 :=
  map_rep_mk_eq_zero_iff hv

/-- An isometry of `Q` preserves and reflects singularity of points. -/
theorem smul_mem_singularPoints_iff {g : V ≃ₗ[K] V} (hg : g ∈ orthogonalGroup Q) {p : ℙ K V} :
    g • p ∈ Q.singularPoints ↔ p ∈ Q.singularPoints := by
  induction p using Projectivization.ind with | h v hv => ?_
  rw [Projectivization.smul_mk, mk_mem_singularPoints_iff, mk_mem_singularPoints_iff,
    LinearEquiv.smul_def, map_app_of_mem_orthogonalGroup hg]

/-- **The singular points as an invariant subset**: for a subgroup `H` of the orthogonal group of
`Q`, the singular points of `Q` form a sub-`MulAction` of the action of `H` on projective
space. -/
def singularPointsSubMulAction {H : Subgroup (V ≃ₗ[K] V)} (hH : H ≤ orthogonalGroup Q) :
    SubMulAction H (ℙ K V) where
  carrier := Q.singularPoints
  smul_mem' g _ hp := (smul_mem_singularPoints_iff (hH g.property)).mpr hp

section SubMulAction

variable {H : Subgroup (V ≃ₗ[K] V)} (hH : H ≤ orthogonalGroup Q)

/-- The carrier of the invariant subset of singular points is the set of singular points. -/
@[simp]
theorem coe_singularPointsSubMulAction :
    (singularPointsSubMulAction hH : Set (ℙ K V)) = Q.singularPoints :=
  (rfl)

/-- Membership in the invariant subset of singular points is singularity. -/
@[simp]
theorem mem_singularPointsSubMulAction_iff {p : ℙ K V} :
    p ∈ singularPointsSubMulAction hH ↔ p ∈ Q.singularPoints :=
  Iff.rfl

variable {hH} in
/-- The chosen representative of a singular point is a singular vector. -/
theorem map_rep_eq_zero (p : singularPointsSubMulAction hH) : Q (p : ℙ K V).rep = 0 :=
  mem_singularPoints_iff.mp p.property

variable {hH} in
/-- The chosen representative of a singular point does not lie on the line spanned by the chosen
representative of a different singular point. -/
theorem rep_notMem_span_rep_of_ne {p q : singularPointsSubMulAction hH} (h : p ≠ q) :
    (p : ℙ K V).rep ∉ K ∙ (q : ℙ K V).rep :=
  fun hmem => h (Subtype.ext (Projectivization.rep_mem_span_rep_iff.mp hmem))

/-- **The singular point of a singular vector**: the point `[v]` of a nonzero vector `v` with
`Q v = 0`, as an element of the invariant subset of singular points. -/
def singularPointsSubMulAction.mk {v : V} (hv : v ≠ 0) (hQv : Q v = 0) :
    singularPointsSubMulAction hH :=
  ⟨Projectivization.mk K v hv, (mk_mem_singularPoints_iff hv).mpr hQv⟩

/-- The singular point of a nonzero singular vector `v` is the point `[v]` of projective space. -/
@[simp]
theorem singularPointsSubMulAction.coe_mk {v : V} (hv : v ≠ 0) (hQv : Q v = 0) :
    (singularPointsSubMulAction.mk hH hv hQv : ℙ K V) = Projectivization.mk K v hv :=
  (rfl)

end SubMulAction

end Points

section Polar

variable {K V N : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup N] [Module K N]
  {Q : QuadraticMap K V N}

/-- Whether a vector is orthogonal to the chosen representative of the point `[w]` does not depend
on the choice: it is orthogonal to the representative exactly when it is orthogonal to `w`. -/
@[simp]
theorem polar_rep_mk_eq_zero_iff {v w : V} (hw : w ≠ 0) :
    polar Q v (Projectivization.mk K w hw).rep = 0 ↔ polar Q v w = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K w hw
  rw [← ha, Units.smul_def, polar_smul_right]
  exact a.isUnit.smul_eq_zero

end Polar

section Kernel

/-! ### Automorphisms fixing every singular point -/

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

/-- If a linear map preserves every singular line, then it has the same eigenvalue on two
linearly independent orthogonal singular vectors, because their sum is singular too. -/
private theorem eq_of_apply_eq_smul_of_polar_eq_zero {g : V →ₗ[K] V}
    (hg : ∀ u, Q u = 0 → g u ∈ K ∙ u) {u v : V} (hu : Q u = 0) (hv : Q v = 0)
    (huv : polar Q u v = 0) (hli : LinearIndependent K ![u, v]) {a b : K} (hgu : g u = a • u)
    (hgv : g v = b • v) : a = b := by
  have huv' : Q (u + v) = 0 := by rw [QuadraticMap.map_add Q, hu, hv, huv, add_zero, add_zero]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hg _ huv')
  rw [map_add, hgu, hgv] at hc
  have h := LinearIndependent.pair_iff.mp hli (c - a) (c - b)
    (by linear_combination (norm := module) hc)
  exact (sub_eq_zero.mp h.1).symm.trans (sub_eq_zero.mp h.2)

/-- **A linear map preserving every singular line is a scalar.** Let the polar form of `Q` be
nondegenerate, and let `Q` vanish on a subspace of dimension at least two. If a linear map `g`
maps every singular vector `u` into its line `K ∙ u`, then `g` is the multiplication by a
scalar. -/
theorem exists_forall_apply_eq_smul_of_forall_mem_span (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) (hW₂ : 2 ≤ Module.finrank K W)
    {g : V →ₗ[K] V} (hg : ∀ u, Q u = 0 → g u ∈ K ∙ u) : ∃ a : K, ∀ x, g x = a • x := by
  -- Choose two linearly independent vectors `e`, `e'` of `W`.
  obtain ⟨e, he, e', he', hli⟩ := Submodule.exists_linearIndependent_pair_of_two_le_finrank hW₂
  have he₀ : e ≠ 0 := hli.ne_zero 0
  have hQe : Q e = 0 := hW.apply_eq_zero he
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hg e hQe)
  -- The eigenvalue `a` of `e` propagates to every singular vector.
  have hsing {u : V} (hu : Q u = 0) : g u = a • u := by
    rcases eq_or_ne u 0 with rfl | hu₀
    · rw [map_zero, smul_zero]
    refine hW.singular_induction (P := fun u => g u = a • u) he he' hli ha.symm
      (fun {x y} hx hy hxy hxyli hgx => ?_) hu hu₀
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hg y hy)
    rw [← hb, eq_of_apply_eq_smul_of_polar_eq_zero hg hx hy hxy hxyli hgx hb.symm]
  refine ⟨a, ?_⟩
  -- A vector `x` not orthogonal to `e` is a combination of `e` and a singular vector.
  have hne {x : V} (hx : polar Q x e ≠ 0) : g x = a • x := by
    have hs : Q (x + -(Q x / polar Q x e) • e) = 0 := by
      rw [QuadraticMap.map_add Q]
      simp [QuadraticMap.map_smul, hQe, polar_smul_right, div_mul_cancel₀ _ hx]
    have h := hsing hs
    rw [map_add, map_smul, ← ha] at h
    linear_combination (norm := module) h
  intro x
  by_cases hx : polar Q x e = 0
  · -- If `x` is orthogonal to `e`, add to it a vector `y` that is not.
    obtain ⟨y, hy⟩ : ∃ y, polar Q y e ≠ 0 := by
      by_contra! h
      exact he₀ (hQ.1 e fun y => by simpa [polar_comm] using h y)
    have hxy : polar Q (x + y) e ≠ 0 := by rwa [polar_add_left, hx, zero_add]
    have h := hne hxy
    rw [map_add, hne hy, smul_add] at h
    exact add_right_cancel h
  · exact hne hx

/-- **A linear automorphism fixing every singular point is a scalar.** Let the polar form of `Q`
be nondegenerate, and let `Q` vanish on a subspace of dimension at least two. If a linear
automorphism fixes every singular point of `Q`, then it is the multiplication by a scalar. -/
theorem exists_forall_apply_eq_smul_of_forall_smul_eq (hQ : (polarBilin Q).Nondegenerate)
    {W : Submodule K V} (hW : Q.IsTotallyIsotropic W) (hW₂ : 2 ≤ Module.finrank K W)
    {g : V ≃ₗ[K] V} (hg : ∀ p ∈ Q.singularPoints, g • p = p) : ∃ a : K, ∀ x, g x = a • x := by
  refine exists_forall_apply_eq_smul_of_forall_mem_span (g := g.toLinearMap) hQ hW hW₂
    fun u hu => ?_
  rcases eq_or_ne u 0 with rfl | hu₀
  · simp
  have h := hg (Projectivization.mk K u hu₀) ((mk_mem_singularPoints_iff hu₀).mpr hu)
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at h
  exact Submodule.mem_span_singleton.mpr h

/-- **The kernel of the action on singular points is central.** Let the polar form of `Q` be
nondegenerate, let `Q` vanish on a subspace of dimension at least two, and let `H` be a group of
isometries of `Q`. An element of `H` fixing every singular point of `Q` is a scalar, so it lies
in the centre of `H`. -/
theorem mem_center_of_forall_smul_eq (hQ : (polarBilin Q).Nondegenerate) {W : Submodule K V}
    (hW : Q.IsTotallyIsotropic W) (hW₂ : 2 ≤ Module.finrank K W) {H : Subgroup (V ≃ₗ[K] V)}
    (hH : H ≤ orthogonalGroup Q) {g : H} (hg : ∀ p : singularPointsSubMulAction hH, g • p = p) :
    g ∈ Subgroup.center H := by
  obtain ⟨a, ha⟩ := exists_forall_apply_eq_smul_of_forall_smul_eq (g := (g : V ≃ₗ[K] V)) hQ hW
    hW₂ fun p hp => congrArg Subtype.val (hg ⟨p, (mem_singularPointsSubMulAction_iff hH).mpr hp⟩)
  refine Subgroup.mem_center_iff.mpr fun h => Subtype.ext (LinearEquiv.ext fun x => ?_)
  simp only [Subgroup.coe_mul, mul_apply_eq_comp, ha, map_smul]

end Kernel

end QuadraticMap
