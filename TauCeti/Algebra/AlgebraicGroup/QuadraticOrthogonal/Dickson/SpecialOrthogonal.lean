/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Descent
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Kernel

/-!
# The special orthogonal group scheme of a flat-locally split form of even rank

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is isometric to the standard split form over
a faithfully flat `R`-algebra (`QuadraticForm.IsFlatLocallySplit`). These are the nondegenerate
forms (`QuadraticForm.isFlatLocallySplit_iff_isDiscrNondegenerate`, in
`TauCeti.LinearAlgebra.QuadraticForm.EtaleNormalForm`). The special orthogonal group scheme of `q`
is the kernel of the Dickson invariant,
```text
SO(q) = ker (D_q : O(q) → ℤ/2ℤ),
```
a closed subgroup scheme of `O(q)`. In characteristic two the determinant is trivial on `O(q)`,
so its kernel is all of `O(q)`, which is larger than `SO(q)`. On points with values in an algebra
in which `2` is not a zero divisor, `SO(q)` is the kernel of the determinant
(`TauCeti.QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff_det_eq_one`).

## Main definitions

* `TauCeti.QuadraticOrthogonal.dicksonKernelHopfIdeal`: the Hopf ideal of `SO(q)` in the coordinate
  Hopf algebra of `O(q)`.
* `TauCeti.QuadraticOrthogonal.dicksonKernelGroupScheme` and
  `TauCeti.QuadraticOrthogonal.dicksonKernelInclusion`: the group scheme `SO(q)` and its closed
  immersion into `O(q)`.
* `TauCeti.QuadraticOrthogonal.dicksonKernelPointsMulEquiv`: the points of `SO(q)` with values in
  `A` are the points of `O(q)` with Dickson invariant `0`
  (`TauCeti.QuadraticOrthogonal.dicksonKernelPointsSubgroup`).

## Main results

* `TauCeti.QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff`: a point of
  `O(q)` lies in `SO(q)` exactly when its Dickson invariant is `0`.
* `QuadraticForm.IsSplitting.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff`:
  if `P` splits `q` over `A`, a point `g` lies in `SO(q)` exactly when `P g P⁻¹` lies in the special
  orthogonal group of the split form.
* `TauCeti.QuadraticOrthogonal.dicksonKernelHopfIdeal_splitForm`: for the split form, the Hopf
  ideal of `SO(q)` is `TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the special orthogonal group
  scheme of a nondegenerate quadratic space of even rank as the kernel of the Dickson invariant.
-/

public section

open CategoryTheory Matrix
open QuadraticForm (IsFlatLocallySplit IsSplitting)
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q)

/-- **The Hopf ideal of `SO(q)`**: the kernel Hopf ideal of the Dickson invariant
`D_q : O(q) → ℤ/2ℤ`, in the coordinate Hopf algebra of `O(q)`. -/
noncomputable abbrev dicksonKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra R (2 * n) q) :=
  CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq)

/-- The coordinate Hopf algebra of `SO(q)`. -/
noncomputable abbrev dicksonKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra R (2 * n) q) (dicksonKernelHopfIdeal hq)

/-- **The special orthogonal group scheme `SO(q)`** of a flat-locally split form of rank `2n ≥ 2`:
the kernel of the Dickson invariant `D_q : O(q) → ℤ/2ℤ`, a closed subgroup scheme of `O(q)`. -/
noncomputable abbrev dicksonKernelGroupScheme :=
  CommHopfAlgCat.kernelSpec (dicksonMap hq)

/-- The closed-subgroup inclusion of `SO(q)` into `O(q)`. -/
noncomputable def dicksonKernelInclusion :
    dicksonKernelGroupScheme hq ⟶ groupScheme R (2 * n) q :=
  CommHopfAlgCat.kernelSpecι (dicksonMap hq)

/-- The inclusion of `SO(q)` into `O(q)` is the inclusion of the kernel of the Dickson invariant, so
the API of `TauCeti.CommHopfAlgCat.kernelSpecι` applies to it. -/
theorem dicksonKernelInclusion_def :
    dicksonKernelInclusion hq = CommHopfAlgCat.kernelSpecι (dicksonMap hq) :=
  (rfl)

/-- The inclusion of `SO(q)` into `O(q)` is a closed immersion. -/
instance isClosedImmersion_dicksonKernelInclusion :
    AlgebraicGeometry.IsClosedImmersion (dicksonKernelInclusion hq).hom.hom.left := by
  rw [dicksonKernelInclusion, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

/-- For the split form, the Hopf ideal of `SO(q)` is
`TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal`. -/
theorem dicksonKernelHopfIdeal_splitForm (h : IsFlatLocallySplit (splitForm R (2 * n))) :
    dicksonKernelHopfIdeal h = splitDicksonKernelHopfIdeal R n := by
  rw [dicksonKernelHopfIdeal, dicksonMap_splitForm]

section Points

variable {A : Type w} [CommRing A] [Algebra R A]
  (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A))

/-- **The points of `SO(q)` among those of `O(q)`**: a point of `O(q)` with values in an `R`-algebra
lies in the subgroup cut out by the Hopf ideal of `SO(q)` exactly when its Dickson invariant is
`0`. -/
@[simp]
theorem mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      p.ofConv ((dicksonMap hq).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 0 := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mapDomain_dicksonMap_eq_one_iff hq,
    BialgHom.mapDomain_apply]

variable {p} in
/-- **`SO(q)` over an algebra which splits `q`**: if `P` splits `q` over `A`, a point `g` of `O(q)`
lies in `SO(q)` exactly when `P g P⁻¹` lies in the special orthogonal group of the split form. -/
theorem _root_.QuadraticForm.IsSplitting.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff
    {P : GL (Fin (2 * n)) A} (hP : IsSplitting q P) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      splitConj hP p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A) := by
  rw [QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff,
    mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff,
    dicksonMap_delta_eq_splitEvenDickson hq hP]

variable (A) in
/-- **The points of `SO(q)` in `O(q)(A)`**: the subgroup of the matrices of points of `O(q)` with
values in `A` whose Dickson invariant is `0`. -/
noncomputable def dicksonKernelPointsSubgroup : Subgroup (pointsSubgroup R (2 * n) q A) :=
  (CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A)).comap
    ((pointsMulEquiv R (2 * n) q A).symm : pointsSubgroup R (2 * n) q A →* _)

/-- A matrix of a point of `O(q)` lies in `SO(q)` exactly when the Dickson invariant of the point
is `0`. -/
@[simp]
theorem mem_dicksonKernelPointsSubgroup_iff (g : pointsSubgroup R (2 * n) q A) :
    g ∈ dicksonKernelPointsSubgroup hq A ↔
      ((pointsMulEquiv R (2 * n) q A).symm g).ofConv ((dicksonMap hq).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 0 := by
  rw [dicksonKernelPointsSubgroup, Subgroup.mem_comap, MonoidHom.coe_ofClass,
    mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff]

variable (A) in
/-- **The points of `SO(q)`**: a point with values in an `R`-algebra `A` is a point of `O(q)` with
Dickson invariant `0`. -/
noncomputable def dicksonKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := dicksonKernelCoordinateHopfAlgebra hq) (CommAlgCat.of R A) ≃*
      dicksonKernelPointsSubgroup hq A :=
  (CommHopfAlgCat.quotientPointsSubgroupIso _ (dicksonKernelHopfIdeal hq)
      (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq (pointsMulEquiv R (2 * n) q A) (Subgroup.map_equiv_eq_comap_symm _ _))

/-- Under the points identifications, the inclusion of `SO(q)` into `O(q)` is the inclusion of the
points with Dickson invariant `0`. -/
@[simp]
theorem coe_dicksonKernelPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := dicksonKernelCoordinateHopfAlgebra hq)
      (CommAlgCat.of R A)) :
    (dicksonKernelPointsMulEquiv hq A p : pointsSubgroup R (2 * n) q A) =
      pointsMulEquiv R (2 * n) q A
        (CommHopfAlgCat.quotientPointsHom _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) p) := by
  rw [dicksonKernelPointsMulEquiv, MulEquiv.trans_apply]
  refine (Subgroup.coe_congrOfMapEq_apply _ _ _).trans ?_
  -- The component isomorphism sends a quotient point to its image among the points of `O(q)`.
  exact congrArg _
    (congrArg Subtype.val (CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply _ _ _ p))

/-- **`SO(q)` has determinant one.** -/
theorem det_eq_one_of_mem_quotientPointsSubgroup_dicksonKernelHopfIdeal
    (hp : p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq)
      (CommAlgCat.of R A)) :
    ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
      Matrix (Fin (2 * n)) (Fin (2 * n)) A).det = 1 := by
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff] at hp
  rw [det_eq_one_sub_two_mul_dicksonMap_delta hq, hp, mul_zero, sub_zero]

/-- **Where `2` is not a zero divisor, `SO(q)` is the kernel of the determinant on `O(q)`.** -/
theorem mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff_det_eq_one
    (h2 : IsLeftRegular (2 : A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      ((pointsMulEquiv R (2 * n) q A p : GL (Fin (2 * n)) A) :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det = 1 := by
  refine ⟨det_eq_one_of_mem_quotientPointsSubgroup_dicksonKernelHopfIdeal hq p, fun h ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff]
  rw [det_eq_one_sub_two_mul_dicksonMap_delta hq, sub_eq_self] at h
  exact h2 (h.trans (mul_zero 2).symm)

end Points

end TauCeti.QuadraticOrthogonal
