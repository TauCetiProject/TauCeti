/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Similitude.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal

/-!
# The special similitude group scheme `GSO(q)`

Let `q` be a quadratic form on `R^{2n}`, `n ≥ 1`, which is split over a faithfully flat `R`-algebra
(`QuadraticForm.IsFlatLocallySplit`). The special similitude group scheme `GSO(q)` is the kernel of
the Dickson invariant of similitudes `GO(q) → ℤ/2ℤ` (`TauCeti.QuadraticSimilitude.dicksonMap`), a
closed normal subgroup scheme of `GO(q)`. Nothing is assumed of `2`.

It contains the scalars, and its intersection with `O(q)` is `SO(q)`. The determinant of a point
`(g, c)` of `GSO(q)` is `c^n`. If `2` is not a zero divisor in an `R`-algebra `A`, this condition
characterizes the points of `GSO(q)` with values in `A`; if `2 = 0` in `A`, every similitude over
`A` satisfies it. So `GSO(q)` is the closed subgroup scheme `det g = c^n` of `GO(q)` over the locus
where `2` is invertible, but not in general.

## Main definitions

* `TauCeti.QuadraticSimilitude.dicksonKernelHopfIdeal`: the Hopf ideal of `GSO(q)` in the coordinate
  Hopf algebra of `GO(q)`.
* `TauCeti.QuadraticSimilitude.dicksonKernelGroupScheme` and
  `TauCeti.QuadraticSimilitude.dicksonKernelInclusion`: the group scheme `GSO(q)` and its closed
  immersion into `GO(q)`.
* `TauCeti.QuadraticSimilitude.dicksonKernelPointsMulEquiv`: the points of `GSO(q)` with values in
  `A` are the similitudes with Dickson invariant `0`
  (`TauCeti.QuadraticSimilitude.dicksonKernelPointsSubgroup`).

## Main results

* `TauCeti.QuadraticSimilitude.mapDomain_orthogonalCoordinateMap_mem_iff`: `GSO(q) ∩ O(q) = SO(q)`.
* `TauCeti.QuadraticSimilitude.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_of_eq_scalar`:
  `GSO(q)` contains the scalars.
* `TauCeti.QuadraticSimilitude.det_eq_pow_of_mem_quotientPointsSubgroup_dicksonKernelHopfIdeal` and
  `TauCeti.QuadraticSimilitude.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff_det_eq_pow`:
  the determinant on `GSO(q)`, and the description by the determinant of the points of `GSO(q)` with
  values in an algebra in which `2` is not a zero divisor.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §§C.2 and C.3, for the Dickson invariant and
  the special orthogonal group scheme of a nondegenerate quadratic space of even rank.

The construction of the kernel and of its points follows the one of `SO(q)` in
`TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.SpecialOrthogonal`
(`TauCeti.QuadraticOrthogonal.dicksonKernelHopfIdeal`,
`TauCeti.QuadraticOrthogonal.dicksonKernelPointsMulEquiv`), with `O(q)` replaced by `GO(q)`.
-/

public section

open CategoryTheory Matrix WithConv
open QuadraticForm (IsFlatLocallySplit)

namespace TauCeti.QuadraticSimilitude

universe u w

local notation "τ" => (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsFlatLocallySplit q)

/-- **The Hopf ideal of `GSO(q)`**: the kernel Hopf ideal of the Dickson invariant of similitudes
`GO(q) → ℤ/2ℤ`, in the coordinate Hopf algebra of `GO(q)`. -/
noncomputable abbrev dicksonKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra R (2 * n) q) :=
  CommHopfAlgCat.kernelHopfIdeal (dicksonMap hq)

/-- The coordinate Hopf algebra of `GSO(q)`. -/
noncomputable abbrev dicksonKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra R (2 * n) q) (dicksonKernelHopfIdeal hq)

/-- **The special similitude group scheme `GSO(q)`** of a flat-locally split form of rank `2n ≥ 2`:
the kernel of the Dickson invariant of similitudes `GO(q) → ℤ/2ℤ`, a closed subgroup scheme of
`GO(q)`. -/
noncomputable abbrev dicksonKernelGroupScheme :=
  CommHopfAlgCat.kernelSpec (dicksonMap hq)

/-- **The inclusion `GSO(q) → GO(q)`**, a closed immersion of group schemes. -/
noncomputable def dicksonKernelInclusion :
    dicksonKernelGroupScheme hq ⟶ groupScheme R (2 * n) q :=
  CommHopfAlgCat.kernelSpecι (dicksonMap hq)

/-- The inclusion of `GSO(q)` is the kernel inclusion of the Dickson invariant of similitudes. -/
theorem dicksonKernelInclusion_def :
    dicksonKernelInclusion hq = CommHopfAlgCat.kernelSpecι (dicksonMap hq) :=
  (rfl)

/-- The inclusion of `GSO(q)` into `GO(q)` is a closed immersion. -/
instance isClosedImmersion_dicksonKernelInclusion :
    AlgebraicGeometry.IsClosedImmersion (dicksonKernelInclusion hq).hom.hom.left := by
  rw [dicksonKernelInclusion, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

variable {A : Type w} [CommRing A] [Algebra R A]
  (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) q) (CommAlgCat.of R A))

/-- **The points of `GSO(q)`**: a point of `GO(q)` with values in any `R`-algebra lies in the
subgroup cut out by the Hopf ideal of `GSO(q)` exactly when its Dickson invariant is `0`. -/
@[simp]
theorem mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      p.ofConv ((dicksonMap hq).hom
        (ConstantGroup.delta R (Multiplicative (ZMod 2)) (Multiplicative.ofAdd 1))) = 0 := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mapDomain_dicksonMap_eq_one_iff hq,
    BialgHom.mapDomain_apply]

/-- **`GSO(q) ∩ O(q) = SO(q)`**: a point `g` of `O(q)` with values in any `R`-algebra lies in
`GSO(q)`, as the similitude `(g, 1)`, exactly when it lies in `SO(q)`. -/
theorem mapDomain_orthogonalCoordinateMap_mem_iff
    (g : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q)
      (CommAlgCat.of R A)) :
    BialgHom.mapDomain (A := A) (orthogonalCoordinateMap R (2 * n) q).hom g ∈
        CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      g ∈ CommHopfAlgCat.quotientPointsSubgroup _ (QuadraticOrthogonal.dicksonKernelHopfIdeal hq)
        (CommAlgCat.of R A) := by
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff,
    QuadraticOrthogonal.mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff,
    BialgHom.mapDomain_apply_apply, ← dicksonMap_comp_orthogonalCoordinateMap hq,
    _root_.CommHopfAlgCat.comp_apply]

variable {p}

/-- **`GSO(q)` contains the scalars** `(s, s²)`. -/
theorem mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_of_eq_scalar {s : Aˣ}
    (hp : (pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ) =
      (GeneralLinearGroup.scalar (Fin (2 * n)) s, s ^ 2)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq)
      (CommAlgCat.of R A) := by
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff, ← mapDomain_dicksonMap_eq_one_iff hq]
  exact mapDomain_dicksonMap_eq_one_of_eq_scalar hq hp

/-- **The determinant on `GSO(q)`**: a point `(g, c)` of `GSO(q)`, for `q` of rank `2n`, has
`det g = c^n`. -/
theorem det_eq_pow_of_mem_quotientPointsSubgroup_dicksonKernelHopfIdeal
    (hp : p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq)
      (CommAlgCat.of R A)) :
    ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).1 :
        Matrix (Fin (2 * n)) (Fin (2 * n)) A).det =
      ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).2 : A) ^ n := by
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff] at hp
  rw [det_eq_pow_mul_one_sub_two_mul_dicksonMap_delta hq, hp, mul_zero, sub_zero, mul_one]

/-- **The points of `GSO(q)` with values in an algebra in which `2` is not a zero divisor** are the
similitudes `(g, c)` with `det g = c^n`. In particular this holds for the values in every
`R`-algebra in which `2` is invertible. -/
theorem mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff_det_eq_pow
    (h2 : IsLeftRegular (2 : A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) ↔
      ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).1 :
          Matrix (Fin (2 * n)) (Fin (2 * n)) A).det =
        ((pointsMulEquiv R (2 * n) q (A := A) p : GL (Fin (2 * n)) A × Aˣ).2 : A) ^ n := by
  refine ⟨det_eq_pow_of_mem_quotientPointsSubgroup_dicksonKernelHopfIdeal hq, fun h ↦ ?_⟩
  rw [mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff]
  rw [det_eq_pow_mul_one_sub_two_mul_dicksonMap_delta hq,
    ← Units.val_pow_eq_pow_val] at h
  have h1 := (Units.isUnit _).mul_left_cancel (h.trans (mul_one _).symm)
  exact h2 ((sub_eq_self.mp h1).trans (mul_zero 2).symm)

variable (A) in
/-- **The points of `GSO(q)` in `GO(q)(A)`**: the subgroup of the similitudes of `q_A` whose Dickson
invariant is `0`. -/
noncomputable def dicksonKernelPointsSubgroup : Subgroup (pointsSubgroup R (2 * n) q A) :=
  (CommHopfAlgCat.quotientPointsSubgroup _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A)).comap
    ((pointsMulEquiv R (2 * n) q (A := A)).symm : pointsSubgroup R (2 * n) q A →* _)

/-- A similitude lies in `GSO(q)` exactly when the Dickson invariant of its point is `0`. -/
@[simp]
theorem mem_dicksonKernelPointsSubgroup_iff (g : pointsSubgroup R (2 * n) q A) :
    g ∈ dicksonKernelPointsSubgroup hq A ↔
      ((pointsMulEquiv R (2 * n) q (A := A)).symm g).ofConv
        ((dicksonMap hq).hom (ConstantGroup.delta R (Multiplicative (ZMod 2)) τ)) = 0 := by
  rw [dicksonKernelPointsSubgroup, Subgroup.mem_comap]
  exact mem_quotientPointsSubgroup_dicksonKernelHopfIdeal_iff hq _

variable (A) in
/-- **The points of `GSO(q)`** with values in `A` are the similitudes of `q_A` with Dickson
invariant `0`. -/
noncomputable def dicksonKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := dicksonKernelCoordinateHopfAlgebra hq) (CommAlgCat.of R A) ≃*
      dicksonKernelPointsSubgroup hq A :=
  (CommHopfAlgCat.quotientPointsSubgroupIso _ (dicksonKernelHopfIdeal hq)
      (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq (pointsMulEquiv R (2 * n) q (A := A))
      (Subgroup.map_equiv_eq_comap_symm _ _))

/-- Under the points identifications, the inclusion of `GSO(q)` into `GO(q)` is the inclusion of the
similitudes with Dickson invariant `0`. -/
@[simp]
theorem coe_dicksonKernelPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := dicksonKernelCoordinateHopfAlgebra hq)
      (CommAlgCat.of R A)) :
    (dicksonKernelPointsMulEquiv hq A p : pointsSubgroup R (2 * n) q A) =
      pointsMulEquiv R (2 * n) q (A := A)
        (CommHopfAlgCat.quotientPointsHom _ (dicksonKernelHopfIdeal hq) (CommAlgCat.of R A) p) := by
  rw [dicksonKernelPointsMulEquiv, MulEquiv.trans_apply]
  refine (Subgroup.coe_congrOfMapEq_apply _ _ _).trans ?_
  -- The component isomorphism sends a quotient point to its image among the points of `GO(q)`.
  exact congrArg _
    (congrArg Subtype.val (CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply _ _ _ p))

end TauCeti.QuadraticSimilitude
