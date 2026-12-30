/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Scheme.Kernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.Basic

/-!
# The special orthogonal group scheme of the split form of even rank

Let `R` be a commutative ring, `n ≥ 1`, and `q_{2n}` the standard split form on `R^{2n}`
(`TauCeti.QuadraticForm.splitForm`). The special orthogonal group scheme of a nondegenerate
quadratic form of even rank `2n ≥ 2` is the kernel of its Dickson invariant. This file constructs
```text
SO(q_{2n}) = ker (D_q : O(q_{2n}) → ℤ/2ℤ)
```
as the kernel closed subgroup scheme (`TauCeti.CommHopfAlgCat.kernelSpec`) of the Dickson invariant
`TauCeti.QuadraticOrthogonal.splitDicksonMap`, a closed subgroup scheme of `O(q_{2n})`. Its points
with values in an `R`-algebra `A` are the orthogonal automorphisms of the split even space over `A`
with Dickson invariant `0` (`TauCeti.splitEvenDicksonKernel`). Nothing is assumed of `2`. Its
formation commutes with base change along every `R → S`, as for every flat-locally split form
(`TauCeti.QuadraticOrthogonal.dicksonKernelGroupSchemeBaseChangeIso`, in
`TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Dickson.BaseChange`).

Since `det = 1 - 2 D_q`, the points of `SO(q_{2n})` have determinant `1`
(`TauCeti.splitEvenDicksonKernel_le_specialOrthogonalGroup_subgroupOf`), and when multiplication by
`2` is injective they are exactly the points of determinant `1`
(`TauCeti.splitEvenDicksonKernel_eq_specialOrthogonalGroup_subgroupOf`). In characteristic two
`det` is trivial on `O(q_{2n})` but `D_q` is not: over `𝔽₂` the swap of the coordinates preserves
`q₂ = xy` and has determinant `1` and Dickson invariant `1`.

## Main definitions

* `TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal`: the Hopf ideal of `SO(q_{2n})` in the
  coordinate Hopf algebra of `O(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelGroupScheme` and
  `TauCeti.QuadraticOrthogonal.splitDicksonKernelInclusion`: the group scheme `SO(q_{2n})` and its
  closed immersion into `O(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelPointsMulEquiv`: the points of `SO(q_{2n})` with
  values in `A` are the orthogonal automorphisms of the split even space over `A` with Dickson
  invariant `0`.

## Main results

* `TauCeti.QuadraticOrthogonal.mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff`: a point
  of `O(q_{2n})` lies in `SO(q_{2n})` exactly when its Dickson invariant is `0`.
* `TauCeti.QuadraticOrthogonal.splitDicksonKernelHopfIdeal_toIdeal_le_ker_of_dickson_eq_zero`: a
  homomorphism to `ker(det) ⊆ O(q_{2n})` whose generic point has Dickson invariant `0` lands in
  `SO(q_{2n})`.
* `TauCeti.QuadraticOrthogonal.pointsMulEquiv_quotientPointsHom_mem_detKernelPointsSubgroup`: the
  matrix of a point of `SO(q_{2n})` lies in `ker(det) ⊆ O(q_{2n})`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: the definition (C.2.2) of `D_q` on p. 313, and
  Definition C.2.10 (p. 317), `SO(q) = ker D_q` in even rank.
-/

public section

open CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.QuadraticOrthogonal

universe u w

/-! ### The group scheme -/

section GroupScheme

variable (R : Type u) [CommRing R] (n : ℕ) [NeZero n]

/-- **The Hopf ideal of `SO(q_{2n})`**: the kernel Hopf ideal of the Dickson invariant
`D_q : O(q_{2n}) → ℤ/2ℤ`, in the coordinate Hopf algebra of `O(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelHopfIdeal :
    HopfIdeal R (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) :=
  CommHopfAlgCat.kernelHopfIdeal (splitDicksonMap R n)

/-- The coordinate Hopf algebra of `SO(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
    (splitDicksonKernelHopfIdeal R n)

/-- **The special orthogonal group scheme `SO(q_{2n})`** of the split form of rank `2n ≥ 2`: the
kernel of the Dickson invariant `D_q : O(q_{2n}) → ℤ/2ℤ`, a closed subgroup scheme of
`O(q_{2n})`. -/
noncomputable abbrev splitDicksonKernelGroupScheme :=
  CommHopfAlgCat.kernelSpec (splitDicksonMap R n)

/-- The closed-subgroup inclusion of `SO(q_{2n})` into `O(q_{2n})`. -/
noncomputable def splitDicksonKernelInclusion :
    splitDicksonKernelGroupScheme R n ⟶ groupScheme R (2 * n) (splitForm R (2 * n)) :=
  CommHopfAlgCat.kernelSpecι (splitDicksonMap R n)

/-- The inclusion of `SO(q_{2n})` into `O(q_{2n})` is the inclusion of the kernel of the Dickson
invariant, so the API of `TauCeti.CommHopfAlgCat.kernelSpecι` applies to it. -/
theorem splitDicksonKernelInclusion_def :
    splitDicksonKernelInclusion R n = CommHopfAlgCat.kernelSpecι (splitDicksonMap R n) :=
  (rfl)

/-- The inclusion of `SO(q_{2n})` into `O(q_{2n})` is a closed immersion. -/
instance isClosedImmersion_splitDicksonKernelInclusion :
    AlgebraicGeometry.IsClosedImmersion (splitDicksonKernelInclusion R n).hom.hom.left := by
  rw [splitDicksonKernelInclusion, CommHopfAlgCat.kernelSpecι_def]
  infer_instance

end GroupScheme

/-! ### Points -/

section Points

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] {A : Type w} [CommRing A] [Algebra R A]

/-- **The points of `SO(q_{2n})` among those of `O(q_{2n})`**: a point of `O(q_{2n})` with values in
an `R`-algebra lies in the subgroup cut out by the Hopf ideal of `SO(q_{2n})` exactly when the
Dickson invariant of its orthogonal automorphism of the split even space is `0`. -/
@[simp]
theorem mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)))
      (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A) ↔
      splitEvenDickson (splitPointsMulEquiv R n A p) = 0 := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mapDomain_splitDicksonMap_eq_one_iff,
    BialgHom.mapDomain_apply]

/-- **Homomorphisms to `ker(det) ⊆ O(q_{2n})` that land in `SO(q_{2n})`**: let `f` be the coordinate
morphism of a homomorphism from an affine group to `ker(det) ⊆ O(q_{2n})`. If the point of
`O(q_{2n})` with the matrix of its generic point has Dickson invariant `0`, then the Hopf ideal of
`SO(q_{2n})` vanishes on that affine group. -/
theorem splitDicksonKernelHopfIdeal_toIdeal_le_ker_of_dickson_eq_zero
    {K : _root_.CommHopfAlgCat.{u} R}
    (f : detKernelCoordinateHopfAlgebra R (2 * n) (splitForm R (2 * n)) ⟶ K)
    (hf : ∀ p : HopfAlgebra.points (R := R)
        (H := coordinateHopfAlgebra R (2 * n) (splitForm R (2 * n))) (CommAlgCat.of R K),
      (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) K p : GL (Fin (2 * n)) K) =
          GeneralLinear.pointToGeneralLinear (2 * n)
            (toConv (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R (2 * n))
              (detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫ f).hom.toAlgHom) →
        splitEvenDickson (splitPointsMulEquiv R n K p) = 0) :
    (splitDicksonKernelHopfIdeal R n).toIdeal ≤
      RingHom.ker (CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
        (definingHopfIdeal_le_detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫
          f).hom.toAlgHom.toRingHom := by
  set g := CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R (2 * n))
    (definingHopfIdeal_le_detKernelHopfIdeal R (2 * n) (splitForm R (2 * n))) ≫ f
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _
    (CommAlgCat.of R K) (toConv g.hom.toAlgHom)).mp ?_
  refine (mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff _).mpr (hf _ ?_)
  -- Evaluate the point maps at the identity point of `K`.
  have hquot := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (definingHopfIdeal R (2 * n) (splitForm R (2 * n))) g _
    (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc _ _ _)
    (CommAlgCat.of R K) (toConv (AlgHom.id R _))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply g, AlgHom.id_comp, AlgHom.id_comp] at hquot
  rw [← pointsMulEquiv_coe, ← hquot, GeneralLinear.pointsMulEquiv_apply]

variable (R n A) in
/-- The points of `O(q_{2n})` cut out by the Hopf ideal of `SO(q_{2n})` are, as orthogonal
automorphisms of the split even space, the kernel of the Dickson invariant. -/
theorem map_splitPointsMulEquiv_quotientPointsSubgroup :
    (CommHopfAlgCat.quotientPointsSubgroup _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A)).map (splitPointsMulEquiv R n A : _ →* _) =
      splitEvenDicksonKernel A n := by
  ext g
  simp [Subgroup.map_equiv_eq_comap_symm,
    mem_quotientPointsSubgroup_splitDicksonKernelHopfIdeal_iff (A := A)]

variable (R n A) in
/-- **The points of `SO(q_{2n})`**: a point with values in an `R`-algebra `A` is an orthogonal
automorphism of the split even space over `A` with Dickson invariant `0`. -/
noncomputable def splitDicksonKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := splitDicksonKernelCoordinateHopfAlgebra R n)
        (CommAlgCat.of R A) ≃*
      splitEvenDicksonKernel A n :=
  (CommHopfAlgCat.quotientPointsSubgroupIso _ (splitDicksonKernelHopfIdeal R n)
      (CommAlgCat.of R A)).groupIsoToMulEquiv.trans
    (Subgroup.congrOfMapEq (splitPointsMulEquiv R n A)
      (map_splitPointsMulEquiv_quotientPointsSubgroup R n A))

/-- Under the points identifications, the inclusion of `SO(q_{2n})` into `O(q_{2n})` is the
inclusion of the kernel of the Dickson invariant into the orthogonal group. -/
@[simp]
theorem coe_splitDicksonKernelPointsMulEquiv
    (p : HopfAlgebra.points (R := R) (H := splitDicksonKernelCoordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    (splitDicksonKernelPointsMulEquiv R n A p :
        QuadraticMap.orthogonalGroup (splitEvenForm A n)) =
      splitPointsMulEquiv R n A
        (CommHopfAlgCat.quotientPointsHom _ (splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) := by
  simp only [splitDicksonKernelPointsMulEquiv, MulEquiv.trans_apply,
    Subgroup.coe_congrOfMapEq_apply]
  -- The component isomorphism sends a quotient point to its image among the points of `O(q_{2n})`.
  exact congrArg _
    (congrArg Subtype.val (CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply _ _ _ p))

/-- **The matrix of a point of `SO(q_{2n})` has determinant one and preserves `q_{2n}`**: it lies in
`ker(det) ⊆ O(q_{2n})`. -/
theorem pointsMulEquiv_quotientPointsHom_mem_detKernelPointsSubgroup
    (p : HopfAlgebra.points (R := R) (H := splitDicksonKernelCoordinateHopfAlgebra R n)
      (CommAlgCat.of R A)) :
    (pointsMulEquiv R (2 * n) (splitForm R (2 * n)) A
        (CommHopfAlgCat.quotientPointsHom _ (splitDicksonKernelHopfIdeal R n)
          (CommAlgCat.of R A) p) : GL (Fin (2 * n)) A) ∈
      detKernelPointsSubgroup R (2 * n) (splitForm R (2 * n)) A := by
  have h0 : splitEvenDickson (splitPointsMulEquiv R n A
      (CommHopfAlgCat.quotientPointsHom _ (splitDicksonKernelHopfIdeal R n)
        (CommAlgCat.of R A) p)) = 0 := by
    rw [← coe_splitDicksonKernelPointsMulEquiv]
    exact mem_splitEvenDicksonKernel.mp (Subtype.property _)
  refine (mem_detKernelPointsSubgroup_iff _).mpr ⟨Subtype.property _, ?_⟩
  rw [det_pointsMulEquiv_eq_det_splitPointsMulEquiv, det_eq_one_sub_two_mul_splitEvenDickson, h0,
    mul_zero, sub_zero]

end Points

end TauCeti.QuadraticOrthogonal
