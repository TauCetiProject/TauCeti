/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Dickson
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar.Spin
public import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm

/-!
# The kernel of `Spin(q) ⟶ SO(q)` is `μ₂`

Let `q` be a nondegenerate quadratic form on `R^n`, over any commutative ring `R`. This file shows
that the scalars `μ₂ ⟶ Spin(q)` (`TauCeti.GeneralSpin.spinScalar`) are an isomorphism onto the
kernel of the action `ρ` of `Spin(q)` on the vectors. This is the exactness on the left of
`1 → μ₂ → Spin(q) → SO(q) → 1`. It holds in every rank and with no assumption on `2`; in
characteristic two the kernel is not reduced.

The action is given with each of its three targets: the orthogonal group `O(q)`, the kernel of the
determinant on `O(q)`, which is `SO(q)` in odd rank, and the kernel of the Dickson invariant on
`O(q)`, which is `SO(q)` in even rank. The kernel is the same for all three.

## Main declarations

* `TauCeti.GeneralSpin.spinVectorAction`, `TauCeti.GeneralSpin.spinDetKernelVectorAction`,
  `TauCeti.GeneralSpin.spinDicksonKernelVectorAction`: the vector action of `Spin(q)` as a morphism
  to `O(q)`, to the kernel of the determinant, and to the kernel of the Dickson invariant.
* `TauCeti.GeneralSpin.rootsOfUnityIsoSpinVectorActionKernel`,
  `TauCeti.GeneralSpin.rootsOfUnityIsoSpinDetKernelVectorActionKernel`,
  `TauCeti.GeneralSpin.rootsOfUnityIsoSpinDicksonKernelVectorActionKernel`: the isomorphisms of
  `μ₂` with the kernels of these three morphisms. Followed by the inclusion of the kernel, each is
  `TauCeti.GeneralSpin.spinScalar`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for `μ₂` as the kernel of
  `Spin(q) → SO(q)`.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace TauCeti.GeneralSpin

universe u w

section Spin

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-! ### The vector action to `O(q)` -/

/-- **The coordinate morphism `O(O(q)) ⟶ O(Spin(q))`** of the vector action of `Spin(q)`. -/
noncomputable def spinVectorActionMap :
    QuadraticOrthogonal.coordinateHopfAlgebra R n q ⟶ spinCoordinateHopfAlgebra hq b :=
  vectorActionMap b ≫ CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b)

/-- The coordinate morphism of the vector action of `Spin(q)` is that of `GSpin(q)` followed by the
restriction to `Spin(q)`. -/
theorem spinVectorActionMap_def :
    spinVectorActionMap hq b =
      vectorActionMap b ≫ CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b) :=
  (rfl)

/-- **The vector action `ρ : Spin(q) ⟶ O(q)`**, a morphism of group schemes over `R`. -/
noncomputable def spinVectorAction :
    spinGroupScheme hq b ⟶ QuadraticOrthogonal.groupScheme R n q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinVectorActionMap hq b).op

/-- The vector action of `Spin(q)` is the image under `hopfSpec` of its coordinate morphism. -/
theorem spinVectorAction_def :
    spinVectorAction hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinVectorActionMap hq b).op :=
  (rfl)

/-- The vector action of `Spin(q)` is the restriction of that of `GSpin(q)`. -/
@[reassoc (attr := simp)]
theorem spinInclusion_comp_vectorAction :
    spinInclusion hq b ≫ vectorAction b = spinVectorAction hq b := by
  rw [vectorAction_def, spinInclusion_def, CommHopfAlgCat.kernelSpecι_comp_hopfSpec_map,
    spinVectorAction_def, spinVectorActionMap_def]

/-- **`μ₂` is the kernel of the vector action `ρ : Spin(q) ⟶ O(q)`**, as group schemes over `R`, for
`q` nondegenerate of any rank and with no assumption on `2`. -/
noncomputable def rootsOfUnityIsoSpinVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (vectorActionMap b) (fun _ _ _ ↦ pointsHom_scalarMap_injective b)
    fun _ _ _ ↦ mapDomain_vectorActionMap_eq_one_iff b hq

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ O(q)`, followed by the inclusion of the
kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinVectorActionMap hq b) = spinScalar hq b := by
  rw [spinScalar_def, spinScalarMap_def]
  exact MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

/-! ### The vector action to the kernel of the determinant -/

/-- The coordinate morphism of the vector action of `Spin(q)`, as a morphism to the kernel of the
determinant on `O(q)`. -/
noncomputable def spinDetKernelVectorActionMap :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R n q ⟶ spinCoordinateHopfAlgebra hq b :=
  detKernelVectorActionMap b ≫ CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b)

/-- The coordinate morphism of the vector action of `Spin(q)` to `ker(det)` is that of `GSpin(q)`
followed by the restriction to `Spin(q)`. -/
theorem spinDetKernelVectorActionMap_def :
    spinDetKernelVectorActionMap hq b =
      detKernelVectorActionMap b ≫ CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b) :=
  (rfl)

/-- **The vector action `ρ : Spin(q) ⟶ ker(det) ⊆ O(q)`**. In odd rank, `ker(det)` is `SO(q)`. -/
noncomputable def spinDetKernelVectorAction :
    spinGroupScheme hq b ⟶ QuadraticOrthogonal.detKernelGroupScheme R n q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinDetKernelVectorActionMap hq b).op

/-- The vector action of `Spin(q)` to `ker(det)` is the image under `hopfSpec` of its coordinate
morphism. -/
theorem spinDetKernelVectorAction_def :
    spinDetKernelVectorAction hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinDetKernelVectorActionMap hq b).op :=
  (rfl)

/-- The vector action of `Spin(q)` to `ker(det)` is the restriction of that of `GSpin(q)`. -/
@[reassoc (attr := simp)]
theorem spinInclusion_comp_detKernelVectorAction :
    spinInclusion hq b ≫ detKernelVectorAction b = spinDetKernelVectorAction hq b := by
  rw [detKernelVectorAction_def, spinInclusion_def, CommHopfAlgCat.kernelSpecι_comp_hopfSpec_map,
    spinDetKernelVectorAction_def, spinDetKernelVectorActionMap_def]

/-- In coordinates, the vector actions of `Spin(q)` to `ker(det)` and to `O(q)` agree on `GLₙ`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_spinDetKernelVectorActionMap :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.detKernelHopfIdeal R n q) ≫ spinDetKernelVectorActionMap hq b =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R n)
        (QuadraticOrthogonal.definingHopfIdeal R n q) ≫ spinVectorActionMap hq b := by
  rw [spinDetKernelVectorActionMap_def, mkQuotient_comp_detKernelVectorActionMap_assoc,
    spinVectorActionMap_def]

/-- **The vector action of `Spin(q)` to `ker(det)` followed by the inclusion into `GLₙ`** is the
vector action to `O(q)` followed by the inclusion into `GLₙ`. -/
@[reassoc (attr := simp)]
theorem spinDetKernelVectorAction_comp_detKernelInclusion :
    spinDetKernelVectorAction hq b ≫ QuadraticOrthogonal.detKernelInclusion R n q =
      spinVectorAction hq b ≫ QuadraticOrthogonal.inclusion R n q := by
  rw [← spinInclusion_comp_detKernelVectorAction, Category.assoc,
    detKernelVectorAction_comp_detKernelInclusion, spinInclusion_comp_vectorAction_assoc]

/-- **`μ₂` is the kernel of `ρ : Spin(q) ⟶ ker(det)`**, as group schemes over `R`. In odd rank this
is the kernel of `Spin(q) ⟶ SO(q)`. -/
noncomputable def rootsOfUnityIsoSpinDetKernelVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinDetKernelVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (detKernelVectorActionMap b)
    (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun _ _ _ y ↦
      (mapDomain_detKernelVectorActionMap_eq_one_iff b y).trans
        (mapDomain_vectorActionMap_eq_one_iff b hq y)

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ ker(det)`, followed by the inclusion of
the kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinDetKernelVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinDetKernelVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinDetKernelVectorActionMap hq b) = spinScalar hq b := by
  rw [spinScalar_def, spinScalarMap_def]
  exact MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

end Spin

/-! ### The vector action to the kernel of the Dickson invariant -/

section Dickson

variable {R : Type u} [CommRing R] {n N : ℕ} [NeZero n] {q : QuadraticForm R (Fin (2 * n) → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The coordinate morphism of the vector action `Spin(q) ⟶ SO(q)` in even rank. -/
noncomputable def spinDicksonKernelVectorActionMap :
    QuadraticOrthogonal.dicksonKernelCoordinateHopfAlgebra hq.isFlatLocallySplit ⟶
      spinCoordinateHopfAlgebra hq b :=
  dicksonKernelVectorActionMap hq.isFlatLocallySplit b ≫
    CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b)

/-- The coordinate morphism of the vector action `Spin(q) ⟶ SO(q)` in even rank is that of
`GSpin(q)` followed by the restriction to `Spin(q)`. -/
theorem spinDicksonKernelVectorActionMap_def :
    spinDicksonKernelVectorActionMap hq b =
      dicksonKernelVectorActionMap hq.isFlatLocallySplit b ≫
        CommHopfAlgCat.mkQuotient _ (spinHopfIdeal hq b) :=
  (rfl)

/-- **The vector action `ρ : Spin(q) ⟶ SO(q)`** of a nondegenerate form of rank `2n ≥ 2`, a morphism
of group schemes over `R`. -/
noncomputable def spinDicksonKernelVectorAction :
    spinGroupScheme hq b ⟶ QuadraticOrthogonal.dicksonKernelGroupScheme hq.isFlatLocallySplit :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinDicksonKernelVectorActionMap hq b).op

/-- The vector action of `Spin(q)` to `SO(q)` in even rank is the image under `hopfSpec` of its
coordinate morphism. -/
theorem spinDicksonKernelVectorAction_def :
    spinDicksonKernelVectorAction hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map
        (spinDicksonKernelVectorActionMap hq b).op :=
  (rfl)

/-- The vector action of `Spin(q)` to `SO(q)` in even rank is the restriction of that of
`GSpin(q)`. -/
@[reassoc (attr := simp)]
theorem spinInclusion_comp_dicksonKernelVectorAction :
    spinInclusion hq b ≫ dicksonKernelVectorAction hq.isFlatLocallySplit b =
      spinDicksonKernelVectorAction hq b := by
  rw [dicksonKernelVectorAction_def, spinInclusion_def,
    CommHopfAlgCat.kernelSpecι_comp_hopfSpec_map, spinDicksonKernelVectorAction_def,
    spinDicksonKernelVectorActionMap_def]

/-- In coordinates, the vector action of `Spin(q)` to `SO(q)` is induced by that to `O(q)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_spinDicksonKernelVectorActionMap :
    CommHopfAlgCat.mkQuotient (QuadraticOrthogonal.coordinateHopfAlgebra R (2 * n) q)
        (QuadraticOrthogonal.dicksonKernelHopfIdeal hq.isFlatLocallySplit) ≫
          spinDicksonKernelVectorActionMap hq b =
      spinVectorActionMap hq b := by
  rw [spinDicksonKernelVectorActionMap_def, mkQuotient_comp_dicksonKernelVectorActionMap_assoc,
    spinVectorActionMap_def]

/-- **The vector action of `Spin(q)` to `SO(q)` followed by the inclusion `SO(q) ⟶ O(q)`** is the
vector action to `O(q)`. -/
@[reassoc (attr := simp)]
theorem spinDicksonKernelVectorAction_comp_dicksonKernelInclusion :
    spinDicksonKernelVectorAction hq b ≫
        QuadraticOrthogonal.dicksonKernelInclusion hq.isFlatLocallySplit =
      spinVectorAction hq b := by
  rw [← spinInclusion_comp_dicksonKernelVectorAction, Category.assoc,
    dicksonKernelVectorAction_comp_dicksonKernelInclusion, spinInclusion_comp_vectorAction]

/-- **`μ₂` is the kernel of `ρ : Spin(q) ⟶ SO(q)`** in even rank `2n ≥ 2`, as group schemes over
`R`. -/
noncomputable def rootsOfUnityIsoSpinDicksonKernelVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinDicksonKernelVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (dicksonKernelVectorActionMap hq.isFlatLocallySplit b)
    (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun _ _ _ y ↦
      (mapDomain_dicksonKernelVectorActionMap_eq_one_iff hq.isFlatLocallySplit b y).trans
        (mapDomain_vectorActionMap_eq_one_iff b hq y)

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ SO(q)` in even rank, followed by the
inclusion of the kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinDicksonKernelVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinDicksonKernelVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinDicksonKernelVectorActionMap hq b) =
      spinScalar hq b := by
  rw [spinScalar_def, spinScalarMap_def]
  exact MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

end Dickson

end TauCeti.GeneralSpin
