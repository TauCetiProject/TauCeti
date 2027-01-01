/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Dickson
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.KernelCover
public import TauCeti.LinearAlgebra.QuadraticForm.FppfNormalForm

/-!
# The kernel of `Spin(q) ⟶ SO(q)` is `μ₂`

Let `q` be a nondegenerate quadratic form on `R^n`, over any commutative ring `R`. The Clifford norm
of the scalar `c` in `GSpin(q)` is `c²`, so the scalars in `Spin(q)` are the square roots of unity.
This file constructs the resulting morphism of group schemes `μ₂ ⟶ Spin(q)`, and shows that it is an
isomorphism onto the kernel of the action `ρ` of `Spin(q)` on the vectors. This is the exactness on
the left of `1 → μ₂ → Spin(q) → SO(q) → 1`. It holds in every rank and with no assumption on `2`; in
characteristic two the kernel is not reduced.

The action is given with each of its three targets: the orthogonal group `O(q)`, the kernel of the
determinant on `O(q)`, which is `SO(q)` in odd rank, and the kernel of the Dickson invariant on
`O(q)`, which is `SO(q)` in even rank. The kernel is the same for all three.

## Main declarations

* `TauCeti.GeneralSpin.isCentralPoint_scalarMap`: the scalars are central in `GSpin(q)`.
* `TauCeti.GeneralSpin.scalarMap_normMap_T`: in coordinates, the norm of a scalar is its square.
* `TauCeti.GeneralSpin.spinScalarMap`, `TauCeti.GeneralSpin.spinScalar`: the morphism
  `μ₂ ⟶ Spin(q)` of the scalars.
* `TauCeti.GeneralSpin.spinVectorAction`, `TauCeti.GeneralSpin.spinDetKernelVectorAction`,
  `TauCeti.GeneralSpin.spinDicksonKernelVectorAction`: the vector action of `Spin(q)` as a morphism
  to `O(q)`, to the kernel of the determinant, and to the kernel of the Dickson invariant.
* `TauCeti.GeneralSpin.rootsOfUnityIsoSpinVectorActionKernel`,
  `TauCeti.GeneralSpin.rootsOfUnityIsoSpinDetKernelVectorActionKernel`,
  `TauCeti.GeneralSpin.rootsOfUnityIsoSpinDicksonKernelVectorActionKernel`: the isomorphisms of
  `μ₂` with the kernels of these three morphisms. Followed by the inclusion of the kernel, each is
  `TauCeti.GeneralSpin.spinScalar`.
* `TauCeti.GeneralSpin.isIso_spinScalar_of_le_one`: `Spin(q) = μ₂` in rank at most one.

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

/-! ### The scalars in `GSpin(q)` -/

section Scalar

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The value at `c` of the cocharacter of the scalars is the scalar `c`. -/
theorem pointsMulEquiv_pointsHom_scalarMap {A : Type w} [CommRing A] [Algebra R A] (c : Aˣ) :
    pointsMulEquiv b A (Cocharacter.pointsHom A (scalarMap b).hom c) =
      scalarSpecialCliffordGroup (baseChangeForm q A) c := by
  rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply, pointsMulEquiv_toConv_comp_scalarMap, MulEquiv.apply_symm_apply]

/-- The scalars embed in `GSpin(q)` on points. -/
theorem pointsHom_scalarMap_injective {A : Type w} [CommRing A] [Algebra R A] :
    Function.Injective (Cocharacter.pointsHom A (scalarMap b).hom) := fun c c' h ↦
  scalarSpecialCliffordGroup_injective (algebraMap_injective_of_projective (baseChangeForm q A)) <|
    by rw [← pointsMulEquiv_pointsHom_scalarMap b, h, pointsMulEquiv_pointsHom_scalarMap]

/-- **The scalars are central in `GSpin(q)`**, for every quadratic form. -/
theorem isCentralPoint_scalarMap :
    HopfAlgebra.IsCentralPoint (toConv (scalarMap b).hom.toAlgHom) := by
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ g
  refine Commute.of_map (pointsMulEquiv b B).injective ?_
  have hφ := pointsMulEquiv_toConv_comp_scalarMap b (toConv φ)
  rw [ofConv_toConv] at hφ
  rw [AlgHom.mapValue_apply, ofConv_toConv, hφ]
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_scalarSpecialCliffordGroup]
  exact Algebra.commutes _ _

/-- **In coordinates, the Clifford norm of a scalar is its square.** -/
theorem scalarMap_normMap_T (hq : IsDiscrNondegenerate q) :
    (scalarMap b).hom ((normMap hq b).hom (LaurentPolynomial.T 1)) =
      (LaurentPolynomial.T (2 : ℕ) : R[T;T⁻¹]) := by
  -- read off the norm of the universal scalar
  have h := congrArg Units.val
    (multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap_comp_scalarMap_eq_sq b hq
      (toConv (AlgHom.id R R[T;T⁻¹])))
  rw [Units.val_pow_eq_pow_val, ← MultiplicativeGroup.ofConv_T_one,
    ← MultiplicativeGroup.ofConv_T_one, ofConv_toConv, ofConv_toConv, AlgHom.id_comp,
    AlgHom.id_apply, LaurentPolynomial.T_pow] at h
  simpa using h

/-- A point of `GSpin(q)` acts trivially on the vectors exactly when it is a scalar, for `q`
nondegenerate. -/
private theorem mapDomain_vectorActionMap_eq_one_iff (hq : IsDiscrNondegenerate q) (A : Type w)
    [CommRing A] [Algebra R A] (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (vectorActionMap b).hom y = 1 ↔
      ∃ c, Cocharacter.pointsHom A (scalarMap b).hom c = y := by
  rw [BialgHom.mapDomain_apply]
  refine (toConv_comp_vectorActionMap_eq_one_iff b hq y).trans ?_
  rw [(MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm.surjective.exists]
  refine exists_congr fun c ↦ ?_
  rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply]

end Scalar

/-! ### The scalars `μ₂ ⟶ Spin(q)` -/

section Spin

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- **The coordinate morphism `O(Spin(q)) ⟶ O(μ₂)`** of the scalars. -/
noncomputable def spinScalarMap :
    spinCoordinateHopfAlgebra hq b ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))) :=
  MultiplicativeGroup.rootsOfUnityToKernel (normMap hq b) (scalarMap b) (scalarMap_normMap_T b hq)

/-- The coordinate morphism of `μ₂ ⟶ Spin(q)` is the restriction of the scalars of `GSpin(q)` to the
kernel of the Clifford norm. -/
theorem spinScalarMap_def :
    spinScalarMap hq b = MultiplicativeGroup.rootsOfUnityToKernel (normMap hq b) (scalarMap b)
      (scalarMap_normMap_T b hq) :=
  (rfl)

/-- **The scalars `μ₂ ⟶ Spin(q)`**, a morphism of group schemes over `R`. -/
noncomputable def spinScalar :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ⟶
      spinGroupScheme hq b :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinScalarMap hq b).op

/-- The morphism `μ₂ ⟶ Spin(q)` is the image under `hopfSpec` of its coordinate morphism. -/
theorem spinScalar_def :
    spinScalar hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (spinScalarMap hq b).op :=
  (rfl)

/-- **The scalars `μ₂ ⟶ Spin(q)` on points** with values in an `R`-algebra in any universe: a square
root of unity `ζ` goes to the scalar `ζ` of `C(q_A)`. -/
theorem coe_spinPointsMulEquiv_mapDomain_spinScalarMap {A : Type w} [CommRing A] [Algebra R A]
    (ζ : rootsOfUnity 2 A) :
    (spinPointsMulEquiv hq b A (BialgHom.mapDomain (spinScalarMap hq b).hom
        ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ)) : (CliffordAlgebra (baseChangeForm q A))ˣ) =
      Units.map (algebraMap A (CliffordAlgebra (baseChangeForm q A)) :
        A →* CliffordAlgebra (baseChangeForm q A)) ζ := by
  rw [coe_spinPointsMulEquiv, CommHopfAlgCat.coe_quotientPointsHom, spinScalarMap_def,
    MultiplicativeGroup.mapDomain_mkQuotient_mapDomain_rootsOfUnityToKernel,
    pointsMulEquiv_pointsHom_scalarMap]
  exact Units.ext (coe_scalarSpecialCliffordGroup _)

/-- **`Spin(q) = μ₂` in rank at most one**: the scalars `μ₂ ⟶ Spin(q)` are an isomorphism of group
schemes. -/
theorem isIso_spinScalar_of_le_one (hn : n ≤ 1) : IsIso (spinScalar hq b) := by
  have : IsIso (spinScalarMap hq b) :=
    MultiplicativeGroup.isIso_rootsOfUnityToKernel _ _ _
      (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun A _ _ y ↦ by
        obtain ⟨c, hc⟩ := exists_toConv_comp_scalarMap_eq_of_le_one b hn y
        refine ⟨MultiplicativeGroup.pointsMulEquiv c, ?_⟩
        rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
          MulEquiv.symm_apply_apply, BialgHom.mapDomain_apply]
        exact hc
  rw [spinScalar_def]
  infer_instance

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
  rw [spinInclusion_def, CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    vectorAction_def, ← Functor.map_comp, ← op_comp, spinVectorAction_def, spinVectorActionMap]

/-- **`μ₂` is the kernel of the vector action `ρ : Spin(q) ⟶ O(q)`**, as group schemes over `R`, for
`q` nondegenerate of any rank and with no assumption on `2`. -/
noncomputable def rootsOfUnityIsoSpinVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (vectorActionMap b) (fun _ _ _ ↦ pointsHom_scalarMap_injective b)
    fun A _ _ ↦ mapDomain_vectorActionMap_eq_one_iff b hq A

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ O(q)`, followed by the inclusion of the
kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinVectorActionMap hq b) = spinScalar hq b :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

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
  rw [spinInclusion_def, CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    detKernelVectorAction_def, ← Functor.map_comp, ← op_comp, spinDetKernelVectorAction_def,
    spinDetKernelVectorActionMap]

private theorem mapDomain_detKernelVectorActionMap_eq_one_iff {A : Type w} [CommRing A]
    [Algebra R A] (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (detKernelVectorActionMap b).hom y = 1 ↔
      BialgHom.mapDomain (vectorActionMap b).hom y = 1 := by
  rw [← map_eq_one_iff _ (BialgHom.mapDomain_injective_of_surjective (A := A) _
      (CommHopfAlgCat.mkQuotient_surjective _ (QuadraticOrthogonal.detKernelHopfIdeal R n q))),
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    mkQuotient_comp_detKernelVectorActionMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  exact map_eq_one_iff _ (BialgHom.mapDomain_injective_of_surjective _
    (CommHopfAlgCat.mkQuotient_surjective _ (QuadraticOrthogonal.definingHopfIdeal R n q)))

/-- **`μ₂` is the kernel of `ρ : Spin(q) ⟶ ker(det)`**, as group schemes over `R`. In odd rank this
is the kernel of `Spin(q) ⟶ SO(q)`. -/
noncomputable def rootsOfUnityIsoSpinDetKernelVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinDetKernelVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (detKernelVectorActionMap b)
    (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun A _ _ y ↦
      (mapDomain_detKernelVectorActionMap_eq_one_iff b y).trans
        (mapDomain_vectorActionMap_eq_one_iff b hq A y)

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ ker(det)`, followed by the inclusion of
the kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinDetKernelVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinDetKernelVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinDetKernelVectorActionMap hq b) = spinScalar hq b :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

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
  rw [spinInclusion_def, CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.quotientSpecι_def,
    dicksonKernelVectorAction_def, ← Functor.map_comp, ← op_comp,
    spinDicksonKernelVectorAction_def, spinDicksonKernelVectorActionMap]

private theorem mapDomain_dicksonKernelVectorActionMap_eq_one_iff {A : Type w} [CommRing A]
    [Algebra R A] (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (dicksonKernelVectorActionMap hq.isFlatLocallySplit b).hom y = 1 ↔
      BialgHom.mapDomain (vectorActionMap b).hom y = 1 := by
  rw [← map_eq_one_iff _ (BialgHom.mapDomain_injective_of_surjective (A := A) _
      (CommHopfAlgCat.mkQuotient_surjective _
        (QuadraticOrthogonal.dicksonKernelHopfIdeal hq.isFlatLocallySplit))),
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    mkQuotient_comp_dicksonKernelVectorActionMap]

/-- **`μ₂` is the kernel of `ρ : Spin(q) ⟶ SO(q)`** in even rank `2n ≥ 2`, as group schemes over
`R`. -/
noncomputable def rootsOfUnityIsoSpinDicksonKernelVectorActionKernel :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))))) ≅
      CommHopfAlgCat.kernelSpec (spinDicksonKernelVectorActionMap hq b) :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec (normMap hq b) (scalarMap b)
    (scalarMap_normMap_T b hq) (dicksonKernelVectorActionMap hq.isFlatLocallySplit b)
    (fun _ _ _ ↦ pointsHom_scalarMap_injective b) fun A _ _ y ↦
      (mapDomain_dicksonKernelVectorActionMap_eq_one_iff hq b y).trans
        (mapDomain_vectorActionMap_eq_one_iff b hq A y)

/-- The isomorphism of `μ₂` with the kernel of `Spin(q) ⟶ SO(q)` in even rank, followed by the
inclusion of the kernel, is the morphism `μ₂ ⟶ Spin(q)` of the scalars. -/
@[reassoc (attr := simp)]
theorem rootsOfUnityIsoSpinDicksonKernelVectorActionKernel_hom_comp_kernelSpecι :
    (rootsOfUnityIsoSpinDicksonKernelVectorActionKernel hq b).hom ≫
        CommHopfAlgCat.kernelSpecι (spinDicksonKernelVectorActionMap hq b) =
      spinScalar hq b :=
  MultiplicativeGroup.rootsOfUnityIsoKernelSpec_hom_comp_kernelSpecι _ _ _ _ _ _

end Dickson

end TauCeti.GeneralSpin
