/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Points
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Norm
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.VectorAction
public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Scalar
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LowRank
import TauCeti.LinearAlgebra.Span.Pi

/-!
# The scalars `𝔾_m ⟶ GSpin(q)` and the kernel of the vector action

Let `q` be a quadratic form on `R^n`, over any commutative ring `R`, and let `b` be a basis of its
Clifford algebra. The units of a commutative `R`-algebra `A`, as scalars of `C(q_A)`, lie in
`GSpin(q_A)`. This file constructs the resulting morphism of group schemes `𝔾_m ⟶ GSpin(q)`.

If `q` is nondegenerate, a point of `GSpin(q)` with values in any `A` acts trivially on the vectors
exactly when it is a scalar (`TauCeti.GeneralSpin.toConv_comp_vectorActionMap_eq_one_iff`). So the
scalars are an isomorphism of `𝔾_m` onto the group scheme kernel of `ρ : GSpin(q) ⟶ O(q)`
(`TauCeti.GeneralSpin.scalarIsoVectorActionKernel`). This holds in every rank and with no
assumption on `2`, and is the exactness on the left of `1 → 𝔾_m → GSpin(q) → SO(q) → 1`. The
Clifford norm of a scalar is its square, so the scalars in `Spin(q)` are the square roots of unity.

## Main declarations

* `TauCeti.GeneralSpin.scalarMap`, `TauCeti.GeneralSpin.scalar`: the coordinate morphism and the
  morphism of group schemes `𝔾_m ⟶ GSpin(q)`.
* `TauCeti.GeneralSpin.pointsMulEquiv_toConv_comp_scalarMap`: on points it is
  `CliffordAlgebra.scalarSpecialCliffordGroup`.
* `TauCeti.GeneralSpin.toConv_comp_scalarMap_injective`: it is injective on points.
* `TauCeti.GeneralSpin.toConv_comp_vectorActionMap_eq_one_iff`: for `q` nondegenerate its image on
  points is the kernel of the vector action.
* `TauCeti.GeneralSpin.scalarIsoVectorActionKernel`: for `q` nondegenerate, the isomorphism of
  group schemes `𝔾_m ≅ ker ρ`, which composed with the inclusion of the kernel is
  `TauCeti.GeneralSpin.scalar`.
* `TauCeti.GeneralSpin.isIso_scalar_of_le_one`: `GSpin(q) = 𝔾_m` in rank at most one.
* `TauCeti.GeneralSpin.multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap_comp_scalarMap_eq_sq`:
  the Clifford norm of the scalar `c` is `c²`. In coordinates this is
  `TauCeti.GeneralSpin.scalarMap_normMap_T`.
* `TauCeti.GeneralSpin.isCentralPoint_scalarMap`: the scalars are central in `GSpin(q)`.
* `TauCeti.GeneralSpin.pointsMulEquiv_pointsHom_scalarMap` and
  `TauCeti.GeneralSpin.mapDomain_vectorActionMap_eq_one_iff`: the values of the scalars as a
  cocharacter, and the kernel of the vector action in terms of them.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the central `𝔾_m` in the special
  Clifford group scheme as the kernel of its action on the vectors.
-/

public section

open CategoryTheory CliffordAlgebra WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace TauCeti.GeneralSpin

universe u w w'

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The scalars on points are compatible with change of the value algebra. -/
private theorem scalarSpecialCliffordGroup_mapValue_eq {A : Type w} [CommRing A] [Algebra R A]
    {B : Type w'} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A))
    (h : scalarSpecialCliffordGroup (baseChangeForm q A) (MultiplicativeGroup.pointsMulEquiv c) =
      pointsMulEquiv b A p) :
    scalarSpecialCliffordGroup (baseChangeForm q B)
        (MultiplicativeGroup.pointsMulEquiv (AlgHom.mapValue (H := R[T;T⁻¹]) φ c)) =
      pointsMulEquiv b B (AlgHom.mapValue (H := coordinateHopfAlgebra b) φ p) := by
  refine Subtype.ext (Units.ext ?_)
  rw [coe_pointsMulEquiv_mapValue_eq_map_baseChangeFormMap, ← h,
    MultiplicativeGroup.pointsMulEquiv_mapValue]
  simp only [Units.coe_map, MonoidHom.coe_ofClass, coe_scalarSpecialCliffordGroup,
    baseChangeFormMap_algebraMap]

/-- **The coordinate morphism `O(GSpin(q)) ⟶ O(𝔾_m)`** of the scalars. -/
noncomputable def scalarMap : coordinateHopfAlgebra b ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  CommHopfAlgCat.homOfPoints (fun A ↦ specialCliffordGroup (baseChangeForm q A))
    (fun A ↦ ((scalarSpecialCliffordGroup (baseChangeForm q A)).comp
      (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).toMonoidHom).toMulHom)
    (fun A ↦ pointsMulEquiv b A) fun f ↦ scalarSpecialCliffordGroup_mapValue_eq b f.hom

/-- **The scalars `𝔾_m ⟶ GSpin(q)`**, a morphism of group schemes over `R`. -/
noncomputable def scalar :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) ⟶ groupScheme b :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (scalarMap b).op

/-- The morphism of the scalars is the image under `hopfSpec` of its coordinate morphism. -/
theorem scalar_def :
    scalar b = (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (scalarMap b).op := by
  unfold scalar
  rfl

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The scalars on points** with values in an `R`-algebra in any universe: the unit `c` goes to
the scalar `c` of `C(q_A)`. -/
theorem pointsMulEquiv_toConv_comp_scalarMap
    (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A)) :
    pointsMulEquiv b A
        (toConv (c.ofConv.comp ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹]))) =
      scalarSpecialCliffordGroup (baseChangeForm q A) (MultiplicativeGroup.pointsMulEquiv c) := by
  unfold scalarMap
  refine CommHopfAlgCat.apply_comp_homOfPoints
    (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹]) (A := CommAlgCat.of R A) _ _ _
    (fun f ↦ scalarSpecialCliffordGroup_mapValue_eq b f.hom)
    (fun c ↦ scalarSpecialCliffordGroup (baseChangeForm q A)
      (MultiplicativeGroup.pointsMulEquiv c))
    (pointsMulEquiv b A) (fun _ φ ↦ ?_) c
  exact scalarSpecialCliffordGroup_mapValue_eq b φ

/-- **The scalars embed in `GSpin(q)`** on points. -/
theorem toConv_comp_scalarMap_injective :
    Function.Injective fun c : HopfAlgebra.points (R := R)
        (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹]) (CommAlgCat.of R A) ↦
      toConv (c.ofConv.comp ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹])) := by
  intro c c' h
  refine MultiplicativeGroup.pointsMulEquiv.injective
    (scalarSpecialCliffordGroup_injective
      (algebraMap_injective_of_projective (baseChangeForm q A)) ?_)
  exact (pointsMulEquiv_toConv_comp_scalarMap b c).symm.trans
    ((congrArg (pointsMulEquiv b A) h).trans (pointsMulEquiv_toConv_comp_scalarMap b c'))

/-- **The kernel of the vector action `ρ : GSpin(q) ⟶ O(q)` is `𝔾_m`** on points: for `q`
nondegenerate of any rank, a point of `GSpin(q)` acts trivially on the vectors exactly when it is a
scalar. -/
theorem toConv_comp_vectorActionMap_eq_one_iff (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    toConv (p.ofConv.comp ((vectorActionMap b).hom :
        QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b)) = 1 ↔
      ∃ c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
          (CommAlgCat.of R A),
        toConv (c.ofConv.comp ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹])) =
          p := by
  rw [← map_eq_one_iff _ (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).injective,
    pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap,
    (hq.baseChangeForm A).cliffordGroupToOrthogonal_eq_one_iff_of_mem_even _ _
      (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A p).property).2,
    (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm.surjective.exists]
  refine exists_congr fun c ↦ ?_
  rw [← (pointsMulEquiv b A).injective.eq_iff, pointsMulEquiv_toConv_comp_scalarMap,
    MulEquiv.apply_symm_apply]
  simp only [Subtype.ext_iff, Units.ext_iff, coe_scalarSpecialCliffordGroup, Units.coe_map,
    MonoidHom.coe_ofClass, Subgroup.coe_inclusion]

/-- **The Clifford norm of a scalar is its square**: `ν(c) = c²`. -/
theorem multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap_comp_scalarMap_eq_sq
    (hq : IsDiscrNondegenerate q)
    (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A)) :
    MultiplicativeGroup.pointsMulEquiv
        (toConv (c.ofConv.comp ((normMap hq b ≫ scalarMap b).hom : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹]))) =
      MultiplicativeGroup.pointsMulEquiv c ^ 2 := by
  rw [← (hq.baseChangeForm A).specialCliffordGroupNorm_scalarSpecialCliffordGroup,
    ← pointsMulEquiv_toConv_comp_scalarMap b,
    ← multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply]

/-! ### The scalars as a cocharacter -/

/-- The value at `c` of the cocharacter of the scalars is the scalar `c`. -/
@[simp↓] -- Apply before `Cocharacter.pointsHom_apply` unfolds the left side.
theorem pointsMulEquiv_pointsHom_scalarMap (c : Aˣ) :
    pointsMulEquiv b A (Cocharacter.pointsHom A (scalarMap b).hom c) =
      scalarSpecialCliffordGroup (baseChangeForm q A) c := by
  rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply, pointsMulEquiv_toConv_comp_scalarMap, MulEquiv.apply_symm_apply]

/-- The scalars embed in `GSpin(q)` on points, as values of a cocharacter. -/
theorem pointsHom_scalarMap_injective :
    Function.Injective (Cocharacter.pointsHom A (scalarMap b).hom) := by
  refine (EquivLike.injective_comp (MultiplicativeGroup.pointsMulEquiv (R := R)) _).mp ?_
  convert toConv_comp_scalarMap_injective (A := A) b using 2 with c
  rw [Function.comp_apply, Cocharacter.pointsHom_apply,
    ← MultiplicativeGroup.pointsMulEquiv_symm_apply, MulEquiv.symm_apply_apply,
    BialgHom.mapDomain_apply]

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
theorem mapDomain_vectorActionMap_eq_one_iff (hq : IsDiscrNondegenerate q)
    (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (vectorActionMap b).hom y = 1 ↔
      ∃ c, Cocharacter.pointsHom A (scalarMap b).hom c = y := by
  rw [BialgHom.mapDomain_apply]
  refine (toConv_comp_vectorActionMap_eq_one_iff b hq y).trans ?_
  rw [(MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm.surjective.exists]
  refine exists_congr fun c ↦ ?_
  rw [Cocharacter.pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply]

/-! ### The kernel of the vector action as a group scheme -/

/-- **Scalars act trivially on the vectors**, for every quadratic form. -/
theorem toConv_comp_vectorActionMap_comp_scalarMap_eq_one
    (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A)) :
    toConv ((toConv (c.ofConv.comp
        ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹]))).ofConv.comp
          ((vectorActionMap b).hom :
            QuadraticOrthogonal.coordinateHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra b)) =
      1 := by
  rw [← map_eq_one_iff _ (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).injective,
    pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap,
    cliffordGroupToOrthogonal_eq_one_iff_forall, pointsMulEquiv_toConv_comp_scalarMap]
  intro v
  rw [Subgroup.coe_inclusion, coe_scalarSpecialCliffordGroup, AlgHom.commutes]
  exact Algebra.commutes _ _

private theorem kernelHopfIdeal_vectorActionMap_toIdeal_le_ker :
    (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)).toIdeal ≤
      RingHom.ker (scalarMap b).hom.toAlgHom.toRingHom := by
  -- the generic scalar acts trivially on the vectors
  have h := (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff (vectorActionMap b) _ _).mp
    (toConv_comp_vectorActionMap_comp_scalarMap_eq_one b
      (toConv (AlgHom.id R (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))))
  rwa [CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker, ofConv_toConv, ofConv_toConv,
    AlgHom.id_comp] at h

/-- The coordinate morphism `O(ker ρ) ⟶ O(𝔾_m)` of the scalars, as a morphism to the kernel of the
vector action of `GSpin(q)`. -/
noncomputable def scalarVectorActionKernelMap :
    _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra b)
        (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)) ⟶
      _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  CommHopfAlgCat.liftQuotient _ _ (kernelHopfIdeal_vectorActionMap_toIdeal_le_ker b)

/-- In coordinates, the scalars as a morphism to the kernel of the vector action induce the
scalars as a morphism to `GSpin(q)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_scalarVectorActionKernelMap :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra b)
        (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)) ≫ scalarVectorActionKernelMap b =
      scalarMap b :=
  CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _

/-- **The scalars are the kernel of the vector action, in coordinates**: for `q` nondegenerate,
`O(ker ρ) ⟶ O(𝔾_m)` is an isomorphism. -/
theorem isIso_scalarVectorActionKernelMap (hq : IsDiscrNondegenerate q) :
    IsIso (scalarVectorActionKernelMap b) := by
  refine CommHopfAlgCat.isIso_of_bijective_points _ fun A _ _ ↦ ?_
  have hcomp (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A)) :
      CommHopfAlgCat.quotientPointsHom _ (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)) _
          (toConv (c.ofConv.comp ((scalarVectorActionKernelMap b).hom : _ →ₐ[R] R[T;T⁻¹]))) =
        toConv (c.ofConv.comp
          ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹])) := by
    rw [← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      ← CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _ _ _
        (mkQuotient_comp_scalarVectorActionKernelMap b)]
  refine ⟨fun c c' h ↦ toConv_comp_scalarMap_injective b ?_, fun p ↦ ?_⟩
  · exact (hcomp c).symm.trans ((congrArg _ h).trans (hcomp c'))
  · obtain ⟨c, hc⟩ := (toConv_comp_vectorActionMap_eq_one_iff b hq _).mp
      ((CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff (vectorActionMap b) _ _).mpr
        (CommHopfAlgCat.quotientPointsHom_mem_quotientPointsSubgroup _ _ _ p))
    exact ⟨c, CommHopfAlgCat.quotientPointsHom_injective _ _ _ ((hcomp c).trans hc)⟩

/-- **`𝔾_m` is the kernel of the vector action `ρ : GSpin(q) ⟶ O(q)`**, as group schemes over `R`,
for `q` nondegenerate of any rank and with no assumption on `2`. -/
noncomputable def scalarIsoVectorActionKernel (hq : IsDiscrNondegenerate q) :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) ≅
      CommHopfAlgCat.kernelSpec (vectorActionMap b) :=
  have := isIso_scalarVectorActionKernelMap b hq
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (asIso (scalarVectorActionKernelMap b)).op

/-- The isomorphism `𝔾_m ≅ ker ρ` is the image under `hopfSpec` of its coordinate morphism. -/
theorem scalarIsoVectorActionKernel_hom (hq : IsDiscrNondegenerate q) :
    (scalarIsoVectorActionKernel b hq).hom =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (scalarVectorActionKernelMap b).op := by
  unfold scalarIsoVectorActionKernel
  rfl

/-- **The isomorphism `𝔾_m ≅ ker ρ` followed by the inclusion `ker ρ ⟶ GSpin(q)`** is the morphism
of the scalars. -/
@[reassoc (attr := simp)]
theorem scalarIsoVectorActionKernel_hom_comp_kernelSpecι (hq : IsDiscrNondegenerate q) :
    (scalarIsoVectorActionKernel b hq).hom ≫ CommHopfAlgCat.kernelSpecι (vectorActionMap b) =
      scalar b := by
  rw [scalarIsoVectorActionKernel_hom, CommHopfAlgCat.kernelSpecι_def,
    CommHopfAlgCat.quotientSpecι_def, ← Functor.map_comp, ← op_comp,
    mkQuotient_comp_scalarVectorActionKernelMap, scalar_def]

/-! ### Rank at most one -/

/-- **In rank at most one every point of `GSpin(q)` is a scalar**, for every quadratic form. -/
theorem exists_toConv_comp_scalarMap_eq_of_le_one (hn : n ≤ 1)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra b) (CommAlgCat.of R A)) :
    ∃ c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
        (CommAlgCat.of R A),
      toConv (c.ofConv.comp ((scalarMap b).hom : coordinateHopfAlgebra b →ₐ[R] R[T;T⁻¹])) = p := by
  have := Fin.subsingleton_iff_le_one.mpr hn
  obtain ⟨c, hc⟩ := (scalarSpecialCliffordGroup_bijective_of_isPrincipal
    (algebraMap_injective_of_projective (baseChangeForm q A))).2
    (pointsMulEquiv b A p)
  refine ⟨MultiplicativeGroup.pointsMulEquiv.symm c, (pointsMulEquiv b A).injective ?_⟩
  rw [pointsMulEquiv_toConv_comp_scalarMap, MulEquiv.apply_symm_apply, hc]

/-- **`GSpin(q) = 𝔾_m` in rank at most one**, for every quadratic form: the scalars
`𝔾_m ⟶ GSpin(q)` are an isomorphism of group schemes. -/
theorem isIso_scalar_of_le_one (hn : n ≤ 1) : IsIso (scalar b) := by
  have : IsIso (scalarMap b) := CommHopfAlgCat.isIso_of_bijective_points _ fun _ _ _ ↦
    ⟨toConv_comp_scalarMap_injective b, exists_toConv_comp_scalarMap_eq_of_le_one b hn⟩
  rw [scalar_def]
  infer_instance

end TauCeti.GeneralSpin
