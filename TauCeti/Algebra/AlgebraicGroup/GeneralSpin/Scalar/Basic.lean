/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Character
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Norm
public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.VectorAction
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.Scalar
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Iso
import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LowRank
import TauCeti.LinearAlgebra.Span.Pi

/-!
# The scalars `𝔾_m ⟶ GSpin(q)` and the kernel of the vector action

Let `q` be a quadratic form on `R^n`, over any commutative ring `R`, and let `b` be a basis of its
Clifford algebra. The units of a commutative `R`-algebra `A`, as scalars of `C(q_A)`, lie in
`GSpin(q_A)`. This file constructs the resulting morphism of group schemes `𝔾_m ⟶ GSpin(q)`.

If `q` is nondegenerate, a point of `GSpin(q)` with values in any `A` acts trivially on the vectors
exactly when it is a scalar (`TauCeti.GeneralSpin.mapDomain_vectorActionMap_eq_one_iff`). So the
scalars are an isomorphism of `𝔾_m` onto the group scheme kernel of `ρ : GSpin(q) ⟶ O(q)`
(`TauCeti.GeneralSpin.scalarIsoVectorActionKernel`). This holds in every rank and with no
assumption on `2`, and is the exactness on the left of `1 → 𝔾_m → GSpin(q) → SO(q) → 1`. The
Clifford norm of a scalar is its square, so the scalars in `Spin(q)` are the square roots of unity.

On points the scalars are given as the values `TauCeti.Cocharacter.pointsHom` of a cocharacter.

## Main declarations

* `TauCeti.GeneralSpin.scalarMap`, `TauCeti.GeneralSpin.scalar`: the coordinate morphism and the
  morphism of group schemes `𝔾_m ⟶ GSpin(q)`.
* `TauCeti.GeneralSpin.pointsMulEquiv_pointsHom_scalarMap`: on points it is
  `CliffordAlgebra.scalarSpecialCliffordGroup`.
* `TauCeti.GeneralSpin.pointsHom_scalarMap_injective`: it is injective on points.
* `TauCeti.GeneralSpin.mapDomain_vectorActionMap_eq_one_iff`: for `q` nondegenerate its image on
  points is the kernel of the vector action.
* `TauCeti.GeneralSpin.scalarIsoVectorActionKernel`: for `q` nondegenerate, the isomorphism of
  group schemes `𝔾_m ≅ ker ρ`, which composed with the inclusion of the kernel is
  `TauCeti.GeneralSpin.scalar`. In coordinates it is
  `TauCeti.GeneralSpin.vectorActionKernelCoordinateIso`.
* `TauCeti.GeneralSpin.isIso_scalar_of_le_one`: `GSpin(q) = 𝔾_m` in rank at most one.
* `TauCeti.GeneralSpin.mapDomain_normMap_pointsHom_scalarMap`: the Clifford norm of the scalar `c`
  is `c²`. In coordinates this is `TauCeti.GeneralSpin.scalarMap_normMap_T`.
* `TauCeti.GeneralSpin.isCentralPoint_scalarMap`: the scalars are central in `GSpin(q)`.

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

/-- **The scalars on points** with values in an `R`-algebra in any universe: the value at the unit
`c` of the cocharacter of the scalars is the scalar `c` of `C(q_A)`. -/
@[simp↓] -- Apply before `Cocharacter.pointsHom_apply` unfolds the left side.
theorem pointsMulEquiv_pointsHom_scalarMap (c : Aˣ) :
    pointsMulEquiv b A (Cocharacter.pointsHom A (scalarMap b).hom c) =
      scalarSpecialCliffordGroup (baseChangeForm q A) c := by
  obtain ⟨c, rfl⟩ := (MultiplicativeGroup.pointsMulEquiv (R := R)).surjective c
  rw [Cocharacter.pointsHom_pointsMulEquiv, BialgHom.mapDomain_apply]
  unfold scalarMap
  refine CommHopfAlgCat.apply_comp_homOfPoints
    (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹]) (A := CommAlgCat.of R A) _ _ _
    (fun f ↦ scalarSpecialCliffordGroup_mapValue_eq b f.hom)
    (fun c ↦ scalarSpecialCliffordGroup (baseChangeForm q A)
      (MultiplicativeGroup.pointsMulEquiv c))
    (pointsMulEquiv b A) (fun _ φ ↦ ?_) c
  exact scalarSpecialCliffordGroup_mapValue_eq b φ

/-- **The scalars embed in `GSpin(q)`** on points. -/
theorem pointsHom_scalarMap_injective :
    Function.Injective (Cocharacter.pointsHom A (scalarMap b).hom) := by
  intro c c' h
  refine scalarSpecialCliffordGroup_injective
    (algebraMap_injective_of_projective (baseChangeForm q A)) ?_
  rw [← pointsMulEquiv_pointsHom_scalarMap b, h, pointsMulEquiv_pointsHom_scalarMap]

/-- **The kernel of the vector action `ρ : GSpin(q) ⟶ O(q)` is `𝔾_m`** on points: for `q`
nondegenerate of any rank, a point of `GSpin(q)` acts trivially on the vectors exactly when it is a
scalar. -/
theorem mapDomain_vectorActionMap_eq_one_iff (hq : IsDiscrNondegenerate q)
    (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (vectorActionMap b).hom y = 1 ↔
      ∃ c, Cocharacter.pointsHom A (scalarMap b).hom c = y := by
  rw [← map_eq_one_iff _ (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).injective,
    BialgHom.mapDomain_apply, pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap,
    (hq.baseChangeForm A).cliffordGroupToOrthogonal_eq_one_iff_of_mem_even _ _
      (mem_specialCliffordGroup_iff.mp (pointsMulEquiv b A y).property).2]
  refine exists_congr fun c ↦ ?_
  rw [← (pointsMulEquiv b A).injective.eq_iff, pointsMulEquiv_pointsHom_scalarMap]
  simp only [Subtype.ext_iff, Units.ext_iff, coe_scalarSpecialCliffordGroup, Units.coe_map,
    MonoidHom.coe_ofClass, Subgroup.coe_inclusion]

/-- **The Clifford norm of a scalar is its square**: `ν(c) = c²`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_normMap_pointsHom_scalarMap (hq : IsDiscrNondegenerate q) (c : Aˣ) :
    BialgHom.mapDomain (normMap hq b).hom (Cocharacter.pointsHom A (scalarMap b).hom c) =
      (MultiplicativeGroup.pointsMulEquiv (R := R)).symm (c ^ 2) := by
  rw [MulEquiv.eq_symm_apply, BialgHom.mapDomain_apply,
    multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap, pointsMulEquiv_pointsHom_scalarMap,
    (hq.baseChangeForm A).specialCliffordGroupNorm_scalarSpecialCliffordGroup]

/-- **In coordinates, the Clifford norm of a scalar is its square.** -/
@[simp]
theorem scalarMap_normMap_T (hq : IsDiscrNondegenerate q) :
    (scalarMap b).hom ((normMap hq b).hom (LaurentPolynomial.T 1)) =
      (LaurentPolynomial.T (2 : ℕ) : R[T;T⁻¹]) :=
  MultiplicativeGroup.apply_apply_T_of_mapDomain_pointsHom_eq_zpow _ _ fun _ _ _ c ↦ by
    rw [zpow_natCast, mapDomain_normMap_pointsHom_scalarMap b hq c]

/-- **The scalars are central in `GSpin(q)`**, for every quadratic form. -/
theorem isCentralPoint_scalarMap :
    HopfAlgebra.IsCentralPoint (toConv (scalarMap b).hom.toAlgHom) := by
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ g
  refine Commute.of_map (pointsMulEquiv b B).injective ?_
  have hφ := pointsMulEquiv_pointsHom_scalarMap b (MultiplicativeGroup.pointsMulEquiv (toConv φ))
  rw [Cocharacter.pointsHom_pointsMulEquiv, BialgHom.mapDomain_apply, ofConv_toConv] at hφ
  rw [AlgHom.mapValue_apply, ofConv_toConv, hφ]
  refine Subtype.ext (Units.ext ?_)
  simp only [Subgroup.coe_mul, Units.val_mul, coe_scalarSpecialCliffordGroup]
  exact Algebra.commutes _ _

/-! ### The kernel of the vector action as a group scheme -/

/-- **Scalars act trivially on the vectors**, for every quadratic form. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem mapDomain_vectorActionMap_pointsHom_scalarMap_eq_one (c : Aˣ) :
    BialgHom.mapDomain (vectorActionMap b).hom (Cocharacter.pointsHom A (scalarMap b).hom c) =
      1 := by
  rw [← map_eq_one_iff _ (QuadraticOrthogonal.pointsMulEquivOrthogonalGroup R n q A).injective,
    BialgHom.mapDomain_apply, pointsMulEquivOrthogonalGroup_toConv_comp_vectorActionMap,
    cliffordGroupToOrthogonal_eq_one_iff_forall, pointsMulEquiv_pointsHom_scalarMap]
  intro v
  rw [Subgroup.coe_inclusion, coe_scalarSpecialCliffordGroup, AlgHom.commutes]
  exact Algebra.commutes _ _

private theorem mapDomain_scalarMap_injective :
    Function.Injective (BialgHom.mapDomain (A := A) (scalarMap b).hom) := fun x y h ↦
  MultiplicativeGroup.pointsMulEquiv.injective <| pointsHom_scalarMap_injective b <| by
    rwa [Cocharacter.pointsHom_pointsMulEquiv, Cocharacter.pointsHom_pointsMulEquiv]

private theorem mapDomain_vectorActionMap_eq_one_iff_mem_range (hq : IsDiscrNondegenerate q)
    (y : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    BialgHom.mapDomain (vectorActionMap b).hom y = 1 ↔
      y ∈ Set.range (BialgHom.mapDomain (A := A) (scalarMap b).hom) := by
  rw [mapDomain_vectorActionMap_eq_one_iff b hq, Set.mem_range,
    (MultiplicativeGroup.pointsMulEquiv (R := R)).surjective.exists]
  simp only [Cocharacter.pointsHom_pointsMulEquiv]

/-- **The scalars are the kernel of the vector action, in coordinates**: for `q` nondegenerate, the
isomorphism `O(ker ρ) ≅ O(𝔾_m)`. -/
noncomputable def vectorActionKernelCoordinateIso (hq : IsDiscrNondegenerate q) :
    _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra b)
        (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)) ≅
      _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  CommHopfAlgCat.kernelIsoOfPoints (vectorActionMap b) (scalarMap b)
    (fun _ _ _ ↦ mapDomain_vectorActionMap_eq_one_iff_mem_range b hq)
    fun _ _ _ ↦ mapDomain_scalarMap_injective b

/-- In coordinates, the scalars as an isomorphism onto the kernel of the vector action induce the
scalars as a morphism to `GSpin(q)`. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_vectorActionKernelCoordinateIso_hom (hq : IsDiscrNondegenerate q) :
    CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra b)
        (CommHopfAlgCat.kernelHopfIdeal (vectorActionMap b)) ≫
          (vectorActionKernelCoordinateIso b hq).hom =
      scalarMap b :=
  CommHopfAlgCat.mkQuotient_comp_kernelIsoOfPoints_hom _ _ _ _

/-- **`𝔾_m` is the kernel of the vector action `ρ : GSpin(q) ⟶ O(q)`**, as group schemes over `R`,
for `q` nondegenerate of any rank and with no assumption on `2`. -/
noncomputable def scalarIsoVectorActionKernel (hq : IsDiscrNondegenerate q) :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (_root_.CommHopfAlgCat.of R R[T;T⁻¹])) ≅
      CommHopfAlgCat.kernelSpec (vectorActionMap b) :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (vectorActionKernelCoordinateIso b hq).op

/-- **The isomorphism `𝔾_m ≅ ker ρ` followed by the inclusion `ker ρ ⟶ GSpin(q)`** is the morphism
of the scalars. -/
@[reassoc (attr := simp)]
theorem scalarIsoVectorActionKernel_hom_comp_kernelSpecι (hq : IsDiscrNondegenerate q) :
    (scalarIsoVectorActionKernel b hq).hom ≫ CommHopfAlgCat.kernelSpecι (vectorActionMap b) =
      scalar b := by
  rw [scalarIsoVectorActionKernel, Functor.mapIso_hom, Iso.op_hom,
    CommHopfAlgCat.kernelSpecι_def, CommHopfAlgCat.hopfSpec_map_comp_quotientSpecι,
    mkQuotient_comp_vectorActionKernelCoordinateIso_hom, scalar_def]

/-! ### Rank at most one -/

/-- **In rank at most one every point of `GSpin(q)` is a scalar**, for every quadratic form. -/
theorem pointsHom_scalarMap_surjective_of_le_one (hn : n ≤ 1) :
    Function.Surjective (Cocharacter.pointsHom A (scalarMap b).hom) := by
  have := Fin.subsingleton_iff_le_one.mpr hn
  intro y
  obtain ⟨c, hc⟩ := (scalarSpecialCliffordGroup_bijective_of_isPrincipal
    (algebraMap_injective_of_projective (baseChangeForm q A))).2
    (pointsMulEquiv b A y)
  exact ⟨c, (pointsMulEquiv b A).injective (by rw [pointsMulEquiv_pointsHom_scalarMap, hc])⟩

/-- In rank at most one the coordinate morphism `O(GSpin(q)) ⟶ O(𝔾_m)` of the scalars is an
isomorphism, for every quadratic form. -/
theorem isIso_scalarMap_of_le_one (hn : n ≤ 1) : IsIso (scalarMap b) :=
  CommHopfAlgCat.isIso_of_bijective_points _ fun A _ _ ↦ by
    simp only [← BialgHom.mapDomain_apply]
    refine ⟨mapDomain_scalarMap_injective b, fun y ↦ ?_⟩
    obtain ⟨c, rfl⟩ := pointsHom_scalarMap_surjective_of_le_one b hn y
    obtain ⟨x, rfl⟩ := (MultiplicativeGroup.pointsMulEquiv (R := R)).surjective c
    exact ⟨x, (Cocharacter.pointsHom_pointsMulEquiv _ x).symm⟩

/-- **`GSpin(q) = 𝔾_m` in rank at most one**, for every quadratic form: the scalars
`𝔾_m ⟶ GSpin(q)` are an isomorphism of group schemes. -/
theorem isIso_scalar_of_le_one (hn : n ≤ 1) : IsIso (scalar b) := by
  have := isIso_scalarMap_of_le_one b hn
  rw [scalar_def]
  infer_instance

end TauCeti.GeneralSpin
