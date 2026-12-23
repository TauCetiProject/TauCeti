/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.FreeModule.Basic
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.FreeModule.Similitude
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.QuotientIso
import TauCeti.LinearAlgebra.End.ScalarExtension.Equiv

/-!
# The orthogonal group scheme of a quadratic module is the kernel of the multiplier

Let `q` be a quadratic form on a finite free module `V` over a commutative ring `R`. The orthogonal
group scheme `O(q)` (`TauCeti.QuadraticOrthogonal.FreeModule.groupScheme`) is the kernel of the
multiplier character `GO(q) → 𝔾_m` of the orthogonal similitude group scheme
(`TauCeti.QuadraticSimilitude.FreeModule.multiplier`), as group schemes and not only on points: the
quotient of the coordinate Hopf algebra of `GO(q)` by the kernel Hopf ideal of the multiplier is the
coordinate Hopf algebra of `O(q)`. On points the inclusion `O(q) → GO(q)` is `g ↦ (g, 1)`. Nothing
is assumed of `q` or of `2`.

## Main declarations

* `TauCeti.QuadraticSimilitude.FreeModule.multiplierKernelHopfIdeal`: the Hopf ideal of the kernel
  of the multiplier, and its points `multiplierKernelPointsMulEquiv`.
* `TauCeti.QuadraticSimilitude.FreeModule.multiplierKernelIso` and
  `TauCeti.QuadraticSimilitude.FreeModule.multiplierKernelGroupSchemeIso`: `O(q)` is the kernel.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.1, for the orthogonal and orthogonal
  similitude groups of a quadratic space over a ring.
-/

public section

open CategoryTheory TensorProduct WithConv
open scoped LaurentPolynomial

namespace TauCeti.QuadraticSimilitude.FreeModule

universe u v w

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] (q : QuadraticForm R V)

/-- The Hopf ideal of the kernel of the multiplier `GO(q) → 𝔾_m`. -/
noncomputable def multiplierKernelHopfIdeal : HopfIdeal R (coordinateHopfAlgebra q) :=
  CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap q)

/-- `multiplierKernelHopfIdeal` is the kernel Hopf ideal of the multiplier coordinate morphism. -/
theorem multiplierKernelHopfIdeal_def :
    multiplierKernelHopfIdeal q = CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap q) :=
  (rfl)

/-- **A point of `GO(q)` lies in the kernel of the multiplier exactly when its multiplier is
`1`.** -/
@[simp↓]
theorem mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff {A : Type w} [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra q) (CommAlgCat.of R A)) :
    p ∈ CommHopfAlgCat.quotientPointsSubgroup (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q) (CommAlgCat.of R A) ↔
      pointsMulEquiv q A p ∈
        (QuadraticMap.similitudeMultiplier (q.scalarExtension A)).ker := by
  rw [multiplierKernelHopfIdeal_def, ← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff,
    MonoidHom.mem_ker, ← multiplicativeGroupPointsMulEquiv_comp_multiplierCoordinateMap,
    EmbeddingLike.map_eq_one_iff]

/-- **The points of the kernel of the multiplier are the orthogonal group of `q_A`**: the
similitudes `(g, 1)`, identified with `g`. -/
noncomputable def multiplierKernelPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A) ≃*
      QuadraticMap.orthogonalGroup (q.scalarExtension A) :=
  (CommHopfAlgCat.quotientPointsMulEquivOfMemIff _ (multiplierKernelHopfIdeal q)
    (pointsMulEquiv q A) _ (mem_quotientPointsSubgroup_multiplierKernelHopfIdeal_iff q)).trans
    (QuadraticMap.kerSimilitudeMultiplierMulEquiv (q.scalarExtension A))

/-- The point of `GO(q)` underlying a point of the kernel of the multiplier is `(g, 1)` for its
orthogonal automorphism `g`. -/
theorem coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal (A : Type w) [CommRing A]
    [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) :
    (pointsMulEquiv q A (CommHopfAlgCat.quotientPointsHom _ (multiplierKernelHopfIdeal q)
        (CommAlgCat.of R A) p) : ((A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) × Aˣ) =
      ((multiplierKernelPointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)), 1) := by
  rw [← QuadraticMap.coe_kerSimilitudeMultiplierMulEquiv_symm, multiplierKernelPointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    CommHopfAlgCat.coe_quotientPointsMulEquivOfMemIff]

/-- **The points of the kernel of the multiplier are natural in the value algebra.** -/
theorem multiplierKernelPointsMulEquiv_mapValue_rTensor {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) (x : A ⊗[R] V) :
    (multiplierKernelPointsMulEquiv q B (AlgHom.mapValue (H := CommHopfAlgCat.quotient
        (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)) φ p) :
          (B ⊗[R] V) ≃ₗ[B] (B ⊗[R] V)) (φ.toLinearMap.rTensor V x) =
      φ.toLinearMap.rTensor V
        ((multiplierKernelPointsMulEquiv q A p : (A ⊗[R] V) ≃ₗ[A] (A ⊗[R] V)) x) := by
  have h := (pointsMulEquiv_mapValue q φ (CommHopfAlgCat.quotientPointsHom _
    (multiplierKernelHopfIdeal q) (CommAlgCat.of R A) p)).1 x
  rwa [CommHopfAlgCat.mapValue_quotientPointsHom,
    coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal,
    coe_pointsMulEquiv_quotientPointsHom_multiplierKernelHopfIdeal] at h

/-- Points of the kernel of the multiplier and of `O(q)` with the same automorphism still have the
same automorphism after changing the value algebra. -/
private theorem pointsMulEquiv_mapValue_congr {A B : Type*} [CommRing A] [Algebra R A]
    [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (x : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A))
    (y : HopfAlgebra.points (R := R) (H := QuadraticOrthogonal.FreeModule.coordinateHopfAlgebra q)
      (CommAlgCat.of R A))
    (h : multiplierKernelPointsMulEquiv q A x =
      QuadraticOrthogonal.FreeModule.pointsMulEquiv q A y) :
    multiplierKernelPointsMulEquiv q B (AlgHom.mapValue (H := CommHopfAlgCat.quotient
        (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)) φ x) =
      QuadraticOrthogonal.FreeModule.pointsMulEquiv q B (AlgHom.mapValue
        (H := QuadraticOrthogonal.FreeModule.coordinateHopfAlgebra q) φ y) := by
  refine Subtype.ext (LinearEquiv.eq_of_forall_apply_rTensor
    (multiplierKernelPointsMulEquiv_mapValue_rTensor q φ x) ?_)
  rw [h]
  exact QuadraticOrthogonal.FreeModule.pointsMulEquiv_mapValue_rTensor q φ y

/-- **`O(q)` is the kernel of the multiplier `GO(q) → 𝔾_m`**: the coordinate Hopf algebra of `O(q)`
is isomorphic to the quotient of that of `GO(q)` by the kernel Hopf ideal of the multiplier. The
isomorphism matches the points with the same action on `A ⊗[R] V`
(`pointsMulEquiv_comp_multiplierKernelIso_hom`). -/
noncomputable def multiplierKernelIso :
    QuadraticOrthogonal.FreeModule.coordinateHopfAlgebra q ≅
      CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) :=
  CommHopfAlgCat.isoOfPoints (fun A ↦ QuadraticMap.orthogonalGroup (q.scalarExtension A))
    (fun A ↦ multiplierKernelPointsMulEquiv q A)
    (fun A ↦ QuadraticOrthogonal.FreeModule.pointsMulEquiv q A)
    fun φ x y h ↦ pointsMulEquiv_mapValue_congr q φ.hom x y h

/-- **The identification of `O(q)` with the kernel of the multiplier preserves the action on
`A ⊗[R] V`**: the point `(g, 1)` of the kernel corresponds to the point `g` of `O(q)`. -/
@[simp]
theorem pointsMulEquiv_comp_multiplierKernelIso_hom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := CommHopfAlgCat.quotient (coordinateHopfAlgebra q)
        (multiplierKernelHopfIdeal q)) (CommAlgCat.of R A)) :
    QuadraticOrthogonal.FreeModule.pointsMulEquiv q A (toConv (p.ofConv.comp
        ((multiplierKernelIso q).hom.hom :
          QuadraticOrthogonal.FreeModule.coordinateHopfAlgebra q →ₐ[R]
            CommHopfAlgCat.quotient (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q)))) =
      multiplierKernelPointsMulEquiv q A p := by
  unfold multiplierKernelIso
  exact CommHopfAlgCat.apply_comp_isoOfPoints_hom _ _ _
    (fun φ x y h ↦ pointsMulEquiv_mapValue_congr q φ.hom x y h) (CommAlgCat.of R A) p
    (multiplierKernelPointsMulEquiv q A) (QuadraticOrthogonal.FreeModule.pointsMulEquiv q A)
    fun y hy ↦ pointsMulEquiv_mapValue_congr q p.ofConv _ y hy

/-- **The kernel of the multiplier, as a closed subgroup scheme of `GO(q)`, is `O(q)`.** -/
noncomputable def multiplierKernelGroupSchemeIso :
    CommHopfAlgCat.quotientSpec (coordinateHopfAlgebra q) (multiplierKernelHopfIdeal q) ≅
      QuadraticOrthogonal.FreeModule.groupScheme q :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (multiplierKernelIso q).op

/-- The identification of group schemes is the spectrum of the one of coordinate algebras. -/
theorem multiplierKernelGroupSchemeIso_def :
    multiplierKernelGroupSchemeIso q =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).mapIso (multiplierKernelIso q).op :=
  (rfl)

end TauCeti.QuadraticSimilitude.FreeModule
