/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique

/-!
# The determinant-one subgroup scheme of an orthogonal group scheme

For a commutative ring `R` and a quadratic form `q` on `Rⁿ`, this file constructs the closed
subgroup scheme `ker(det) ⊆ O(q)` of `GLₙ`, cut out by the join of the defining Hopf ideal of
`O(q)` (`TauCeti.QuadraticOrthogonal.definingHopfIdeal`) and the determinant kernel
(`TauCeti.SpecialLinear.definingHopfIdeal`), as `TauCeti.AntidiagonalSpecialOrthogonal` does for
the antidiagonal constant form. Its points over a commutative `R`-algebra `A` are the
determinant-one matrices preserving `q_A`.

For `n` odd and `q` nondegenerate this is the special orthogonal group scheme `SO(q)`. For `n`
even it is `SO(q)` only once `2` is invertible: in characteristic two `det` is trivial on `O(q)`,
and `SO(q)` is instead the kernel of the Dickson invariant.

## Main declarations

* `TauCeti.QuadraticOrthogonal.detKernelHopfIdeal`: the Hopf ideal of `ker(det) ⊆ O(q)` in
  `O(GLₙ)`.
* `TauCeti.QuadraticOrthogonal.detKernelGroupScheme` and
  `TauCeti.QuadraticOrthogonal.detKernelInclusion`: the group scheme and its closed immersion into
  `GLₙ`.
* `TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup`,
  `TauCeti.QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal` and
  `TauCeti.QuadraticOrthogonal.detKernelPointsMulEquiv`: its points are the determinant-one
  matrices preserving `q_A`.
* `TauCeti.QuadraticOrthogonal.coe_detKernelPointsMulEquiv_mapValue`: the points identification
  is natural in the value algebra.
* `TauCeti.QuadraticOrthogonal.coe_pointsMulEquiv_quotientPointsHom_of_mkQuotient_comp`: a group
  mapping compatibly to a closed subgroup of `O(q)` and to `ker(det) ⊆ O(q)` has the same matrices
  in both.
* `TauCeti.QuadraticOrthogonal.detKernelPointsSubgroup_fin_one_eq_bot`: in rank one the group is
  trivial.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for orthogonal and special orthogonal group
  schemes of quadratic spaces over rings.
-/

public section

open CategoryTheory Matrix

namespace TauCeti.QuadraticOrthogonal

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-- **The Hopf ideal of `ker(det) ⊆ O(q)`**: the join of the defining Hopf ideal of `O(q)` and
the determinant kernel. -/
noncomputable def detKernelHopfIdeal : HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R n) :=
  definingHopfIdeal R n q ⊔ SpecialLinear.definingHopfIdeal R n

/-- The Hopf ideal of `ker(det) ⊆ O(q)` is the join of the form and determinant Hopf ideals. -/
theorem detKernelHopfIdeal_def :
    detKernelHopfIdeal R n q = definingHopfIdeal R n q ⊔ SpecialLinear.definingHopfIdeal R n :=
  (rfl)

/-- The Hopf ideal of `O(q)` is contained in that of `ker(det) ⊆ O(q)`. -/
theorem definingHopfIdeal_le_detKernelHopfIdeal :
    definingHopfIdeal R n q ≤ detKernelHopfIdeal R n q := by
  rw [detKernelHopfIdeal_def]
  exact le_sup_left

/-- The coordinate Hopf algebra of `ker(det) ⊆ O(q)`. -/
noncomputable abbrev detKernelCoordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra R n) (detKernelHopfIdeal R n q)

/-- The finite-type coordinate Hopf algebra of the determinant kernel of `O(q)`. -/
noncomputable def finiteTypeDetKernelCoordinateHopfAlgebra : FiniteTypeCommHopfAlgCat R :=
  FiniteTypeCommHopfAlgCat.quotient
    (FiniteTypeCommHopfAlgCat.of R (GeneralLinear.coordinateHopfAlgebra R n))
    (detKernelHopfIdeal R n q)

/-- The finite-type object has the determinant kernel quotient as its underlying algebra. -/
@[simp]
theorem finiteTypeDetKernelCoordinateHopfAlgebra_obj :
    (finiteTypeDetKernelCoordinateHopfAlgebra R n q).obj =
      detKernelCoordinateHopfAlgebra R n q := by
  rw [finiteTypeDetKernelCoordinateHopfAlgebra]

/-- **The group scheme `ker(det) ⊆ O(q)`**, the closed subgroup scheme of `GLₙ` of
determinant-one matrices preserving `q`. -/
noncomputable abbrev detKernelGroupScheme :=
  CommHopfAlgCat.quotientSpec (GeneralLinear.coordinateHopfAlgebra R n) (detKernelHopfIdeal R n q)

/-- The closed-subgroup inclusion of `ker(det) ⊆ O(q)` into the general linear group scheme. -/
noncomputable def detKernelInclusion : detKernelGroupScheme R n q ⟶ GeneralLinear.groupScheme R n :=
  GeneralLinear.hopfIdealInclusion R n (detKernelHopfIdeal R n q)

/-- The inclusion is the generic Hopf-ideal closed immersion at `detKernelHopfIdeal`, the Hopf
ideal of `ker(det) ⊆ O(q)`. -/
theorem detKernelInclusion_def :
    detKernelInclusion R n q = GeneralLinear.hopfIdealInclusion R n (detKernelHopfIdeal R n q) := by
  rw [detKernelInclusion]

/-- The inclusion of `ker(det) ⊆ O(q)` into `GLₙ` is a closed immersion. -/
instance isClosedImmersion_detKernelInclusion :
    AlgebraicGeometry.IsClosedImmersion (detKernelInclusion R n q).hom.hom.left := by
  rw [detKernelInclusion_def]
  infer_instance

/-! ### Algebra-valued points -/

section Points

variable (A : Type w) [CommRing A] [Algebra R A]

/-- The points of `ker(det) ⊆ O(q)` over `A`: the determinant-one matrices preserving `q_A`. -/
noncomputable def detKernelPointsSubgroup : Subgroup (GL (Fin n) A) :=
  pointsSubgroup R n q A ⊓ (Matrix.GeneralLinearGroup.det : GL (Fin n) A →* Aˣ).ker

variable {R n q A} in
/-- Membership in the points of `ker(det) ⊆ O(q)`: `g` preserves `q_A` and has determinant one. -/
@[simp]
theorem mem_detKernelPointsSubgroup_iff (g : GL (Fin n) A) :
    g ∈ detKernelPointsSubgroup R n q A ↔
      g ∈ pointsSubgroup R n q A ∧ (g : Matrix (Fin n) (Fin n) A).det = 1 := by
  rw [detKernelPointsSubgroup, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

variable {R n q A} in
/-- Membership in the points of `ker(det) ⊆ O(q)`, in terms of the determinant character of
`GLₙ(A)`: `g` preserves `q_A` and lies in its kernel. -/
theorem mem_detKernelPointsSubgroup_iff_det_eq_one (g : GL (Fin n) A) :
    g ∈ detKernelPointsSubgroup R n q A ↔
      g ∈ pointsSubgroup R n q A ∧ Matrix.GeneralLinearGroup.det g = 1 := by
  rw [detKernelPointsSubgroup, Subgroup.mem_inf, MonoidHom.mem_ker]

/-- **In rank one, `ker(det) ⊆ O(q)` is trivial**: a `1 × 1` matrix of determinant one is the
identity. -/
theorem detKernelPointsSubgroup_fin_one_eq_bot (q : QuadraticForm R (Fin 1 → R)) :
    detKernelPointsSubgroup R 1 q A = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot, Matrix.GeneralLinearGroup.eq_scalar_det g,
    ((mem_detKernelPointsSubgroup_iff_det_eq_one g).mp hg).2, map_one]

/-- **The ambient membership criterion**: the subgroup of `GLₙ(A)` cut out by the Hopf ideal of
`ker(det) ⊆ O(q)` is `detKernelPointsSubgroup R n q A`. -/
theorem hopfIdealPointsSubgroup_detKernelHopfIdeal :
    GeneralLinear.hopfIdealPointsSubgroup n (detKernelHopfIdeal R n q) A =
      detKernelPointsSubgroup R n q A := by
  rw [detKernelHopfIdeal, GeneralLinear.hopfIdealPointsSubgroup_sup,
    hopfIdealPointsSubgroup_definingHopfIdeal,
    SpecialLinear.hopfIdealPointsSubgroup_definingHopfIdeal, detKernelPointsSubgroup]

/-- **The points of `ker(det) ⊆ O(q)`**: the group of algebra-valued points of its coordinate Hopf
algebra is `detKernelPointsSubgroup R n q A`. -/
noncomputable def detKernelPointsMulEquiv :
    HopfAlgebra.points (R := R) (H := detKernelCoordinateHopfAlgebra R n q)
        (CommAlgCat.of R A) ≃*
      detKernelPointsSubgroup R n q A :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (detKernelHopfIdeal R n q)
      (CommAlgCat.of R A)).trans
    (MulEquiv.subgroupCongr (hopfIdealPointsSubgroup_detKernelHopfIdeal R n q A))

/-- Under the points identifications, the quotient-point inclusion is the inclusion of
`detKernelPointsSubgroup R n q A` into `GLₙ(A)`. -/
theorem detKernelPointsMulEquiv_coe
    (f : HopfAlgebra.points (R := R) (H := detKernelCoordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)) :
    GeneralLinear.pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
          (detKernelHopfIdeal R n q) (CommAlgCat.of R A) f) =
      (detKernelPointsMulEquiv R n q A f : GL (Fin n) A) := by
  rw [detKernelPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]

/-- **Naturality of the points identification**: changing the value algebra of a point of
`ker(det) ⊆ O(q)` along an algebra map `φ : A →ₐ[R] B`, with `B` in any universe, applies `φ` to
the entries of its matrix. -/
theorem coe_detKernelPointsMulEquiv_mapValue {B : Type*} [CommRing B] [Algebra R B]
    (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := detKernelCoordinateHopfAlgebra R n q)
      (CommAlgCat.of R A)) :
    (detKernelPointsMulEquiv R n q B
        (AlgHom.mapValue (H := detKernelCoordinateHopfAlgebra R n q) φ p) : GL (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B)
        (detKernelPointsMulEquiv R n q A p : GL (Fin n) A) := by
  rw [← detKernelPointsMulEquiv_coe, ← detKernelPointsMulEquiv_coe,
    ← GeneralLinear.pointsMulEquiv_mapValue, CommHopfAlgCat.mapValue_quotientPointsHom]

variable {R n q A} in
/-- **Comparison of matrices in a closed subgroup of `O(q)` and in `ker(det) ⊆ O(q)`**: let `g` and
`f` be the coordinate morphisms of homomorphisms from an affine group `K` to the closed subgroup of
`O(q)` cut out by `J`, and to `ker(det) ⊆ O(q)`. If they agree as homomorphisms to `O(q)`, then the
images of a point of `K` under both have the same matrix. -/
theorem coe_pointsMulEquiv_quotientPointsHom_of_mkQuotient_comp
    (J : HopfIdeal R (coordinateHopfAlgebra R n q)) {K : _root_.CommHopfAlgCat.{u} R}
    (g : CommHopfAlgCat.quotient (coordinateHopfAlgebra R n q) J ⟶ K)
    (f : detKernelCoordinateHopfAlgebra R n q ⟶ K)
    (hgf : CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R n q) J ≫ g =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R n)
        (definingHopfIdeal_le_detKernelHopfIdeal R n q) ≫ f)
    (p : HopfAlgebra.points (R := R) (H := K) (CommAlgCat.of R A)) :
    (pointsMulEquiv R n q A
        (CommHopfAlgCat.quotientPointsHom (coordinateHopfAlgebra R n q) J (CommAlgCat.of R A)
          ((CommHopfAlgCat.Hom.mapPointsFunctor g).app (CommAlgCat.of R A) p)) : GL (Fin n) A) =
      detKernelPointsMulEquiv R n q A
        ((CommHopfAlgCat.Hom.mapPointsFunctor f).app (CommAlgCat.of R A) p) := by
  -- Both sides are the matrix of the image of `p` in `GLₙ`.
  have hJ := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp J g _ hgf
    (CommAlgCat.of R A) p
  have hO := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (definingHopfIdeal R n q) _ _ (CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe_assoc _
      (definingHopfIdeal_le_detKernelHopfIdeal R n q) f) (CommAlgCat.of R A) p
  have hdet := CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp
    (detKernelHopfIdeal R n q) f _ rfl (CommAlgCat.of R A) p
  rw [← pointsMulEquiv_coe, ← hJ, ← hO, hdet]
  exact detKernelPointsMulEquiv_coe R n q A _

end Points

end TauCeti.QuadraticOrthogonal
