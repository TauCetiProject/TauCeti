/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.Torus
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable
import TauCeti.LinearAlgebra.QuadraticForm.Split.UpperTriangular

/-!
# The upper triangular subgroup of `ker(det) ⊆ O(q_l)` over every ring

Let `q_l(x) = Σ_{2i < l} x_i x_{l-1-i}` be the standard split form on `Rˡ`
(`TauCeti.QuadraticForm.splitForm`) over a commutative ring `R`, with no assumption on `2`. This
file constructs the subgroup of upper triangular matrices of the determinant-one subgroup scheme
`ker(det) ⊆ O(q_l)` (`TauCeti.QuadraticOrthogonal.detKernelGroupScheme`), as a closed subgroup
scheme over `R`, and identifies its points with values in every `R`-algebra. For odd `l` the ambient
group is the special orthogonal group scheme `SO(q_l)`. For even `l` it is larger than `SO(q_l)` in
characteristic two, but its upper triangular subgroup lies in `SO(q_l)`; see
`TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.SplitForm.UpperTriangular.Even`.

The defining Hopf ideal is the join of the Hopf ideal of `ker(det) ⊆ O(q_l)` and the upper
triangular Hopf ideal of `GL_l`, as for the upper triangular subgroup of `SO_l^J`
(`TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular`), to which it is related by conjugation
when `2` is invertible. The diagonal torus `diag(t₁, …, tₙ, (1), tₙ⁻¹, …, t₁⁻¹)`
(`TauCeti.AntidiagonalSpecialOrthogonal.splitFormDiagonalTorus`) factors through the upper
triangular subgroup as a closed subgroup scheme.

## Main declarations

In the namespace `TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular`:

* `pointsSubgroup`: the upper triangular matrices of determinant one preserving `q_l`, with
  `pointsSubgroupMap`, entrywise mapping along a ring homomorphism.
* `pointsSubgroupMap_surjective`: these matrices lift along every surjective ring homomorphism along
  which units lift.
* `definingHopfIdeal`, `coordinateHopfAlgebra` and `groupScheme`: the closed subgroup scheme of
  `GL_l`, with its closed immersion `inclusion` into `ker(det) ⊆ O(q_l)`.
* `orthogonalHopfIdeal`: the Hopf ideal of the coordinate Hopf algebra of `ker(det) ⊆ O(q_l)`
  cutting out the upper triangular subgroup, with
  `mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff`.
* `pointsMulEquiv`: the points with values in an `R`-algebra `A` are `pointsSubgroup l A`, naturally
  in `A` (`pointsMulEquiv_mapValue`). They form a solvable group (`isSolvable_points`).
* `diagonalTorus`: the diagonal torus as a closed subgroup scheme of the upper triangular subgroup.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, for the special orthogonal group scheme of the
  standard split form over any ring.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3, for the upper triangular subgroup of the
  orthogonal groups in the antidiagonal model.

The construction follows
`TauCeti.Algebra.AlgebraicGroup.AntidiagonalSpecialOrthogonal.UpperTriangular.Basic`.
-/

public section

open AlgebraicGeometry CategoryTheory Matrix WithConv
open TauCeti.QuadraticForm (splitForm)

namespace TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular

universe u v w

/-! ### The point groups -/

section PointsSubgroup

variable (l : ℕ) (A : Type w) [CommRing A]

/-- **The upper triangular points of `ker(det) ⊆ O(q_l)` over `A`**: the upper triangular matrices
of determinant one preserving `q_l`. -/
noncomputable def pointsSubgroup : Subgroup (GL (Fin l) A) :=
  QuadraticOrthogonal.detKernelPointsSubgroup A l (splitForm A l) A ⊓ upperTriangularGroup (Fin l) A

variable {l A}

/-- Membership in the upper triangular points of `ker(det) ⊆ O(q_l)`. -/
@[simp]
theorem mem_pointsSubgroup_iff (g : GL (Fin l) A) :
    g ∈ pointsSubgroup l A ↔
      ((∀ x, splitForm A l ((g : Matrix (Fin l) (Fin l) A) *ᵥ x) = splitForm A l x) ∧
        (g : Matrix (Fin l) (Fin l) A).det = 1) ∧
          (g : Matrix (Fin l) (Fin l) A).IsUpperTriangular := by
  rw [pointsSubgroup, Subgroup.mem_inf, UpperTriangularGroup.mem_iff,
    QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff]

/-- The upper triangular points of `ker(det) ⊆ O(q_l)` are the points of `ker(det) ⊆ O(q_l)`, for
the form `q_l` over any ring `R` below `A`, that are upper triangular. -/
theorem pointsSubgroup_eq_inf (R : Type u) [CommRing R] [Algebra R A] :
    pointsSubgroup l A =
      QuadraticOrthogonal.detKernelPointsSubgroup R l (splitForm R l) A ⊓
        upperTriangularGroup (Fin l) A := by
  ext g
  rw [mem_pointsSubgroup_iff, Subgroup.mem_inf, UpperTriangularGroup.mem_iff,
    QuadraticOrthogonal.mem_detKernelPointsSubgroup_splitForm_iff]

/-- The upper triangular points of `ker(det) ⊆ O(q_l)` form a solvable group. -/
instance isSolvable_pointsSubgroup : Group.IsSolvable (pointsSubgroup l A) :=
  Group.isSolvable_of_isSolvable_injective
    (f := Subgroup.inclusion (inf_le_right :
      pointsSubgroup l A ≤ upperTriangularGroup (Fin l) A))
    (Subgroup.inclusion_injective _)

variable {B : Type v} [CommRing B]

/-- Entrywise mapping along a ring homomorphism preserves the upper triangular points of
`ker(det) ⊆ O(q_l)`. -/
theorem map_mem_pointsSubgroup (f : A →+* B) {g : GL (Fin l) A} (hg : g ∈ pointsSubgroup l A) :
    Matrix.GeneralLinearGroup.map f g ∈ pointsSubgroup l B := by
  let _ : Algebra A B := f.toAlgebra
  -- The matrix of `g` over `B` is the image of its matrix under the algebra morphism `A → B`.
  let p := (QuadraticOrthogonal.detKernelPointsMulEquiv A l (splitForm A l) A).symm
    ⟨g, (Subgroup.mem_inf.mp hg).1⟩
  have hp := QuadraticOrthogonal.coe_detKernelPointsMulEquiv_mapValue A l (splitForm A l) A
    (Algebra.ofId A B) p
  rw [MulEquiv.apply_symm_apply] at hp
  rw [pointsSubgroup_eq_inf A]
  exact ⟨hp ▸ Subtype.property _,
    UpperTriangularGroup.mem_iff.mpr
      ((UpperTriangularGroup.mem_iff.mp (Subgroup.mem_inf.mp hg).2).map f)⟩

/-- The homomorphism of upper triangular point groups of `ker(det) ⊆ O(q_l)` induced by a ring
homomorphism. -/
noncomputable def pointsSubgroupMap (f : A →+* B) : pointsSubgroup l A →* pointsSubgroup l B :=
  ((Matrix.GeneralLinearGroup.map f).comp (pointsSubgroup l A).subtype).codRestrict _
    fun g ↦ map_mem_pointsSubgroup f g.property

/-- The induced map on upper triangular points is entrywise mapping of matrices. -/
@[simp]
theorem coe_pointsSubgroupMap (f : A →+* B) (g : pointsSubgroup l A) :
    (pointsSubgroupMap f g : GL (Fin l) B) = Matrix.GeneralLinearGroup.map f (g : GL (Fin l) A) :=
  (rfl)

/-- **Upper triangular points of `ker(det) ⊆ O(q_l)` lift** along every surjective ring homomorphism
along which units lift. Nothing is assumed of `2`. -/
theorem pointsSubgroupMap_surjective (f : A →+* B) (hf : Function.Surjective f)
    (hu : Function.Surjective (Units.map (f : A →* B))) :
    Function.Surjective (pointsSubgroupMap (l := l) f) := by
  intro g
  obtain ⟨⟨hq, hdet⟩, hg⟩ := (mem_pointsSubgroup_iff _).mp g.property
  obtain ⟨g', hg', hq', hdet', hmap⟩ :=
    QuadraticForm.exists_isUpperTriangular_map_eq f hf hu hg hq hdet
  refine ⟨⟨Matrix.GeneralLinearGroup.mk'' g' (by rw [hdet']; exact isUnit_one),
    (mem_pointsSubgroup_iff _).mpr ⟨⟨hq', hdet'⟩, hg'⟩⟩, Subtype.ext ?_⟩
  rw [coe_pointsSubgroupMap]
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  exact congrArg (fun M ↦ M i j) hmap

end PointsSubgroup

/-! ### The defining Hopf ideal and the group scheme -/

variable (R : Type u) [CommRing R] (l : ℕ)

/-- **The defining Hopf ideal of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`**: the join of
the Hopf ideal of `ker(det) ⊆ O(q_l)` and the upper triangular Hopf ideal of `GL_l`. -/
noncomputable def definingHopfIdeal : HopfIdeal R (GeneralLinear.coordinateHopfAlgebra R l) :=
  QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l) ⊔
    GeneralLinear.UpperTriangular.definingHopfIdeal R l

/-- The defining Hopf ideal is the join of those of `ker(det) ⊆ O(q_l)` and of the upper triangular
matrices. -/
theorem definingHopfIdeal_def :
    definingHopfIdeal R l =
      QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l) ⊔
        GeneralLinear.UpperTriangular.definingHopfIdeal R l :=
  (rfl)

/-- The Hopf ideal of `ker(det) ⊆ O(q_l)` is contained in that of its upper triangular subgroup. -/
theorem le_definingHopfIdeal :
    QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l) ≤ definingHopfIdeal R l :=
  le_sup_left

/-- The defining Hopf ideal is finitely generated as an ideal. -/
theorem definingHopfIdeal_toIdeal_fg : (definingHopfIdeal R l).toIdeal.FG := by
  rw [definingHopfIdeal_def, QuadraticOrthogonal.detKernelHopfIdeal_def, HopfIdeal.sup_toIdeal,
    HopfIdeal.sup_toIdeal, SpecialLinear.definingHopfIdeal_toIdeal]
  exact (Submodule.FG.sup (QuadraticOrthogonal.definingHopfIdeal_toIdeal_fg R l _)
    (Submodule.fg_span_singleton _)).sup
      (GeneralLinear.weightParabolicDefiningHopfIdeal_toIdeal_fg R _)

/-- The coordinate Hopf algebra of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`. -/
noncomputable abbrev coordinateHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  CommHopfAlgCat.quotient (GeneralLinear.coordinateHopfAlgebra R l) (definingHopfIdeal R l)

/-- Restriction of functions from `ker(det) ⊆ O(q_l)` to its upper triangular subgroup. -/
noncomputable def coordinateMap :
    QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l) ⟶
      coordinateHopfAlgebra R l :=
  CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R l)
    (le_definingHopfIdeal R l)

/-- Restriction from `ker(det) ⊆ O(q_l)` to its upper triangular subgroup is the
quotient-to-quotient morphism of the inclusion of Hopf ideals. -/
theorem coordinateMap_def :
    coordinateMap R l =
      CommHopfAlgCat.quotientMapOfLe (GeneralLinear.coordinateHopfAlgebra R l)
        (le_definingHopfIdeal R l) :=
  (rfl)

/-- Restricting from `GL_l` to `ker(det) ⊆ O(q_l)` and then to the upper triangular subgroup is the
quotient map of the defining Hopf ideal. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_coordinateMap :
    CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
        (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l)) ≫ coordinateMap R l =
      CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
        (definingHopfIdeal R l) := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe _ _

/-- **The Hopf ideal of `ker(det) ⊆ O(q_l)` cutting out the upper triangular subgroup**: the image
of the upper triangular Hopf ideal of `GL_l` under restriction of functions. -/
noncomputable def orthogonalHopfIdeal :
    HopfIdeal R (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l)) :=
  (GeneralLinear.UpperTriangular.definingHopfIdeal R l).map
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
      (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom

/-- The Hopf ideal of the upper triangular subgroup in the coordinate Hopf algebra of
`ker(det) ⊆ O(q_l)` is the image of the upper triangular Hopf ideal of `GL_l`. -/
theorem orthogonalHopfIdeal_def :
    orthogonalHopfIdeal R l =
      (GeneralLinear.UpperTriangular.definingHopfIdeal R l).map
        (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
          (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom :=
  (rfl)

/-- The Hopf ideal of the upper triangular subgroup in the coordinate Hopf algebra of
`ker(det) ⊆ O(q_l)` is generated by the restrictions of the matrix coordinates strictly below the
diagonal. -/
theorem orthogonalHopfIdeal_toIdeal :
    (orthogonalHopfIdeal R l).toIdeal =
      Ideal.span ((CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
        (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom ''
          GeneralLinear.UpperTriangular.definingRelationSet R l) := by
  rw [orthogonalHopfIdeal, HopfIdeal.map_toIdeal,
    GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal, Ideal.map_span, RingHom.coe_coe]

/-- **The inverse image in `O(GL_l)` of the Hopf ideal of the upper triangular subgroup of
`ker(det) ⊆ O(q_l)` is its defining Hopf ideal.** -/
theorem comapOfSurjective_orthogonalHopfIdeal :
    (orthogonalHopfIdeal R l).comapOfSurjective
        (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra R l)
          (QuadraticOrthogonal.detKernelHopfIdeal R l (splitForm R l))).hom
        (CommHopfAlgCat.mkQuotient_surjective _ _) =
      definingHopfIdeal R l := by
  rw [orthogonalHopfIdeal, HopfIdeal.comapOfSurjective_map, definingHopfIdeal_def, sup_comm]
  congr 1
  ext x
  rw [HopfIdeal.mem_kerOfSurjective, CommHopfAlgCat.mkQuotient_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, HopfIdeal.mem_toIdeal]

/-- **The upper triangular subgroup of `ker(det) ⊆ O(q_l)`**, a closed subgroup scheme of `GL_l` and
of `ker(det) ⊆ O(q_l)`. For odd `l` it is the upper triangular subgroup of `SO(q_l)`. -/
noncomputable abbrev groupScheme :=
  CommHopfAlgCat.quotientSpec (GeneralLinear.coordinateHopfAlgebra R l) (definingHopfIdeal R l)

/-- The closed-subgroup inclusion of the upper triangular subgroup into `ker(det) ⊆ O(q_l)`. -/
noncomputable def inclusion :
    groupScheme R l ⟶ QuadraticOrthogonal.detKernelGroupScheme R l (splitForm R l) :=
  CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R l)
    (le_definingHopfIdeal R l)

/-- The inclusion into `ker(det) ⊆ O(q_l)` is the closed immersion of the inclusion of Hopf
ideals. -/
theorem inclusion_def :
    inclusion R l =
      CommHopfAlgCat.quotientSpecMapOfLe (GeneralLinear.coordinateHopfAlgebra R l)
        (le_definingHopfIdeal R l) :=
  (rfl)

/-- The upper triangular subgroup is a closed subgroup scheme of `ker(det) ⊆ O(q_l)`. -/
instance isClosedImmersion_inclusion : IsClosedImmersion (inclusion R l).hom.hom.left := by
  rw [inclusion_def]
  infer_instance

/-- Including the upper triangular subgroup into `ker(det) ⊆ O(q_l)` and then into `GL_l` is its
inclusion into `GL_l` as the closed subgroup cut out by its defining Hopf ideal. -/
@[reassoc (attr := simp)]
theorem inclusion_comp_detKernelInclusion :
    inclusion R l ≫ QuadraticOrthogonal.detKernelInclusion R l (splitForm R l) =
      GeneralLinear.hopfIdealInclusion R l (definingHopfIdeal R l) := by
  rw [inclusion_def, QuadraticOrthogonal.detKernelInclusion_def,
    GeneralLinear.hopfIdealInclusion_def, GeneralLinear.hopfIdealInclusion_def,
    ← Category.assoc, CommHopfAlgCat.quotientSpecMapOfLe_comp_quotientSpecι]

/-! ### Algebra-valued points -/

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- A point of `ker(det) ⊆ O(q_l)` lies in the closed subgroup cut out by `orthogonalHopfIdeal`
exactly when its matrix is upper triangular. -/
@[simp↓]
theorem mem_quotientPointsSubgroup_orthogonalHopfIdeal_iff
    (g : HopfAlgebra.points (R := R)
      (H := QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
      (CommAlgCat.of R A)) :
    g ∈ CommHopfAlgCat.quotientPointsSubgroup
        (QuadraticOrthogonal.detKernelCoordinateHopfAlgebra R l (splitForm R l))
        (orthogonalHopfIdeal R l) (CommAlgCat.of R A) ↔
      (QuadraticOrthogonal.detKernelPointsMulEquiv R l (splitForm R l) A g : GL (Fin l) A) ∈
        upperTriangularGroup (Fin l) A := by
  rw [orthogonalHopfIdeal_def,
    CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff,
    GeneralLinear.UpperTriangular.mem_definingPointsSubgroup_iff,
    ← QuadraticOrthogonal.detKernelPointsMulEquiv_coe,
    CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.quotientPointsHom_apply]

/-- The matrix subgroup of `GL_l(A)` cut out by the defining Hopf ideal is the group of upper
triangular points of `ker(det) ⊆ O(q_l)`. -/
theorem hopfIdealPointsSubgroup_definingHopfIdeal :
    GeneralLinear.hopfIdealPointsSubgroup l (definingHopfIdeal R l) A = pointsSubgroup l A := by
  rw [definingHopfIdeal, GeneralLinear.hopfIdealPointsSubgroup_sup,
    QuadraticOrthogonal.hopfIdealPointsSubgroup_detKernelHopfIdeal,
    GeneralLinear.UpperTriangular.hopfIdealPointsSubgroup_eq, pointsSubgroup_eq_inf R]

/-- **The points of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`**: the group of
algebra-valued points of its coordinate Hopf algebra is the group of upper triangular matrices of
determinant one preserving `q_l`. -/
noncomputable def pointsMulEquiv :
    HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l) (CommAlgCat.of R A) ≃*
      pointsSubgroup l A :=
  (GeneralLinear.hopfIdealPointsSubgroupMulEquiv l (definingHopfIdeal R l)
    (CommAlgCat.of R A)).trans
    (MulEquiv.subgroupCongr (hopfIdealPointsSubgroup_definingHopfIdeal R l))

/-- Under the point equivalences, the quotient-point inclusion into `GL_l` is the inclusion of
the upper triangular points of `ker(det) ⊆ O(q_l)`. -/
theorem pointsMulEquiv_coe
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l) (CommAlgCat.of R A)) :
    GeneralLinear.pointsMulEquiv l
        (CommHopfAlgCat.quotientPointsHom
          (GeneralLinear.coordinateHopfAlgebra R l) (definingHopfIdeal R l)
          (CommAlgCat.of R A) f) =
      (pointsMulEquiv R l (A := A) f : GL (Fin l) A) := by
  rw [pointsMulEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]

/-- The ambient point attached to an upper triangular point of `ker(det) ⊆ O(q_l)` is the
general-linear point of its matrix. -/
@[simp↓]
theorem quotientPointsHom_pointsMulEquiv_symm (g : pointsSubgroup l A) :
    CommHopfAlgCat.quotientPointsHom
        (GeneralLinear.coordinateHopfAlgebra R l) (definingHopfIdeal R l)
        (CommAlgCat.of R A) ((pointsMulEquiv R l (A := A)).symm g) =
      (GeneralLinear.pointsMulEquiv (R := R) (A := A) l).symm (g : GL (Fin l) A) := by
  apply (GeneralLinear.pointsMulEquiv (R := R) (A := A) l).injective
  rw [pointsMulEquiv_coe, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

variable {B : Type v} [CommRing B] [Algebra R B]

/-- **The points of the upper triangular subgroup are natural in the value algebra**:
postcomposition of Hopf points agrees with entrywise mapping of matrices. -/
theorem pointsMulEquiv_mapValue (phi : A →ₐ[R] B)
    (f : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l) (CommAlgCat.of R A)) :
    pointsMulEquiv R l (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R l) phi f) =
      pointsSubgroupMap (phi : A →+* B) (pointsMulEquiv R l (A := A) f) := by
  apply Subtype.ext
  rw [coe_pointsSubgroupMap, ← pointsMulEquiv_coe, ← pointsMulEquiv_coe,
    ← CommHopfAlgCat.mapValue_quotientPointsHom, GeneralLinear.pointsMulEquiv_mapValue]

/-- **Points of the upper triangular subgroup lift** along every surjective morphism of `R`-algebras
along which units lift. -/
theorem mapValue_surjective (phi : A →ₐ[R] B) (hphi : Function.Surjective phi)
    (hu : Function.Surjective (Units.map (phi : A →* B))) :
    Function.Surjective (AlgHom.mapValue (H := coordinateHopfAlgebra R l) phi) := by
  intro p
  obtain ⟨g, hg⟩ := pointsSubgroupMap_surjective (l := l) (phi : A →+* B) hphi hu
    (pointsMulEquiv R l (A := B) p)
  refine ⟨(pointsMulEquiv R l (A := A)).symm g, (pointsMulEquiv R l (A := B)).injective ?_⟩
  rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, hg]

/-- Every algebra-valued point group of the upper triangular subgroup of `ker(det) ⊆ O(q_l)` is
solvable. -/
theorem isSolvable_points :
    Group.IsSolvable
      (HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R l) (CommAlgCat.of R A)) :=
  Group.isSolvable_of_isSolvable_injective
    (f := (pointsMulEquiv R l (A := A)).toMonoidHom) (pointsMulEquiv R l (A := A)).injective

end Points

/-! ### The diagonal torus -/

/-- The general-linear weight torus of the diagonal torus kills the defining Hopf ideal of the upper
triangular subgroup: its matrix is diagonal and lies in `ker(det) ⊆ O(q_l)`. -/
theorem definingHopfIdeal_toIdeal_le_ker_weightTorusCoordinateMap :
    (definingHopfIdeal R l).toIdeal ≤
      RingHom.ker (GeneralLinear.weightTorusCoordinateMap (R := R)
        (diagonalTorusWeight.{u} l)).hom.toAlgHom.toRingHom := by
  rw [definingHopfIdeal, HopfIdeal.sup_toIdeal, sup_le_iff]
  refine ⟨detKernelHopfIdeal_splitForm_toIdeal_le_ker_weightTorusCoordinateMap R l,
    GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal_le_ker R l _ fun i j hji ↦ ?_⟩
  have h := congrFun₂ (GeneralLinear.map_genericMatrix_weightTorusCoordinateMap
    (R := R) (diagonalTorusWeight.{u} l)) i j
  rw [Matrix.map_apply, GeneralLinear.genericMatrix_apply,
    Matrix.diagonal_apply_ne _ (ne_of_gt hji)] at h
  exact h

/-- **The coordinate morphism of the diagonal torus of the upper triangular subgroup of
`ker(det) ⊆ O(q_l)`.** Its direction is opposite to the represented group-scheme morphism. -/
noncomputable def diagonalTorusCoordinateMap :
    coordinateHopfAlgebra R l ⟶
      (DiagonalizableGroup.coordinateRing R
        (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))).obj :=
  CommHopfAlgCat.liftQuotient (definingHopfIdeal R l)
    (GeneralLinear.weightTorusCoordinateMap (diagonalTorusWeight l))
    (definingHopfIdeal_toIdeal_le_ker_weightTorusCoordinateMap R l)

/-- Restricting from `ker(det) ⊆ O(q_l)` to its upper triangular subgroup and then to the diagonal
torus is restriction to the diagonal torus of `ker(det) ⊆ O(q_l)`. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_diagonalTorusCoordinateMap :
    coordinateMap R l ≫ diagonalTorusCoordinateMap R l =
      splitFormDiagonalTorusCoordinateMap R l := by
  rw [coordinateMap_def]
  exact CommHopfAlgCat.quotientMapOfLe_comp_liftQuotient_eq _ _ _ _ _
    (mkQuotient_comp_splitFormDiagonalTorusCoordinateMap R l)

/-- The coordinate morphism of the diagonal torus of the upper triangular subgroup is surjective
over every commutative base ring. -/
theorem diagonalTorusCoordinateMap_surjective :
    Function.Surjective (diagonalTorusCoordinateMap R l).hom :=
  CommHopfAlgCat.liftQuotient_surjective_of_surjective _ _ _
    (GeneralLinear.weightTorusCoordinateMap_surjective _ span_range_diagonalTorusWeight_eq_top)

/-- **The diagonal torus of the upper triangular subgroup of `ker(det) ⊆ O(q_l)`**, as a
group-scheme morphism from the rank-`l / 2` split torus. -/
noncomputable def diagonalTorus :
    SplitTorus.groupScheme R (ULift.{u} (Fin (l / 2))) ⟶ groupScheme R l :=
  eqToHom
      (DiagonalizableGroup.groupScheme_def R
        (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))) ≫
    (hopfSpec (CommRingCat.of R)).map (diagonalTorusCoordinateMap R l).op

/-- The diagonal torus of the upper triangular subgroup is relative spectrum applied to its
coordinate morphism. -/
theorem diagonalTorus_def :
    diagonalTorus R l =
      eqToHom
          (DiagonalizableGroup.groupScheme_def R
            (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))) ≫
        (hopfSpec (CommRingCat.of R)).map (diagonalTorusCoordinateMap R l).op :=
  (rfl)

/-- **The diagonal torus of `ker(det) ⊆ O(q_l)` factors through its upper triangular
subgroup.** -/
@[reassoc (attr := simp)]
theorem diagonalTorus_comp_inclusion :
    diagonalTorus R l ≫ inclusion R l = splitFormDiagonalTorus R l := by
  simp only [diagonalTorus_def, inclusion_def, CommHopfAlgCat.quotientSpecMapOfLe_def,
    splitFormDiagonalTorus_def, ← coordinateMap_comp_diagonalTorusCoordinateMap, coordinateMap_def,
    op_comp, Functor.map_comp, Category.assoc]

/-- The diagonal torus is a closed subgroup scheme of the upper triangular subgroup. -/
instance isClosedImmersion_diagonalTorus :
    IsClosedImmersion (diagonalTorus R l).hom.hom.left := by
  rw [diagonalTorus]
  exact (CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff
    (DiagonalizableGroup.groupScheme_def R
      (SplitTorus.characterGroup (ULift.{u} (Fin (l / 2))))) _).mpr
    (diagonalTorusCoordinateMap_surjective R l)

end TauCeti.AntidiagonalSpecialOrthogonal.SplitFormUpperTriangular
