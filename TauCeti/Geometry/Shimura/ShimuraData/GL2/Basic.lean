/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.StandardHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
public import TauCeti.Geometry.Shimura.ShimuraData.Pure
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.Hopf.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.CartanInvolution
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient
import TauCeti.Geometry.Shimura.ShimuraData.GeneralLinearHodge
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normal

/-!
# The pure Shimura datum of `GL₂`

The conjugacy class of the standard homomorphism `h : S → GL₂` over `ℝ`,
`h(a + b i) = [[a, b], [-b, a]]`, makes the rational group `GL₂` a pure Shimura datum
`(GL₂, ℍ^±)`, the datum of the modular curves. Its points are identified with the union
`ℍ^± = ℂ ∖ ℝ` of the two half-planes, equivariantly for the Möbius action of `GL₂(ℝ)`.

The three axioms are checked on `h`.

* **SV1.** Over `ℂ` the homomorphism `h` is `(z₁, z₂) ↦ z₁ P + z₂ Q` for complementary projections
  `P` and `Q`, so it acts on `𝔤𝔩₂` through the characters `1`, `z₁ / z₂` and `z₂ / z₁`.
* **SV2.** The quotient of `GL₂` by its center is `PGL₂`, on which conjugation by
  `h(i) = [[0, 1], [-1, 0]]` is a Cartan involution
  (`TauCeti.ProjectiveGeneralLinear.isCartanInvolution_innerConjugationIso_S_inv`).
* **SV3.** If the composite of `h` with a rational quotient `GL₂ → PGL₂ → Q` is trivial, then the
  kernel of `GL₂(ℂ) → Q(ℂ)` is a normal subgroup containing a conjugate of every diagonal matrix.
  Such a subgroup is all of `GL₂(ℂ)`, so `Q` is trivial.

## Main definitions

* `TauCeti.Shimura.PureDatum.gl2`: the pure Shimura datum `(GL₂, ℍ^±)`.
* `TauCeti.Shimura.PureDatum.gl2.realPointsMulEquiv`: the real points of its group are `GL₂(ℝ)`.
* `TauCeti.Shimura.PureDatum.gl2.rationalPointsMulEquiv`: its rational points are `GL₂(ℚ)`.
* `TauCeti.Shimura.PureDatum.gl2.point`: the standard homomorphism, as a point of the datum.
* `TauCeti.Shimura.PureDatum.gl2.pointEquiv`: the points of the datum are `ℍ^±`.

## Main results

* `TauCeti.Shimura.PureDatum.gl2_G` and `TauCeti.Shimura.PureDatum.gl2_X`: the group and the
  conjugacy class of the datum.
* `TauCeti.DeligneTorus.hasShimuraAdjointHodgeTypes_standardHom`: SV1 for the standard
  homomorphism.
* `TauCeti.Shimura.eq_unit_comp_counit_of_comp_standardHomRat`: a rational homomorphism from `GL₂`
  which is trivial on the standard homomorphism is trivial.
* `TauCeti.Shimura.PureDatum.gl2.pointEquiv_smul`: the identification of the points with `ℍ^±` is
  equivariant.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5.
-/

public section

noncomputable section

open CategoryTheory TauCeti.GeneralLinear WithConv
open scoped TensorProduct MatrixGroups

namespace TauCeti

/-! ### Axiom SV1 -/

namespace DeligneTorus

/-- **Axiom SV1 for the standard homomorphism** `S → GL₂`: only the Hodge types `(-1, 1)`,
`(0, 0)` and `(1, -1)` occur in `𝔤𝔩₂`. -/
theorem hasShimuraAdjointHodgeTypes_standardHom : HasShimuraAdjointHodgeTypes standardHom :=
  hasShimuraAdjointHodgeTypes_of_eq_smul_add_smul _ _ fun s ↦
    (congrArg Units.val (standardMatrix_apply s)).symm.trans (coe_standardMatrix_complex s)

end DeligneTorus

namespace Shimura

open DeligneTorus

local notation "κ₂" => ProjectiveGeneralLinear.conjugationMap 2 ℚ

/-- The standard homomorphism `S → GL₂` over `ℝ`, with target the real scalar extension of the
rational group `GL₂`: the homomorphism `TauCeti.DeligneTorus.comoduleDeligneHom` of the tautological
representation of `S` on `ℂ` in the basis `(i, 1)`. -/
def standardHomRat :
    CommHopfAlgCat.baseChange (K := ℝ) (GeneralLinear.coordinateHopfAlgebra ℚ 2) ⟶
      _root_.CommHopfAlgCat.of ℝ S :=
  letI := tautologicalComodule
  comoduleDeligneHom Complex.basisIOne

/-- `standardHomRat` is the homomorphism of the tautological representation of `S` on `ℂ` in the
basis `(i, 1)`. -/
theorem standardHomRat_def :
    letI := tautologicalComodule
    standardHomRat = comoduleDeligneHom Complex.basisIOne :=
  (rfl)

/-- `standardHomRat` is the standard homomorphism transported along `O(GL₂)_ℝ ≃ O(GL₂, ℝ)`. -/
theorem standardHomRat_eq_comp_standardHom :
    standardHomRat = (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom ≫ standardHom := by
  let := tautologicalComodule
  refine _root_.CommHopfAlgCat.hom_ext ?_
  rw [standardHomRat_def, comoduleDeligneHom_hom, _root_.CommHopfAlgCat.hom_comp, standardHom_def,
    _root_.CommHopfAlgCat.hom_ofHom]

/-- **The matrix of a point of `standardHomRat` is that of the standard homomorphism**, when its
point of the rational group `GL₂` is read through restriction of scalars. -/
-- Simplify before `BialgHom.mapDomain` is unfolded.
@[simp↓]
theorem pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat {A : Type*} [CommRing A]
    [Algebra ℝ A] [Algebra ℚ A] (s : WithConv (S →ₐ[ℝ] A)) :
    GeneralLinear.pointsMulEquiv (R := ℚ) 2 ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := A)).symm
        (BialgHom.mapDomain standardHomRat.hom s)) = standardMatrix A s := by
  rw [GeneralLinear.pointsMulEquiv_baseChangePointsMulEquiv_symm, standardMatrix_apply,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    standardHomRat_eq_comp_standardHom, Iso.inv_hom_id_assoc]

/-! ### Axiom SV2 -/

/-- The point `h(i)` of `GL₂(ℝ)` is the image of the point `[[0, 1], [-1, 0]]` of `SL₂(ℝ)`. -/
private theorem mapPointsFunctor_standardHom_imaginaryUnitPoint :
    standardHom.mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint =
      (SpecialLinear.coordinateMap ℝ 2).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ)
        ((SpecialLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm
          ((ModularGroup.S : SL(2, ℤ)) : SL(2, ℝ))⁻¹) := by
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
    ← BialgHom.mapDomain_apply]
  refine (GeneralLinear.pointsMulEquiv 2).injective ((standardMatrix_apply _).symm.trans
    (Eq.trans (Units.ext ?_) (SpecialLinear.toGL_pointsMulEquiv ℝ 2 _)))
  rw [MulEquiv.apply_symm_apply, coe_standardMatrix_imaginaryUnitPoint,
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- **Axiom SV2 for the standard homomorphism**: conjugation by `h(i)` is a Cartan involution of
`PGL₂`. -/
private theorem isCartanInvolutionAtI_conjugationMap :
    IsCartanInvolutionAtI (CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat) := by
  rw [standardHomRat_eq_comp_standardHom,
    ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp_assoc,
    IsCartanInvolutionAtI.iso_hom_comp_iff, IsCartanInvolutionAtI.iff_innerConjugationIso,
    CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply,
    mapPointsFunctor_standardHom_imaginaryUnitPoint,
    ← CommHopfAlgCat.Hom.mapPointsFunctor_comp_app_apply, ← SpecialLinear.conjugationMap_def]
  exact ProjectiveGeneralLinear.isCartanInvolution_innerConjugationIso_S_inv

/-! ### Axiom SV3 -/

/-- The matrix `[[i, 1], [-i, 1]]`, which diagonalizes the standard homomorphism. -/
private def diagonalizer : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![Complex.I, 1; -Complex.I, 1]
    (by simp [Matrix.det_fin_two, ← two_mul])

/-- The matrix of `diagonalizer`. -/
private theorem coe_diagonalizer :
    (diagonalizer : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 1; -Complex.I, 1] :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

/-- Conjugation by `diagonalizer` carries `h(s)` to the diagonal matrix of the coordinates of
`s`. -/
private theorem diagonal_eq_conj_standardMatrix (s : WithConv (S →ₐ[ℝ] ℂ)) :
    Matrix.GeneralLinearGroup.diagonal ![(complexSplitting ℂ s).1, (complexSplitting ℂ s).2] =
      diagonalizer * standardMatrix ℂ s * diagonalizer⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, coe_diagonalizer, Matrix.GeneralLinearGroup.coe_diagonal_apply]
  refine Eq.trans ?_ (mul_standardMatrix s).symm
  congr 2
  ext i
  fin_cases i <;> simp

/-- A normal subgroup of `GL₂(ℂ)` containing the image of the standard homomorphism contains all
diagonal matrices, and so is `GL₂(ℂ)`. -/
private theorem eq_top_of_forall_standardMatrix_mem {N : Subgroup (GL (Fin 2) ℂ)} [N.Normal]
    (hN : ∀ s : WithConv (S →ₐ[ℝ] ℂ), standardMatrix ℂ s ∈ N) : N = ⊤ := by
  refine eq_top_of_normal_of_diagonal_mem (Units.mk0 2 two_ne_zero)
    (fun h ↦ by simpa using congrArg Units.val h) fun t ↦ ?_
  have ht := diagonal_eq_conj_standardMatrix ((complexSplitting ℂ).symm (t 0, t 1))
  have ht' : ![t 0, t 1] = t := by
    ext i
    fin_cases i <;> simp
  rw [MulEquiv.apply_symm_apply, ht'] at ht
  exact ht ▸ ‹N.Normal›.conj_mem _ (hN _) diagonalizer

/-- **The standard homomorphism detects rational homomorphisms from `GL₂`**: a rational homomorphism
which becomes trivial after composition with the standard homomorphism is trivial. -/
theorem eq_unit_comp_counit_of_comp_standardHomRat {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2)
    (h : CommHopfAlgCat.baseChangeMap f ≫ standardHomRat =
      _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S).comp
        (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q)))) :
    f = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom ℚ _).comp (Bialgebra.counitBialgHom ℚ Q)) := by
  let F : GL (Fin 2) ℂ →* WithConv (Q →ₐ[ℚ] ℂ) :=
    (BialgHom.mapDomain f.hom).comp (GeneralLinear.pointsMulEquiv 2).symm.toMonoidHom
  -- The kernel on complex points contains `h(S(ℂ))`, so it is everything.
  have hF : F.ker = ⊤ := eq_top_of_forall_standardMatrix_mem fun s ↦ by
    rw [MonoidHom.mem_ker, ← pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      ← CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp, h,
      _root_.CommHopfAlgCat.hom_ofHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, map_one]
  -- A homomorphism from `GL₂` is determined by its effect on the complex points.
  refine _root_.CommHopfAlgCat.hom_ext
    (BialgHom.eq_unit_comp_counit_of_forall_mapDomain_eq_one ℂ fun p ↦ ?_)
  have hp : F (GeneralLinear.pointsMulEquiv 2 p) = 1 :=
    MonoidHom.mem_ker.1 (hF ▸ Subgroup.mem_top _)
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at hp

/-- The rational nontriviality condition for the standard homomorphism. -/
theorem isNontrivialOnRationalQuotients_standardHomRat :
    IsNontrivialOnRationalQuotients standardHomRat :=
  .of_forall_eq_unit_comp_counit fun _ f h ↦ eq_unit_comp_counit_of_comp_standardHomRat f h

namespace PureDatum

/-! ### The datum -/

private theorem baseChangeMap_centerQuotientι_comp :
    CommHopfAlgCat.baseChangeMap (K := ℝ)
        (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι ≫ standardHomRat =
      ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).mapIso
        (ProjectiveGeneralLinear.generalLinearCenterQuotientIso 2 ℚ).symm).hom ≫
        CommHopfAlgCat.baseChangeMap κ₂ ≫ standardHomRat := by
  rw [← ProjectiveGeneralLinear.generalLinearCenterQuotientIso_inv_comp 2 ℚ, ← Category.assoc]
  exact congrArg (· ≫ standardHomRat)
    ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _)

/-- **The pure Shimura datum `(GL₂, ℍ^±)`** of the modular curves: the rational group `GL₂` with the
`GL₂(ℝ)`-conjugacy class of the standard homomorphism `a + b i ↦ [[a, b], [-b, a]]`. -/
-- The group and the class occur in the types of the comparison maps below.
@[expose]
def gl2 : PureDatum :=
  ofHom (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2) standardHomRat
    (by
      rw [standardHomRat_eq_comp_standardHom]
      exact hasShimuraAdjointHodgeTypes_standardHom.comp_of_injective _
        (ConcreteCategory.bijective_of_isIso (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom).1)
    (by
      rw [baseChangeMap_centerQuotientι_comp, IsCartanInvolutionAtI.iso_hom_comp_iff]
      exact isCartanInvolutionAtI_conjugationMap)
    (isNontrivialOnRationalQuotients_standardHomRat.baseChangeMap_comp_of_faithfullyFlat _
      (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.faithfullyFlat_centerQuotientι)

/-- The group of the datum `gl2` is `GL₂`. -/
theorem gl2_G : gl2.G = GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2 :=
  rfl

/-- The class of the datum `gl2` is the conjugacy class of the standard homomorphism. -/
theorem gl2_X : gl2.X = ShimuraData.ConjugacyClass.ofHom standardHomRat :=
  rfl

namespace gl2

/-- The standard homomorphism, as a point of the datum `gl2`. -/
def point : gl2.Point :=
  ofHom.point _ _ _ _ _

/-- The base point of `gl2` is the standard homomorphism. -/
@[simp]
theorem coe_point : point.val = standardHomRat :=
  ofHom.coe_point _ _ _ _ _

/-- The real points of the group of `gl2` are the invertible real matrices. -/
def realPointsMulEquiv :
    HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ) ≃* GL (Fin 2) ℝ :=
  (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm.trans
      (GeneralLinear.pointsMulEquiv 2)

/-- The matrix of a real point of the group of `gl2` is the matrix of the point of `GL₂` that it
restricts to. -/
theorem realPointsMulEquiv_def
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) :
    realPointsMulEquiv g = GeneralLinear.pointsMulEquiv 2
      ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
        (A := GeneralLinear.coordinateHopfAlgebra ℚ 2) (R := ℝ)).symm g) :=
  (rfl)

/-- The matrix of a real point of the group of `gl2` consists of its values at the matrix entries
of the generic rational matrix. -/
theorem realPointsMulEquiv_apply
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (i j : Fin 2) :
    realPointsMulEquiv g i j = g.ofConv (1 ⊗ₜ[ℚ] genericMatrix ℚ 2 i j) := by
  rw [genericMatrix_apply]
  refine (congrArg (fun M : GL (Fin 2) ℝ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    ((pointToGeneralLinear_apply ..).trans ?_)
  exact AlgHom.baseChangePointsMulEquiv_symm_apply ..

/-- The rational points of the group of `gl2` are the invertible rational matrices. -/
def rationalPointsMulEquiv : gl2.RationalPoints ≃* GL (Fin 2) ℚ :=
  GeneralLinear.pointsMulEquiv 2

/-- The matrix of a rational point of the group of `gl2` is its matrix as a point of `GL₂`. -/
theorem rationalPointsMulEquiv_def (q : gl2.RationalPoints) :
    rationalPointsMulEquiv q = GeneralLinear.pointsMulEquiv 2 q :=
  (rfl)

/-- The matrix of a rational point of the group of `gl2` consists of its values at the entries of
the generic rational matrix. -/
theorem rationalPointsMulEquiv_apply (q : gl2.RationalPoints) (i j : Fin 2) :
    rationalPointsMulEquiv q i j = q.ofConv (GeneralLinear.genericMatrix ℚ 2 i j) := by
  rw [rationalPointsMulEquiv_def, genericMatrix_apply]
  -- The group of `gl2` is by definition `GL₂`, so `q` is a point of `GL₂`.
  exact (congrArg (fun M : GL (Fin 2) ℚ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    (pointToGeneralLinear_apply (R := ℚ) (A := ℚ) 2 q i j)

/-- The real matrix of a rational point of the group of `gl2` is its rational matrix. -/
@[simp]
theorem realPointsMulEquiv_pointsBaseChange (q : gl2.RationalPoints) :
    realPointsMulEquiv (AlgHom.pointsBaseChange (A := gl2.G.obj.obj) ℝ q) =
      (rationalPointsMulEquiv q).map (algebraMap ℚ ℝ) := by
  rw [realPointsMulEquiv_def, rationalPointsMulEquiv_def, AlgHom.pointsBaseChange_def]
  -- The group of `gl2` is by definition `GL₂`, so `q` is a point of `GL₂`.
  exact (congrArg (GeneralLinear.pointsMulEquiv 2) (MulEquiv.symm_apply_apply _ _)).trans
    (GeneralLinear.pointsMulEquiv_mapValue 2 (Algebra.ofId ℚ ℝ) q)

/-- The points of `gl2`, read as conjugates of the standard homomorphism over `ℝ`. -/
private def pointEquivOrbit : gl2.Point ≃ MulAction.orbit
    (HopfAlgebra.points (R := ℝ) (H := GeneralLinear.coordinateHopfAlgebra ℝ 2)
      (CommAlgCat.of ℝ ℝ)) standardHom :=
  (ShimuraData.ConjugacyClass.mapPointEquiv (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2)
    (X := ShimuraData.ConjugacyClass.ofHom standardHom) (Y := gl2.X)
    (by rw [gl2_X, standardHomRat_eq_comp_standardHom,
      ShimuraData.ConjugacyClass.map_ofHom])).symm.trans
      (Set.equivOfEq (ShimuraData.ConjugacyClass.orbit_ofHom standardHom))

private theorem coe_pointEquivOrbit (x : gl2.Point) :
    (pointEquivOrbit x).val = (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv ≫ x.val := by
  rw [pointEquivOrbit]
  -- `Set.equivOfEq` does not change underlying homomorphisms.
  exact ShimuraData.ConjugacyClass.coe_mapPointEquiv_symm_apply _ _ x

/-- **The points of the datum `gl2` are `ℍ^± = ℂ ∖ ℝ`**, through `g h g⁻¹ ↦ g • i`, where `h` is
the standard homomorphism. -/
def pointEquiv : gl2.Point ≃ UpperLowerHalfPlane :=
  pointEquivOrbit.trans orbitStandardHomEquiv

/-- **The identification of the points of `gl2` with `ℍ^±` is `GL₂(ℝ)`-equivariant**, for
conjugation and the Möbius action. -/
@[simp]
theorem pointEquiv_smul
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) (x : gl2.Point) :
    pointEquiv (g • x) = realPointsMulEquiv g • pointEquiv x := by
  have h : pointEquivOrbit (g • x) = BialgHom.mapDomain
      (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv.hom g • pointEquivOrbit x :=
    Subtype.ext <| (coe_pointEquivOrbit _).trans <| (CommHopfAlgCat.Hom.comp_smul _ g x.val).trans
      (congrArg (_ • ·) (coe_pointEquivOrbit x).symm)
  rw [pointEquiv, Equiv.trans_apply, Equiv.trans_apply, h, orbitStandardHomEquiv_smul]
  -- `realPointsMulEquiv` is by definition `baseChangePointsMulEquiv.symm` followed by
  -- `pointsMulEquiv 2`. `rw` cannot unfold the composite here, because the group of `gl2` is `GL₂`
  -- only by definition (`gl2_G`).
  exact congrArg (· • _) (GeneralLinear.pointsMulEquiv_baseChangePointsMulEquiv_symm ℚ ℝ 2 g).symm

/-- The inverse of `pointEquiv` sends `z = x + i y` to the conjugate of the standard homomorphism
by `[[y, x], [0, 1]]`, read on the real scalar extension of the rational group. -/
@[simp]
theorem coe_pointEquiv_symm_apply (z : UpperLowerHalfPlane) :
    (pointEquiv.symm z).val = (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom ≫
      (((GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm z.sectionGL :
        HopfAlgebra.points (R := ℝ) (H := GeneralLinear.coordinateHopfAlgebra ℝ 2)
          (CommAlgCat.of ℝ ℝ)) • standardHom) := by
  refine (Iso.inv_comp_eq _).1 ((coe_pointEquivOrbit _).symm.trans ?_)
  rw [← coe_orbitStandardHomEquiv_symm_apply, pointEquiv, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply]

/-- The standard homomorphism corresponds to the point `i`. -/
@[simp]
theorem pointEquiv_point : pointEquiv point = UpperLowerHalfPlane.I := by
  have h : pointEquivOrbit point = ⟨(1 :
      HopfAlgebra.points (R := ℝ) (H := GeneralLinear.coordinateHopfAlgebra ℝ 2)
        (CommAlgCat.of ℝ ℝ)) • standardHom, MulAction.mem_orbit _ _⟩ := by
    refine Subtype.ext ?_
    rw [coe_pointEquivOrbit, coe_point, standardHomRat_eq_comp_standardHom, Iso.inv_hom_id_assoc]
    exact (one_smul _ standardHom).symm
  rw [pointEquiv, Equiv.trans_apply, h, orbitStandardHomEquiv_mk, map_one, one_smul]

end gl2

end PureDatum

end Shimura

end TauCeti

end
