/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.BlockScalar
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Reductive
public import TauCeti.Geometry.Shimura.ShimuraData.GL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.PointsIso
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Symplectic.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Symplectic.CartanInvolution
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.CenterQuotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Center
import TauCeti.Analysis.Matrix.UnitaryGroup.Basic
import TauCeti.Geometry.Shimura.ShimuraData.GeneralLinearHodge

/-!
# The Siegel Shimura datum

The Siegel homomorphism `h : S → GSp₂ₘ` over `ℝ` is given on real points by `h(a + b i) = a - b J`.
It is the composite of the standard homomorphism `S → GL₂` with the block-scalar homomorphism
`GL₂ → GSp₂ₘ`, `g ↦ (g ⊗ 1, det g)`. Its `GSp₂ₘ(ℝ)`-conjugacy class makes the rational group `GSp₂ₘ`
a pure Shimura datum, the Siegel datum. The three axioms are checked on `h`.

* **SV1.** On `ℂ²ᵐ` the group `S` acts through the characters `z₁` and `z₂`, so it acts on `𝔤𝔩₂ₘ`
  through `1`, `z₁ / z₂` and `z₂ / z₁`. The Lie algebra of `GSp₂ₘ` embeds into that of
  `GL₂ₘ × 𝔾_m`.
* **SV2.** Conjugation by `h(i) = -J` is inverse transpose on `Sp₂ₘ`, a Cartan involution. It
  remains one on the adjoint group of `GSp₂ₘ`, onto whose complex points `Sp₂ₘ(ℂ)` surjects.
* **SV3.** A rational homomorphism from `GSp₂ₘ` which is trivial on `h` is trivial on `GL₂`, and
  `GL₂` generates `GSp₂ₘ` as a normal subgroup.

## Main definitions

* `TauCeti.Shimura.siegelHom`: the Siegel homomorphism.
* `TauCeti.Shimura.PureDatum.siegel`: the Siegel datum.
* `TauCeti.Shimura.PureDatum.siegel.point`: the Siegel homomorphism, as a point of the datum.
* `TauCeti.Shimura.PureDatum.siegel.ofGL2`: the morphism of data from that of the modular curves.

## Main results

* `TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real`: `h(a + b i) = a - b J`.
* `TauCeti.Shimura.PureDatum.siegel_G` and `TauCeti.Shimura.PureDatum.siegel_X`: the group and the
  conjugacy class of the datum.
* `TauCeti.Shimura.PureDatum.siegel.isIso_ofGL2_one`: for `m = 1` the Siegel datum is the datum of
  the modular curves.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.

The proof of SV2, including the argument that a lift of a twisted real point is unitary, follows
that of `TauCeti.ProjectiveGeneralLinear.isCartanInvolution_innerConjugationIso_S_inv` for `PGL₂`.
-/

public section

noncomputable section

open CategoryTheory Matrix WithConv TauCeti.DeligneTorus
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.Shimura

variable (m : ℕ)

/-- **The Siegel homomorphism** `h : S → GSp₂ₘ` over `ℝ`, in coordinates and with target the real
scalar extension of the rational group. On real points it is `a + b i ↦ a - b J`
(`TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real`). -/
def siegelHom :
    CommHopfAlgCat.baseChange (K := ℝ) (SymplecticSimilitude.coordinateHopfAlgebra ℚ m) ⟶
      _root_.CommHopfAlgCat.of ℝ S :=
  CommHopfAlgCat.baseChangeMap (SymplecticSimilitude.blockScalarMap ℚ m) ≫ standardHomRat

/-- The Siegel homomorphism is the block-scalar image of the standard homomorphism. -/
theorem siegelHom_def :
    siegelHom m =
      CommHopfAlgCat.baseChangeMap (SymplecticSimilitude.blockScalarMap ℚ m) ≫ standardHomRat :=
  (rfl)

/-- **The similitude of a point of the Siegel homomorphism** is `(h(s) ⊗ 1, det h(s))`, for the
matrix `h(s)` of the standard homomorphism. -/
theorem pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom {A : Type} [CommRing A]
    [Algebra ℝ A] [Algebra ℚ A] (s : WithConv (S →ₐ[ℝ] A)) :
    SymplecticSimilitude.pointsMulEquiv ℚ m A ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := A)).symm
        (BialgHom.mapDomain (siegelHom m).hom s)) =
      SymplecticSimilitude.blockScalarPoints ℚ m A (standardMatrix A s) := by
  rw [← pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat,
    ← SymplecticSimilitude.pointsMulEquiv_mapDomain_blockScalarMap, siegelHom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    CommHopfAlgCat.hom_baseChangeMap, BialgHom.baseChangePointsMulEquiv_symm_mapDomain]

/-- **The real points of the Siegel homomorphism**: `h(a + b i) = a - b J`. -/
theorem coe_pointsMulEquiv_siegelHom_real (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (((SymplecticSimilitude.pointsMulEquiv ℚ m ℝ ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := ℝ)).symm
        (BialgHom.mapDomain (siegelHom m).hom s)) : GL (Fin (m + m)) ℝ × ℝˣ).1 :
          GL (Fin (m + m)) ℝ) : Matrix (Fin (m + m)) (Fin (m + m)) ℝ) =
      (realPointsMulEquiv s : ℂ).re • 1 - (realPointsMulEquiv s : ℂ).im • JFin m ℝ := by
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints, GSp.coe_blockScalarFin, coe_standardMatrix_real,
    JFin_eq_submatrix, J, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
  ext i j
  simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;> simp

/-! ### Axiom SV3 -/

/-- The rational nontriviality condition for the Siegel homomorphism. -/
theorem isNontrivialOnRationalQuotients_siegelHom :
    IsNontrivialOnRationalQuotients (siegelHom m) := by
  refine .of_forall_eq fun Q f h ↦
    SymplecticSimilitude.eq_unit_comp_counit_of_comp_blockScalarMap m f
      (eq_unit_comp_counit_of_comp_standardHomRat _ (Eq.trans ?_ h))
  rw [siegelHom, ← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc]

/-! ### Axiom SV1 -/

/-- The matrix `M ⊗ 1` of size `2m`, in the block order of `TauCeti.JFin`. -/
private def blockScalarMatrix (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (m + m)) (Fin (m + m)) ℂ :=
  (fromBlocks (M 0 0 • 1) (M 0 1 • 1) (M 1 0 • 1) (M 1 1 • 1)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

private theorem blockScalarMatrix_smul_add_smul (a b : ℂ) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    blockScalarMatrix m (a • P + b • Q) =
      a • blockScalarMatrix m P + b • blockScalarMatrix m Q := by
  ext i j
  simp only [blockScalarMatrix, submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [add_mul, mul_assoc]

/-- **Axiom SV1 for the composite `S → GSp₂ₘ → GL₂ₘ`**, which acts on `ℂ²ᵐ` through the two
characters `z₁` and `z₂`. -/
private theorem hasShimuraAdjointHodgeTypes_inl_comp_siegelHom :
    HasShimuraAdjointHodgeTypes
      (CommHopfAlgCat.baseChangeMap (K := ℝ) (ConstantFormSimilitude.inl ℚ (m + m) ≫
        ConstantFormSimilitude.coordinateMap ℚ (m + m) (JFin m ℚ)) ≫ siegelHom m) := by
  rw [← HasShimuraAdjointHodgeTypes.iso_hom_comp_iff
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ (m + m)).symm]
  refine hasShimuraAdjointHodgeTypes_of_eq_smul_add_smul
    (blockScalarMatrix m !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2])
    (blockScalarMatrix m !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2]) fun s ↦ ?_
  rw [← blockScalarMatrix_smul_add_smul, ← coe_standardMatrix_complex, Iso.symm_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← GeneralLinear.pointsMulEquiv_baseChangePointsMulEquiv_symm, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, CommHopfAlgCat.hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain, BialgHom.mapDomain_apply]
  have hfst := ConstantFormSimilitude.pointsMulEquiv_matrixProjection ℚ (m + m) (JFin m ℚ)
    (CommAlgCat.of ℚ ℂ) ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)).symm
      (BialgHom.mapDomain (siegelHom m).hom s))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hfst
  refine (congrArg Units.val hfst).trans ?_
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints, GSp.coe_blockScalarFin, blockScalarMatrix]

/-- **Axiom SV1 for the Siegel homomorphism**: only the Hodge types `(-1, 1)`, `(0, 0)` and
`(1, -1)` occur in `𝔤𝔰𝔭₂ₘ`. -/
theorem hasShimuraAdjointHodgeTypes_siegelHom : HasShimuraAdjointHodgeTypes (siegelHom m) := by
  have hc : Function.Surjective
      (ConstantFormSimilitude.coordinateMap ℚ (m + m) (JFin m ℚ)).hom := by
    rw [ConstantFormSimilitude.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  have he : Function.Surjective
      (ConstantFormSimilitude.tensorProductIsoAmbient ℚ (m + m)).hom.hom :=
    (ConcreteCategory.bijective_of_isIso _).surjective
  -- Embed `GSp₂ₘ` into `GL₂ₘ × 𝔾_m`; the second factor is commutative.
  refine .of_surjective (CommHopfAlgCat.baseChangeMap (K := ℝ)
    ((ConstantFormSimilitude.tensorProductIsoAmbient ℚ (m + m)).hom ≫
      ConstantFormSimilitude.coordinateMap ℚ (m + m) (JFin m ℚ)))
    (CommHopfAlgCat.baseChangeMap_surjective _ (hc.comp he)) ?_
  refine (hasShimuraAdjointHodgeTypes_baseChange_tensorProduct_iff
    (A := GeneralLinear.coordinateHopfAlgebra ℚ (m + m))
    (B := _root_.CommHopfAlgCat.of ℚ ℚ[T;T⁻¹])).2
      ⟨?_, hasShimuraAdjointHodgeTypes_of_isCocomm _⟩
  have h := hasShimuraAdjointHodgeTypes_inl_comp_siegelHom m
  rw [← ConstantFormSimilitude.includeLeft_comp_tensorProductIsoAmbient_hom, Category.assoc,
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc] at h
  exact h

/-! ### Axiom SV2 -/

/-- The homomorphism `Sp₂ₘ → (GSp₂ₘ / Z)_ℝ` over `ℝ`, in coordinates. -/
private def symplecticAdjointMap :
    CommHopfAlgCat.baseChange (K := ℝ)
        (FiniteTypeCommHopfAlgCat.of ℚ
          (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotient.obj ⟶
      Symplectic.coordinateHopfAlgebra ℝ m :=
  CommHopfAlgCat.baseChangeMap (SymplecticSimilitude.symplecticCenterQuotientMap ℚ m) ≫
    (Symplectic.coordinateHopfAlgebraBaseChangeIso ℚ ℝ m).hom

variable {m}

private theorem symm_mapDomain_symplecticAdjointMap {A : Type} [CommRing A] [Algebra ℝ A]
    [Algebra ℚ A] (q : WithConv (Symplectic.coordinateHopfAlgebra ℝ m →ₐ[ℝ] A)) :
    (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := A)).symm
        (BialgHom.mapDomain (symplecticAdjointMap m).hom q) =
      BialgHom.mapDomain (SymplecticSimilitude.symplecticCenterQuotientMap ℚ m).hom
        ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := A)).symm
          (BialgHom.mapDomain
            (Symplectic.coordinateHopfAlgebraBaseChangeIso ℚ ℝ m).hom.hom q)) := by
  rw [symplecticAdjointMap, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
    MonoidHom.comp_apply, CommHopfAlgCat.hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain]

private theorem mapDomain_symplecticAdjointMap_eq_one_iff {A : Type} [CommRing A] [Algebra ℝ A]
    [Algebra ℚ A] {q : WithConv (Symplectic.coordinateHopfAlgebra ℝ m →ₐ[ℝ] A)} :
    BialgHom.mapDomain (symplecticAdjointMap m).hom q = 1 ↔
      Symplectic.pointsMulEquiv ℝ m (A := A) q ∈ Subgroup.center (GLSymplecticFin m A) := by
  rw [← MulEquiv.map_eq_one_iff (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := A)).symm,
    symm_mapDomain_symplecticAdjointMap,
    SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_eq_one_iff,
    Symplectic.pointsMulEquiv_baseChangePointsMulEquiv_symm]

private theorem mapDomain_symplecticAdjointMap_surjective :
    Function.Surjective (BialgHom.mapDomain (A := ℂ) (symplecticAdjointMap m).hom) := by
  intro p
  let e := AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := ℂ)
    (A := (FiniteTypeCommHopfAlgCat.of ℚ
          (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotient.obj)
  obtain ⟨q, hq⟩ :=
    SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap_surjective (m := m) ℂ (e.symm p)
  let i := Symplectic.coordinateHopfAlgebraBaseChangeIso ℚ ℝ m
  let q' := AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := ℂ) q
  have hi : BialgHom.mapDomain i.hom.hom (BialgHom.mapDomain i.inv.hom q') = q' := by
    rw [BialgHom.mapDomain_apply, BialgHom.mapDomain_apply]
    exact CommHopfAlgCat.toConv_comp_inv_comp_hom i (A := CommAlgCat.of ℝ ℂ) q'
  refine ⟨BialgHom.mapDomain i.inv.hom q', e.symm.injective ?_⟩
  exact (symm_mapDomain_symplecticAdjointMap _).trans ((congrArg _ ((congrArg _ hi).trans
    (MulEquiv.symm_apply_apply _ q))).trans hq)

/-- The matrix of `h(i)` is symplectic. -/
private theorem blockScalarFin_standardMatrix_mem :
    GSp.blockScalarFin m (standardMatrix ℝ imaginaryUnitPoint) ∈ GLSymplecticFin m ℝ := by
  rw [GLSymplecticFin.mem_iff, GSp.blockScalarFin_mul_JFin_mul_transpose,
    GeneralLinearGroup.val_det_apply, coe_standardMatrix_imaginaryUnitPoint]
  simp

variable (m) in
/-- The point `h(i) = -J` of `Sp₂ₘ(ℝ)`. -/
private def negJPoint :
    HopfAlgebra.points (R := ℝ) (H := Symplectic.coordinateHopfAlgebra ℝ m) (CommAlgCat.of ℝ ℝ) :=
  (Symplectic.pointsMulEquiv ℝ m (A := ℝ)).symm ⟨_, blockScalarFin_standardMatrix_mem⟩

private theorem coe_pointsMulEquiv_negJPoint :
    ((Symplectic.pointsMulEquiv ℝ m (A := ℝ) (negJPoint m) : GL (Fin (m + m)) ℝ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = -JFin m ℝ := by
  rw [negJPoint, MulEquiv.apply_symm_apply]
  exact GSp.coe_blockScalarFin_eq_neg_JFin coe_standardMatrix_imaginaryUnitPoint

/-- The image of `i` under the Siegel homomorphism in the adjoint group is the image of `-J`. -/
private theorem mapDomain_centerQuotientι_comp_siegelHom :
    BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
        (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫ siegelHom m).hom
          imaginaryUnitPoint =
      BialgHom.mapDomain (symplecticAdjointMap m).hom (negJPoint m) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := ℝ)).symm.injective
  rw [symm_mapDomain_symplecticAdjointMap,
    SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap, _root_.CommHopfAlgCat.hom_comp,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, CommHopfAlgCat.hom_baseChangeMap,
    BialgHom.baseChangePointsMulEquiv_symm_mapDomain]
  refine congrArg _ ((SymplecticSimilitude.pointsMulEquiv ℚ m ℝ).injective (Subtype.ext ?_))
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints,
    SymplecticSimilitude.coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap,
    Symplectic.pointsMulEquiv_baseChangePointsMulEquiv_symm, negJPoint, MulEquiv.apply_symm_apply]
  refine Prod.ext rfl (Units.ext ?_)
  rw [GeneralLinearGroup.val_det_apply, coe_standardMatrix_imaginaryUnitPoint]
  simp

/-- A symplectic matrix whose image in the adjoint group is a twisted real point for conjugation by
`h(i)` is unitary. -/
private theorem mem_unitaryGroup_of_comp_mem_twistedRealPoints
    (q : WithConv (Symplectic.coordinateHopfAlgebra ℝ m →ₐ[ℝ] ℂ))
    (hq : q.ofConv.comp (symplecticAdjointMap m).hom.toAlgHom ∈
      twistedRealPoints (CommHopfAlgCat.innerConjugationIso _
        ((symplecticAdjointMap m).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) (negJPoint m)))) :
    ((Symplectic.pointsMulEquiv ℝ m (A := ℂ) q : GL (Fin (m + m)) ℂ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℂ) ∈ Matrix.unitaryGroup (Fin (m + m)) ℂ := by
  let θ := (Symplectic.inverseTransposeCoordinateIso ℝ m).hom
  have hcomm := (symplecticAdjointMap m).innerConjugationIso_hom_comp (negJPoint m)
  rw [Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso
    coe_pointsMulEquiv_negJPoint] at hcomm
  rw [mem_twistedRealPoints_iff_comp_eq] at hq
  -- The points `θ(q)` and `conj q` of `Sp₂ₘ` have the same image in the adjoint group.
  have hpt : BialgHom.mapDomain (symplecticAdjointMap m).hom
        (toConv (q.ofConv.comp θ.hom.toAlgHom)) =
      BialgHom.mapDomain (symplecticAdjointMap m).hom
        (AlgHom.mapValue (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) q) := by
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    rw [BialgHom.mapDomain_apply_apply, BialgHom.mapDomain_apply_apply, AlgHom.mapValue_apply]
    exact (congrArg q.ofConv (ConcreteCategory.congr_hom hcomm x).symm).trans
      (DFunLike.congr_fun hq x)
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, mapDomain_symplecticAdjointMap_eq_one_iff,
    GLSymplecticFin.mem_center_iff] at hpt
  obtain ⟨c, hc, -⟩ := hpt
  -- The matrix `g` of `q` satisfies `gᵀ (conj g) = c`; transpose this identity.
  rw [map_mul, map_inv, Symplectic.pointsMulEquiv_mapValue, Subgroup.coe_mul, Subgroup.coe_inv,
    GLSymplecticFin.coe_map, Symplectic.coe_pointsMulEquiv_comp_inverseTransposeCoordinateIso,
    toConv_ofConv] at hc
  have hdet := GLSymplecticFin.det_eq_one (Symplectic.pointsMulEquiv ℝ m (A := ℂ) q)
  generalize (Symplectic.pointsMulEquiv ℝ m (A := ℂ) q : GL (Fin (m + m)) ℂ) = g at hc hdet ⊢
  refine Matrix.mem_unitaryGroup_of_star_mul_self_eq_scalar (u := c) (by rw [hdet, norm_one]) ?_
  have h := congrArg Matrix.transpose hc
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_inv_inverseTranspose, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.scalar_apply, Matrix.diagonal_transpose,
    ← Matrix.scalar_apply] at h
  refine Eq.trans (congrArg (· * _) (Matrix.ext fun i j ↦ ?_)) h
  simp

/-- **Axiom SV2 for the Siegel homomorphism**: conjugation by `h(i)` is a Cartan involution of the
adjoint group of `GSp₂ₘ`. -/
theorem isCartanInvolutionAtI_siegelHom :
    IsCartanInvolutionAtI (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
      (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫ siegelHom m) := by
  have hψ : IsCartanInvolution
      ((Symplectic.coordinateHopfAlgebra ℝ m).innerConjugationIso (negJPoint m)) :=
    Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso coe_pointsMulEquiv_negJPoint ▸
      Symplectic.isCartanInvolution_inverseTransposeCoordinateIso
  have hi : (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
      (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫
        siegelHom m).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint =
      (symplecticAdjointMap m).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) (negJPoint m) := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      ← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply]
    exact mapDomain_centerQuotientι_comp_siegelHom
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso, hi]
  refine hψ.of_forall_exists_comp_eq (symplecticAdjointMap m)
    ((symplecticAdjointMap m).innerConjugationIso_hom_comp _) ?_ fun p hp ↦ ?_
  · -- `(-J)² = -1` is central, so its image in the adjoint group is trivial.
    have hJ : (symplecticAdjointMap m).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ)
        (negJPoint m * negJPoint m) = 1 := by
      rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, ← BialgHom.mapDomain_apply]
      refine mapDomain_symplecticAdjointMap_eq_one_iff.2 ((GLSymplecticFin.mem_center_iff _).2
        ⟨-1, ?_, by norm_num⟩)
      rw [map_mul, Subgroup.coe_mul, Units.val_mul, coe_pointsMulEquiv_negJPoint, Matrix.neg_mul,
        Matrix.mul_neg, neg_neg, JFin_mul_self, map_neg, map_one]
    exact (congrArg Iso.hom (CommHopfAlgCat.innerConjugationIso_mul _ _ _)).symm.trans
      ((congrArg (fun x ↦ (CommHopfAlgCat.innerConjugationIso _ x).hom)
        ((map_mul _ _ _).symm.trans hJ)).trans
          (congrArg Iso.hom (CommHopfAlgCat.innerConjugationIso_one _)))
  · obtain ⟨q, hq⟩ := mapDomain_symplecticAdjointMap_surjective (toConv p)
    obtain rfl := toConv_injective ((BialgHom.mapDomain_apply _ q).symm.trans hq)
    refine ⟨q.ofConv, ?_, rfl⟩
    rw [Symplectic.innerConjugationIso_eq_inverseTransposeCoordinateIso
      coe_pointsMulEquiv_negJPoint,
      Symplectic.mem_twistedRealPoints_inverseTransposeCoordinateIso_iff]
    exact mem_unitaryGroup_of_comp_mem_twistedRealPoints q hp

namespace PureDatum

variable (m)

/-- **The Siegel Shimura datum**: the rational group `GSp₂ₘ` with the `GSp₂ₘ(ℝ)`-conjugacy class of
the Siegel homomorphism `a + b i ↦ a - b J`. -/
-- The group and the class occur in the types of maps to and from the datum.
@[expose]
def siegel : PureDatum :=
  ofHom (SymplecticSimilitude.reductiveCoordinateHopfAlgebra ℚ m) (siegelHom m)
    (hasShimuraAdjointHodgeTypes_siegelHom m) isCartanInvolutionAtI_siegelHom
    ((isNontrivialOnRationalQuotients_siegelHom m).baseChangeMap_comp_of_faithfullyFlat _
      (FiniteTypeCommHopfAlgCat.of ℚ
        (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).faithfullyFlat_centerQuotientι)

/-- The group of the Siegel datum is `GSp₂ₘ`. -/
theorem siegel_G : (siegel m).G = SymplecticSimilitude.reductiveCoordinateHopfAlgebra ℚ m :=
  rfl

/-- The class of the Siegel datum is the conjugacy class of the Siegel homomorphism. -/
theorem siegel_X : (siegel m).X = ShimuraData.ConjugacyClass.ofHom (siegelHom m) :=
  rfl

namespace siegel

/-- The Siegel homomorphism, as a point of the Siegel datum. -/
def point : (siegel m).Point :=
  ofHom.point _ _ _ _ _

/-- The base point of the Siegel datum is the Siegel homomorphism. -/
@[simp]
theorem coe_point : (point m).val = siegelHom m :=
  ofHom.coe_point _ _ _ _ _

/-- **The morphism from the datum of the modular curves to the Siegel datum** given by
the homomorphism `GL₂ → GSp₂ₘ`, `g ↦ (g ⊗ 1, det g)`. -/
def ofGL2 : gl2 ⟶ siegel m where
  comap := SymplecticSimilitude.blockScalarMap ℚ m
  map_X := (ShimuraData.ConjugacyClass.map_ofHom _ _).trans
    (congrArg ShimuraData.ConjugacyClass.ofHom (siegelHom_def m).symm)

/-- The coordinate morphism of `ofGL2` is `blockScalarMap`. -/
@[simp]
theorem ofGL2_comap : (ofGL2 m).comap = SymplecticSimilitude.blockScalarMap ℚ m :=
  (rfl)

/-- **In genus one the Siegel datum is the datum of the modular curves**: the morphism `ofGL2` is an
isomorphism for `m = 1`. -/
instance isIso_ofGL2_one : IsIso (ofGL2 1) := by
  have h := (SymplecticSimilitude.coordinateIsoGLTwo ℚ).isIso_hom
  rw [← SymplecticSimilitude.blockScalarMap_one] at h
  exact (isIso_iff_isIso_comap _).2 h

end siegel

end PureDatum

end TauCeti.Shimura

end
