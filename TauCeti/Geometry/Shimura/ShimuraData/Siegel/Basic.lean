/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.BlockScalar
public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Reductive
public import TauCeti.Geometry.Shimura.ShimuraData.GL2.Basic
import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.CartanInvolution
import TauCeti.Geometry.Shimura.ShimuraData.GeneralLinearHodge

/-!
# The Siegel Shimura datum

The Siegel homomorphism `h : S → GSp₂ₘ` over `ℝ` is given on real points by
`h(a + b i) = (a - b J, a² + b²)`, a similitude with matrix `a - b J` and multiplier `a² + b²`. For
`m = 0` there is no matrix, and `h` is the multiplier.
It is the composite of the standard homomorphism `S → GL₂` with the block-scalar homomorphism
`GL₂ → GSp₂ₘ`, `g ↦ (g ⊗ 1, det g)`. Its `GSp₂ₘ(ℝ)`-conjugacy class makes the rational group `GSp₂ₘ`
a pure Shimura datum, the Siegel datum. The three axioms are checked on `h`.

* **SV1.** On `ℂ²ᵐ` the group `S` acts through the characters `z₁` and `z₂`, so it acts on `𝔤𝔩₂ₘ`
  through `1`, `z₁ / z₂` and `z₂ / z₁`. The Lie algebra of `GSp₂ₘ` embeds into that of
  `GL₂ₘ × 𝔾_m`.
* **SV2.** The matrix of `h(i)` is `-J`, and conjugation by `-J` is inverse transpose on `Sp₂ₘ`, a
  Cartan involution. It remains one on the adjoint group of `GSp₂ₘ`, onto whose complex points
  `Sp₂ₘ(ℂ)` surjects.
* **SV3.** A rational homomorphism from `GSp₂ₘ` which is trivial on `h` is trivial on `GL₂`, and
  `GL₂` generates `GSp₂ₘ` as a normal subgroup.

## Main definitions

* `TauCeti.Shimura.siegelHom`: the Siegel homomorphism.
* `TauCeti.Shimura.PureDatum.siegel`: the Siegel datum.
* `TauCeti.Shimura.PureDatum.siegel.point`: the Siegel homomorphism, as a point of the datum.
* `TauCeti.Shimura.PureDatum.siegel.ofGL2`: the morphism of data from that of the modular curves.

## Main results

* `TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real_fst` and
  `TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real_snd`: the matrix of `h(a + b i)` is `a - b J`,
  and its multiplier is `a² + b²`.
* `TauCeti.Shimura.PureDatum.siegel_G` and `TauCeti.Shimura.PureDatum.siegel_X`: the group and the
  conjugacy class of the datum.
* `TauCeti.Shimura.PureDatum.siegel.isIso_ofGL2_one`: for `m = 1` the Siegel datum is the datum of
  the modular curves.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §6.
* P. Deligne, *Travaux de Shimura*, Séminaire Bourbaki 389 (1971), §1.
-/

public section

noncomputable section

open CategoryTheory Matrix WithConv TauCeti.DeligneTorus
open TauCeti.SymplecticSimilitude (symplecticCenterQuotientBaseChangeMap
  baseChangePointsMulEquiv_symm_mapDomain_symplecticCenterQuotientBaseChangeMap)
open scoped TensorProduct LaurentPolynomial

namespace TauCeti.Shimura

variable (m : ℕ)

/-- **The Siegel homomorphism** `h : S → GSp₂ₘ` over `ℝ`, in coordinates and with target the real
scalar extension of the rational group. On real points it is `a + b i ↦ (a - b J, a² + b²)`
(`TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real_fst` for the matrix and
`TauCeti.Shimura.coe_pointsMulEquiv_siegelHom_real_snd` for the multiplier). -/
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
-- Simplify before `BialgHom.mapDomain` is unfolded.
@[simp↓]
theorem pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom {A : Type*} [CommRing A]
    [Algebra ℝ A] [Algebra ℚ A] (s : WithConv (S →ₐ[ℝ] A)) :
    SymplecticSimilitude.pointsMulEquiv ℚ m A ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := A)).symm
        (BialgHom.mapDomain (siegelHom m).hom s)) =
      SymplecticSimilitude.blockScalarPoints ℚ m A (standardMatrix A s) := by
  rw [← pointsMulEquiv_baseChangePointsMulEquiv_symm_standardHomRat,
    ← SymplecticSimilitude.pointsMulEquiv_mapDomain_blockScalarMap, siegelHom_def,
    CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp]

/-- **The matrix of a real point of the Siegel homomorphism**: that of `h(a + b i)` is `a - b J`. -/
theorem coe_pointsMulEquiv_siegelHom_real_fst (s : WithConv (S →ₐ[ℝ] ℝ)) :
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

/-- **The multiplier of a real point of the Siegel homomorphism**: that of `h(z)` is `|z|²`. -/
theorem coe_pointsMulEquiv_siegelHom_real_snd (s : WithConv (S →ₐ[ℝ] ℝ)) :
    ((SymplecticSimilitude.pointsMulEquiv ℚ m ℝ ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)
      (A := SymplecticSimilitude.coordinateHopfAlgebra ℚ m) (R := ℝ)).symm
        (BialgHom.mapDomain (siegelHom m).hom s)) : GL (Fin (m + m)) ℝ × ℝˣ).2 : ℝ) =
      Complex.normSq (realPointsMulEquiv s) := by
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints, GeneralLinearGroup.val_det_apply,
    coe_standardMatrix_real, det_fin_two_of, Complex.normSq_apply]
  ring

/-! ### Axiom SV3 -/

/-- The rational nontriviality condition for the Siegel homomorphism. -/
theorem isNontrivialOnRationalQuotients_siegelHom :
    IsNontrivialOnRationalQuotients (siegelHom m) := by
  refine .of_forall_eq_unit_comp_counit fun Q f h ↦
    SymplecticSimilitude.eq_unit_comp_counit_of_comp_blockScalarMap m f
      (eq_unit_comp_counit_of_comp_standardHomRat _ (Eq.trans ?_ h))
  rw [siegelHom, ← CommHopfAlgCat.baseChangeFunctor_map, ← CommHopfAlgCat.baseChangeFunctor_map,
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc]

/-! ### Axiom SV1 -/

/-- **Axiom SV1 for the composite `S → GSp₂ₘ → GL₂ₘ`**, which acts on `ℂ²ᵐ` through the two
characters `z₁` and `z₂`. -/
private theorem hasShimuraAdjointHodgeTypes_inl_comp_siegelHom :
    HasShimuraAdjointHodgeTypes
      (CommHopfAlgCat.baseChangeMap (K := ℝ) (ConstantFormSimilitude.inl ℚ (m + m) ≫
        ConstantFormSimilitude.coordinateMap ℚ (m + m) (JFin m ℚ)) ≫ siegelHom m) := by
  rw [← HasShimuraAdjointHodgeTypes.iso_hom_comp_iff
    (GeneralLinear.coordinateHopfAlgebraBaseChangeIso ℚ ℝ (m + m)).symm]
  refine hasShimuraAdjointHodgeTypes_of_eq_smul_add_smul
    (GSp.blockScalarMatrixFin m !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2])
    (GSp.blockScalarMatrixFin m !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2]) fun s ↦ ?_
  rw [← map_smul (GSp.blockScalarMatrixFin m), ← map_smul (GSp.blockScalarMatrixFin m), ← map_add,
    ← coe_standardMatrix_complex, Iso.symm_hom,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    ← GeneralLinear.pointsMulEquiv_baseChangePointsMulEquiv_symm,
    CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp,
    BialgHom.mapDomain_apply]
  have hfst := ConstantFormSimilitude.pointsMulEquiv_matrixProjection ℚ (m + m) (JFin m ℚ)
    (CommAlgCat.of ℚ ℂ) ((AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ)).symm
      (BialgHom.mapDomain (siegelHom m).hom s))
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at hfst
  refine (congrArg Units.val hfst).trans ?_
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints, GSp.coe_blockScalarFin_eq_blockScalarMatrixFin]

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
    ← CommHopfAlgCat.baseChangeFunctor_map, Functor.map_comp, Category.assoc,
    CommHopfAlgCat.baseChangeFunctor_map, CommHopfAlgCat.baseChangeFunctor_map] at h
  exact h

/-! ### Axiom SV2 -/

variable {m}

/-- The matrix of `h(i)` is symplectic. -/
private theorem blockScalarFin_standardMatrix_mem :
    GSp.blockScalarFin m (standardMatrix ℝ imaginaryUnitPoint) ∈ GLSymplecticFin m ℝ := by
  rw [GLSymplecticFin.mem_iff, GSp.blockScalarFin_mul_JFin_mul_transpose,
    GeneralLinearGroup.val_det_apply, coe_standardMatrix_imaginaryUnitPoint]
  simp

variable (m) in
/-- The point `-J` of `Sp₂ₘ(ℝ)`, the matrix of `h(i)`. -/
private def negJPoint :
    HopfAlgebra.points (R := ℝ) (H := Symplectic.coordinateHopfAlgebra ℝ m) (CommAlgCat.of ℝ ℝ) :=
  (Symplectic.pointsMulEquiv ℝ m (A := ℝ)).symm ⟨_, blockScalarFin_standardMatrix_mem⟩

private theorem coe_pointsMulEquiv_negJPoint :
    ((Symplectic.pointsMulEquiv ℝ m (A := ℝ) (negJPoint m) : GL (Fin (m + m)) ℝ) :
      Matrix (Fin (m + m)) (Fin (m + m)) ℝ) = -JFin m ℝ := by
  rw [negJPoint, MulEquiv.apply_symm_apply]
  exact (GSp.coe_blockScalarFin_eq_blockScalarMatrixFin _).trans
    (coe_standardMatrix_imaginaryUnitPoint ▸ GSp.blockScalarMatrixFin_antidiagonal_eq_neg_JFin)

/-- The image of `i` under the Siegel homomorphism in the adjoint group is the image of `-J`. -/
private theorem mapDomain_centerQuotientι_comp_siegelHom :
    BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
        (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫ siegelHom m).hom
          imaginaryUnitPoint =
      BialgHom.mapDomain (symplecticCenterQuotientBaseChangeMap ℚ m ℝ).hom (negJPoint m) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := ℚ) (K := ℝ) (R := ℝ)).symm.injective
  rw [baseChangePointsMulEquiv_symm_mapDomain_symplecticCenterQuotientBaseChangeMap,
    SymplecticSimilitude.mapDomain_symplecticCenterQuotientMap,
    CommHopfAlgCat.baseChangePointsMulEquiv_symm_mapDomain_baseChangeMap_comp]
  refine congrArg _ ((SymplecticSimilitude.pointsMulEquiv ℚ m ℝ).injective (Subtype.ext ?_))
  rw [pointsMulEquiv_baseChangePointsMulEquiv_symm_siegelHom,
    SymplecticSimilitude.coe_blockScalarPoints,
    SymplecticSimilitude.coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap,
    Symplectic.pointsMulEquiv_baseChangePointsMulEquiv_symm_mapDomain, negJPoint,
    MulEquiv.apply_symm_apply]
  refine Prod.ext rfl (Units.ext ?_)
  rw [GeneralLinearGroup.val_det_apply, coe_standardMatrix_imaginaryUnitPoint]
  simp

/-- **Axiom SV2 for the Siegel homomorphism**: conjugation by `h(i)` is a Cartan involution of the
adjoint group of `GSp₂ₘ`. -/
theorem isCartanInvolutionAtI_baseChangeMap_centerQuotientι_comp_siegelHom :
    IsCartanInvolutionAtI (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
      (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫ siegelHom m) := by
  have hi : (CommHopfAlgCat.baseChangeMap (K := ℝ) (FiniteTypeCommHopfAlgCat.of ℚ
      (SymplecticSimilitude.coordinateHopfAlgebra ℚ m)).centerQuotientι ≫
        siegelHom m).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint =
      (symplecticCenterQuotientBaseChangeMap ℚ m ℝ).mapPointsFunctor.app (CommAlgCat.of ℝ ℝ)
        (negJPoint m) := by
    rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      CommHopfAlgCat.Hom.mapPointsFunctor_app_apply,
      ← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply]
    -- The value of `HopfAlgebra.pointsFunctor` is the group of points only by definition, so the
    -- equality of points is given with `exact`.
    exact mapDomain_centerQuotientι_comp_siegelHom
  rw [IsCartanInvolutionAtI.iff_innerConjugationIso, hi]
  exact SymplecticSimilitude.isCartanInvolution_innerConjugationIso_centerQuotient_of_eq_smul
    ℚ (c := -1) (coe_pointsMulEquiv_negJPoint.trans (neg_one_smul ℝ _).symm)

namespace PureDatum

variable (m)

/-- **The Siegel Shimura datum**: the rational group `GSp₂ₘ` with the `GSp₂ₘ(ℝ)`-conjugacy class of
the Siegel homomorphism `a + b i ↦ (a - b J, a² + b²)`. -/
-- The group and the class occur in the types of maps to and from the datum.
@[expose]
def siegel : PureDatum :=
  ofHom (SymplecticSimilitude.reductiveCoordinateHopfAlgebra ℚ m) (siegelHom m)
    (hasShimuraAdjointHodgeTypes_siegelHom m)
    isCartanInvolutionAtI_baseChangeMap_centerQuotientι_comp_siegelHom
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
  map_X := by
    rw [gl2_X, siegel_X, siegelHom_def, ← CommHopfAlgCat.baseChangeFunctor_map]
    -- The groups of the two data are `GL₂` and `GSp₂ₘ` only by definition (`gl2_G` and `siegel_G`),
    -- so the lemma is given with `exact` rather than by rewriting.
    exact ShimuraData.ConjugacyClass.map_ofHom _ _

/-- The coordinate morphism of `ofGL2` is `blockScalarMap`. -/
@[simp]
theorem ofGL2_comap : (ofGL2 m).comap = SymplecticSimilitude.blockScalarMap ℚ m :=
  (rfl)

/-- The morphism `ofGL2` sends the standard homomorphism to the Siegel homomorphism. -/
@[simp]
theorem ofGL2_mapPoint : (ofGL2 m).mapPoint gl2.point = point m := by
  refine Subtype.ext ?_
  rw [Hom.coe_mapPoint, ofGL2_comap, gl2.coe_point, coe_point, siegelHom_def]
  -- The groups of the two data are `GL₂` and `GSp₂ₘ` only by definition (`gl2_G` and `siegel_G`),
  -- so the equality is given with `exact` rather than by rewriting.
  exact congrArg (· ≫ standardHomRat) (CommHopfAlgCat.baseChangeFunctor_map _)

/-- **In genus one the Siegel datum is the datum of the modular curves**: the morphism `ofGL2` is an
isomorphism for `m = 1`. -/
instance isIso_ofGL2_one : IsIso (ofGL2 1) := by
  have h := (SymplecticSimilitude.coordinateIsoGLTwo ℚ).isIso_hom
  rw [← SymplecticSimilitude.blockScalarMap_one_eq_coordinateIsoGLTwo_hom] at h
  rw [isIso_iff_isIso_comap, ofGL2_comap]
  -- The groups of the two data are `GL₂` and `GSp₂` only by definition (`gl2_G` and `siegel_G`),
  -- so `h` is given with `exact` rather than by rewriting.
  exact h

end siegel

end PureDatum

end TauCeti.Shimura

end
