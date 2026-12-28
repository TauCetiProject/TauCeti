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
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.PointSeparation
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.CartanInvolution
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Center.Quotient
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normal

/-!
# The pure Shimura datum of `GL₂`

The conjugacy class of the standard homomorphism `h : S → GL₂` over `ℝ`,
`h(a + b i) = [[a, b], [-b, a]]`, makes the rational group `GL₂` a pure Shimura datum
`(GL₂, ℍ^±)`, the datum of the modular curves. Its points are identified with the union
`ℍ^± = ℂ ∖ ℝ` of the two half-planes, equivariantly for the Möbius action of `GL₂(ℝ)`.

The three axioms are checked on `h`.

* **SV1.** Over `ℂ` the homomorphism `h` is conjugate to `(z₁, z₂) ↦ diag(z₁, z₂)`, which acts on
  the matrix entries of `𝔤𝔩₂` through the characters `1`, `z₁ / z₂` and `z₂ / z₁`.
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

private theorem two_zpow_injective {a b : ℤ} (h : (2 : ℂ) ^ a = 2 ^ b) : a = b :=
  zpow_right_injective₀ (a := (2 : ℝ)) two_pos (by norm_num)
    (Complex.ofReal_injective (by push_cast; exact h))

/-- The matrix `[[i, 1], [-i, 1]]`, which diagonalizes the standard homomorphism. -/
private def diagonalizer : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![Complex.I, 1; -Complex.I, 1]
    (by simp [Matrix.det_fin_two, ← two_mul])

/-- `mkOfDetNeZero` has the given matrix as its value by definition. -/
private theorem coe_diagonalizer :
    (diagonalizer : Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 1; -Complex.I, 1] :=
  rfl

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

/-- On the component of type `(p, q)` a point `s` of `S` acts by conjugation by `h(s)` and by the
scalar `z₁ ^ (-p) z₂ ^ (-q)`. -/
private theorem standardMatrix_mul_tangentMatrix_mul_inv {p q : ℤ}
    (s : WithConv (S →ₐ[ℝ] ℂ)) {v} (hv : v ∈ adjointHodgeComponent standardHom p q) :
    (standardMatrix ℂ s : Matrix (Fin 2) (Fin 2) ℂ) *
        tangentMatrix 2 (Derivation.tangentScalarExtensionEquiv (R := ℝ)
          (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ) v) *
          ((standardMatrix ℂ s)⁻¹ : GL (Fin 2) ℂ) =
      (((complexSplitting ℂ s).1 : ℂ) ^ (-p) * ((complexSplitting ℂ s).2 : ℂ) ^ (-q)) •
        tangentMatrix 2 (Derivation.tangentScalarExtensionEquiv v) := by
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ)
  have hs := adjointActionHom_of_mem_adjointHodgeComponent standardHom s hv
  have hid : LinearMap.rTensor _ (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap v = v := by
    have h : (IsScalarTower.toAlgHom ℝ ℂ ℂ).toLinearMap = LinearMap.id := by
      ext
      simp
    rw [h, LinearMap.rTensor_id, LinearMap.id_apply]
  rw [hid] at hs
  -- The point `h(s)` acts on the matrix of `v` by conjugation.
  have hg : counitPointsMulEquiv 2 (Derivation.pointInCounitAlgebra (CommAlgCat.of ℝ ℂ)
      (standardHom.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s)) = standardMatrix ℂ s :=
    (counitPointsMulEquiv_pointInCounitAlgebra 2 _).trans (standardMatrix_apply s).symm
  have hAd := (congrArg (tangentMatrix 2) (Derivation.tangentScalarExtensionEquiv_adjointActionHom
    (CommAlgCat.of ℝ ℂ) (standardHom.mapPointsFunctor.app (CommAlgCat.of ℝ ℂ) s) v)).trans
      ((tangentMatrix_adDerivation ..).trans
        (congrArg (fun g : GL (Fin 2) ℂ ↦
          (g : Matrix (Fin 2) (Fin 2) ℂ) * tangentMatrix 2 (e v) * (g⁻¹ : GL (Fin 2) ℂ)) hg))
  refine hAd.symm.trans ((congrArg (fun w ↦ tangentMatrix 2 (e w)) hs).trans ?_)
  simp [e, characterGroup_apply]

/-- The Hodge types `(p, q)` which occur among the characters `z₁`, `z₂` of the diagonal entries:
if the points `(2, 2)` and `(2, 1)` act on the entry in position `(i, j)` through the type `(p, q)`,
then `p + q = 0` and `|p| ≤ 1`. -/
private theorem add_eq_zero_and_mem_of_two_eq {p q : ℤ} (i j : Fin 2)
    (h₁ : (2 : ℂ) = 2 ^ (-p) * 2 ^ (-q) * 2)
    (h₂ : ![(2 : ℂ), 1] i = 2 ^ (-p) * ![(2 : ℂ), 1] j) :
    p + q = 0 ∧ (p = 0 ∨ p = 1 ∨ p = -1) := by
  have hsum : 0 = -p + -q := two_zpow_injective <| by
    rw [zpow_add₀ two_ne_zero, zpow_zero]
    exact mul_right_cancel₀ two_ne_zero ((one_mul _).trans h₁)
  have hp : p = 0 ∨ p = 1 ∨ p = -1 := by
    fin_cases i <;> fin_cases j
    · refine Or.inl ?_
      have := two_zpow_injective (a := 0) (b := -p)
        (mul_right_cancel₀ (two_ne_zero (α := ℂ)) (by simpa using h₂))
      omega
    · refine Or.inr (Or.inr ?_)
      have := two_zpow_injective (a := 1) (b := -p) (by simpa using h₂)
      omega
    · refine Or.inr (Or.inl ?_)
      have := two_zpow_injective (a := 0) (b := -p + 1) (by
        rw [zpow_add_one₀ two_ne_zero]
        simpa using h₂)
      omega
    · refine Or.inl ?_
      have := two_zpow_injective (a := 0) (b := -p) (by simpa using h₂)
      omega
  exact ⟨by omega, hp⟩

/-- **Axiom SV1 for the standard homomorphism** `S → GL₂`: only the Hodge types `(-1, 1)`,
`(0, 0)` and `(1, -1)` occur in `𝔤𝔩₂`. -/
theorem hasShimuraAdjointHodgeTypes_standardHom : HasShimuraAdjointHodgeTypes standardHom := by
  rw [hasShimuraAdjointHodgeTypes_iff]
  intro p q hpq
  refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
  let e := Derivation.tangentScalarExtensionEquiv (R := ℝ)
    (A := GeneralLinear.coordinateHopfAlgebra ℝ 2) (B := ℂ)
  let X := tangentMatrix 2 (e v)
  let Y := (diagonalizer : Matrix (Fin 2) (Fin 2) ℂ) * X * (diagonalizer⁻¹ : GL (Fin 2) ℂ)
  -- After conjugation by `diagonalizer`, the point with coordinates `(a, b)` acts diagonally.
  have key (a b : ℂˣ) (i j : Fin 2) (hne : Y i j ≠ 0) :
      (![a, b] i : ℂ) = (a : ℂ) ^ (-p) * (b : ℂ) ^ (-q) * (![a, b] j : ℂ) := by
    let s := (complexSplitting ℂ).symm (a, b)
    have hs := standardMatrix_mul_tangentMatrix_mul_inv s hv
    have hd := diagonal_eq_conj_standardMatrix s
    rw [MulEquiv.apply_symm_apply] at hs hd
    have h : ((Matrix.GeneralLinearGroup.diagonal ![a, b] : GL (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) * Y =
        ((a : ℂ) ^ (-p) * (b : ℂ) ^ (-q)) • (Y * (Matrix.GeneralLinearGroup.diagonal ![a, b] :
          GL (Fin 2) ℂ)) := by
      have hs' : (standardMatrix ℂ s : Matrix (Fin 2) (Fin 2) ℂ) * X =
          ((a : ℂ) ^ (-p) * (b : ℂ) ^ (-q)) • (X * (standardMatrix ℂ s : GL (Fin 2) ℂ)) := by
        rw [← Matrix.smul_mul, ← hs, mul_assoc _ _ (standardMatrix ℂ s : Matrix (Fin 2) (Fin 2) ℂ),
          Units.inv_mul, mul_one]
      simp only [Y, hd, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
      rw [← mul_assoc _ X, hs', Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
    have hij := congrFun (congrFun h i) j
    rw [Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_mul, Matrix.smul_apply,
      Matrix.mul_diagonal, smul_eq_mul] at hij
    exact mul_right_cancel₀ hne (hij.trans (by ring))
  let two : ℂˣ := Units.mk0 2 two_ne_zero
  have hzero : Y = 0 := by
    ext i j
    by_contra hne
    have htwo (k : Fin 2) : ![two, two] k = two := by fin_cases k <;> rfl
    have hone (k : Fin 2) : ((![two, 1] k : ℂˣ) : ℂ) = ![(2 : ℂ), 1] k := by
      fin_cases k <;> rfl
    have h₁ := key two two i j hne
    have h₂ := key two 1 i j hne
    rw [htwo, htwo] at h₁
    rw [hone, hone, Units.val_one, one_zpow, mul_one] at h₂
    have h := add_eq_zero_and_mem_of_two_eq (p := p) (q := q) i j h₁ h₂
    omega
  have hX : X = 0 := by
    have h : (diagonalizer⁻¹ : GL (Fin 2) ℂ) * Y * (diagonalizer : Matrix (Fin 2) (Fin 2) ℂ) =
        X := by
      simp only [Y, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    rw [← h, hzero, mul_zero, zero_mul]
  refine e.injective ((tangentLinearEquivMatrix 2).injective ?_)
  rw [tangentLinearEquivMatrix_apply, map_zero, map_zero]
  exact hX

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

/-- The homomorphism `GL₂(ℂ) → Q(ℂ)` given by a rational homomorphism `GL₂ → Q`. -/
private def complexPointsMap {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2) :
    GL (Fin 2) ℂ →* WithConv (CommHopfAlgCat.baseChange (K := ℝ) Q →ₐ[ℝ] ℂ) :=
  (BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap f ≫
    (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).hom).hom).comp
      (GeneralLinear.pointsMulEquiv 2).symm.toMonoidHom

/-- The value of `complexPointsMap f g` at a rational function on `Q` is the value at `g` of its
pullback to `GL₂`. -/
private theorem complexPointsMap_apply_one_tmul {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2) (g : GL (Fin 2) ℂ) (x : Q) :
    (complexPointsMap f g).ofConv ((1 : ℝ) ⊗ₜ[ℚ] x) =
      (generalLinearToPoint (R := ℚ) 2 g).ofConv (f.hom x) := by
  rw [complexPointsMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    GeneralLinear.pointsMulEquiv_symm_apply, BialgHom.mapDomain_apply_apply,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply, CommHopfAlgCat.baseChangeMap_apply_tmul,
    generalLinearToPoint_coordinateHopfAlgebraBaseChangeIso_hom_one_tmul]

/-- On the image of `h`, the map `complexPointsMap f` is the composite of `f` with `h`. -/
private theorem complexPointsMap_standardMatrix {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2) (s : WithConv (S →ₐ[ℝ] ℂ)) :
    complexPointsMap f (standardMatrix ℂ s) =
      BialgHom.mapDomain (CommHopfAlgCat.baseChangeMap f ≫ standardHomRat).hom s := by
  refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [complexPointsMap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, standardMatrix_apply,
    MulEquiv.symm_apply_apply, standardHomRat_eq_comp_standardHom]
  simp only [BialgHom.mapDomain_apply_apply, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- If `GL₂ → Q` is trivial on complex points, then every function on `Q` vanishing at the identity
pulls back to zero, since it vanishes on `GL₂(ℚ)`. -/
private theorem hom_eq_zero_of_ker_complexPointsMap_eq_top {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2) (htop : (complexPointsMap f).ker = ⊤) {x : Q}
    (hx₀ : Coalgebra.counit (R := ℚ) x = 0) : f.hom x = 0 :=
  eq_of_forall_generalLinearToPoint_apply_eq fun g ↦ by
    have hg : complexPointsMap f (g.map (algebraMap ℚ ℂ)) = 1 := by
      rw [← MonoidHom.mem_ker, htop]
      exact Subgroup.mem_top _
    have hgx := DFunLike.congr_fun (congrArg ofConv hg) ((1 : ℝ) ⊗ₜ[ℚ] x)
    have hr : (generalLinearToPoint (R := ℚ) 2 (g.map (algebraMap ℚ ℂ))).ofConv (f.hom x) =
        algebraMap ℚ ℂ ((generalLinearToPoint (R := ℚ) 2 g).ofConv (f.hom x)) :=
      (DFunLike.congr_fun (congrArg ofConv
        (toConv_comp_generalLinearToPoint_ofConv (R := ℚ) 2 (Algebra.ofId ℚ ℂ) g)) (f.hom x)).symm
    refine (algebraMap ℚ ℂ).injective ?_
    rw [← hr, ← complexPointsMap_apply_one_tmul, hgx, map_zero, map_zero]
    simp [AlgHom.convOne_apply, hx₀]

/-- **Axiom SV3 for the standard homomorphism**: it is nontrivial on every nontrivial rational
quotient of `PGL₂`, in the form that a rational homomorphism from `GL₂` with injective coordinate
map which kills `h` is trivial. -/
private theorem augmentation_eq_bot_of_comp_standardHomRat {Q : _root_.CommHopfAlgCat.{0} ℚ}
    (f : Q ⟶ GeneralLinear.coordinateHopfAlgebra ℚ 2) (hf : Function.Injective f.hom)
    (h : CommHopfAlgCat.baseChangeMap f ≫ standardHomRat =
      _root_.CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom ℝ S).comp
        (Bialgebra.counitBialgHom ℝ (CommHopfAlgCat.baseChange (K := ℝ) Q)))) :
    HopfIdeal.augmentation ℚ Q = ⊥ := by
  -- The kernel on complex points contains `h(S(ℂ))`.
  have hstd (s : WithConv (S →ₐ[ℝ] ℂ)) : standardMatrix ℂ s ∈ (complexPointsMap f).ker := by
    rw [MonoidHom.mem_ker, complexPointsMap_standardMatrix, h]
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    simp [AlgHom.convOne_apply]
  refine (eq_bot_iff).2 fun x hx ↦ hf (Eq.trans ?_ (map_zero _).symm)
  exact hom_eq_zero_of_ker_complexPointsMap_eq_top f (eq_top_of_forall_standardMatrix_mem hstd)
    ((HopfIdeal.mem_augmentation ..).1 hx)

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
    (by
      refine ⟨fun Q f hf hQ h ↦ hQ <| augmentation_eq_bot_of_comp_standardHomRat
        (f ≫ (GeneralLinear.reductiveCoordinateHopfAlgebra ℚ 2).obj.centerQuotientι)
        ((GeneralLinear.reductiveCoordinateHopfAlgebra ℚ
          2).obj.faithfullyFlat_centerQuotientι.injective.comp hf.injective) ?_⟩
      refine Eq.trans (Eq.trans ?_ (Category.assoc _ _ _)) h
      exact congrArg (· ≫ standardHomRat)
        ((CommHopfAlgCat.baseChangeFunctor (k := ℚ) (K := ℝ)).map_comp _ _))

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

/-- The matrix of a rational point of the group of `gl2` consists of its values at the entries of
the generic rational matrix. -/
theorem rationalPointsMulEquiv_apply (q : gl2.RationalPoints) (i j : Fin 2) :
    rationalPointsMulEquiv q i j = q.ofConv (GeneralLinear.genericMatrix ℚ 2 i j) := by
  -- The group of `gl2` is by definition `GL₂`, so `q` is a point of `GL₂`.
  have h : rationalPointsMulEquiv q = pointToGeneralLinear (R := ℚ) (A := ℚ) 2 q :=
    GeneralLinear.pointsMulEquiv_apply 2 _
  rw [h, genericMatrix_apply]
  exact pointToGeneralLinear_apply (R := ℚ) (A := ℚ) 2 q i j

/-- The real matrix of a rational point of the group of `gl2` is its rational matrix. -/
theorem realPointsMulEquiv_pointsBaseChange (q : gl2.RationalPoints) :
    realPointsMulEquiv (AlgHom.pointsBaseChange (A := gl2.G.obj.obj) ℝ q) =
      (rationalPointsMulEquiv q).map (algebraMap ℚ ℝ) := by
  refine Units.ext (Matrix.ext fun i j ↦ (realPointsMulEquiv_apply _ i j).trans ?_)
  rw [Matrix.GeneralLinearGroup.map_apply, rationalPointsMulEquiv_apply]
  -- The coordinates of the group of `gl2` are by definition those of `GL₂`.
  exact (AlgHom.pointsBaseChange_apply_tmul ..).trans (one_mul _)

/-- Read in `O(GL₂, ℝ)`, a real point of the group of `gl2` has the same matrix. -/
private theorem pointsMulEquiv_mapDomain_inv
    (g : HopfAlgebra.points (R := ℝ) (H := CommHopfAlgCat.baseChange (K := ℝ) gl2.G.obj.obj)
      (CommAlgCat.of ℝ ℝ)) :
    GeneralLinear.pointsMulEquiv 2
        (BialgHom.mapDomain (coordinateHopfAlgebraBaseChangeIso ℚ ℝ 2).inv.hom g) =
      realPointsMulEquiv g := by
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  refine (congrArg (fun M : GL (Fin 2) ℝ ↦ M i j) (GeneralLinear.pointsMulEquiv_apply 2 _)).trans
    ((pointToGeneralLinear_apply ..).trans (Eq.trans ?_ (realPointsMulEquiv_apply g i j).symm))
  rw [genericMatrix_apply]
  exact (BialgHom.mapDomain_apply_apply _ _ _).trans
    (congrArg g.ofConv (coordinateHopfAlgebraBaseChangeIso_inv_X ℚ ℝ 2 i j))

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
  rw [pointEquiv, Equiv.trans_apply, Equiv.trans_apply, h, orbitStandardHomEquiv_smul,
    pointsMulEquiv_mapDomain_inv]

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
