/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Splitting
public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Tautological
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
public import TauCeti.LinearAlgebra.Complex.BasisIOne
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul

/-!
# The standard homomorphism from the Deligne torus to `GL₂`

The Deligne torus `S = Res_{ℂ/ℝ} 𝔾ₘ` acts on `ℂ` by multiplication. In the real basis `(i, 1)` of
`ℂ` this is the homomorphism `h : S → GL₂` over `ℝ` given on real points by
`h(a + b i) = [[a, b], [-b, a]]`. Over a complex algebra it is diagonalized by the matrix
`[[i, 1], [-i, 1]]`, with diagonal entries the two coordinates of the splitting of `S`.

The stabilizer of `h` for conjugation by `GL₂(ℝ)` is the stabilizer `ℝ^× SO(2)` of `i` for the
Möbius action on `ℍ^± = ℂ ∖ ℝ`. Hence `g h g⁻¹ ↦ g • i` is a `GL₂(ℝ)`-equivariant bijection from the
conjugacy class of `h` onto `ℍ^±`, the union of both half-planes.

## Main definitions

* `TauCeti.DeligneTorus.standardHom`: the homomorphism `h : S → GL₂`, in coordinates.
* `TauCeti.DeligneTorus.standardMatrix`: the invertible matrix `h(s)` of a point `s` of `S`.
* `TauCeti.DeligneTorus.orbitStandardHomEquiv`: the bijection from the conjugacy class of `h` to
  `ℍ^±`.

## Main results

* `TauCeti.DeligneTorus.coe_standardMatrix_real`: `h(a + b i) = [[a, b], [-b, a]]`.
* `TauCeti.DeligneTorus.coe_standardMatrix_complex`: `h(z₁, z₂) = z₁ P + z₂ Q` for the two
  projections `P` and `Q` onto the eigenlines of `h`.
* `TauCeti.DeligneTorus.mul_standardMatrix`: the diagonalization over a complex algebra.
* `TauCeti.DeligneTorus.standardMatrix_mem_center_iff`: `h(z₁, z₂)` is central exactly when
  `z₁ = z₂`.
* `TauCeti.DeligneTorus.smul_standardHom_eq_self_iff`: the stabilizer of `h` is that of `i`.
* `TauCeti.DeligneTorus.orbitStandardHomEquiv_smul`: the bijection is equivariant.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5.
-/

public section

noncomputable section

open CategoryTheory TauCeti.GeneralLinear WithConv
open scoped TensorProduct MatrixGroups

namespace TauCeti.DeligneTorus

/-- **The standard homomorphism `h : S → GL₂`** over `ℝ`, in coordinates: the action of `S` on `ℂ`
by multiplication, in the basis `(i, 1)`. On real points it is `a + b i ↦ [[a, b], [-b, a]]`
(`TauCeti.DeligneTorus.coe_standardMatrix_real`). -/
def standardHom : GeneralLinear.coordinateHopfAlgebra ℝ 2 ⟶ _root_.CommHopfAlgCat.of ℝ S :=
  letI := tautologicalComodule
  _root_.CommHopfAlgCat.ofHom (Comodule.coordinateBialgHom (H := S) Complex.basisIOne)

/-- The standard homomorphism is the coordinate map of the tautological representation of `S` on
`ℂ` in the basis `(i, 1)`. -/
theorem standardHom_def :
    letI := tautologicalComodule
    standardHom =
      _root_.CommHopfAlgCat.ofHom (Comodule.coordinateBialgHom (H := S) Complex.basisIOne) :=
  (rfl)

section Points

variable (R : Type*) [CommRing R] [Algebra ℝ R]

/-- The invertible matrix `h(s)` of a point `s` of the Deligne torus. -/
def standardMatrix : WithConv (S →ₐ[ℝ] R) →* GL (Fin 2) R :=
  (GeneralLinear.pointsMulEquiv 2).toMonoidHom.comp (BialgHom.mapDomain standardHom.hom)

variable {R}

/-- `standardMatrix` is the action of the standard homomorphism on points. -/
theorem standardMatrix_apply (s : WithConv (S →ₐ[ℝ] R)) :
    standardMatrix R s =
      GeneralLinear.pointsMulEquiv 2 (BialgHom.mapDomain standardHom.hom s) :=
  (rfl)

/-- The columns of `h(s)` are the coordinates of the products of the unit of `s` with the basis. -/
private theorem sum_basis_tmul_standardMatrix (s : WithConv (S →ₐ[ℝ] R)) (j : Fin 2) :
    ∑ i, Complex.basisIOne i ⊗ₜ[ℝ] standardMatrix R s i j =
      (pointsMulEquiv R s : ℂ ⊗[ℝ] R) * Complex.basisIOne j ⊗ₜ[ℝ] 1 := by
  let := tautologicalComodule
  have h := comm_endOfPoint_tautologicalComodule s ((1 : R) ⊗ₜ[ℝ] Complex.basisIOne j)
  rw [Algebra.TensorProduct.comm_tmul] at h
  rw [← h, Comodule.endOfPoint_tmul,
    Comodule.coact_eq_sum_basis_matrixCoefficient Complex.basisIOne]
  simp only [map_sum, LinearMap.lTensor_tmul, one_smul, TensorProduct.comm_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hM := AlgHom.pointsMulEquiv_comp_coordinateBialgHom s.ofConv Complex.basisIOne
  have hij := congrFun (congrFun hM i) j
  rw [Algebra.TensorProduct.comm_tmul, standardMatrix_apply, standardHom, CommHopfAlgCat.hom_ofHom,
    BialgHom.mapDomain_apply]
  exact congrArg _ (hij.trans (by simp [Comodule.coefficientMatrix_apply]))

/-- The first column of `h(s)` is the second one multiplied by `i`, in the basis `(i, 1)`. -/
private theorem tmul_standardMatrix_add_tmul_standardMatrix (s : WithConv (S →ₐ[ℝ] R)) :
    Complex.I ⊗ₜ[ℝ] standardMatrix R s 0 0 + (1 : ℂ) ⊗ₜ[ℝ] standardMatrix R s 1 0 =
      (-1 : ℂ) ⊗ₜ[ℝ] standardMatrix R s 0 1 + Complex.I ⊗ₜ[ℝ] standardMatrix R s 1 1 := by
  have h₀ := sum_basis_tmul_standardMatrix s 0
  have h₁ := sum_basis_tmul_standardMatrix s 1
  rw [Fin.sum_univ_two, Complex.basisIOne_zero, Complex.basisIOne_one] at h₀ h₁
  rw [← Algebra.TensorProduct.one_def, mul_one] at h₁
  rwa [← h₁, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Complex.I_mul_I, one_mul, mul_one, mul_one] at h₀

/-- The diagonal entries of `h(s)` agree. -/
theorem standardMatrix_zero_zero_eq_one_one (s : WithConv (S →ₐ[ℝ] R)) :
    standardMatrix R s 0 0 = standardMatrix R s 1 1 := by
  simpa using congrArg (fun t ↦ TensorProduct.lid ℝ R (Complex.imLm.rTensor R t))
    (tmul_standardMatrix_add_tmul_standardMatrix s)

/-- The off-diagonal entries of `h(s)` are opposite. -/
theorem standardMatrix_zero_one_eq_neg_one_zero (s : WithConv (S →ₐ[ℝ] R)) :
    standardMatrix R s 0 1 = -standardMatrix R s 1 0 := by
  have h := congrArg (fun t ↦ TensorProduct.lid ℝ R (Complex.reLm.rTensor R t))
    (tmul_standardMatrix_add_tmul_standardMatrix s)
  exact eq_neg_of_add_eq_zero_left (by simpa [eq_neg_iff_add_eq_zero, add_comm] using h)

/-- **The real points of the standard homomorphism**: `h(a + b i) = [[a, b], [-b, a]]`. -/
theorem coe_standardMatrix_real (s : WithConv (S →ₐ[ℝ] ℝ)) :
    (standardMatrix ℝ s : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(realPointsMulEquiv s : ℂ).re, (realPointsMulEquiv s : ℂ).im;
        -(realPointsMulEquiv s : ℂ).im, (realPointsMulEquiv s : ℂ).re] := by
  have h := congrArg (Algebra.TensorProduct.rid ℝ ℝ ℂ) (sum_basis_tmul_standardMatrix s 1)
  rw [Fin.sum_univ_two, Complex.basisIOne_zero, Complex.basisIOne_one,
    ← Algebra.TensorProduct.one_def, mul_one, ← coe_realPointsMulEquiv, map_add,
    Algebra.TensorProduct.rid_tmul, Algebra.TensorProduct.rid_tmul] at h
  have h01 : standardMatrix ℝ s 0 1 = (realPointsMulEquiv s : ℂ).im := by simp [← h]
  have h11 : standardMatrix ℝ s 1 1 = (realPointsMulEquiv s : ℂ).re := by simp [← h]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [h11] using standardMatrix_zero_zero_eq_one_one s
  · simpa using h01
  · simpa [h01] using (congrArg Neg.neg (standardMatrix_zero_one_eq_neg_one_zero s)).symm
  · simpa using h11

/-- The standard homomorphism sends the imaginary unit to `[[0, 1], [-1, 0]]`. -/
@[simp]
theorem coe_standardMatrix_imaginaryUnitPoint :
    (standardMatrix ℝ imaginaryUnitPoint : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
  simp [coe_standardMatrix_real]

/-- **Diagonalization of the standard homomorphism over a complex algebra**: conjugation by
`[[i, 1], [-i, 1]]` carries `h(s)` to the diagonal matrix of the two coordinates of `s`. -/
theorem mul_standardMatrix [Algebra ℂ R] [IsScalarTower ℝ ℂ R] (s : WithConv (S →ₐ[ℝ] R)) :
    !![algebraMap ℂ R Complex.I, 1; -algebraMap ℂ R Complex.I, 1] *
        (standardMatrix R s : Matrix (Fin 2) (Fin 2) R) =
      Matrix.diagonal ![((complexSplitting R s).1 : R), ((complexSplitting R s).2 : R)] *
        !![algebraMap ℂ R Complex.I, 1; -algebraMap ℂ R Complex.I, 1] := by
  have key (j : Fin 2) := congrArg (complexTensorProductEquivProd R)
    (sum_basis_tmul_standardMatrix s j)
  have h₀ := key 0
  have h₁ := key 1
  rw [Fin.sum_univ_two, Complex.basisIOne_zero, Complex.basisIOne_one, map_add, map_mul,
    complexTensorProductEquivProd_tmul, complexTensorProductEquivProd_tmul,
    complexTensorProductEquivProd_tmul, Prod.ext_iff] at h₀ h₁
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul, ← coe_complexSplitting_fst,
    ← coe_complexSplitting_snd, Algebra.smul_def, Complex.conj_I, map_neg, map_one, one_mul,
    mul_one] at h₀ h₁
  rw [Matrix.eta_fin_two (standardMatrix R s : Matrix (Fin 2) (Fin 2) R),
    Matrix.diagonal_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [one_mul, zero_mul, mul_one, add_zero, zero_add, Matrix.cons_val_zero,
    Matrix.cons_val_one, h₀.1, h₀.2, h₁.1, h₁.2]

/-- **The points of `S` with central image in `GL₂`** over a complex algebra are those whose two
coordinates agree. -/
theorem standardMatrix_mem_center_iff [Algebra ℂ R] [IsScalarTower ℝ ℂ R]
    (s : WithConv (S →ₐ[ℝ] R)) :
    standardMatrix R s ∈ Subgroup.center (GL (Fin 2) R) ↔
      (complexSplitting R s).1 = (complexSplitting R s).2 := by
  have h₀ : algebraMap ℂ R Complex.I * standardMatrix R s 0 1 + standardMatrix R s 1 1 =
      (complexSplitting R s).1 := by
    simpa [Matrix.mul_apply, -coe_complexSplitting_fst] using
      congrFun (congrFun (mul_standardMatrix s) 0) 1
  have h₁ : -(algebraMap ℂ R Complex.I * standardMatrix R s 0 1) + standardMatrix R s 1 1 =
      (complexSplitting R s).2 := by
    simpa [Matrix.mul_apply, -coe_complexSplitting_snd] using
      congrFun (congrFun (mul_standardMatrix s) 1) 1
  have hI : IsUnit (2 * algebraMap ℂ R Complex.I) := by
    simpa only [map_mul, map_ofNat] using
      (IsUnit.mk0 (2 * Complex.I) (by simp)).map (algebraMap ℂ R)
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, Units.ext_iff, ← h₀, ← h₁]
  trans standardMatrix R s 0 1 = 0
  · constructor
    · rintro ⟨c, hc⟩
      simp [← hc]
    · intro h
      refine ⟨standardMatrix R s 1 1, ?_⟩
      have h' := standardMatrix_zero_one_eq_neg_one_zero s
      rw [h, eq_comm, neg_eq_zero] at h'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, h', standardMatrix_zero_zero_eq_one_one]
  · rw [← hI.mul_right_eq_zero]
    constructor <;> intro h <;> linear_combination h

/-- **The complex points of the standard homomorphism** are `h(z₁, z₂) = z₁ P + z₂ Q` for the two
projections `P` and `Q` of `ℂ²` onto the eigenlines of `h`. -/
theorem coe_standardMatrix_complex (s : WithConv (S →ₐ[ℝ] ℂ)) :
    (standardMatrix ℂ s : Matrix (Fin 2) (Fin 2) ℂ) =
      ((complexSplitting ℂ s).1 : ℂ) • !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2] +
        ((complexSplitting ℂ s).2 : ℂ) • !![1 / 2, Complex.I / 2; -Complex.I / 2, 1 / 2] := by
  have hinv : !![-Complex.I / 2, Complex.I / 2; 1 / 2, 1 / 2] *
      !![Complex.I, 1; -Complex.I, 1] = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, neg_div,
      div_mul_eq_mul_div]
  have h := congrArg (!![-Complex.I / 2, Complex.I / 2; 1 / 2, 1 / 2] * ·) (mul_standardMatrix s)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← mul_assoc, hinv, one_mul] at h
  rw [h]
  generalize ((complexSplitting ℂ s).1 : ℂ) = a
  generalize ((complexSplitting ℂ s).2 : ℂ) = b
  have hI := Complex.I_mul_I
  rw [Matrix.diagonal_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> grind

end Points

/-! ### The conjugacy class of the standard homomorphism -/

local notation "GL₂ℝ" => HopfAlgebra.points (R := ℝ) (H := GeneralLinear.coordinateHopfAlgebra ℝ 2)
  (CommAlgCat.of ℝ ℝ)

/-- **The stabilizer of the standard homomorphism** under conjugation by `GL₂(ℝ)` is the stabilizer
`ℝ^× SO(2)` of `i` for the Möbius action on `ℍ^±`. -/
theorem smul_standardHom_eq_self_iff (g : GL₂ℝ) :
    g • standardHom = standardHom ↔
      GeneralLinear.pointsMulEquiv 2 g • UpperLowerHalfPlane.I = UpperLowerHalfPlane.I := by
  rw [← MulAction.mem_stabilizer_iff, _root_.CommHopfAlgCat.Hom.mem_stabilizer_iff,
    UpperLowerHalfPlane.smul_I_eq_I_iff]
  constructor
  · intro h
    -- Commuting with `h(i) = [[0, 1], [-1, 0]]` forces the form `[[a, b], [-b, a]]`.
    have hc := (h (CommAlgCat.of ℝ ℝ) imaginaryUnitPoint).map (GeneralLinear.pointsMulEquiv 2)
    rw [HopfAlgebra.extendPoint_self] at hc
    have hm := congrArg (Units.val (α := Matrix (Fin 2) (Fin 2) ℝ)) hc.eq
    rw [Units.val_mul, Units.val_mul, ← standardMatrix_apply,
      coe_standardMatrix_imaginaryUnitPoint] at hm
    have h00 := congrFun (congrFun hm 0) 0
    have h01 := congrFun (congrFun hm 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, mul_neg, zero_mul, one_mul,
      zero_add, add_zero] at h00 h01
    exact ⟨h01, by linarith⟩
  · rintro ⟨h₁, h₂⟩ A s
    refine (GeneralLinear.pointsMulEquiv 2).injective ?_
    rw [map_mul, map_mul, ← standardMatrix_apply]
    have hg (i j : Fin 2) : GeneralLinear.pointsMulEquiv 2 (HopfAlgebra.extendPoint _ A g) i j =
        algebraMap ℝ A (GeneralLinear.pointsMulEquiv 2 g i j) := by
      rw [GeneralLinear.pointsMulEquiv_apply, GeneralLinear.pointsMulEquiv_apply,
        GeneralLinear.pointToGeneralLinear_apply, GeneralLinear.pointToGeneralLinear_apply,
        HopfAlgebra.extendPoint_ofConv_apply]
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, h₁, h₂, standardMatrix_zero_zero_eq_one_one s,
        standardMatrix_zero_one_eq_neg_one_zero s, map_neg] <;> ring

/-- Conjugates of the standard homomorphism agree exactly when the corresponding Möbius images of
`i` agree. -/
theorem smul_standardHom_eq_smul_standardHom_iff (g g' : GL₂ℝ) :
    g • standardHom = g' • standardHom ↔
      GeneralLinear.pointsMulEquiv 2 g • UpperLowerHalfPlane.I =
        GeneralLinear.pointsMulEquiv 2 g' • UpperLowerHalfPlane.I := by
  rw [← inv_smul_eq_iff, ← mul_smul, smul_standardHom_eq_self_iff, map_mul, map_inv, mul_smul,
    inv_smul_eq_iff]

/-- **The conjugacy class of the standard homomorphism is `ℍ^± = ℂ ∖ ℝ`**, the union of both
half-planes, through `g h g⁻¹ ↦ g • i`. -/
def orbitStandardHomEquiv : MulAction.orbit GL₂ℝ standardHom ≃ UpperLowerHalfPlane :=
  (Equiv.ofBijective (fun z ↦ ⟨(GeneralLinear.pointsMulEquiv 2).symm z.sectionGL • standardHom,
    MulAction.mem_orbit _ _⟩) <| by
      constructor
      · intro z w hzw
        have h := (smul_standardHom_eq_smul_standardHom_iff _ _).1 (congrArg Subtype.val hzw)
        rwa [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
          UpperLowerHalfPlane.sectionGL_smul_I, UpperLowerHalfPlane.sectionGL_smul_I] at h
      · rintro ⟨_, g, rfl⟩
        refine ⟨GeneralLinear.pointsMulEquiv 2 g • UpperLowerHalfPlane.I, Subtype.ext ?_⟩
        refine (smul_standardHom_eq_smul_standardHom_iff _ _).2 ?_
        rw [MulEquiv.apply_symm_apply, UpperLowerHalfPlane.sectionGL_smul_I]).symm

/-- `orbitStandardHomEquiv` sends `g h g⁻¹` to `g • i`. -/
@[simp]
theorem orbitStandardHomEquiv_mk (g : GL₂ℝ)
    (hg : g • standardHom ∈ MulAction.orbit GL₂ℝ standardHom) :
    orbitStandardHomEquiv ⟨g • standardHom, hg⟩ =
      GeneralLinear.pointsMulEquiv 2 g • UpperLowerHalfPlane.I := by
  rw [orbitStandardHomEquiv, Equiv.symm_apply_eq]
  refine Subtype.ext ((smul_standardHom_eq_smul_standardHom_iff _ _).2 ?_)
  rw [MulEquiv.apply_symm_apply, UpperLowerHalfPlane.sectionGL_smul_I]

/-- The inverse of `orbitStandardHomEquiv` sends `z = x + i y` to the conjugate of the standard
homomorphism by `[[y, x], [0, 1]]`, which carries `i` to `z`. -/
@[simp]
theorem coe_orbitStandardHomEquiv_symm_apply (z : UpperLowerHalfPlane) :
    (orbitStandardHomEquiv.symm z).val =
      ((GeneralLinear.pointsMulEquiv (R := ℝ) (A := ℝ) 2).symm z.sectionGL : GL₂ℝ) • standardHom :=
  (rfl)

/-- **The bijection from the conjugacy class of the standard homomorphism to `ℍ^±` is
`GL₂(ℝ)`-equivariant**, for conjugation and the Möbius action `z ↦ (a z + b) / (c z + d)`. -/
@[simp]
theorem orbitStandardHomEquiv_smul (g : GL₂ℝ) (x : MulAction.orbit GL₂ℝ standardHom) :
    orbitStandardHomEquiv (g • x) =
      GeneralLinear.pointsMulEquiv 2 g • orbitStandardHomEquiv x := by
  obtain ⟨_, g', rfl⟩ := x
  have h : g • (⟨g' • standardHom, MulAction.mem_orbit _ _⟩ : MulAction.orbit GL₂ℝ standardHom) =
      ⟨(g * g') • standardHom, MulAction.mem_orbit _ _⟩ := Subtype.ext (mul_smul _ _ _).symm
  refine (congrArg _ h).trans ?_
  rw [orbitStandardHomEquiv_mk, map_mul, mul_smul]
  exact congrArg _ (orbitStandardHomEquiv_mk g' _).symm

end TauCeti.DeligneTorus

end
