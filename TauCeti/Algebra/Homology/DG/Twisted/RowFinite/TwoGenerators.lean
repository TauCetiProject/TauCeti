/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.Homology.DG.Module.Right.Category
public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Coefficients

/-!
# Row-finite twisting cocycles on two generators with coefficients in degree zero

Let `m` be a row-finite twisting cocycle on two generators `p` and `q` of indices `1` and `0`, and
let `M` be a DG right module concentrated in degree zero, such as a classical local system. Every
coefficient vector of total degree `n` vanishes at `p` unless `n = -1` and at `q` unless `n = 0`,
so the coefficient complex `M ⊗ ⟨p, q⟩` is `M → M` in degrees `-1` and `0`. Its differential is
`α ↦ α x`, right multiplication by the entry `x = m p q`: the differential of `M` vanishes, and
the other entries of `m` have nonzero degree, so they act by zero. Hence the homology is

* the cokernel `M ⧸ M x` in degree `0` (`homologyZeroLinearEquivOfIsConcentratedInDegreeZero`);
* the kernel of `α ↦ α x` in degree `-1`
  (`homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`);
* zero in every other degree
  (`isZero_coefficientCochainComplex_homology_of_isConcentratedInDegreeZero`).

This computes the twisted complex of a finite twisting cocycle on two generators
(`TauCeti.TwistingCocycle.homologyZeroLinearEquivOfIsConcentratedInDegreeZero`), such as the
Barraud–Cornea cocycle of a Morse function with two critical points, and Brown's twisted complex
of the circle (`TauCeti.loopCellCocycleHomologyZeroIso`).

The declarations of this file are in the namespace `TauCeti.RowFiniteTwistingCocycle`, which is
omitted below.

## Main definitions

* `homologyZeroLinearEquivOfIsConcentratedInDegreeZero`,
  `homologyNegOneLinearEquivOfIsConcentratedInDegreeZero`: the homology in degrees `0` and `-1` is
  the cokernel and the kernel of right multiplication by `m p q`.

## Main results

* `homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ`,
  `coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ`: the two equivalences read
  off the coefficient of `q`, respectively `p`, of a cycle.
* `isZero_coefficientCochainComplex_homology_of_isConcentratedInDegreeZero`: the homology vanishes
  outside degrees `0` and `-1`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 1.4.
-/

public noncomputable section

open CategoryTheory Limits MulOpposite

namespace TauCeti

namespace RowFiniteTwistingCocycle

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type uP} {ind : P → ℤ} {p q : P} {M : DGRightModuleCat.{uR, uA, uM} h}
  (m : RowFiniteTwistingCocycle 𝒜 d P ind) (hP : ∀ z, z = p ∨ z = q) (hp : ind p = 1)
  (hq : ind q = 0) (hM : M.IsConcentratedInDegreeZero)

/-! ### The terms of the coefficient complex -/

/-- A vector of total degree `n` vanishes at every generator `z` with `n + ind z ≠ 0`. -/
private theorem apply_eq_zero_of_add_ne_zero (hM : M.IsConcentratedInDegreeZero) {n : ℤ}
    {f : P →₀ M} (hf : f ∈ rowFiniteTotalGrading M.grading ind n) {z : P} (hz : n + ind z ≠ 0) :
    f z = 0 :=
  (hM.mem_grading_iff.1 ((mem_rowFiniteTotalGrading_iff _ _).1 hf z)).resolve_left hz

/-- On two generators `z` and `z'`, a vector vanishing at `z'` is supported at `z`. -/
private theorem eq_single_of_apply_eq_zero {z z' : P} (hzz : ∀ w, w = z ∨ w = z') {f : P →₀ M}
    (hf : f z' = 0) : f = Finsupp.single z (f z) := by
  ext w
  by_cases hw : w = z
  · subst hw; simp
  · obtain rfl := (hzz w).resolve_left hw
    rw [hf, Finsupp.single_eq_of_ne hw]

/-- On two generators `z` and `z'`, in a total degree `n` with `n + ind z = 0` and
`n + ind z' ≠ 0`, the vectors are read off at `z`. -/
private def gradingEquiv {z z' : P} (hzz : ∀ w, w = z ∨ w = z') {n : ℤ} (hz : n + ind z = 0)
    (hz' : n + ind z' ≠ 0) : rowFiniteTotalGrading M.grading ind n ≃ₗ[R] M where
  toFun f := (f : P →₀ M) z
  invFun α := ⟨Finsupp.single z α, (mem_rowFiniteTotalGrading_iff _ _).2 fun w ↦ by
    rw [hM.mem_grading_iff]
    by_cases hw : w = z
    · exact .inl (hw ▸ hz)
    · exact .inr (Finsupp.single_eq_of_ne hw)⟩
  left_inv f := Subtype.ext
    (eq_single_of_apply_eq_zero hzz (apply_eq_zero_of_add_ne_zero hM f.property hz')).symm
  right_inv α := by simp
  map_add' f g := by simp
  map_smul' r f := by simp

/-- On two generators `z` and `z'`, the term of total degree `n` with `n + ind z = 0` and
`n + ind z' ≠ 0` of the coefficient complex is `M` at `z`. -/
private def xEquiv {z z' : P} (hzz : ∀ w, w = z ∨ w = z') {n : ℤ} (hz : n + ind z = 0)
    (hz' : n + ind z' ≠ 0) : (m.coefficientCochainComplex M.isDGRightModule).X n ≃ₗ[R] M :=
  (m.coefficientCochainComplexXEquiv M.isDGRightModule n).trans (gradingEquiv hM hzz hz hz')

private theorem xEquiv_apply {z z' : P} (hzz : ∀ w, w = z ∨ w = z') {n : ℤ} (hz : n + ind z = 0)
    (hz' : n + ind z' ≠ 0) (x : (m.coefficientCochainComplex M.isDGRightModule).X n) :
    xEquiv m hM hzz hz hz' x =
      (m.coefficientCochainComplexXEquiv M.isDGRightModule n x : P →₀ M) z :=
  (rfl)

include hP hp hq hM

/-- The term of degree `0` is `M` at the lower generator `q`. -/
private abbrev xZeroEquiv := xEquiv m hM (fun w ↦ (hP w).symm) (n := 0) (by rw [hq, add_zero])
  (by rw [hp]; norm_num)

/-- The term of degree `-1` is `M` at the upper generator `p`. -/
private abbrev xNegOneEquiv :=
  xEquiv m hM hP (n := -1) (by rw [hp]; norm_num) (by rw [hq]; norm_num)

/-- **On two generators of indices `1` and `0`, with coefficients concentrated in degree zero, the
coefficient complex vanishes outside degrees `0` and `-1`.** -/
theorem subsingleton_coefficientCochainComplex_X_of_isConcentratedInDegreeZero {n : ℤ}
    (h₀ : n ≠ 0) (h₁ : n ≠ -1) :
    Subsingleton ((m.coefficientCochainComplex M.isDGRightModule).X n) := by
  have hf (f : rowFiniteTotalGrading M.grading ind n) : (f : P →₀ M) = 0 := by
    rw [eq_single_of_apply_eq_zero hP
        (apply_eq_zero_of_add_ne_zero hM f.property (by rw [hq, add_zero]; exact h₀)),
      apply_eq_zero_of_add_ne_zero hM f.property (by rw [hp]; omega), Finsupp.single_zero]
  exact (m.coefficientCochainComplexXEquiv M.isDGRightModule n).toEquiv.subsingleton_congr.2
    ⟨fun f g ↦ Subtype.ext ((hf f).trans (hf g).symm)⟩

/-- The differential from degree `-1` to degree `0`, read on `M`, is right multiplication by the
entry `m p q`. -/
private theorem xZeroEquiv_d {i : ℤ} (hi : i + 1 = 0)
    (x : (m.coefficientCochainComplex M.isDGRightModule).X i) :
    xZeroEquiv m hP hp hq hM (((m.coefficientCochainComplex M.isDGRightModule).d i 0).hom x) =
      op (m.m p q) • (m.coefficientCochainComplexXEquiv M.isDGRightModule i x : P →₀ M) p := by
  obtain rfl : i = -1 := by omega
  set f := (m.coefficientCochainComplexXEquiv M.isDGRightModule (-1) x : P →₀ M)
  -- `coefficientCochainComplexXEquiv_d` is stated for the differential into degree `-1 + 1`,
  -- which is the numeral `0` by evaluation.
  have hd : (m.coefficientCochainComplexXEquiv M.isDGRightModule 0
      (((m.coefficientCochainComplex M.isDGRightModule).d (-1) 0).hom x) : P →₀ M) =
        m.coefficientDifferential M.isDGRightModule f :=
    m.coefficientCochainComplexXEquiv_d M.isDGRightModule (-1) x
  have hq' : f q = 0 := apply_eq_zero_of_add_ne_zero hM
    (m.coefficientCochainComplexXEquiv M.isDGRightModule (-1) x).property (by rw [hq]; norm_num)
  rw [xEquiv_apply, hd]
  conv_lhs => rw [eq_single_of_apply_eq_zero hP hq']
  rw [m.coefficientDifferential_single M.isDGRightModule p (hM.mem_grading_zero (f p)),
    hM.differential_eq_zero, LinearMap.zero_apply, Finsupp.single_zero, zero_add,
    Int.negOnePow_zero, one_smul, Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single q, Finsupp.single_eq_same]
  · exact fun y _ hy ↦ Finsupp.single_eq_of_ne' hy
  · intro
    rw [MulOpposite.op_zero, zero_smul, Finsupp.single_zero, Finsupp.zero_apply]

/-- The image of the differential into degree `0`, read on `M`, is the range of right
multiplication by `m p q`. -/
private theorem map_range_d {i : ℤ} (hi : i + 1 = 0) :
    (LinearMap.range ((m.coefficientCochainComplex M.isDGRightModule).d i 0).hom).map
        (xZeroEquiv m hP hp hq hM : _ →ₗ[R] M) =
      LinearMap.range (DistribSMul.toLinearMap R M (op (m.m p q))) := by
  obtain rfl : i = -1 := by omega
  ext α
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap,
    DistribSMul.toLinearMap_apply]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (xZeroEquiv_d m hP hp hq hM hi x).symm⟩
  · rintro ⟨β, rfl⟩
    refine ⟨_, ⟨(xNegOneEquiv m hP hp hq hM).symm β, rfl⟩, ?_⟩
    rw [xZeroEquiv_d m hP hp hq hM hi]
    exact congrArg _ ((xNegOneEquiv m hP hp hq hM).apply_symm_apply β)

/-- The cycles of degree `-1`, read on `M`, are the kernel of right multiplication by `m p q`. -/
private theorem map_ker_d {j : ℤ} (hj : -1 + 1 = j) :
    (LinearMap.ker ((m.coefficientCochainComplex M.isDGRightModule).d (-1) j).hom).map
        (xNegOneEquiv m hP hp hq hM : _ →ₗ[R] M) =
      LinearMap.ker (DistribSMul.toLinearMap R M (op (m.m p q))) := by
  obtain rfl : j = 0 := by omega
  ext α
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, ← (xZeroEquiv m hP hp hq hM).map_eq_zero_iff,
    xZeroEquiv_d m hP hp hq hM (by norm_num), LinearMap.mem_ker, DistribSMul.toLinearMap_apply]
  exact iff_of_eq
    (congrArg (op (m.m p q) • · = 0) ((xNegOneEquiv m hP hp hq hM).apply_symm_apply α))

/-! ### The homology -/

/-- **The homology in degree `0` of a row-finite twisted complex on two generators** of indices
`1` and `0`, with coefficients `M` concentrated in degree zero, is `M ⧸ M x`, the cokernel of
right multiplication by the entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1`
and `0`. -/
def homologyZeroLinearEquivOfIsConcentratedInDegreeZero :
    (m.coefficientCochainComplex M.isDGRightModule).homology 0 ≃ₗ[R]
      M ⧸ LinearMap.range (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  have := m.subsingleton_coefficientCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM
    (n := 1) (by norm_num) (by norm_num)
  (((m.coefficientCochainComplex M.isDGRightModule).isoHomologyι 0 1 (by simp)
      ((ModuleCat.isZero_of_subsingleton _).eq_of_tgt _ _) ≪≫
    ((m.coefficientCochainComplex M.isDGRightModule).sc 0).moduleCatOpcyclesIso)
      |>.toLinearEquiv).trans
    (Submodule.Quotient.equiv _ _ (xZeroEquiv m hP hp hq hM) (map_range_d m hP hp hq hM (by simp)))

/-- **The homology in degree `-1` of a row-finite twisted complex on two generators** of indices
`1` and `0`, with coefficients `M` concentrated in degree zero, is the kernel of right
multiplication by the entry `x = m p q`: the complex is `M → M`, `α ↦ α x`, in degrees `-1` and
`0`. -/
def homologyNegOneLinearEquivOfIsConcentratedInDegreeZero :
    (m.coefficientCochainComplex M.isDGRightModule).homology (-1) ≃ₗ[R]
      LinearMap.ker (DistribSMul.toLinearMap R M (op (m.m p q))) :=
  have := m.subsingleton_coefficientCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM
    (n := -2) (by norm_num) (by norm_num)
  ((((m.coefficientCochainComplex M.isDGRightModule).isoHomologyπ (-2) (-1) (by simp)
      ((ModuleCat.isZero_of_subsingleton _).eq_of_src _ _)).symm ≪≫
    ((m.coefficientCochainComplex M.isDGRightModule).sc (-1)).moduleCatCyclesIso)
      |>.toLinearEquiv).trans
    (LinearEquiv.ofSubmodules (xNegOneEquiv m hP hp hq hM) _ _ (map_ker_d m hP hp hq hM (by simp)))

/-- The equivalence `homologyZeroLinearEquivOfIsConcentratedInDegreeZero` sends the class of a
cycle to the class of its coefficient of `q`. -/
@[simp]
theorem homologyZeroLinearEquivOfIsConcentratedInDegreeZero_homologyπ
    (z : (m.coefficientCochainComplex M.isDGRightModule).cycles 0) :
    m.homologyZeroLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM
        ((m.coefficientCochainComplex M.isDGRightModule).homologyπ 0 z) =
      Submodule.Quotient.mk ((m.coefficientCochainComplexXEquiv M.isDGRightModule 0
        ((m.coefficientCochainComplex M.isDGRightModule).iCycles 0 z) : P →₀ M) q) := by
  have h := congr($((m.coefficientCochainComplex M.isDGRightModule).homology_π_ι 0) z)
  simp only [ConcreteCategory.comp_apply] at h
  rw [homologyZeroLinearEquivOfIsConcentratedInDegreeZero, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply]
  simp only [Iso.trans_hom, ConcreteCategory.comp_apply, HomologicalComplex.isoHomologyι_hom, h,
    Submodule.Quotient.equiv_apply]
  -- Unfold `HomologicalComplex.pOpcycles` to the `pOpcycles` of the short complex `sc 0`.
  rw [HomologicalComplex.pOpcycles, ShortComplex.pOpcycles_comp_moduleCatOpcyclesIso_hom_apply]
  rw [Submodule.mapQ_apply, LinearEquiv.coe_toLinearMap, xEquiv_apply]

/-- The equivalence `homologyNegOneLinearEquivOfIsConcentratedInDegreeZero` sends the class of a
cycle to its coefficient of `p`. -/
@[simp]
theorem coe_homologyNegOneLinearEquivOfIsConcentratedInDegreeZero_homologyπ
    (z : (m.coefficientCochainComplex M.isDGRightModule).cycles (-1)) :
    (m.homologyNegOneLinearEquivOfIsConcentratedInDegreeZero hP hp hq hM
        ((m.coefficientCochainComplex M.isDGRightModule).homologyπ (-1) z) : M) =
      (m.coefficientCochainComplexXEquiv M.isDGRightModule (-1)
        ((m.coefficientCochainComplex M.isDGRightModule).iCycles (-1) z) : P →₀ M) p := by
  simp only [homologyNegOneLinearEquivOfIsConcentratedInDegreeZero, LinearEquiv.trans_apply,
    Iso.toLinearEquiv_apply]
  rw [← ConcreteCategory.comp_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom_inv_id_assoc]
  have hz := congr($(((m.coefficientCochainComplex M.isDGRightModule).sc
    (-1)).moduleCatCyclesIso_hom_i) z)
  simp only [ConcreteCategory.comp_apply, ShortComplex.moduleCatLeftHomologyData_i_hom] at hz
  rw [LinearEquiv.ofSubmodules_apply, xEquiv_apply]
  -- `hz` reads the inclusion of the kernel as `Submodule.subtype` and the cycles through the short
  -- complex `sc (-1)`, whose `iCycles` is by definition `HomologicalComplex.iCycles`.
  exact congrArg (fun v ↦ (m.coefficientCochainComplexXEquiv M.isDGRightModule (-1) v :
    P →₀ M) p) hz

/-- On two generators of indices `1` and `0`, with coefficients concentrated in degree zero, the
homology of the coefficient complex vanishes outside degrees `0` and `-1`. -/
theorem isZero_coefficientCochainComplex_homology_of_isConcentratedInDegreeZero {n : ℤ}
    (h₀ : n ≠ 0) (h₁ : n ≠ -1) :
    IsZero ((m.coefficientCochainComplex M.isDGRightModule).homology n) :=
  have := m.subsingleton_coefficientCochainComplex_X_of_isConcentratedInDegreeZero hP hp hq hM h₀ h₁
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((m.coefficientCochainComplex M.isDGRightModule).X n))

end RowFiniteTwistingCocycle

end TauCeti
