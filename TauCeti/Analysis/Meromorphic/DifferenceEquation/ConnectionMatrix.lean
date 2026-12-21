/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.ConstantSystem
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Extension
public import TauCeti.Analysis.Meromorphic.RegularSingular.Constant.Reduction
import TauCeti.Algebra.Group.Hom.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Reversal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.Analysis.Normed.Field.ZPowers
/-!
# Birkhoff connection matrices for regular singular q-difference systems

Fix `q : ℂˣ` with `‖(q : ℂ)‖ < 1`.
For a rational `q`-difference system `σ_q Y = A Y` (`A : GL n (RatFunc ℂ)`) that is regular
singular at both `0` and `∞`, choosing constant-reduction gauges `F₀` on `ℂ` and `FInf` on
`ℙ¹ \ {0}` satisfying `σ_q(Fⱼ) Cⱼ = A Fⱼ` (`BirkhoffEndpointData`) yields:

* the gluing matrix `M = FInf⁻¹ F₀` on `ℂˣ`, satisfying `σ_q(M) C₀ = CInf M`;
* the global meromorphic fundamental solutions `Yⱼ = Fⱼ E_{Cⱼ}` solving `σ_q Yⱼ = A Yⱼ` on `ℂˣ`;
* the Birkhoff connection matrix `P = YInf⁻¹ Y₀ = E_{CInf}⁻¹ M E_{C₀}`, which is `q`-invariant
  and descends to an invertible matrix of meromorphic functions on `ℂˣ ⧸ Subgroup.zpowers q`.

The module proves existence of annulus-normalized endpoint data, the freedom `Yⱼ ↦ Yⱼ Dⱼ`
giving `P ↦ DInf⁻¹ P D₀`, endpoint conjugation, shearing at `0` and `∞`, comparison of two
choices of endpoint data, compatibility with block direct sums, Kronecker products, and inverse
transpose. It also proves that the constant pair `1, 3` at `q = 1/2` has the same connection matrix
but admits no rational gauge equivalence, using `TauCeti.exists_rescale_mul_eq_mul_iff_mem_zpowers`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup.
  **36** (2003), 925–968, Proposition 3.1.1.3 and §§3.1–3.2.1.
-/

public noncomputable section

open Matrix (GeneralLinearGroup)
open scoped LaurentSeries RatFunc

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "𝓜₀" => MeromorphicFunction ℂ
local notation "𝓜i" => MeromorphicFunction (OnePoint.complZero ℂ)
local notation "𝓔" q => MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)

open Matrix.GeneralLinearGroup

/-! ### Section 1: Endpoint constant-reduction data and existence -/

/-- Endpoint constant-reduction data for a rational `q`-difference system `σ_q Y = A Y`:
invertible constant matrices `C₀, CInf ∈ GL n ℂ` together with meromorphic gauges `F₀` on `ℂ` and
`FInf` on `ℙ¹ \ {0}` solving `σ_q(Fⱼ) Cⱼ = A Fⱼ`. -/
@[ext]
structure BirkhoffEndpointData (q : ℂˣ) {n : Type*} [Fintype n] [DecidableEq n]
    (A : GL n (RatFunc ℂ)) where
  /-- Constant system matrix at `0`. -/
  C₀ : GL n ℂ
  /-- Meromorphic gauge on `ℂ` from `C₀` to `A`. -/
  F₀ : GL n 𝓜₀
  /-- Gauge equation at `0`: `σ_q(F₀) C₀ = A F₀` on `ℂ`. -/
  hF₀ : GeneralLinearGroup.map (rescalePlane q : 𝓜₀ →+* 𝓜₀) F₀ *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) C₀ =
    GeneralLinearGroup.map restrictRatFuncPlane.toRingHom A * F₀
  /-- Constant system matrix at `∞` (in the original `z`-shift). -/
  CInf : GL n ℂ
  /-- Meromorphic gauge on `ℙ¹ \ {0}` from `CInf` to `A`. -/
  FInf : GL n 𝓜i
  /-- Gauge equation at `∞`: `σ_q(FInf) CInf = A FInf` on `ℙ¹ \ {0}`. -/
  hFInf : GeneralLinearGroup.map (rescaleComplZero q : 𝓜i →+* 𝓜i) FInf *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜i) CInf =
    GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom A * FInf

namespace BirkhoffEndpointData

variable {q : ℂˣ} {n : Type*} [Fintype n] [DecidableEq n] {A : GL n (RatFunc ℂ)}

/-- Endpoint data are uniquely determined by the two meromorphic gauge matrices `F₀` and `FInf`. -/
theorem ext_F {d₁ d₂ : BirkhoffEndpointData q A} (h0 : d₁.F₀ = d₂.F₀) (hi : d₁.FInf = d₂.FInf) :
    d₁ = d₂ :=
  BirkhoffEndpointData.ext
    (GeneralLinearGroup.map_injective (algebraMap ℂ 𝓜₀).injective
      (mul_left_cancel ((h0 ▸ d₁.hF₀).trans d₂.hF₀.symm))) h0
    (GeneralLinearGroup.map_injective (algebraMap ℂ 𝓜i).injective
      (mul_left_cancel ((hi ▸ d₁.hFInf).trans d₂.hFInf.symm))) hi

/-- The trivial endpoint data of a constant rational `q`-difference system. -/
def ofConstant (q : ℂˣ) (C : GL n ℂ) :
    BirkhoffEndpointData q (GeneralLinearGroup.map (algebraMap ℂ (RatFunc ℂ)) C) where
  C₀ := C
  F₀ := 1
  hF₀ := by
    rw [map_one, one_mul, mul_one, AlgHom.toRingHom_eq_coe,
      map_algHom_map_algebraMap restrictRatFuncPlane]
  CInf := C
  FInf := 1
  hFInf := by
    rw [map_one, one_mul, mul_one, AlgHom.toRingHom_eq_coe,
      map_algHom_map_algebraMap restrictRatFuncComplZero]

@[simp] theorem ofConstant_C₀ (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).C₀ = C := (rfl)
@[simp] theorem ofConstant_F₀ (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).F₀ = 1 := (rfl)
@[simp] theorem ofConstant_CInf (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).CInf = C := (rfl)
@[simp] theorem ofConstant_FInf (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).FInf = 1 := (rfl)

end BirkhoffEndpointData

/-- The local `q`-difference system obtained by restricting a rational system to `0`. -/
def localizeAtZero (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, GeneralLinearGroup.map (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom A⟩

theorem localizeAtZero_eq (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    localizeAtZero q A = ⟨n, GeneralLinearGroup.map (meromorphicGerms.ofRatFunc 0).toRingHom A⟩ :=
  (rfl)

@[simp] theorem localizeAtZero_size (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    (localizeAtZero q A).size = n :=
  congrArg MatrixDifferenceSystem.size (localizeAtZero_eq q A)

/-- The reversed local `q`-difference system at `∞` in coordinate `w = z⁻¹`. -/
def localizeAtInftyReversed (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, MatrixDifferenceSystem.reverseMatrix (meromorphicGerms.rescale q).toRingEquiv.symm
          (GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A)⟩

theorem localizeAtInftyReversed_eq (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    localizeAtInftyReversed q A =
      ⟨n, MatrixDifferenceSystem.reverseMatrix (meromorphicGerms.rescale q).toRingEquiv.symm
          (GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A)⟩ := (rfl)

@[simp] theorem localizeAtInftyReversed_size (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    (localizeAtInftyReversed q A).size = n :=
  congrArg MatrixDifferenceSystem.size (localizeAtInftyReversed_eq q A)

private theorem local_gauge_infty_to_germ {q : ℂˣ} {n : ℕ} {A : GL (Fin n) (RatFunc ℂ)}
    {GInf : GL (Fin n) (meromorphicGerms ℂ 0)} {DInf : GL (Fin n) ℂ}
    (hGInf : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom GInf *
        MatrixDifferenceSystem.reverseMatrix (meromorphicGerms.rescale q).toRingEquiv.symm
          (GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A) * GInf⁻¹ =
        GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) DInf) :
    (GInf⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map (meromorphicGerms.rescale q⁻¹) *
        (DInf⁻¹ : GL (Fin n) ℂ).val.map (algebraMap ℂ (meromorphicGerms ℂ 0)) =
      A.val.map meromorphicGerms.ofRatFuncAtInfty * (GInf⁻¹).val := by
  have h1 := GeneralLinearGroup.map_inv_mul_eq_mul_inv (mul_inv_eq_iff_eq_mul.mp hGInf)
  let σ := (meromorphicGerms.rescale q).toRingEquiv
  let D := GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) DInf
  let M := GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A
  have hd : MatrixDifferenceSystem.reverseMatrix σ D = D⁻¹ := by
    dsimp only [σ, D]
    rw [MatrixDifferenceSystem.reverseMatrix_eq, ← GeneralLinearGroup.map_eq_unitsMap,
      AlgEquiv.toRingEquiv_symm, AlgEquiv.toRingEquiv_toRingHom,
      ← AlgEquiv.toAlgHom_toRingHom (meromorphicGerms.rescale q).symm, map_algHom_map_algebraMap]
  have h1val := congrArg Units.val h1
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply] at h1val
  have he := (MatrixDifferenceSystem.map_symm_mul_reverseMatrix_eq_mul_iff σ D
    (MatrixDifferenceSystem.reverseMatrix σ.symm M) GInf⁻¹.val).mpr h1val
  rw [hd, MatrixDifferenceSystem.reverseMatrix_symm_reverseMatrix] at he
  unfold D at he
  rw [← map_inv] at he
  have hs : (meromorphicGerms.rescale q).symm = meromorphicGerms.rescale q⁻¹ := by
    rw [map_inv, AlgEquiv.aut_inv]
  rw [← hs]
  simpa only [σ, M, ← RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv, GeneralLinearGroup.val_map_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using he

private theorem exists_generalLinearGroup_of_horizontal {S : Type*} [Field S] [Algebra ℂ S]
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : S →ₐ[ℂ] meromorphicGerms ℂ 0) (ι : RatFunc ℂ →ₐ[ℂ] S) (σ : S ≃ₐ[ℂ] S)
    {A : GL n (RatFunc ℂ)} {C : GL n ℂ} {G : GL n (meromorphicGerms ℂ 0)}
    {H : Matrix n n S} (hg : H.map ρ = G.val)
    (hH : H.map σ * (C.val.map (algebraMap ℂ (RatFunc ℂ))).map ι = A.val.map ι * H) :
    ∃ F : GL n S,
      GeneralLinearGroup.map σ.toRingEquiv.toRingHom F *
          GeneralLinearGroup.map (algebraMap ℂ S) C =
        GeneralLinearGroup.map ι.toRingHom A * F := by
  have hu : IsUnit H.det := by
    rw [← Matrix.isUnit_det_map_iff ρ, hg]
    exact Matrix.isUnits_det_units G
  refine ⟨GeneralLinearGroup.mk'' H hu, Units.ext ?_⟩
  simp only [Matrix.map_map, ← AlgHom.coe_toRingHom, ← RingHom.coe_comp, AlgHom.comp_algebraMap]
    at hH
  simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'',
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom] using hH

private theorem extendEndpointZero {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    {A : GL (Fin n) (RatFunc ℂ)} {C₀ : GL (Fin n) ℂ} {G₀ : GL (Fin n) (meromorphicGerms ℂ 0)}
    (hG₀ : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₀ *
        GeneralLinearGroup.map (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom A * G₀⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C₀) :
    ∃ F₀ : GL (Fin n) 𝓜₀,
      GeneralLinearGroup.map (rescalePlane q : 𝓜₀ →+* 𝓜₀) F₀ *
          GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) C₀ =
        GeneralLinearGroup.map restrictRatFuncPlane.toRingHom A * F₀ := by
  have hH₀ : (G₀⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map (meromorphicGerms.rescale q) *
      (C₀.val.map (algebraMap ℂ (RatFunc ℂ))).map (meromorphicGerms.ofRatFunc 0) =
      A.val.map (meromorphicGerms.ofRatFunc 0) * (G₀⁻¹).val := by
    simp only [Matrix.map_map, ← AlgHom.coe_toRingHom, ← RingHom.coe_comp, AlgHom.comp_algebraMap]
    have h := congrArg Units.val (GeneralLinearGroup.map_inv_mul_eq_mul_inv
      (mul_inv_eq_iff_eq_mul.mp hG₀))
    simpa only [Units.val_mul, GeneralLinearGroup.val_map_apply, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h
  obtain ⟨H, ⟨hg, hH⟩, _⟩ := existsUnique_horizontalOnPlane_of_ratFunc hq
    _ _ (Matrix.isUnits_det_units A) _ hH₀
  exact exists_generalLinearGroup_of_horizontal germAtZero restrictRatFuncPlane (rescalePlane q)
    hg hH

private theorem extendEndpointInfty {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    {A : GL (Fin n) (RatFunc ℂ)} {DInf : GL (Fin n) ℂ} {GInf : GL (Fin n) (meromorphicGerms ℂ 0)}
    (hGInf : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom GInf *
        MatrixDifferenceSystem.reverseMatrix (meromorphicGerms.rescale q).toRingEquiv.symm
          (GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A) * GInf⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) DInf) :
    ∃ FInf : GL (Fin n) 𝓜i,
      GeneralLinearGroup.map (rescaleComplZero q : 𝓜i →+* 𝓜i) FInf *
          GeneralLinearGroup.map (algebraMap ℂ 𝓜i) DInf⁻¹ =
        GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom A * FInf := by
  have hHInf0 : (GInf⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map
        (meromorphicGerms.rescale q⁻¹) *
      (DInf⁻¹.val.map (algebraMap ℂ (RatFunc ℂ))).map meromorphicGerms.ofRatFuncAtInfty =
      A.val.map meromorphicGerms.ofRatFuncAtInfty * (GInf⁻¹).val := by
    simp only [Matrix.map_map, ← AlgHom.coe_toRingHom, ← RingHom.coe_comp, AlgHom.comp_algebraMap]
    exact local_gauge_infty_to_germ hGInf
  obtain ⟨H, ⟨hg, hH⟩, _⟩ := existsUnique_horizontalOnComplZero_of_ratFunc hq
    _ (by
      rw [Matrix.isUnit_det_map_iff]
      exact (Matrix.isUnits_det_units DInf⁻¹)) _ _ hHInf0
  exact exists_generalLinearGroup_of_horizontal germAtInfty restrictRatFuncComplZero
    (rescaleComplZero q) hg hH

/-- For `q : ℂˣ` with `‖(q : ℂ)‖ < 1`, every rational system regular singular at `0` and `∞` admits
annulus-normalized `BirkhoffEndpointData`: the spectra of `C₀` and `CInf⁻¹` both lie in
`‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_birkhoffEndpointData_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    (A : GL (Fin n) (RatFunc ℂ))
    (h0 : (localizeAtZero q A).toFrobeniusModule.IsRegularSingular)
    (hInf : (localizeAtInftyReversed q A).toFrobeniusModule.IsRegularSingular) :
    ∃ d : BirkhoffEndpointData q A,
      (∀ a ∈ spectrum ℂ d.C₀.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
      (∀ a ∈ spectrum ℂ d.CInf⁻¹.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) := by
  have hZero := MatrixDifferenceSystem.exists_gauge_ofConstant_of_isRegularSingular hq
    (localizeAtZero q A) h0
  have hInfty := MatrixDifferenceSystem.exists_gauge_ofConstant_of_isRegularSingular hq
    (localizeAtInftyReversed q A) hInf
  rw [localizeAtZero_eq] at hZero
  rw [localizeAtInftyReversed_eq] at hInfty
  obtain ⟨G₀, C₀, hG₀, hspec₀⟩ := hZero
  obtain ⟨GInf, DInf, hGInf, hspecInf⟩ := hInfty
  obtain ⟨F₀, hF₀⟩ := extendEndpointZero hq
    (MatrixDifferenceSystem.map_mul_mul_inv_eq_of_gauge_eq_ofConstant hG₀)
  obtain ⟨FInf, hFInf⟩ := extendEndpointInfty hq
    (MatrixDifferenceSystem.map_mul_mul_inv_eq_of_gauge_eq_ofConstant hGInf)
  refine ⟨⟨C₀, F₀, hF₀, DInf⁻¹, FInf, hFInf⟩, hspec₀, ?_⟩
  -- Reduce the infinity projection of the constructed data before cancelling both inverses.
  change ∀ a ∈ spectrum ℂ (DInf⁻¹)⁻¹.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1
  rw [inv_inv]
  exact hspecInf

/-! ### Section 2: Gluing matrix, fundamental solutions, and Birkhoff connection matrix -/

namespace BirkhoffEndpointData

section Connection

variable {q : ℂˣ} {n : Type*} [Fintype n] [DecidableEq n] {A : GL n (RatFunc ℂ)}
variable (d : BirkhoffEndpointData q A)

/-- Restriction of `d.F₀` to the punctured plane `ℂˣ`. -/
def F₀Units : GL n 𝓜 := GeneralLinearGroup.map restrictPlaneToUnits.toRingHom d.F₀

theorem F₀Units_def :
    d.F₀Units = GeneralLinearGroup.map restrictPlaneToUnits.toRingHom d.F₀ := (rfl)

/-- Restriction of `d.FInf` to the punctured plane `ℂˣ`. -/
def FInfUnits : GL n 𝓜 := GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom d.FInf

theorem FInfUnits_def :
    d.FInfUnits = GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom d.FInf := (rfl)

/-- The restriction of `F₀` to `ℂˣ` gauges `C₀` to `A`. -/
@[simp] theorem map_rescale_F₀Units :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.F₀Units *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.F₀Units :=
  map_map_mul_map_algebraMap_eq_of_semiconj restrictPlaneToUnits (rescalePlane q) (rescale q)
    restrictRatFuncPlane restrictRatFunc (restrictPlaneToUnits_rescalePlane q)
    restrictPlaneToUnits_restrictRatFuncPlane d.hF₀

/-- The restriction of `FInf` to `ℂˣ` gauges `CInf` to `A`. -/
@[simp] theorem map_rescale_FInfUnits :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.FInfUnits *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.FInfUnits :=
  map_map_mul_map_algebraMap_eq_of_semiconj restrictComplZeroToUnits (rescaleComplZero q)
    (rescale q) restrictRatFuncComplZero restrictRatFunc
    (restrictComplZeroToUnits_rescaleComplZero q)
    restrictComplZeroToUnits_restrictRatFuncComplZero d.hFInf

/-- The meromorphic gluing matrix `M = FInf⁻¹ F₀` on `ℂˣ`. -/
def gluingMatrix : GL n 𝓜 := d.FInfUnits⁻¹ * d.F₀Units

theorem gluingMatrix_def : d.gluingMatrix = d.FInfUnits⁻¹ * d.F₀Units := (rfl)

/-- The gluing matrix intertwines the constant models: `M(qz) C₀ = CInf M(z)`. -/
@[simp] theorem map_rescale_gluingMatrix_mul :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.gluingMatrix *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf * d.gluingMatrix := by
  exact GeneralLinearGroup.map_mul_mul_eq_mul_mul d.map_rescale_F₀Units
    (GeneralLinearGroup.map_inv_mul_eq_mul_inv d.map_rescale_FInfUnits)

/-- The trivial endpoint data of a constant system have gluing matrix `1`. -/
@[simp] theorem gluingMatrix_ofConstant (q : ℂˣ) (C : GL n ℂ) :
    (ofConstant q C).gluingMatrix = 1 := by
  rw [gluingMatrix_def, F₀Units, FInfUnits, ofConstant_F₀, ofConstant_FInf,
    map_one, map_one, inv_one, one_mul]

/-- The fundamental solution `Y₀ = F₀ E_{C₀}` on `ℂˣ` associated to `0`. -/
def fundamentalSolutionZero (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  d.F₀Units * constantFundamentalSolution q hq d.C₀

theorem fundamentalSolutionZero_def (hq : ‖(q : ℂ)‖ < 1) :
    d.fundamentalSolutionZero hq = d.F₀Units * constantFundamentalSolution q hq d.C₀ := (rfl)

/-- The fundamental solution `YInf = FInf E_{CInf}` on `ℂˣ` associated to `∞`. -/
def fundamentalSolutionInfty (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  d.FInfUnits * constantFundamentalSolution q hq d.CInf

theorem fundamentalSolutionInfty_def (hq : ‖(q : ℂ)‖ < 1) :
    d.fundamentalSolutionInfty hq = d.FInfUnits * constantFundamentalSolution q hq d.CInf := (rfl)

private theorem map_rescale_mul_constantFundamentalSolution (hq : ‖(q : ℂ)‖ < 1)
    {F B : GL n 𝓜} {C : GL n ℂ}
    (h : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) F *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) C = B * F) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
      (F * constantFundamentalSolution q hq C) = B * (F * constantFundamentalSolution q hq C) := by
  simpa only [mul_one] using GeneralLinearGroup.map_mul_mul_eq_mul_mul
    (σ := (rescale q : 𝓜 →+* 𝓜)) (A := 1)
    ((mul_one _).trans (map_rescale_constantFundamentalSolution q hq C)) h

/-- The fundamental solution at zero satisfies the rational system on the punctured plane. -/
@[simp] theorem map_rescale_fundamentalSolutionZero (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.fundamentalSolutionZero hq) =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.fundamentalSolutionZero hq :=
  map_rescale_mul_constantFundamentalSolution hq d.map_rescale_F₀Units

/-- The fundamental solution at infinity satisfies the same rational system. -/
@[simp] theorem map_rescale_fundamentalSolutionInfty (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.fundamentalSolutionInfty hq) =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.fundamentalSolutionInfty hq :=
  map_rescale_mul_constantFundamentalSolution hq d.map_rescale_FInfUnits
/-- The Birkhoff connection matrix `P = YInf⁻¹ Y₀` on `ℂˣ`. -/
def connectionMatrixUnits (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  (d.fundamentalSolutionInfty hq)⁻¹ * d.fundamentalSolutionZero hq

theorem connectionMatrixUnits_def (hq : ‖(q : ℂ)‖ < 1) :
    d.connectionMatrixUnits hq =
      (d.fundamentalSolutionInfty hq)⁻¹ * d.fundamentalSolutionZero hq := (rfl)

/-- Expression of the connection matrix via the gluing matrix: `P = E_{CInf}⁻¹ M E_{C₀}`. -/
theorem connectionMatrixUnits_eq_inv_mul_gluingMatrix_mul (hq : ‖(q : ℂ)‖ < 1) :
    d.connectionMatrixUnits hq = (constantFundamentalSolution q hq d.CInf)⁻¹ * d.gluingMatrix *
      constantFundamentalSolution q hq d.C₀ := by
  simp only [connectionMatrixUnits, fundamentalSolutionInfty, fundamentalSolutionZero,
    gluingMatrix_def, mul_inv_rev, mul_assoc]

/-- The ratio of the two fundamental solutions is invariant under rescaling. -/
@[simp] theorem map_rescale_connectionMatrixUnits (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.connectionMatrixUnits hq) =
      d.connectionMatrixUnits hq :=
  (GeneralLinearGroup.map (n := n)
    (rescale q : 𝓜 →+* 𝓜)).map_inv_mul_eq_self_of_map_eq_mul
    (d.map_rescale_fundamentalSolutionInfty hq) (d.map_rescale_fundamentalSolutionZero hq)

/-- The Birkhoff connection matrix `P = YInf⁻¹ Y₀ = E_{CInf}⁻¹ M E_{C₀}` on `ℂˣ / q^ℤ`. -/
def connectionMatrix [Fact (‖(q : ℂ)‖ < 1)] : GL n (𝓔 q) :=
  ((mem_range_map_comapQuotientZPowers_iff q (d.connectionMatrixUnits Fact.out)).2
    (d.map_rescale_connectionMatrixUnits Fact.out)).choose

/-- Pulling the descended matrix back to the punctured plane recovers the solution ratio. -/
@[simp] theorem map_comapQuotientZPowers_connectionMatrix [Fact (‖(q : ℂ)‖ < 1)] :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) d.connectionMatrix =
      d.connectionMatrixUnits Fact.out :=
  ((mem_range_map_comapQuotientZPowers_iff q (d.connectionMatrixUnits Fact.out)).2
    (d.map_rescale_connectionMatrixUnits Fact.out)).choose_spec

/-- The pullback of the connection matrix to `ℂˣ` is `E_{CInf}⁻¹ M E_{C₀}`. -/
theorem map_comapQuotientZPowers_connectionMatrix_eq_inv_mul_gluingMatrix_mul
    [Fact (‖(q : ℂ)‖ < 1)] :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) d.connectionMatrix =
      (constantFundamentalSolution q Fact.out d.CInf)⁻¹ * d.gluingMatrix *
        constantFundamentalSolution q Fact.out d.C₀ := by
  rw [map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits_eq_inv_mul_gluingMatrix_mul]

/-- Characterization of `d.connectionMatrix` by its pullback to `ℂˣ`. -/
theorem eq_connectionMatrix_iff [Fact (‖(q : ℂ)‖ < 1)] (P : GL n (𝓔 q)) :
    P = d.connectionMatrix ↔
      GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P =
        d.connectionMatrixUnits Fact.out := by
  rw [← map_comapQuotientZPowers_connectionMatrix, ← AlgHom.toRingHom_eq_coe,
    (GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective).eq_iff]

/-- The fundamental solutions satisfy `Y₀ = YInf * comap P`. -/
theorem fundamentalSolutionZero_eq_fundamentalSolutionInfty_mul_connectionMatrix
    [Fact (‖(q : ℂ)‖ < 1)] :
    d.fundamentalSolutionZero Fact.out =
      d.fundamentalSolutionInfty Fact.out *
        GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) d.connectionMatrix := by
  rw [map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits, mul_inv_cancel_left]

/-- The zero endpoint solution of a constant system is its constant fundamental solution. -/
@[simp] theorem fundamentalSolutionZero_ofConstant (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (C : GL n ℂ) :
    (ofConstant q C).fundamentalSolutionZero hq = constantFundamentalSolution q hq C := by
  simp only [fundamentalSolutionZero_def, F₀Units_def, ofConstant_C₀, ofConstant_F₀,
    map_one, one_mul]

/-- The infinity endpoint solution of a constant system is its constant fundamental solution. -/
@[simp] theorem fundamentalSolutionInfty_ofConstant (q : ℂˣ) (hq : ‖(q : ℂ)‖ < 1)
    (C : GL n ℂ) :
    (ofConstant q C).fundamentalSolutionInfty hq = constantFundamentalSolution q hq C := by
  simp only [fundamentalSolutionInfty_def, FInfUnits_def, ofConstant_CInf, ofConstant_FInf,
    map_one, one_mul]

/-- The same constant model at both endpoints has identity connection matrix. -/
@[simp] theorem connectionMatrix_ofConstant (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) :
    (ofConstant q C).connectionMatrix = 1 := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_one, connectionMatrixUnits_def, fundamentalSolutionInfty_ofConstant,
    fundamentalSolutionZero_ofConstant, inv_mul_cancel]

/-! ### Section 3: Freedom `Yⱼ ↦ Yⱼ Dⱼ`, conjugation, shearing, and change of endpoint data -/

/-- Replacing fundamental solutions by `Y'ⱼ = Yⱼ Dⱼ` with elliptic `D₀, DInf` transforms the
connection matrix by `P' = DInf⁻¹ P D₀`. -/
theorem eq_inv_mul_mul_of_map_comapQuotientZPowers [Fact (‖(q : ℂ)‖ < 1)]
    {Y₀ YInf Y'₀ Y'Inf : GL n 𝓜} {P P' D₀ DInf : GL n (𝓔 q)}
    (hP : YInf⁻¹ * Y₀ = GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P)
    (hP' : Y'Inf⁻¹ * Y'₀ = GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P')
    (h0 : Y'₀ = Y₀ * GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) D₀)
    (hi : Y'Inf = YInf * GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) DInf) :
    P' = DInf⁻¹ * P * D₀ := by
  apply GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective
  rw [AlgHom.toRingHom_eq_coe, ← hP', h0, hi]
  simp only [map_mul, map_inv, mul_inv_rev, ← hP, mul_assoc]

/-- Conjugate the constant endpoint models by constant matrices `G₀, GInf ∈ GL n ℂ`. -/
def conjEndpoint (G₀ GInf : GL n ℂ) : BirkhoffEndpointData q A where
  C₀ := G₀ * d.C₀ * G₀⁻¹
  F₀ := d.F₀ * GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) G₀⁻¹
  hF₀ := map_mul_map_algebraMap_conj_eq_mul (rescalePlane q).toAlgHom G₀ d.hF₀
  CInf := GInf * d.CInf * GInf⁻¹
  FInf := d.FInf * GeneralLinearGroup.map (algebraMap ℂ 𝓜i) GInf⁻¹
  hFInf := map_mul_map_algebraMap_conj_eq_mul (rescaleComplZero q).toAlgHom GInf d.hFInf

@[simp] theorem conjEndpoint_C₀ (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).C₀ =
      G₀ * d.C₀ * G₀⁻¹ := (rfl)

@[simp] theorem conjEndpoint_F₀ (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).F₀ =
      d.F₀ * GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) G₀⁻¹ := (rfl)

@[simp] theorem conjEndpoint_CInf (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).CInf =
      GInf * d.CInf * GInf⁻¹ := (rfl)

@[simp] theorem conjEndpoint_FInf (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).FInf =
      d.FInf * GeneralLinearGroup.map (algebraMap ℂ 𝓜i) GInf⁻¹ := (rfl)

/-- Conjugating the constant model multiplies the zero endpoint solution on the right. -/
@[simp] theorem fundamentalSolutionZero_conjEndpoint (hq : ‖(q : ℂ)‖ < 1) (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).fundamentalSolutionZero hq =
      d.fundamentalSolutionZero hq * (GeneralLinearGroup.map (algebraMap ℂ 𝓜) G₀)⁻¹ := by
  simp only [fundamentalSolutionZero_def, F₀Units_def, conjEndpoint_F₀, conjEndpoint_C₀,
    map_mul, AlgHom.toRingHom_eq_coe, map_algHom_map_algebraMap, constantFundamentalSolution_conj]
  simp only [map_inv, mul_assoc, inv_mul_cancel_left]

/-- Conjugating the constant model multiplies the infinity endpoint solution on the right. -/
@[simp] theorem fundamentalSolutionInfty_conjEndpoint (hq : ‖(q : ℂ)‖ < 1) (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).fundamentalSolutionInfty hq =
      d.fundamentalSolutionInfty hq * (GeneralLinearGroup.map (algebraMap ℂ 𝓜) GInf)⁻¹ := by
  simp only [fundamentalSolutionInfty_def, FInfUnits_def, conjEndpoint_FInf, conjEndpoint_CInf,
    map_mul, AlgHom.toRingHom_eq_coe, map_algHom_map_algebraMap, constantFundamentalSolution_conj]
  simp only [map_inv, mul_assoc, inv_mul_cancel_left]

/-- Conjugating the endpoint models sends the gluing matrix `M` to `GInf M G₀⁻¹`. -/
@[simp] theorem gluingMatrix_conjEndpoint (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).gluingMatrix =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) GInf * d.gluingMatrix *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) G₀⁻¹ := by
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, conjEndpoint_F₀, conjEndpoint_FInf,
    map_mul, AlgHom.toRingHom_eq_coe, map_algHom_map_algebraMap]
  simp only [map_inv, mul_inv_rev, inv_inv, mul_assoc]

/-- Changing endpoint frames multiplies the matrix by `GInf` on the left and `G₀⁻¹` on the right. -/
@[simp] theorem connectionMatrix_conjEndpoint [Fact (‖(q : ℂ)‖ < 1)] (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).connectionMatrix =
      GeneralLinearGroup.map (algebraMap ℂ _) GInf * d.connectionMatrix *
        (GeneralLinearGroup.map (algebraMap ℂ _) G₀)⁻¹ := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_mul, map_inv, map_algHom_map_algebraMap, map_comapQuotientZPowers_connectionMatrix]
  simp only [connectionMatrixUnits_def, fundamentalSolutionInfty_conjEndpoint,
    fundamentalSolutionZero_conjEndpoint, mul_inv_rev, inv_inv, mul_assoc]

private theorem shear_gauge {R : Type*} [Field R] [Algebra ℂ R]
    (ι : RatFunc ℂ →ₐ[ℂ] R) (σ : R ≃ₐ[ℂ] R)
    (hσ : ∀ f, σ (ι f) = ι (RatFunc.rescale q f))
    {F A' : GL n R} {C : GL n ℂ}
    (hF : GeneralLinearGroup.map σ.toRingEquiv.toRingHom F *
      GeneralLinearGroup.map (algebraMap ℂ R) C = A' * F) :
    let s := GeneralLinearGroup.scalar n (Units.mk0 (ι RatFunc.X)
      ((map_ne_zero ι).mpr RatFunc.X_ne_zero))⁻¹
    GeneralLinearGroup.map σ.toRingEquiv.toRingHom (F * s) *
      GeneralLinearGroup.map (algebraMap ℂ R) (GeneralLinearGroup.scalar n q * C) =
        A' * (F * s) := by
  have hx : σ (ι RatFunc.X) = algebraMap ℂ R (q : ℂ) * ι RatFunc.X := by
    rw [hσ, RatFunc.rescale_X, map_mul, ← _root_.RatFunc.algebraMap_eq_C, AlgHom.commutes]
  dsimp only
  rw [map_mul, map_mul, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, mul_assoc,
    map_scalar_inv_mul_of_map_eq_mul
      (c := Units.mk0 (ι RatFunc.X) ((map_ne_zero ι).mpr RatFunc.X_ne_zero)) hx,
    ← mul_assoc, hF, mul_assoc]

/-- Shear the endpoint model at `0` by multiplying `C₀` by `q` and `F₀` by `z⁻¹`. -/
def shearZero : BirkhoffEndpointData q A where
  C₀ := GeneralLinearGroup.scalar n q * d.C₀
  F₀ := d.F₀ * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncPlane RatFunc.X) restrictRatFuncPlane_X_ne_zero)⁻¹
  hF₀ := shear_gauge restrictRatFuncPlane (rescalePlane q)
    (rescalePlane_restrictRatFuncPlane q) d.hF₀
  CInf := d.CInf
  FInf := d.FInf
  hFInf := d.hFInf

@[simp] theorem shearZero_C₀ :
    (d.shearZero).C₀ =
      GeneralLinearGroup.scalar n q * d.C₀ := (rfl)

@[simp] theorem shearZero_F₀ :
    (d.shearZero).F₀ =
      d.F₀ * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncPlane RatFunc.X) restrictRatFuncPlane_X_ne_zero)⁻¹ := (rfl)

@[simp] theorem shearZero_CInf :
    (d.shearZero).CInf =
      d.CInf := (rfl)

@[simp] theorem shearZero_FInf :
    (d.shearZero).FInf =
      d.FInf := (rfl)

/-- Shear the endpoint model at `∞` by multiplying `CInf` by `q` and `FInf` by `z⁻¹`. -/
def shearInfty : BirkhoffEndpointData q A where
  C₀ := d.C₀
  F₀ := d.F₀
  hF₀ := d.hF₀
  CInf := GeneralLinearGroup.scalar n q * d.CInf
  FInf := d.FInf * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncComplZero RatFunc.X) restrictRatFuncComplZero_X_ne_zero)⁻¹
  hFInf := shear_gauge restrictRatFuncComplZero (rescaleComplZero q)
    (rescaleComplZero_restrictRatFuncComplZero q) d.hFInf

@[simp] theorem shearInfty_C₀ :
    (d.shearInfty).C₀ =
      d.C₀ := (rfl)

@[simp] theorem shearInfty_F₀ :
    (d.shearInfty).F₀ =
      d.F₀ := (rfl)

@[simp] theorem shearInfty_CInf :
    (d.shearInfty).CInf =
      GeneralLinearGroup.scalar n q * d.CInf := (rfl)

@[simp] theorem shearInfty_FInf :
    (d.shearInfty).FInf =
      d.FInf * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncComplZero RatFunc.X) restrictRatFuncComplZero_X_ne_zero)⁻¹ := (rfl)

private theorem map_restrict_scalar_inv {R : Type*} [Field R] [Algebra ℂ R]
    (ι : RatFunc ℂ →ₐ[ℂ] R) (ρ : R →ₐ[ℂ] 𝓜)
    (hρ : ρ (ι RatFunc.X) = restrictRatFunc RatFunc.X) (hX : ι RatFunc.X ≠ 0) :
    GeneralLinearGroup.map ρ.toRingHom
      (GeneralLinearGroup.scalar n (Units.mk0 (ι RatFunc.X) hX)⁻¹) =
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero))⁻¹ := by
  rw [GeneralLinearGroup.map_scalar, map_inv, map_inv]
  congr 2
  apply Units.ext
  simp [hρ]

/-- Shearing at `0` multiplies the gluing matrix on the right by `z⁻¹` times the identity. -/
@[simp] theorem gluingMatrix_shearZero :
    d.shearZero.gluingMatrix = d.gluingMatrix *
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero))⁻¹ := by
  have hz := map_restrict_scalar_inv (n := n) restrictRatFuncPlane restrictPlaneToUnits
    (restrictPlaneToUnits_restrictRatFuncPlane _) restrictRatFuncPlane_X_ne_zero
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, shearZero_F₀, shearZero_FInf,
    map_mul, hz, mul_assoc]

/-- Shearing at `∞` multiplies the gluing matrix on the left by `z` times the identity. -/
@[simp] theorem gluingMatrix_shearInfty :
    d.shearInfty.gluingMatrix =
      GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero) * d.gluingMatrix := by
  have hz := map_restrict_scalar_inv (n := n) restrictRatFuncComplZero restrictComplZeroToUnits
    (restrictComplZeroToUnits_restrictRatFuncComplZero _) restrictRatFuncComplZero_X_ne_zero
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, shearInfty_F₀, shearInfty_FInf,
    map_mul, hz, mul_inv_rev, inv_inv, mul_assoc]

/-- Shearing multiplies the zero endpoint solution by the semisimple part of its constant model. -/
@[simp] theorem fundamentalSolutionZero_shearZero (hq : ‖(q : ℂ)‖ < 1) :
    d.shearZero.fundamentalSolutionZero hq =
      d.fundamentalSolutionZero hq *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀.semisimplePart := by
  have hz := map_restrict_scalar_inv (n := n) restrictRatFuncPlane restrictPlaneToUnits
    (restrictPlaneToUnits_restrictRatFuncPlane _) restrictRatFuncPlane_X_ne_zero
  simp only [fundamentalSolutionZero_def, F₀Units_def, shearZero_F₀, shearZero_C₀,
    map_mul, hz, constantFundamentalSolution_scalar_q_mul, mul_assoc, inv_mul_cancel_left]

/-- Shearing at the other endpoint preserves the infinity endpoint solution. -/
@[simp] theorem fundamentalSolutionInfty_shearZero (hq : ‖(q : ℂ)‖ < 1) :
    d.shearZero.fundamentalSolutionInfty hq = d.fundamentalSolutionInfty hq := by
  simp only [fundamentalSolutionInfty_def, FInfUnits_def, shearZero_FInf, shearZero_CInf]

/-- Shearing at the other endpoint preserves the zero endpoint solution. -/
@[simp] theorem fundamentalSolutionZero_shearInfty (hq : ‖(q : ℂ)‖ < 1) :
    d.shearInfty.fundamentalSolutionZero hq = d.fundamentalSolutionZero hq := by
  simp only [fundamentalSolutionZero_def, F₀Units_def, shearInfty_F₀, shearInfty_C₀]

/-- Shearing multiplies the infinity endpoint solution by the semisimple part of its
constant model. -/
@[simp] theorem fundamentalSolutionInfty_shearInfty (hq : ‖(q : ℂ)‖ < 1) :
    d.shearInfty.fundamentalSolutionInfty hq =
      d.fundamentalSolutionInfty hq *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf.semisimplePart := by
  have hz := map_restrict_scalar_inv (n := n) restrictRatFuncComplZero restrictComplZeroToUnits
    (restrictComplZeroToUnits_restrictRatFuncComplZero _) restrictRatFuncComplZero_X_ne_zero
  simp only [fundamentalSolutionInfty_def, FInfUnits_def, shearInfty_FInf, shearInfty_CInf,
    map_mul, hz, constantFundamentalSolution_scalar_q_mul, mul_assoc, inv_mul_cancel_left]

/-- Shearing at `0` multiplies the connection matrix on the right by `d.C₀.semisimplePart`. -/
@[simp] theorem connectionMatrix_shearZero [Fact (‖(q : ℂ)‖ < 1)] :
    d.shearZero.connectionMatrix =
      d.connectionMatrix * GeneralLinearGroup.map (algebraMap ℂ _) d.C₀.semisimplePart := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_mul, map_comapQuotientZPowers_connectionMatrix, map_algHom_map_algebraMap]
  simp only [connectionMatrixUnits_def, fundamentalSolutionZero_shearZero,
    fundamentalSolutionInfty_shearZero, mul_assoc]

/-- Shearing at `∞` multiplies the connection matrix on the left by `(d.CInf.semisimplePart)⁻¹`. -/
@[simp] theorem connectionMatrix_shearInfty [Fact (‖(q : ℂ)‖ < 1)] :
    d.shearInfty.connectionMatrix =
      (GeneralLinearGroup.map (algebraMap ℂ _) d.CInf.semisimplePart)⁻¹ * d.connectionMatrix := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_mul, map_inv, map_comapQuotientZPowers_connectionMatrix, map_algHom_map_algebraMap]
  simp only [connectionMatrixUnits_def, fundamentalSolutionZero_shearInfty,
    fundamentalSolutionInfty_shearInfty, mul_inv_rev, mul_assoc]

/-- Two choices of endpoint data for the same system produce elliptic matrices `D₀, DInf`
relating the fundamental solutions by `Y'ⱼ = Yⱼ Dⱼ` and the matrices by `P' = DInf⁻¹ P D₀`. -/
theorem exists_elliptic_of_two_endpointData [Fact (‖(q : ℂ)‖ < 1)]
    (d' : BirkhoffEndpointData q A) :
    ∃ D₀ DInf : GL n (𝓔 q),
      d'.fundamentalSolutionZero Fact.out = d.fundamentalSolutionZero Fact.out *
        GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) D₀ ∧
      d'.fundamentalSolutionInfty Fact.out = d.fundamentalSolutionInfty Fact.out *
        GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) DInf ∧
      d'.connectionMatrix = DInf⁻¹ * d.connectionMatrix * D₀ := by
  obtain ⟨D₀, h₀⟩ := ((map_rescale_eq_mul_iff_existsUnique_elliptic q
    (d.map_rescale_fundamentalSolutionZero Fact.out)).mp
      (d'.map_rescale_fundamentalSolutionZero Fact.out)).exists
  obtain ⟨DInf, hInf⟩ := ((map_rescale_eq_mul_iff_existsUnique_elliptic q
    (d.map_rescale_fundamentalSolutionInfty Fact.out)).mp
      (d'.map_rescale_fundamentalSolutionInfty Fact.out)).exists
  exact ⟨D₀, DInf, h₀, hInf, eq_inv_mul_mul_of_map_comapQuotientZPowers
    d.map_comapQuotientZPowers_connectionMatrix.symm
    d'.map_comapQuotientZPowers_connectionMatrix.symm h₀ hInf⟩

end Connection

/-! ### Section 4: Direct sums, tensor (Kronecker) products, and dual (inverse transpose) -/

section Operations

variable {q : ℂˣ} {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Block direct sum of endpoint data. -/
def fromBlocks {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    BirkhoffEndpointData q (TauCeti.fromBlocksGL (A₁, A₂)) where
  C₀ := TauCeti.fromBlocksGL (d₁.C₀, d₂.C₀)
  F₀ := TauCeti.fromBlocksGL (d₁.F₀, d₂.F₀)
  hF₀ := by
    simp only [RingHom.map_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]
    exact congrArg TauCeti.fromBlocksGL (Prod.ext d₁.hF₀ d₂.hF₀)
  CInf := TauCeti.fromBlocksGL (d₁.CInf, d₂.CInf)
  FInf := TauCeti.fromBlocksGL (d₁.FInf, d₂.FInf)
  hFInf := by
    simp only [RingHom.map_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]
    exact congrArg TauCeti.fromBlocksGL (Prod.ext d₁.hFInf d₂.hFInf)

@[simp] theorem fromBlocks_C₀ {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).C₀ =
      TauCeti.fromBlocksGL (d₁.C₀, d₂.C₀) := (rfl)

@[simp] theorem fromBlocks_F₀ {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).F₀ =
      TauCeti.fromBlocksGL (d₁.F₀, d₂.F₀) := (rfl)

@[simp] theorem fromBlocks_CInf {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).CInf =
      TauCeti.fromBlocksGL (d₁.CInf, d₂.CInf) := (rfl)

@[simp] theorem fromBlocks_FInf {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).FInf =
      TauCeti.fromBlocksGL (d₁.FInf, d₂.FInf) := (rfl)

/-- The gluing matrix of a direct sum is block diagonal. -/
@[simp] theorem gluingMatrix_fromBlocks {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).gluingMatrix = TauCeti.fromBlocksGL (d₁.gluingMatrix, d₂.gluingMatrix) := by
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, fromBlocks_F₀, fromBlocks_FInf,
    RingHom.map_fromBlocksGL, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The zero endpoint solution of a direct sum is block diagonal. -/
@[simp] theorem fundamentalSolutionZero_fromBlocks
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) (hq : ‖(q : ℂ)‖ < 1) :
    (d₁.fromBlocks d₂).fundamentalSolutionZero hq =
      TauCeti.fromBlocksGL (d₁.fundamentalSolutionZero hq, d₂.fundamentalSolutionZero hq) := by
  simp only [fundamentalSolutionZero_def, F₀Units_def, fromBlocks_F₀, fromBlocks_C₀,
    constantFundamentalSolution_fromBlocksGL, RingHom.map_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

/-- The infinity endpoint solution of a direct sum is block diagonal. -/
@[simp] theorem fundamentalSolutionInfty_fromBlocks
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) (hq : ‖(q : ℂ)‖ < 1) :
    (d₁.fromBlocks d₂).fundamentalSolutionInfty hq =
      TauCeti.fromBlocksGL (d₁.fundamentalSolutionInfty hq, d₂.fundamentalSolutionInfty hq) := by
  simp only [fundamentalSolutionInfty_def, FInfUnits_def, fromBlocks_FInf, fromBlocks_CInf,
    constantFundamentalSolution_fromBlocksGL, RingHom.map_fromBlocksGL, ← map_mul, Prod.mk_mul_mk]

/-- Direct sums of endpoint data give block diagonal connection matrices. -/
@[simp] theorem connectionMatrix_fromBlocks [Fact (‖(q : ℂ)‖ < 1)]
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).connectionMatrix =
      TauCeti.fromBlocksGL (d₁.connectionMatrix, d₂.connectionMatrix) := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [RingHom.map_fromBlocksGL, map_comapQuotientZPowers_connectionMatrix]
  simp only [connectionMatrixUnits_def, fundamentalSolutionZero_fromBlocks,
    fundamentalSolutionInfty_fromBlocks, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

private theorem tensor_solution {R : Type*} [CommRing R] (ρ : R →+* 𝓜)
    (hq : ‖(q : ℂ)‖ < 1) (F : GL m R) (G : GL n R) (C : GL m ℂ) (D : GL n ℂ) :
    GeneralLinearGroup.map ρ (GeneralLinearGroup.kroneckerHom (F, G)) *
      constantFundamentalSolution q hq (GeneralLinearGroup.kroneckerHom (C, D)) *
        constantTensorEllipticFactor q hq C D =
      GeneralLinearGroup.kroneckerHom
        (GeneralLinearGroup.map ρ F * constantFundamentalSolution q hq C,
          GeneralLinearGroup.map ρ G * constantFundamentalSolution q hq D) := by
  rw [GeneralLinearGroup.map_kroneckerHom, mul_assoc, ← kroneckerHom_constantFundamentalSolution,
    ← map_mul, Prod.mk_mul_mk]

private theorem dual_solution {R : Type*} [CommRing R] (ρ : R →+* 𝓜)
    (hq : ‖(q : ℂ)‖ < 1) (F : GL n R) (C : GL n ℂ) :
    GeneralLinearGroup.map ρ (GeneralLinearGroup.inverseTranspose F) *
        constantFundamentalSolution q hq (GeneralLinearGroup.inverseTranspose C) =
      GeneralLinearGroup.inverseTranspose (GeneralLinearGroup.map ρ F *
        constantFundamentalSolution q hq C) * constantDualEllipticFactor q hq C := by
  rw [GeneralLinearGroup.map_inverseTranspose_gl, constantFundamentalSolution_inverseTranspose,
    map_mul, mul_assoc]

/-- Tensor (Kronecker) product of endpoint data. -/
def kronecker {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    BirkhoffEndpointData q (GeneralLinearGroup.kroneckerHom (A₁, A₂)) where
  C₀ := GeneralLinearGroup.kroneckerHom (d₁.C₀, d₂.C₀)
  F₀ := GeneralLinearGroup.kroneckerHom (d₁.F₀, d₂.F₀)
  hF₀ := by
    simp only [GeneralLinearGroup.map_kroneckerHom, ← map_mul, Prod.mk_mul_mk]
    exact congrArg GeneralLinearGroup.kroneckerHom (Prod.ext d₁.hF₀ d₂.hF₀)
  CInf := GeneralLinearGroup.kroneckerHom (d₁.CInf, d₂.CInf)
  FInf := GeneralLinearGroup.kroneckerHom (d₁.FInf, d₂.FInf)
  hFInf := by
    simp only [GeneralLinearGroup.map_kroneckerHom, ← map_mul, Prod.mk_mul_mk]
    exact congrArg GeneralLinearGroup.kroneckerHom (Prod.ext d₁.hFInf d₂.hFInf)

@[simp] theorem kronecker_C₀ {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).C₀ =
      GeneralLinearGroup.kroneckerHom (d₁.C₀, d₂.C₀) := (rfl)

@[simp] theorem kronecker_F₀ {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).F₀ =
      GeneralLinearGroup.kroneckerHom (d₁.F₀, d₂.F₀) := (rfl)

@[simp] theorem kronecker_CInf {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).CInf =
      GeneralLinearGroup.kroneckerHom (d₁.CInf, d₂.CInf) := (rfl)

@[simp] theorem kronecker_FInf {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).FInf =
      GeneralLinearGroup.kroneckerHom (d₁.FInf, d₂.FInf) := (rfl)

/-- The gluing matrix of a tensor product is the Kronecker product of the gluing matrices. -/
@[simp] theorem gluingMatrix_kronecker {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).gluingMatrix =
      GeneralLinearGroup.kroneckerHom (d₁.gluingMatrix, d₂.gluingMatrix) := by
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, kronecker_F₀, kronecker_FInf,
    GeneralLinearGroup.map_kroneckerHom, ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The zero tensor endpoint solution includes the inverse tensor character factor. -/
@[simp] theorem fundamentalSolutionZero_kronecker
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) (hq : ‖(q : ℂ)‖ < 1) :
    (d₁.kronecker d₂).fundamentalSolutionZero hq =
      GeneralLinearGroup.kroneckerHom
        (d₁.fundamentalSolutionZero hq, d₂.fundamentalSolutionZero hq) *
        (constantTensorEllipticFactor q hq d₁.C₀ d₂.C₀)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  simpa only [fundamentalSolutionZero_def, F₀Units_def, kronecker_F₀, kronecker_C₀] using
    tensor_solution restrictPlaneToUnits.toRingHom hq d₁.F₀ d₂.F₀ d₁.C₀ d₂.C₀

/-- The infinity tensor endpoint solution includes the inverse tensor character factor. -/
@[simp] theorem fundamentalSolutionInfty_kronecker
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) (hq : ‖(q : ℂ)‖ < 1) :
    (d₁.kronecker d₂).fundamentalSolutionInfty hq =
      GeneralLinearGroup.kroneckerHom
        (d₁.fundamentalSolutionInfty hq, d₂.fundamentalSolutionInfty hq) *
        (constantTensorEllipticFactor q hq d₁.CInf d₂.CInf)⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  simpa only [fundamentalSolutionInfty_def, FInfUnits_def, kronecker_FInf, kronecker_CInf] using
    tensor_solution restrictComplZeroToUnits.toRingHom hq d₁.FInf d₂.FInf d₁.CInf d₂.CInf

/-- Tensor comparison for Birkhoff connection matrices, with elliptic character factors. -/
@[simp] theorem connectionMatrix_kronecker [Fact (‖(q : ℂ)‖ < 1)]
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).connectionMatrix =
      tensorEllipticFactor q d₁.CInf d₂.CInf *
        GeneralLinearGroup.kroneckerHom (d₁.connectionMatrix, d₂.connectionMatrix) *
        (tensorEllipticFactor q d₁.C₀ d₂.C₀)⁻¹ := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_mul, map_inv, GeneralLinearGroup.map_kroneckerHom,
    map_comapQuotientZPowers_tensorEllipticFactor, map_comapQuotientZPowers_connectionMatrix]
  simp only [connectionMatrixUnits_def, fundamentalSolutionInfty_kronecker,
    fundamentalSolutionZero_kronecker, mul_inv_rev, inv_inv]
  simp only [← Prod.mk_mul_mk, ← Prod.inv_mk, map_mul, map_inv, mul_assoc]

/-- Dual (inverse transpose) of endpoint data. -/
def inverseTranspose {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    BirkhoffEndpointData q (GeneralLinearGroup.inverseTranspose A) where
  C₀ := GeneralLinearGroup.inverseTranspose d.C₀
  F₀ := GeneralLinearGroup.inverseTranspose d.F₀
  hF₀ := by
    simp only [GeneralLinearGroup.map_inverseTranspose_gl, ← map_mul]
    exact congrArg GeneralLinearGroup.inverseTranspose d.hF₀
  CInf := GeneralLinearGroup.inverseTranspose d.CInf
  FInf := GeneralLinearGroup.inverseTranspose d.FInf
  hFInf := by
    simp only [GeneralLinearGroup.map_inverseTranspose_gl, ← map_mul]
    exact congrArg GeneralLinearGroup.inverseTranspose d.hFInf

@[simp] theorem inverseTranspose_C₀ {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    (d.inverseTranspose).C₀ =
      GeneralLinearGroup.inverseTranspose d.C₀ := (rfl)

@[simp] theorem inverseTranspose_F₀ {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    (d.inverseTranspose).F₀ =
      GeneralLinearGroup.inverseTranspose d.F₀ := (rfl)

@[simp] theorem inverseTranspose_CInf {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    (d.inverseTranspose).CInf =
      GeneralLinearGroup.inverseTranspose d.CInf := (rfl)

@[simp] theorem inverseTranspose_FInf {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    (d.inverseTranspose).FInf =
      GeneralLinearGroup.inverseTranspose d.FInf := (rfl)

/-- The gluing matrix of the dual is the inverse transpose of the gluing matrix. -/
@[simp] theorem gluingMatrix_inverseTranspose {A : GL n (RatFunc ℂ)}
    (d : BirkhoffEndpointData q A) :
    d.inverseTranspose.gluingMatrix = GeneralLinearGroup.inverseTranspose d.gluingMatrix := by
  simp only [gluingMatrix_def, F₀Units_def, FInfUnits_def, inverseTranspose_F₀,
    inverseTranspose_FInf, GeneralLinearGroup.map_inverseTranspose_gl, map_mul, map_inv]

/-- The zero dual endpoint solution includes the dual character factor. -/
@[simp] theorem fundamentalSolutionZero_inverseTranspose
    {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) (hq : ‖(q : ℂ)‖ < 1) :
    d.inverseTranspose.fundamentalSolutionZero hq =
      GeneralLinearGroup.inverseTranspose (d.fundamentalSolutionZero hq) *
        constantDualEllipticFactor q hq d.C₀ := by
  simpa only [fundamentalSolutionZero_def, F₀Units_def, inverseTranspose_F₀,
    inverseTranspose_C₀] using dual_solution restrictPlaneToUnits.toRingHom hq d.F₀ d.C₀

/-- The infinity dual endpoint solution includes the dual character factor. -/
@[simp] theorem fundamentalSolutionInfty_inverseTranspose
    {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) (hq : ‖(q : ℂ)‖ < 1) :
    d.inverseTranspose.fundamentalSolutionInfty hq =
      GeneralLinearGroup.inverseTranspose (d.fundamentalSolutionInfty hq) *
        constantDualEllipticFactor q hq d.CInf := by
  simpa only [fundamentalSolutionInfty_def, FInfUnits_def, inverseTranspose_FInf,
    inverseTranspose_CInf] using dual_solution restrictComplZeroToUnits.toRingHom hq d.FInf d.CInf

/-- Dual comparison for Birkhoff connection matrices, with elliptic character factors. -/
@[simp] theorem connectionMatrix_inverseTranspose [Fact (‖(q : ℂ)‖ < 1)]
    {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    d.inverseTranspose.connectionMatrix =
      (dualEllipticFactor q d.CInf)⁻¹ *
        GeneralLinearGroup.inverseTranspose d.connectionMatrix *
        dualEllipticFactor q d.C₀ := by
  symm
  rw [eq_connectionMatrix_iff]
  simp only [map_mul, map_inv, GeneralLinearGroup.map_inverseTranspose_gl,
    map_comapQuotientZPowers_dualEllipticFactor, map_comapQuotientZPowers_connectionMatrix]
  simp only [connectionMatrixUnits_def, fundamentalSolutionZero_inverseTranspose,
    fundamentalSolutionInfty_inverseTranspose, mul_inv_rev, map_mul, map_inv, mul_assoc]

end Operations

end BirkhoffEndpointData

/-! ### Section 5: Rank-one constant systems and the `1` vs `3` example at `q = 1/2` -/

/-- At `q = 1/2`, the constant rank-one systems `1` and `3` both have Birkhoff connection matrix
`1`, yet are not rationally gauge equivalent because `3 ∉ (1/2)^ℤ`. -/
theorem connectionMatrix_ofConstant_one_eq_three_and_not_exists_gauge_half :
    let q : ℂˣ := Units.mk0 (1 / 2 : ℂ) (by norm_num)
    haveI : Fact (‖(q : ℂ)‖ < 1) := ⟨by norm_num [q]⟩
    let c₁ : GL (Fin 1) ℂ := GeneralLinearGroup.scalar (Fin 1) 1
    let c₃ : GL (Fin 1) ℂ := GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (3 : ℂ) (by norm_num))
    (BirkhoffEndpointData.ofConstant q c₁).connectionMatrix =
        (BirkhoffEndpointData.ofConstant q c₃).connectionMatrix ∧
      ¬ ∃ B : GL (Fin 1) (RatFunc ℂ),
        GeneralLinearGroup.map (RatFunc.rescale q).toRingEquiv.toRingHom B *
            GeneralLinearGroup.map (algebraMap ℂ (RatFunc ℂ)) c₁ =
          GeneralLinearGroup.map (algebraMap ℂ (RatFunc ℂ)) c₃ * B := by
  intro q c₁ c₃
  refine ⟨by rw [BirkhoffEndpointData.connectionMatrix_ofConstant,
      BirkhoffEndpointData.connectionMatrix_ofConstant], fun ⟨B, hB⟩ ↦ ?_⟩
  have hd := congrArg GeneralLinearGroup.det hB
  simp only [map_mul, GeneralLinearGroup.map_det] at hd
  have hc : c₃.det * c₁.det⁻¹ ∈ Subgroup.zpowers q :=
    (exists_rescale_mul_eq_mul_iff_mem_zpowers q c₁.det c₃.det).mp
      ⟨B.det, by
        simpa only [Units.val_mul, Units.coe_map, ← RingHom.toMonoidHom_eq_coe,
          RingHom.coe_toMonoidHom, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv]
          using congrArg Units.val hd⟩
  -- Multiplying by `q²` puts the norm in the required annulus `(‖q‖, 1)`.
  have hm := (Subgroup.zpowers q).mul_mem hc ((Subgroup.zpowers q).pow_mem
    (Subgroup.mem_zpowers q) 2)
  exact TauCeti.notMem_zpowers_of_norm_lt_of_norm_lt_one
    (by norm_num [c₁, c₃, q, GeneralLinearGroup.det_scalar_of_unique, norm_mul, norm_pow])
    (by norm_num [c₁, c₃, q, GeneralLinearGroup.det_scalar_of_unique, norm_mul, norm_pow]) hm

end TauCeti.RiemannSurface.MeromorphicFunction
