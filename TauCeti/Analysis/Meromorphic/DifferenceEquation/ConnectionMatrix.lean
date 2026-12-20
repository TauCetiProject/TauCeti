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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero

/-!
# Birkhoff connection matrices for regular singular q-difference systems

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
transpose, and the rank-one constant classification with the non-equivalent pair `1, 3` at
`q = 1/2`.

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. École Norm. Sup.
  **36** (2003), 925–968, Proposition 3.1.1.3 and §§3.1–3.2.1.
-/

public noncomputable section

open Matrix (GeneralLinearGroup)
open scoped LaurentSeries

namespace TauCeti.RiemannSurface.MeromorphicFunction

local notation "𝓜" => MeromorphicFunction ℂˣ
local notation "𝓜₀" => MeromorphicFunction ℂ
local notation "𝓜i" => MeromorphicFunction (OnePoint.complZero ℂ)
local notation "𝓔" q => MeromorphicFunction (ℂˣ ⧸ Subgroup.zpowers q)

section Helpers

private theorem map_map_comp_gl {R S T n : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Fintype n] [DecidableEq n] (f : R →+* S) (g : S →+* T) (h : R →+* T)
    (hfg : g.comp f = h) (M : GL n R) :
    GeneralLinearGroup.map g (GeneralLinearGroup.map f M) = GeneralLinearGroup.map h M := by
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp, hfg]

private theorem map_algEquiv_const_eq {R S n : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n] [DecidableEq n] (σ : S ≃ₐ[R] S) (C : GL n R) :
    GeneralLinearGroup.map σ.toRingEquiv.toRingHom
        (GeneralLinearGroup.map (algebraMap R S) C) =
      GeneralLinearGroup.map (algebraMap R S) C :=
  map_map_comp_gl _ _ _ (RingHom.ext fun r ↦ σ.commutes r) C

private theorem restrictRatFuncPlane_X_ne_zero : restrictRatFuncPlane RatFunc.X ≠ 0 := fun h ↦ by
  have := congrArg (fun f : 𝓜₀ ↦ f (1 : ℂ)) h; simp at this

private theorem restrictRatFuncComplZero_X_ne_zero : restrictRatFuncComplZero RatFunc.X ≠ 0 :=
  fun h ↦ by have := congrArg (fun f : 𝓜i ↦ f (OnePoint.unitsToComplZero 1)) h; simp at this

private theorem scalar_inv_X_eq {R n : Type*} [Field R] [Algebra ℂ R] [Fintype n] [DecidableEq n]
    {σ : R →+* R} {q : ℂˣ} {c : R} (hc : c ≠ 0) (hq : σ c = algebraMap ℂ R (q : ℂ) * c)
    (C : GL n R) :
    GeneralLinearGroup.scalar n (Units.map (σ : R →* R) (Units.mk0 c hc)⁻¹) *
        (GeneralLinearGroup.scalar n (Units.map (algebraMap ℂ R : ℂ →* R) q) * C) =
      C * GeneralLinearGroup.scalar n (Units.mk0 c hc)⁻¹ := by
  have hs : GeneralLinearGroup.scalar n (Units.map (σ : R →* R) (Units.mk0 c hc)⁻¹) *
      GeneralLinearGroup.scalar n (Units.map (algebraMap ℂ R : ℂ →* R) q) =
      GeneralLinearGroup.scalar n (Units.mk0 c hc)⁻¹ :=
    Units.ext (Matrix.ext fun i j ↦ by
      simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      split_ifs with hij
      · subst hij
        simp only [Units.coe_map, Units.val_inv_eq_inv_val, Units.val_mk0]
        change σ c⁻¹ * algebraMap ℂ R (q : ℂ) = c⁻¹
        rw [map_inv₀, hq]
        field_simp [hc, (map_ne_zero (algebraMap ℂ R)).mpr q.ne_zero]
      · simp)
  rw [← mul_assoc, hs]
  exact Units.ext (Matrix.scalar_commute _ (fun _ ↦ Commute.all _ _) _)

private theorem restrict_map_gl {R S T n : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] [Fintype n] [DecidableEq n]
    (ρ : S →ₐ[ℂ] T) (σS : S ≃ₐ[ℂ] S) (σT : T ≃ₐ[ℂ] T) (ιR : R →ₐ[ℂ] S) (ιT : R →ₐ[ℂ] T)
    (hσ : ∀ x, ρ (σS x) = σT (ρ x)) (hι : ∀ x, ρ (ιR x) = ιT x)
    {A : GL n R} {C : GL n ℂ} {F : GL n S}
    (hF : GeneralLinearGroup.map σS.toRingEquiv.toRingHom F *
      GeneralLinearGroup.map (algebraMap ℂ S) C = GeneralLinearGroup.map ιR.toRingHom A * F) :
    GeneralLinearGroup.map σT.toRingEquiv.toRingHom (GeneralLinearGroup.map ρ.toRingHom F) *
      GeneralLinearGroup.map (algebraMap ℂ T) C =
      GeneralLinearGroup.map ιT.toRingHom A * GeneralLinearGroup.map ρ.toRingHom F := by
  have h := congrArg (GeneralLinearGroup.map ρ.toRingHom) hF
  rw [map_mul, map_mul,
    map_map_comp_gl _ _ (σT.toRingEquiv.toRingHom.comp ρ.toRingHom) (RingHom.ext hσ),
    map_map_comp_gl _ _ _ (RingHom.ext ρ.commutes),
    map_map_comp_gl _ _ _ (RingHom.ext hι),
    ← map_map_comp_gl ρ.toRingHom σT.toRingEquiv.toRingHom
      (σT.toRingEquiv.toRingHom.comp ρ.toRingHom) rfl] at h
  exact h

end Helpers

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
  hF₀ : GeneralLinearGroup.map (rescalePlane q).toRingEquiv.toRingHom F₀ *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) C₀ =
    GeneralLinearGroup.map restrictRatFuncPlane.toRingHom A * F₀
  /-- Constant system matrix at `∞` (in the original `z`-shift). -/
  CInf : GL n ℂ
  /-- Meromorphic gauge on `ℙ¹ \ {0}` from `CInf` to `A`. -/
  FInf : GL n 𝓜i
  /-- Gauge equation at `∞`: `σ_q(FInf) CInf = A FInf` on `ℙ¹ \ {0}`. -/
  hFInf : GeneralLinearGroup.map (rescaleComplZero q).toRingEquiv.toRingHom FInf *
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
    rw [map_one, one_mul, mul_one,
      map_map_comp_gl _ _ _ (RingHom.ext restrictRatFuncPlane.commutes)]
  CInf := C
  FInf := 1
  hFInf := by
    rw [map_one, one_mul, mul_one,
      map_map_comp_gl _ _ _ (RingHom.ext restrictRatFuncComplZero.commutes)]

@[simp] theorem ofConstant_C₀ (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).C₀ = C := (rfl)
@[simp] theorem ofConstant_F₀ (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).F₀ = 1 := (rfl)
@[simp] theorem ofConstant_CInf (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).CInf = C := (rfl)
@[simp] theorem ofConstant_FInf (q : ℂˣ) (C : GL n ℂ) : (ofConstant q C).FInf = 1 := (rfl)

end BirkhoffEndpointData

/-- The local `q`-difference system obtained by restricting a rational system to `0`.
Exposed so that `(localizeAtZero q A).size` reduces to `n`. -/
@[expose] def localizeAtZero (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, GeneralLinearGroup.map (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom A⟩

/-- The reversed local `q`-difference system at `∞` in coordinate `w = z⁻¹`.
Exposed so that `(localizeAtInftyReversed q A).size` reduces to `n`. -/
@[expose] def localizeAtInftyReversed (q : ℂˣ) {n : ℕ} (A : GL (Fin n) (RatFunc ℂ)) :
    MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom :=
  ⟨n, (GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
    meromorphicGerms.ofRatFuncAtInfty).toRingHom A)⁻¹⟩

private theorem local_gauge_infty_to_germ {q : ℂˣ} {n : ℕ} {A : GL (Fin n) (RatFunc ℂ)}
    {GInf : GL (Fin n) (meromorphicGerms ℂ 0)} {DInf : GL (Fin n) ℂ}
    (hGInf : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom GInf *
        (GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
          meromorphicGerms.ofRatFuncAtInfty).toRingHom A)⁻¹ * GInf⁻¹ =
        GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) DInf) :
    (GInf⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map (meromorphicGerms.rescale q⁻¹) *
        (DInf⁻¹ : GL (Fin n) ℂ).val.map (algebraMap ℂ (meromorphicGerms ℂ 0)) =
      A.val.map meromorphicGerms.ofRatFuncAtInfty * (GInf⁻¹).val := by
  have h1 := GeneralLinearGroup.map_inv_mul_eq_mul_inv (mul_inv_eq_iff_eq_mul.mp hGInf)
  have h2 := congrArg (fun X ↦ GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
      meromorphicGerms.ofRatFuncAtInfty).toRingHom A * X) h1
  simp only [mul_inv_cancel_left] at h2
  have h3 := congrArg (GeneralLinearGroup.map (meromorphicGerms.rescale q⁻¹).toRingEquiv.toRingHom)
    h2
  have hA : GeneralLinearGroup.map (meromorphicGerms.rescale q⁻¹).toRingEquiv.toRingHom
      (GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
        meromorphicGerms.ofRatFuncAtInfty).toRingHom A) =
      GeneralLinearGroup.map meromorphicGerms.ofRatFuncAtInfty.toRingHom A :=
    Units.ext (Matrix.ext fun i j ↦ by simp)
  have hG : GeneralLinearGroup.map (meromorphicGerms.rescale q⁻¹).toRingEquiv.toRingHom
      (GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom GInf⁻¹) =
      GInf⁻¹ := Units.ext (Matrix.ext fun i j ↦ by
    have : ((meromorphicGerms.rescale q).symm ∘ (meromorphicGerms.rescale q)) = id :=
      funext (meromorphicGerms.rescale q).symm_apply_apply
    simp [this])
  rw [map_mul, map_mul, hA, hG, map_algEquiv_const_eq (meromorphicGerms.rescale q⁻¹)] at h3
  have h4 := congrArg (· * GeneralLinearGroup.map (algebraMap ℂ _) DInf⁻¹) h3
  simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] at h4
  have h5 := congrArg Units.val h4.symm
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply] at h5
  exact h5

private theorem gauge_eq_ofConstant_matrix {q : ℂˣ} {n : ℕ}
    {B G : GL (Fin n) (meromorphicGerms ℂ 0)} {C : GL (Fin n) ℂ}
    (h : (MatrixDifferenceSystem.mk (σ := (meromorphicGerms.rescale q).toRingEquiv.toRingHom)
      n B).gauge G = MatrixDifferenceSystem.ofConstant q C) :
    GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G * B * G⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C := by
  have hm := congrArg
    (fun S : MatrixDifferenceSystem (meromorphicGerms.rescale q).toRingEquiv.toRingHom ↦
      (⟨S.size, S.matrix⟩ : Σ k, GL (Fin k) (meromorphicGerms ℂ 0))) h
  simp only [MatrixDifferenceSystem.gauge_matrix, MatrixDifferenceSystem.ofConstant_matrix] at hm
  exact eq_of_heq (Sigma.mk.inj hm).2

private theorem map_comp_algebraMap_matrix {R S n : Type*} [CommRing R] [CommRing S]
    [Algebra ℂ R] [Algebra ℂ S] (f : R →ₐ[ℂ] S) (C : Matrix n n ℂ) :
    (C.map (algebraMap ℂ R)).map f = C.map (algebraMap ℂ S) := by
  rw [Matrix.map_map]; congr 1; exact funext f.commutes

private theorem extendEndpointZero {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    {A : GL (Fin n) (RatFunc ℂ)} {C₀ : GL (Fin n) ℂ} {G₀ : GL (Fin n) (meromorphicGerms ℂ 0)}
    (hG₀ : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom G₀ *
        GeneralLinearGroup.map (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom A * G₀⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) C₀) :
    ∃ F₀ : GL (Fin n) 𝓜₀,
      GeneralLinearGroup.map (rescalePlane q).toRingEquiv.toRingHom F₀ *
          GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) C₀ =
        GeneralLinearGroup.map restrictRatFuncPlane.toRingHom A * F₀ := by
  have hH₀ : (G₀⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map (meromorphicGerms.rescale q) *
      (C₀.val.map (algebraMap ℂ (RatFunc ℂ))).map (meromorphicGerms.ofRatFunc 0) =
      A.val.map (meromorphicGerms.ofRatFunc 0) * (G₀⁻¹).val := by
    rw [map_comp_algebraMap_matrix]
    have h := congrArg Units.val (GeneralLinearGroup.map_inv_mul_eq_mul_inv
      (mul_inv_eq_iff_eq_mul.mp hG₀))
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply] at h
    exact h
  have hH₀' : (G₀⁻¹).val.map (meromorphicGerms.rescale q) *
      (C₀.val.map (algebraMap ℂ 𝓜₀)).map germAtZero =
      (A.val.map restrictRatFuncPlane).map germAtZero * (G₀⁻¹).val := by
    simpa only [map_comp_algebraMap_matrix] using
      map_rescale_mul_map_restrictRatFuncPlane_map_germAtZero_eq hH₀
  have hAp := (Matrix.isUnit_det_map_iff restrictRatFuncPlane A.val).2
    ((Matrix.isUnit_iff_isUnit_det _).mp A.isUnit)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero
    (extendHorizontalFromZero hq (C₀.val.map (algebraMap ℂ 𝓜₀))
      (A.val.map restrictRatFuncPlane) hAp (G₀⁻¹).val hH₀') (by
      rw [← isUnit_iff_ne_zero, isUnit_det_extendHorizontalFromZero_iff]
      exact (Matrix.isUnit_iff_isUnit_det _).mp G₀⁻¹.isUnit),
    Units.ext (map_rescalePlane_extendHorizontalFromZero_mul hq _ _ hAp _ hH₀')⟩

private theorem extendEndpointInfty {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    {A : GL (Fin n) (RatFunc ℂ)} {DInf : GL (Fin n) ℂ} {GInf : GL (Fin n) (meromorphicGerms ℂ 0)}
    (hGInf : GeneralLinearGroup.map (meromorphicGerms.rescale q).toRingEquiv.toRingHom GInf *
        (GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
          meromorphicGerms.ofRatFuncAtInfty).toRingHom A)⁻¹ * GInf⁻¹ =
      GeneralLinearGroup.map (algebraMap ℂ (meromorphicGerms ℂ 0)) DInf) :
    ∃ FInf : GL (Fin n) 𝓜i,
      GeneralLinearGroup.map (rescaleComplZero q).toRingEquiv.toRingHom FInf *
          GeneralLinearGroup.map (algebraMap ℂ 𝓜i) DInf⁻¹ =
        GeneralLinearGroup.map restrictRatFuncComplZero.toRingHom A * FInf := by
  have hHInf0 : (GInf⁻¹ : GL (Fin n) (meromorphicGerms ℂ 0)).val.map
        (meromorphicGerms.rescale q⁻¹) *
      (DInf⁻¹.val.map (algebraMap ℂ (RatFunc ℂ))).map meromorphicGerms.ofRatFuncAtInfty =
      A.val.map meromorphicGerms.ofRatFuncAtInfty * (GInf⁻¹).val := by
    rw [map_comp_algebraMap_matrix]
    exact local_gauge_infty_to_germ hGInf
  have hHInf' : (GInf⁻¹).val.map (meromorphicGerms.rescale q⁻¹) *
      (DInf⁻¹.val.map (algebraMap ℂ 𝓜i)).map germAtInfty =
      (A.val.map restrictRatFuncComplZero).map germAtInfty * (GInf⁻¹).val := by
    simpa only [map_comp_algebraMap_matrix] using
      map_rescale_mul_map_restrictRatFuncComplZero_map_germAtInfty_eq hHInf0
  have hCu := (Matrix.isUnit_det_map_iff (algebraMap ℂ 𝓜i) DInf⁻¹.val).2
    ((Matrix.isUnit_iff_isUnit_det _).mp DInf⁻¹.isUnit)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero
    (extendHorizontalFromInfty hq (DInf⁻¹.val.map (algebraMap ℂ 𝓜i)) hCu
      (A.val.map restrictRatFuncComplZero) (GInf⁻¹).val hHInf') (by
      rw [← isUnit_iff_ne_zero, isUnit_det_extendHorizontalFromInfty_iff]
      exact (Matrix.isUnit_iff_isUnit_det _).mp GInf⁻¹.isUnit),
    Units.ext (map_rescaleComplZero_extendHorizontalFromInfty_mul hq _ hCu _ _ hHInf')⟩

/-- Every rational `q`-difference system regular singular at both `0` and `∞` admits
annulus-normalized `BirkhoffEndpointData`: the spectra of `C₀` and `CInf⁻¹` both lie in
`‖q‖ < ‖a‖ ≤ 1`. -/
theorem exists_birkhoffEndpointData_of_isRegularSingular {q : ℂˣ} (hq : ‖(q : ℂ)‖ < 1) {n : ℕ}
    (A : GL (Fin n) (RatFunc ℂ))
    (h0 : (localizeAtZero q A).toFrobeniusModule.IsRegularSingular)
    (hInf : (localizeAtInftyReversed q A).toFrobeniusModule.IsRegularSingular) :
    ∃ d : BirkhoffEndpointData q A,
      (∀ a ∈ spectrum ℂ d.C₀.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) ∧
      (∀ a ∈ spectrum ℂ d.CInf⁻¹.val, ‖a‖ ∈ Set.Ioc ‖(q : ℂ)‖ 1) := by
  obtain ⟨G₀, C₀, hG₀, hspec₀⟩ :=
    MatrixDifferenceSystem.exists_gauge_ofConstant_of_isRegularSingular hq
      ⟨n, GeneralLinearGroup.map (meromorphicGerms.ofRatFunc (0 : ℂ)).toRingHom A⟩ h0
  obtain ⟨GInf, DInf, hGInf, hspecInf⟩ :=
    MatrixDifferenceSystem.exists_gauge_ofConstant_of_isRegularSingular hq
      ⟨n, (GeneralLinearGroup.map ((meromorphicGerms.rescale q).toAlgHom.comp
        meromorphicGerms.ofRatFuncAtInfty).toRingHom A)⁻¹⟩ hInf
  obtain ⟨F₀, hF₀⟩ := extendEndpointZero hq (gauge_eq_ofConstant_matrix hG₀)
  obtain ⟨FInf, hFInf⟩ := extendEndpointInfty hq (gauge_eq_ofConstant_matrix hGInf)
  exact ⟨⟨C₀, F₀, hF₀, DInf⁻¹, FInf, hFInf⟩, hspec₀, by simpa only [inv_inv] using hspecInf⟩

/-! ### Section 2: Gluing matrix, fundamental solutions, and Birkhoff connection matrix -/

namespace BirkhoffEndpointData

section Connection

variable {q : ℂˣ} {n : Type*} [Fintype n] [DecidableEq n] {A : GL n (RatFunc ℂ)}
variable (d : BirkhoffEndpointData q A)

/-- Restriction of `d.F₀` to the punctured plane `ℂˣ`. -/
def F₀Units : GL n 𝓜 := GeneralLinearGroup.map restrictPlaneToUnits.toRingHom d.F₀

/-- Restriction of `d.FInf` to the punctured plane `ℂˣ`. -/
def FInfUnits : GL n 𝓜 := GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom d.FInf

theorem map_rescale_F₀Units :
    GeneralLinearGroup.map (rescale q).toRingEquiv.toRingHom d.F₀Units *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.F₀Units :=
  restrict_map_gl restrictPlaneToUnits (rescalePlane q) (rescale q)
    restrictRatFuncPlane restrictRatFunc (restrictPlaneToUnits_rescalePlane q)
    restrictPlaneToUnits_restrictRatFuncPlane d.hF₀

theorem map_rescale_FInfUnits :
    GeneralLinearGroup.map (rescale q).toRingEquiv.toRingHom d.FInfUnits *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.FInfUnits :=
  restrict_map_gl restrictComplZeroToUnits (rescaleComplZero q) (rescale q)
    restrictRatFuncComplZero restrictRatFunc (restrictComplZeroToUnits_rescaleComplZero q)
    restrictComplZeroToUnits_restrictRatFuncComplZero d.hFInf

/-- The meromorphic gluing matrix `M = FInf⁻¹ F₀` on `ℂˣ`. -/
def gluingMatrix : GL n 𝓜 := d.FInfUnits⁻¹ * d.F₀Units

theorem gluingMatrix_def : d.gluingMatrix = d.FInfUnits⁻¹ * d.F₀Units := (rfl)

/-- The gluing matrix intertwines the constant models: `M(qz) C₀ = CInf M(z)`. -/
@[simp] theorem map_rescale_gluingMatrix_mul :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.gluingMatrix *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf * d.gluingMatrix := by
  have h0 : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.F₀Units *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.F₀Units := d.map_rescale_F₀Units
  have hi : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.FInfUnits *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.FInfUnits := d.map_rescale_FInfUnits
  rw [gluingMatrix_def, map_mul, mul_assoc, h0, ← mul_assoc,
    GeneralLinearGroup.map_inv_mul_eq_mul_inv hi, mul_assoc]

@[simp] theorem gluingMatrix_ofConstant (q : ℂˣ) (C : GL n ℂ) :
    (ofConstant q C).gluingMatrix = 1 := by
  rw [gluingMatrix_def, F₀Units, FInfUnits, ofConstant_F₀, ofConstant_FInf,
    map_one, map_one, inv_one, one_mul]

/-- The fundamental solution `Y₀ = F₀ E_{C₀}` on `ℂˣ` associated to `0`. -/
def fundamentalSolutionZero (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  d.F₀Units * constantFundamentalSolution q hq d.C₀

/-- The fundamental solution `YInf = FInf E_{CInf}` on `ℂˣ` associated to `∞`. -/
def fundamentalSolutionInfty (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  d.FInfUnits * constantFundamentalSolution q hq d.CInf

@[simp] theorem map_rescale_fundamentalSolutionZero (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.fundamentalSolutionZero hq) =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.fundamentalSolutionZero hq := by
  have h0 : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.F₀Units *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.F₀Units := d.map_rescale_F₀Units
  rw [fundamentalSolutionZero, map_mul,
    show GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
        (constantFundamentalSolution q hq d.C₀) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.C₀ * constantFundamentalSolution q hq d.C₀ from
      map_rescale_constantFundamentalSolution q hq d.C₀,
    ← mul_assoc, h0, mul_assoc]

@[simp] theorem map_rescale_fundamentalSolutionInfty (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.fundamentalSolutionInfty hq) =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.fundamentalSolutionInfty hq := by
  have hi : GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) d.FInfUnits *
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf =
      GeneralLinearGroup.map restrictRatFunc.toRingHom A * d.FInfUnits := d.map_rescale_FInfUnits
  rw [fundamentalSolutionInfty, map_mul,
    show GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜)
        (constantFundamentalSolution q hq d.CInf) =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) d.CInf * constantFundamentalSolution q hq d.CInf from
      map_rescale_constantFundamentalSolution q hq d.CInf,
    ← mul_assoc, hi, mul_assoc]

/-- The Birkhoff connection matrix `P = YInf⁻¹ Y₀` on `ℂˣ`. -/
def connectionMatrixUnits (hq : ‖(q : ℂ)‖ < 1) : GL n 𝓜 :=
  (d.fundamentalSolutionInfty hq)⁻¹ * d.fundamentalSolutionZero hq

/-- Expression of the connection matrix via the gluing matrix: `P = E_{CInf}⁻¹ M E_{C₀}`. -/
theorem connectionMatrixUnits_eq_gluingMatrix (hq : ‖(q : ℂ)‖ < 1) :
    d.connectionMatrixUnits hq = (constantFundamentalSolution q hq d.CInf)⁻¹ * d.gluingMatrix *
      constantFundamentalSolution q hq d.C₀ := by
  simp only [connectionMatrixUnits, fundamentalSolutionInfty, fundamentalSolutionZero,
    gluingMatrix_def, mul_inv_rev, mul_assoc]

@[simp] theorem map_rescale_connectionMatrixUnits (hq : ‖(q : ℂ)‖ < 1) :
    GeneralLinearGroup.map (rescale q : 𝓜 →+* 𝓜) (d.connectionMatrixUnits hq) =
      d.connectionMatrixUnits hq :=
  (GeneralLinearGroup.map (n := n)
    (rescale q).toRingEquiv.toRingHom).map_inv_mul_eq_self_of_map_eq_mul
    (d.map_rescale_fundamentalSolutionInfty hq) (d.map_rescale_fundamentalSolutionZero hq)

/-- The Birkhoff connection matrix `P = YInf⁻¹ Y₀ = E_{CInf}⁻¹ M E_{C₀}` on `ℂˣ / q^ℤ`. -/
def connectionMatrix [Fact (‖(q : ℂ)‖ < 1)] : GL n (𝓔 q) :=
  ((mem_range_map_comapQuotientZPowers_iff q (d.connectionMatrixUnits Fact.out)).2
    (d.map_rescale_connectionMatrixUnits Fact.out)).choose

@[simp] theorem map_comapQuotientZPowers_connectionMatrix [Fact (‖(q : ℂ)‖ < 1)] :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) d.connectionMatrix =
      d.connectionMatrixUnits Fact.out :=
  ((mem_range_map_comapQuotientZPowers_iff q (d.connectionMatrixUnits Fact.out)).2
    (d.map_rescale_connectionMatrixUnits Fact.out)).choose_spec

theorem map_comapQuotientZPowers_connectionMatrix_eq_gluingMatrix [Fact (‖(q : ℂ)‖ < 1)] :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) d.connectionMatrix =
      (constantFundamentalSolution q Fact.out d.CInf)⁻¹ * d.gluingMatrix *
        constantFundamentalSolution q Fact.out d.C₀ := by
  rw [map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits_eq_gluingMatrix]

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

@[simp] theorem connectionMatrix_ofConstant (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) :
    (ofConstant q C).connectionMatrix = 1 := by
  symm; rw [eq_connectionMatrix_iff, connectionMatrixUnits_eq_gluingMatrix,
    gluingMatrix_ofConstant, mul_one, ofConstant_CInf, ofConstant_C₀, inv_mul_cancel, map_one]

/-! ### Section 3: Freedom `Yⱼ ↦ Yⱼ Dⱼ`, conjugation, shearing, and change of endpoint data -/

/-- Replacing fundamental solutions by `Y'ⱼ = Yⱼ Dⱼ` with elliptic `D₀, DInf` transforms the
connection matrix by `P' = DInf⁻¹ P D₀`. -/
theorem connectionMatrix_freedom [Fact (‖(q : ℂ)‖ < 1)]
    {Y₀ YInf Y'₀ Y'Inf : GL n 𝓜} {P P' D₀ DInf : GL n (𝓔 q)}
    (hP : YInf⁻¹ * Y₀ = GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P)
    (hP' : Y'Inf⁻¹ * Y'₀ = GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) P')
    (h0 : Y'₀ = Y₀ * GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) D₀)
    (hi : Y'Inf = YInf * GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) DInf) :
    P' = DInf⁻¹ * P * D₀ := by
  apply GeneralLinearGroup.map_injective (comapQuotientZPowers q).injective
  rw [AlgHom.toRingHom_eq_coe, ← hP', h0, hi, mul_inv_rev, map_mul, map_mul, map_inv, ← hP]
  simp only [mul_assoc]

/-- Conjugate the constant endpoint models by constant matrices `G₀, GInf ∈ GL n ℂ`. -/
def conjEndpoint (G₀ GInf : GL n ℂ) : BirkhoffEndpointData q A where
  C₀ := G₀ * d.C₀ * G₀⁻¹
  F₀ := d.F₀ * GeneralLinearGroup.map (algebraMap ℂ 𝓜₀) G₀⁻¹
  hF₀ := by
    rw [map_mul, map_algEquiv_const_eq (rescalePlane q), mul_assoc,
      ← map_mul, show G₀⁻¹ * (G₀ * d.C₀ * G₀⁻¹) = d.C₀ * G₀⁻¹ by simp [mul_assoc],
      map_mul, ← mul_assoc, d.hF₀, mul_assoc]
  CInf := GInf * d.CInf * GInf⁻¹
  FInf := d.FInf * GeneralLinearGroup.map (algebraMap ℂ 𝓜i) GInf⁻¹
  hFInf := by
    rw [map_mul, map_algEquiv_const_eq (rescaleComplZero q), mul_assoc,
      ← map_mul, show GInf⁻¹ * (GInf * d.CInf * GInf⁻¹) = d.CInf * GInf⁻¹ by simp [mul_assoc],
      map_mul, ← mul_assoc, d.hFInf, mul_assoc]

@[simp] theorem gluingMatrix_conjEndpoint (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).gluingMatrix =
      GeneralLinearGroup.map (algebraMap ℂ 𝓜) GInf * d.gluingMatrix *
        GeneralLinearGroup.map (algebraMap ℂ 𝓜) G₀⁻¹ := by
  rw [gluingMatrix_def, gluingMatrix_def, F₀Units, FInfUnits, F₀Units, FInfUnits, conjEndpoint]
  simp only [map_mul, mul_inv_rev,
    map_map_comp_gl _ _ _ (RingHom.ext restrictComplZeroToUnits.commutes),
    map_map_comp_gl _ _ _ (RingHom.ext restrictPlaneToUnits.commutes), map_inv, inv_inv, mul_assoc]

@[simp] theorem connectionMatrix_conjEndpoint [Fact (‖(q : ℂ)‖ < 1)] (G₀ GInf : GL n ℂ) :
    (d.conjEndpoint G₀ GInf).connectionMatrix =
      GeneralLinearGroup.map (algebraMap ℂ _) GInf * d.connectionMatrix *
        (GeneralLinearGroup.map (algebraMap ℂ _) G₀)⁻¹ := by
  symm
  rw [eq_connectionMatrix_iff, map_mul, map_mul, map_inv,
    map_comapQuotientZPowers_connectionMatrix, connectionMatrixUnits_eq_gluingMatrix,
    connectionMatrixUnits_eq_gluingMatrix, gluingMatrix_conjEndpoint,
    map_map_comp_gl (algebraMap ℂ (𝓔 q)) (comapQuotientZPowers q : (𝓔 q) →+* 𝓜)
      (algebraMap ℂ 𝓜) (RingHom.ext (comapQuotientZPowers q).commutes),
    map_map_comp_gl (algebraMap ℂ (𝓔 q)) (comapQuotientZPowers q : (𝓔 q) →+* 𝓜)
      (algebraMap ℂ 𝓜) (RingHom.ext (comapQuotientZPowers q).commutes),
    conjEndpoint, constantFundamentalSolution_conj, constantFundamentalSolution_conj]
  simp only [map_inv, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- Shear the endpoint model at `0` by multiplying `C₀` by `q` and `F₀` by `z⁻¹`. -/
def shearZero : BirkhoffEndpointData q A where
  C₀ := GeneralLinearGroup.scalar n q * d.C₀
  F₀ := d.F₀ * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncPlane RatFunc.X) restrictRatFuncPlane_X_ne_zero)⁻¹
  hF₀ := by
    rw [map_mul, map_mul, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, mul_assoc,
      scalar_inv_X_eq restrictRatFuncPlane_X_ne_zero (by
        change rescalePlane q (restrictRatFuncPlane RatFunc.X) = _
        rw [rescalePlane_restrictRatFuncPlane, RatFunc.rescale_X,
          map_mul, ← _root_.RatFunc.algebraMap_eq_C, AlgHom.commutes]),
      ← mul_assoc, d.hF₀, mul_assoc]
  CInf := d.CInf
  FInf := d.FInf
  hFInf := d.hFInf

/-- Shear the endpoint model at `∞` by multiplying `CInf` by `q` and `FInf` by `z⁻¹`. -/
def shearInfty : BirkhoffEndpointData q A where
  C₀ := d.C₀
  F₀ := d.F₀
  hF₀ := d.hF₀
  CInf := GeneralLinearGroup.scalar n q * d.CInf
  FInf := d.FInf * GeneralLinearGroup.scalar n
    (Units.mk0 (restrictRatFuncComplZero RatFunc.X) restrictRatFuncComplZero_X_ne_zero)⁻¹
  hFInf := by
    rw [map_mul, map_mul, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar, mul_assoc,
      scalar_inv_X_eq restrictRatFuncComplZero_X_ne_zero (by
        change rescaleComplZero q (restrictRatFuncComplZero RatFunc.X) = _
        rw [rescaleComplZero_restrictRatFuncComplZero, RatFunc.rescale_X,
          map_mul, ← _root_.RatFunc.algebraMap_eq_C, AlgHom.commutes]),
      ← mul_assoc, d.hFInf, mul_assoc]

/-- Shearing at `0` multiplies the connection matrix on the right by `d.C₀.semisimplePart`. -/
@[simp] theorem connectionMatrix_shearZero [Fact (‖(q : ℂ)‖ < 1)] :
    d.shearZero.connectionMatrix =
      d.connectionMatrix * GeneralLinearGroup.map (algebraMap ℂ _) d.C₀.semisimplePart := by
  have hz : GeneralLinearGroup.map restrictPlaneToUnits.toRingHom
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFuncPlane RatFunc.X) restrictRatFuncPlane_X_ne_zero)⁻¹) =
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero))⁻¹ :=
    Units.ext (Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij])
  symm; rw [eq_connectionMatrix_iff, map_mul, map_comapQuotientZPowers_connectionMatrix,
    map_map_comp_gl (algebraMap ℂ (𝓔 q)) (comapQuotientZPowers q : (𝓔 q) →+* 𝓜)
      (algebraMap ℂ 𝓜) (RingHom.ext (comapQuotientZPowers q).commutes)]
  simp only [connectionMatrixUnits, fundamentalSolutionZero, fundamentalSolutionInfty,
    shearZero, F₀Units, FInfUnits, map_mul, hz, constantFundamentalSolution_scalar_q_mul,
    mul_assoc, inv_mul_cancel_left]

/-- Shearing at `∞` multiplies the connection matrix on the left by `(d.CInf.semisimplePart)⁻¹`. -/
@[simp] theorem connectionMatrix_shearInfty [Fact (‖(q : ℂ)‖ < 1)] :
    d.shearInfty.connectionMatrix =
      (GeneralLinearGroup.map (algebraMap ℂ _) d.CInf.semisimplePart)⁻¹ * d.connectionMatrix := by
  have hz : GeneralLinearGroup.map restrictComplZeroToUnits.toRingHom
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFuncComplZero RatFunc.X) restrictRatFuncComplZero_X_ne_zero)⁻¹) =
      (GeneralLinearGroup.scalar n
        (Units.mk0 (restrictRatFunc RatFunc.X) restrictRatFunc_X_ne_zero))⁻¹ :=
    Units.ext (Matrix.ext fun i j ↦ by by_cases hij : i = j <;> simp [hij])
  symm; rw [eq_connectionMatrix_iff, map_mul, map_inv, map_comapQuotientZPowers_connectionMatrix,
    map_map_comp_gl (algebraMap ℂ (𝓔 q)) (comapQuotientZPowers q : (𝓔 q) →+* 𝓜)
      (algebraMap ℂ 𝓜) (RingHom.ext (comapQuotientZPowers q).commutes)]
  simp only [connectionMatrixUnits, fundamentalSolutionZero, fundamentalSolutionInfty,
    shearInfty, F₀Units, FInfUnits, map_mul, hz, constantFundamentalSolution_scalar_q_mul,
    mul_inv_rev, mul_assoc, inv_mul_cancel_left]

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
  obtain ⟨D₀, hD₀⟩ := (mem_range_map_comapQuotientZPowers_iff q
    ((d.fundamentalSolutionZero Fact.out)⁻¹ * d'.fundamentalSolutionZero Fact.out)).2
    ((GeneralLinearGroup.map (n := n)
      (rescale q).toRingEquiv.toRingHom).map_inv_mul_eq_self_of_map_eq_mul
      (d.map_rescale_fundamentalSolutionZero Fact.out)
      (d'.map_rescale_fundamentalSolutionZero Fact.out))
  obtain ⟨DInf, hDInf⟩ := (mem_range_map_comapQuotientZPowers_iff q
    ((d.fundamentalSolutionInfty Fact.out)⁻¹ * d'.fundamentalSolutionInfty Fact.out)).2
    ((GeneralLinearGroup.map (n := n)
      (rescale q).toRingEquiv.toRingHom).map_inv_mul_eq_self_of_map_eq_mul
      (d.map_rescale_fundamentalSolutionInfty Fact.out)
      (d'.map_rescale_fundamentalSolutionInfty Fact.out))
  have h₀ : d'.fundamentalSolutionZero Fact.out = d.fundamentalSolutionZero Fact.out *
      GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) D₀ := by
    rw [← AlgHom.toRingHom_eq_coe, hD₀, mul_inv_cancel_left]
  have hInf : d'.fundamentalSolutionInfty Fact.out = d.fundamentalSolutionInfty Fact.out *
      GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) DInf := by
    rw [← AlgHom.toRingHom_eq_coe, hDInf, mul_inv_cancel_left]
  exact ⟨D₀, DInf, h₀, hInf, connectionMatrix_freedom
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

@[simp] theorem connectionMatrix_fromBlocks [Fact (‖(q : ℂ)‖ < 1)]
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.fromBlocks d₂).connectionMatrix =
      TauCeti.fromBlocksGL (d₁.connectionMatrix, d₂.connectionMatrix) := by
  symm
  rw [eq_connectionMatrix_iff, RingHom.map_fromBlocksGL,
    map_comapQuotientZPowers_connectionMatrix, map_comapQuotientZPowers_connectionMatrix,
    connectionMatrixUnits_eq_gluingMatrix, connectionMatrixUnits_eq_gluingMatrix,
    connectionMatrixUnits_eq_gluingMatrix]
  simp only [fromBlocks, gluingMatrix_def, F₀Units, FInfUnits,
    constantFundamentalSolution_fromBlocksGL, RingHom.map_fromBlocksGL,
    ← map_inv, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk]

/-- The elliptic tensor comparison factor descended to `ℂˣ ⧸ Subgroup.zpowers q`. -/
def tensorEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL m ℂ) (D : GL n ℂ) :
    GL (m × n) (𝓔 q) :=
  (constantTensorEllipticFactor_mem_range_map_comapQuotientZPowers q C D).choose

@[simp] theorem map_comapQuotientZPowers_tensorEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL m ℂ) (D : GL n ℂ) :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) (tensorEllipticFactor q C D) =
      constantTensorEllipticFactor q Fact.out C D :=
  (constantTensorEllipticFactor_mem_range_map_comapQuotientZPowers q C D).choose_spec

/-- The elliptic dual comparison factor descended to `ℂˣ ⧸ Subgroup.zpowers q`. -/
def dualEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)] (C : GL n ℂ) : GL n (𝓔 q) :=
  (constantDualEllipticFactor_mem_range_map_comapQuotientZPowers q C).choose

@[simp] theorem map_comapQuotientZPowers_dualEllipticFactor (q : ℂˣ) [Fact (‖(q : ℂ)‖ < 1)]
    (C : GL n ℂ) :
    GeneralLinearGroup.map (comapQuotientZPowers q : (𝓔 q) →+* 𝓜) (dualEllipticFactor q C) =
      constantDualEllipticFactor q Fact.out C :=
  (constantDualEllipticFactor_mem_range_map_comapQuotientZPowers q C).choose_spec

/-- Tensor (Kronecker) product of endpoint data. -/
def kronecker {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    BirkhoffEndpointData q (GeneralLinearGroup.kroneckerHom (A₁, A₂)) where
  C₀ := GeneralLinearGroup.kroneckerHom (d₁.C₀, d₂.C₀)
  F₀ := GeneralLinearGroup.kroneckerHom (d₁.F₀, d₂.F₀)
  hF₀ := by
    simp only [GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
      ← map_mul, Prod.mk_mul_mk]
    exact congrArg GeneralLinearGroup.kroneckerHom (Prod.ext d₁.hF₀ d₂.hF₀)
  CInf := GeneralLinearGroup.kroneckerHom (d₁.CInf, d₂.CInf)
  FInf := GeneralLinearGroup.kroneckerHom (d₁.FInf, d₂.FInf)
  hFInf := by
    simp only [GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
      ← map_mul, Prod.mk_mul_mk]
    exact congrArg GeneralLinearGroup.kroneckerHom (Prod.ext d₁.hFInf d₂.hFInf)

/-- Tensor comparison for Birkhoff connection matrices, with elliptic character factors. -/
@[simp] theorem connectionMatrix_kronecker [Fact (‖(q : ℂ)‖ < 1)]
    {A₁ : GL m (RatFunc ℂ)} {A₂ : GL n (RatFunc ℂ)}
    (d₁ : BirkhoffEndpointData q A₁) (d₂ : BirkhoffEndpointData q A₂) :
    (d₁.kronecker d₂).connectionMatrix =
      tensorEllipticFactor q d₁.CInf d₂.CInf *
        GeneralLinearGroup.kroneckerHom (d₁.connectionMatrix, d₂.connectionMatrix) *
        (tensorEllipticFactor q d₁.C₀ d₂.C₀)⁻¹ := by
  symm
  rw [eq_connectionMatrix_iff, map_mul, map_mul, map_inv,
    map_comapQuotientZPowers_tensorEllipticFactor, map_comapQuotientZPowers_tensorEllipticFactor,
    GeneralLinearGroup.map_eq_unitsMap, RingHom.map_kroneckerHom,
    ← GeneralLinearGroup.map_eq_unitsMap, ← GeneralLinearGroup.map_eq_unitsMap,
    map_comapQuotientZPowers_connectionMatrix, map_comapQuotientZPowers_connectionMatrix]
  have hY₀ : (d₁.kronecker d₂).fundamentalSolutionZero Fact.out *
      constantTensorEllipticFactor q Fact.out d₁.C₀ d₂.C₀ =
      GeneralLinearGroup.kroneckerHom (d₁.fundamentalSolutionZero Fact.out,
        d₂.fundamentalSolutionZero Fact.out) := by
    simp only [fundamentalSolutionZero, kronecker, F₀Units, mul_assoc,
      ← kroneckerHom_constantFundamentalSolution, GeneralLinearGroup.map_eq_unitsMap,
      RingHom.map_kroneckerHom, ← map_mul, Prod.mk_mul_mk]
  have hYInf : (d₁.kronecker d₂).fundamentalSolutionInfty Fact.out *
      constantTensorEllipticFactor q Fact.out d₁.CInf d₂.CInf =
      GeneralLinearGroup.kroneckerHom (d₁.fundamentalSolutionInfty Fact.out,
        d₂.fundamentalSolutionInfty Fact.out) := by
    simp only [fundamentalSolutionInfty, kronecker, FInfUnits, mul_assoc,
      ← kroneckerHom_constantFundamentalSolution, GeneralLinearGroup.map_eq_unitsMap,
      RingHom.map_kroneckerHom, ← map_mul, Prod.mk_mul_mk]
  have hYInf' : (d₁.kronecker d₂).fundamentalSolutionInfty Fact.out =
      GeneralLinearGroup.kroneckerHom (d₁.fundamentalSolutionInfty Fact.out,
        d₂.fundamentalSolutionInfty Fact.out) *
        (constantTensorEllipticFactor q Fact.out d₁.CInf d₂.CInf)⁻¹ :=
    eq_mul_inv_of_mul_eq hYInf
  have hY₀' : (d₁.kronecker d₂).fundamentalSolutionZero Fact.out =
      GeneralLinearGroup.kroneckerHom (d₁.fundamentalSolutionZero Fact.out,
        d₂.fundamentalSolutionZero Fact.out) *
        (constantTensorEllipticFactor q Fact.out d₁.C₀ d₂.C₀)⁻¹ :=
    eq_mul_inv_of_mul_eq hY₀
  rw [connectionMatrixUnits, connectionMatrixUnits, connectionMatrixUnits, hYInf', hY₀',
    mul_inv_rev, inv_inv, ← map_inv, ← Prod.mk_mul_mk, map_mul, ← Prod.inv_mk]
  simp only [mul_assoc]

/-- Dual (inverse transpose) of endpoint data. -/
def inverseTranspose {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    BirkhoffEndpointData q (GeneralLinearGroup.inverseTranspose A) where
  C₀ := GeneralLinearGroup.inverseTranspose d.C₀
  F₀ := GeneralLinearGroup.inverseTranspose d.F₀
  hF₀ := by
    simp only [GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose,
      ← map_mul]
    exact congrArg GeneralLinearGroup.inverseTranspose d.hF₀
  CInf := GeneralLinearGroup.inverseTranspose d.CInf
  FInf := GeneralLinearGroup.inverseTranspose d.FInf
  hFInf := by
    simp only [GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose,
      ← map_mul]
    exact congrArg GeneralLinearGroup.inverseTranspose d.hFInf

/-- Dual comparison for Birkhoff connection matrices, with elliptic character factors. -/
@[simp] theorem connectionMatrix_inverseTranspose [Fact (‖(q : ℂ)‖ < 1)]
    {A : GL n (RatFunc ℂ)} (d : BirkhoffEndpointData q A) :
    d.inverseTranspose.connectionMatrix =
      (dualEllipticFactor q d.CInf)⁻¹ *
        GeneralLinearGroup.inverseTranspose d.connectionMatrix *
        dualEllipticFactor q d.C₀ := by
  symm
  rw [eq_connectionMatrix_iff, map_mul, map_mul, map_inv,
    map_comapQuotientZPowers_dualEllipticFactor, map_comapQuotientZPowers_dualEllipticFactor,
    GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose,
    ← GeneralLinearGroup.map_eq_unitsMap, map_comapQuotientZPowers_connectionMatrix]
  have hY₀ : d.inverseTranspose.fundamentalSolutionZero Fact.out =
      GeneralLinearGroup.inverseTranspose (d.fundamentalSolutionZero Fact.out) *
        constantDualEllipticFactor q Fact.out d.C₀ := by
    simp only [fundamentalSolutionZero, inverseTranspose, F₀Units,
      constantFundamentalSolution_inverseTranspose, ← mul_assoc,
      GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose, ← map_mul]
  have hYInf : d.inverseTranspose.fundamentalSolutionInfty Fact.out =
      GeneralLinearGroup.inverseTranspose (d.fundamentalSolutionInfty Fact.out) *
        constantDualEllipticFactor q Fact.out d.CInf := by
    simp only [fundamentalSolutionInfty, inverseTranspose, FInfUnits,
      constantFundamentalSolution_inverseTranspose, ← mul_assoc,
      GeneralLinearGroup.map_eq_unitsMap, GeneralLinearGroup.map_inverseTranspose, ← map_mul]
  simp only [connectionMatrixUnits, hY₀, hYInf, mul_inv_rev, map_mul, map_inv, mul_assoc]

end Operations

end BirkhoffEndpointData

/-! ### Section 5: Rank-one constant systems and the `1` vs `3` example at `q = 1/2` -/

/-- Two rank-one constant rational `q`-difference systems `c, c' ∈ ℂˣ` are rationally gauge
equivalent if and only if `c' c⁻¹ ∈ q^ℤ`. -/
theorem exists_rationalGauge_ofConstant_scalar_iff (q c c' : ℂˣ) :
    (∃ g : (RatFunc ℂ)ˣ, TauCeti.RatFunc.rescale q g.val * algebraMap ℂ (RatFunc ℂ) (c : ℂ) =
        algebraMap ℂ (RatFunc ℂ) (c' : ℂ) * g.val) ↔
      c' * c⁻¹ ∈ Subgroup.zpowers q := by
  constructor
  · rintro ⟨g, hg⟩
    have hc0 : algebraMap ℂ (RatFunc ℂ) (c : ℂ) ≠ 0 := (map_ne_zero _).mpr c.ne_zero
    have hgr : TauCeti.RatFunc.rescale q g.val =
        algebraMap ℂ (RatFunc ℂ) ((c' * c⁻¹ : ℂˣ) : ℂ) * g.val := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
      field_simp [hc0]; linear_combination hg
    let ι : RatFunc ℂ →ₐ[ℂ] ℂ⸨X⸩ :=
      (meromorphicGerms.laurentSeries (0 : ℂ)).comp (meromorphicGerms.ofRatFunc (0 : ℂ))
    have hls := congrArg ι hgr
    have hne : ι g.val ≠ 0 := (map_ne_zero _).mpr g.ne_zero
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (ι g.val).coeff m ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (HahnSeries.ext (funext hall))
    have hcm := congrArg (fun f : ℂ⸨X⸩ ↦ f.coeff m) hls
    have hlhs : (ι (TauCeti.RatFunc.rescale q g.val)).coeff m =
        (q : ℂ) ^ m * (ι g.val).coeff m := by
      simp only [ι, AlgHom.comp_apply, ← meromorphicGerms.rescale_ofRatFunc,
        meromorphicGerms.laurentSeries_rescale, LaurentSeries.coeff_rescale,
        Units.val_zpow_eq_zpow_val]
    have hrhs : (ι (algebraMap ℂ (RatFunc ℂ) ((c' * c⁻¹ : ℂˣ) : ℂ) * g.val)).coeff m =
        ((c' * c⁻¹ : ℂˣ) : ℂ) * (ι g.val).coeff m := by
      rw [map_mul, AlgHom.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
        HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    rw [hlhs, hrhs] at hcm
    exact ⟨m, Units.ext (by rw [Units.val_zpow_eq_zpow_val]; exact mul_right_cancel₀ hm hcm)⟩
  · rintro ⟨m, hm⟩
    refine ⟨Units.mk0 ((RatFunc.X : RatFunc ℂ) ^ m) (zpow_ne_zero m RatFunc.X_ne_zero), ?_⟩
    have hm' : (q : ℂ) ^ m = (c' : ℂ) * (c : ℂ)⁻¹ := by
      simpa only [Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val] using
        congrArg Units.val hm
    rw [Units.val_mk0, map_zpow₀, TauCeti.RatFunc.rescale_X, mul_zpow,
      ← _root_.RatFunc.algebraMap_eq_C, ← map_zpow₀, hm', map_mul, map_inv₀]
    field_simp [(map_ne_zero (algebraMap ℂ (RatFunc ℂ))).mpr c.ne_zero]

/-- At `q = 1/2`, the constant rank-one systems `1` and `3` both have Birkhoff connection matrix
`1`, yet are not rationally gauge equivalent because `3 ∉ (1/2)^ℤ`. -/
theorem not_exists_rationalGauge_one_three_half :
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
  let q : ℂˣ := Units.mk0 (1 / 2 : ℂ) (by norm_num)
  have : Fact (‖(q : ℂ)‖ < 1) := ⟨by norm_num [q]⟩
  refine ⟨by rw [BirkhoffEndpointData.connectionMatrix_ofConstant,
      BirkhoffEndpointData.connectionMatrix_ofConstant], fun ⟨B, hB⟩ ↦ ?_⟩
  have h1 : B.val 0 0 ≠ 0 := by simpa [Matrix.det_fin_one] using B.det_ne_zero
  have hB00 := congrArg (fun M : GL (Fin 1) (RatFunc ℂ) ↦ M.val 0 0) hB
  simp only [Units.val_mul, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply,
    Matrix.one_apply_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ↓reduceIte,
    map_one, Units.val_one, Units.val_mk0, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_toRingEquiv] at hB00
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    ((exists_rationalGauge_ofConstant_scalar_iff q 1 (Units.mk0 (3 : ℂ) (by norm_num))).mp
      ⟨Units.mk0 (B.val 0 0) h1, by simpa only [Units.val_mk0, Units.val_one, map_one] using hB00⟩)
  have hm' : (2 : ℝ) ^ (-m) = 3 := by
    have hc := congrArg (fun x : ℂˣ ↦ ‖(x : ℂ)‖) hm
    simp only [q, Units.val_zpow_eq_zpow_val, Units.val_mk0, inv_one, mul_one,
      norm_zpow, Complex.norm_ofNat, one_div, inv_zpow, ← zpow_neg] at hc
    simpa using hc
  rcases le_or_gt (-m) 0 with hle | hgt
  · linarith [zpow_le_one_of_nonpos₀ (a := (2 : ℝ)) (by norm_num) hle]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -m = (k : ℤ) := ⟨(-m).toNat, (Int.toNat_of_nonneg hgt.le).symm⟩
    rw [hk, zpow_natCast] at hm'
    have hnat : (2 : ℕ) ^ k = 3 := by exact_mod_cast hm'
    have : k ≤ 1 := by
      by_contra h2
      have h4 : 4 ≤ (2 : ℕ) ^ k :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 2 ≤ k by omega))
      omega
    interval_cases k <;> norm_num at hnat

end TauCeti.RiemannSurface.MeromorphicFunction
