/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar

/-!
# Change of variables on pairs of infinite and finite adelic vectors

The adelic vectors `𝔸^ι` are often written as pairs `K_∞^ι × 𝔸_f^ι` of an infinite and a finite
vector, and an invertible adelic matrix as a pair `(a_∞, a_f)` acting componentwise. Pushing
an additive Haar measure on the pairs forward by `(a_∞, a_f)` divides it by the idele norm of the
idele `(det a_∞, det a_f)`, as for adelic vectors
(`MeasureTheory.Measure.map_mulVec_addHaar_adeleRing`).

## Main results

* `Matrix.GeneralLinearGroup.det_prodEquiv_symm_adeleRing`: the determinant of the adelic matrix
  `(a_∞, a_f)` is the idele `(det a_∞, det a_f)`.
* `MeasureTheory.Measure.map_prodMap_mulVec_addHaar`: `ν ∘ (a_∞, a_f)⁻¹ = |det a|⁻¹ ν`.
* `MeasureTheory.Measure.integral_comp_prodMap_mulVec`:
  `∫ f(a_∞ x_∞, a_f x_f) dν(x) = |det a|⁻¹ ∫ f dν` for every `f`.
-/

public noncomputable section

open MeasureTheory NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing NNReal

namespace Matrix.GeneralLinearGroup

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- The determinant of the adelic matrix with infinite component `a_∞` and finite component `a_f`
is the idele `(det a_∞, det a_f)`. -/
theorem det_prodEquiv_symm_adeleRing (a : GL ι K∞ × GL ι 𝔸ᶠ[K]) :
    det ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a : GL ι 𝔸[K]) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K (det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K (det a.2) := by
  -- The components of the adelic matrix are `a.1` and `a.2`.
  have h₁ := congrArg Prod.fst ((prodEquiv ι K∞ 𝔸ᶠ[K]).apply_symm_apply a)
  have h₂ := congrArg Prod.snd ((prodEquiv ι K∞ 𝔸ᶠ[K]).apply_symm_apply a)
  simp only [prodEquiv_apply] at h₁ h₂
  refine Units.ext (Prod.ext ?_ ?_)
  · have h := congrArg Units.val (GeneralLinearGroup.map_det (f := RingHom.fst K∞ 𝔸ᶠ[K])
      ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a : GL ι 𝔸[K]))
    rw [h₁, Units.coe_map, MonoidHom.coe_ofClass] at h
    rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
      Prod.mk_mul_mk, mul_one, one_mul, h, RingHom.coe_fst]
  · have h := congrArg Units.val (GeneralLinearGroup.map_det (f := RingHom.snd K∞ 𝔸ᶠ[K])
      ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a : GL ι 𝔸[K]))
    rw [h₂, Units.coe_map, MonoidHom.coe_ofClass] at h
    rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
      Prod.mk_mul_mk, mul_one, one_mul, h, RingHom.coe_snd]

end Matrix.GeneralLinearGroup

namespace MeasureTheory.Measure

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- Pushing an additive Haar measure on `K_∞^ι × 𝔸_f^ι` forward by the componentwise action of
`(a_∞, a_f) ∈ GL_ι(K_∞) × GL_ι(𝔸_f)` divides it by the idele norm of `(det a_∞, det a_f)`. -/
theorem map_prodMap_mulVec_addHaar (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K])))
    [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K]) :
    ν.map (Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·)) =
      (TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0)⁻¹ • ν := by
  set g : GL ι 𝔸[K] := (GeneralLinearGroup.prodEquiv ι K∞ 𝔸ᶠ[K]).symm a
  let fi : GL ι 𝔸[K] →* GL ι K∞ := GeneralLinearGroup.map (RingHom.fst _ _)
  let ff : GL ι 𝔸[K] →* GL ι 𝔸ᶠ[K] := GeneralLinearGroup.map (RingHom.snd _ _)
  let : DistribMulAction (GL ι 𝔸[K]) (ι → K∞) := DistribMulAction.compHom _ fi
  let : DistribMulAction (GL ι 𝔸[K]) (ι → 𝔸ᶠ[K]) := DistribMulAction.compHom _ ff
  let : ContinuousConstSMul (GL ι 𝔸[K]) (ι → K∞) :=
    ⟨fun h ↦ continuous_const_smul (fi h)⟩
  let : ContinuousConstSMul (GL ι 𝔸[K]) (ι → 𝔸ᶠ[K]) :=
    ⟨fun h ↦ continuous_const_smul (ff h)⟩
  -- The pair space is the space of adelic vectors, on which `g` acts as in
  -- `Matrix.GeneralLinearGroup.distribHaarChar_pi_adeleRing`.
  let e : (ι → 𝔸[K]) ≃ₜ+ (ι → K∞) × (ι → 𝔸ᶠ[K]) :=
    { Homeomorph.arrowProdHomeomorphProdArrow (fun _ : ι ↦ K∞) (fun _ ↦ 𝔸ᶠ[K]) with
      map_add' := by
        intro x y
        ext <;> simp }
  have he (v : ι → 𝔸[K]) : e (g • v) = g • e v := by
    apply Prod.ext <;> apply funext <;> intro i
    · simp only [e, Homeomorph.toEquiv_arrowProdHomeomorphProdArrow, Prod.smul_fst,
        MulAction.compHom_smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
      exact (RingHom.fst K∞ 𝔸ᶠ[K]).map_mulVec (g : Matrix ι ι 𝔸[K]) v i
    · simp only [e, Homeomorph.toEquiv_arrowProdHomeomorphProdArrow, Prod.smul_snd,
        MulAction.compHom_smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
      exact (RingHom.snd K∞ 𝔸ᶠ[K]).map_mulVec (g : Matrix ι ι 𝔸[K]) v i
  -- The components of `g` are `a.1` and `a.2`.
  have h₁ : fi g = a.1 :=
    congrArg Prod.fst ((GeneralLinearGroup.prodEquiv ι K∞ 𝔸ᶠ[K]).apply_symm_apply a)
  have h₂ : ff g = a.2 :=
    congrArg Prod.snd ((GeneralLinearGroup.prodEquiv ι K∞ 𝔸ᶠ[K]).apply_symm_apply a)
  have hsmul : (g • · : (ι → K∞) × (ι → 𝔸ᶠ[K]) → _) =
      Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) := by
    ext1 v
    refine Prod.ext ?_ ?_
    · rw [Prod.smul_fst, MulAction.compHom_smul_def, h₁, Units.smul_def, Matrix.smul_eq_mulVec,
        Prod.map_fst]
    · rw [Prod.smul_snd, MulAction.compHom_smul_def, h₂, Units.smul_def, Matrix.smul_eq_mulVec,
        Prod.map_snd]
  have : ν.Regular := by
    obtain ⟨L⟩ : Nonempty (TopologicalSpace.PositiveCompacts ((ι → K∞) × (ι → 𝔸ᶠ[K]))) :=
      inferInstance
    exact Measure.regular_of_isAddLeftInvariant L.isCompact L.interior_nonempty
      L.isCompact.measure_ne_top
  rw [← hsmul, map_smul_eq_inv_distribHaarChar_smul, (e.distribHaarChar_eq g g he).symm,
    GeneralLinearGroup.distribHaarChar_pi_adeleRing,
    GeneralLinearGroup.det_prodEquiv_symm_adeleRing]

/-- **Change of variables** on `K_∞^ι × 𝔸_f^ι`: for an additive Haar measure `ν`, any `f` and
`(a_∞, a_f) ∈ GL_ι(K_∞) × GL_ι(𝔸_f)`, `∫ f(a_∞ x_∞, a_f x_f) dν(x) = |(det a_∞, det a_f)|⁻¹ ∫ f dν`.
-/
theorem integral_comp_prodMap_mulVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K]))) [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K])
    (f : (ι → K∞) × (ι → 𝔸ᶠ[K]) → F) :
    ∫ ξ, f (Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) ξ) ∂ν =
      ((TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0) : ℝ)⁻¹ • ∫ ξ, f ξ ∂ν := by
  -- The componentwise action of `a` is a homeomorphism, with inverse the action of `a⁻¹`.
  let φ : (ι → K∞) × (ι → 𝔸ᶠ[K]) ≃ₜ (ι → K∞) × (ι → 𝔸ᶠ[K]) :=
    { toFun := Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·)
      invFun := Prod.map ((↑a.1⁻¹ : Matrix ι ι K∞) *ᵥ ·) ((↑a.2⁻¹ : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·)
      left_inv v := by
        ext1 <;> simp only [Prod.map_fst, Prod.map_snd, mulVec_mulVec, Units.inv_mul, one_mulVec]
      right_inv v := by
        ext1 <;> simp only [Prod.map_fst, Prod.map_snd, mulVec_mulVec, Units.mul_inv, one_mulVec]
      continuous_toFun := (Continuous.matrix_mulVec continuous_const continuous_id).prodMap
        (Continuous.matrix_mulVec continuous_const continuous_id)
      continuous_invFun := (Continuous.matrix_mulVec continuous_const continuous_id).prodMap
        (Continuous.matrix_mulVec continuous_const continuous_id) }
  have h := φ.measurableEmbedding.integral_map (μ := ν) f
  simp only [φ, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk] at h
  rw [map_prodMap_mulVec_addHaar ν a, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv] at h
  exact h.symm

end MeasureTheory.Measure
