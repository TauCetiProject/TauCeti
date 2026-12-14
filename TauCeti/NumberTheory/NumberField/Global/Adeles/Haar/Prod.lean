/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Prod
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Haar
public import TauCeti.NumberTheory.NumberField.Global.Adeles.MulVec

/-!
# Change of variables on pairs of infinite and finite adelic vectors

The adelic vectors `𝔸^ι` are often written as pairs `K_∞^ι × 𝔸_f^ι` of an infinite and a finite
vector (`TauCeti.adelicVectorEquiv`), and an invertible adelic matrix as a pair `(a_∞, a_f)`
acting componentwise. Pushing an additive Haar measure on the pairs forward by `(a_∞, a_f)`
divides it by the idele norm of the idele `(det a_∞, det a_f)`, as for adelic vectors
(`MeasureTheory.Measure.map_mulVec_addHaar_adeleRing`).

## Main results

* `Matrix.GeneralLinearGroup.det_prodEquivGL_symm_adeleRing`: the determinant of the adelic
  matrix `(a_∞, a_f)` is the idele `(det a_∞, det a_f)`, over any Dedekind domain.
* `TauCeti.adelicVectorEquiv_symm_mulVec`: an adelic matrix `g` acts on the pairs by its
  components `(g_∞, g_f)`, over any Dedekind domain.
* `MeasureTheory.Measure.map_adelicMulVec_addHaar`: `ν ∘ (a_∞, a_f)⁻¹ = |det a|⁻¹ ν`.
* `MeasureTheory.Measure.integral_comp_adelicMulVec`:
  `∫ f(a_∞ x_∞, a_f x_f) dν(x) = |det a|⁻¹ ∫ f dν` for every `f`.

## References

The measure statement is the pair form of `New.volume_map_mulVec_adele` in
`src/Lib/Adelic/Adeles/IdeleModulus.lean`, and the integral form follows
`integral_comp_conjTranspose_mulVec` in `src/Lib/Weil/MixedModel/ThetaInvariance.lean`, of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open MeasureTheory NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing NNReal

namespace Matrix.GeneralLinearGroup

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype ι] [DecidableEq ι]

/-- The determinant of the adelic matrix with infinite component `a_∞` and finite component `a_f`
is the idele `(det a_∞, det a_f)`, over any Dedekind domain `R` with fraction field `K`. -/
@[simp]
theorem det_prodEquivGL_symm_adeleRing
    (a : GL ι (InfiniteAdeleRing K) × GL ι (FiniteAdeleRing R K)) :
    det ((TauCeti.prodEquivGL ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm a :
        GL ι (AdeleRing R K)) =
      IdeleGroup.ofInfiniteIdele R K (det a.1) * IdeleGroup.ofFiniteIdele R K (det a.2) := by
  -- The underlying matrix is the entrywise pairing of the components `a.1` and `a.2`.
  have h : ((TauCeti.prodEquivGL ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm a :
      Matrix ι ι (InfiniteAdeleRing K × FiniteAdeleRing R K)) =
        (prodRingEquiv ι (InfiniteAdeleRing K) (FiniteAdeleRing R K)).symm
          ((a.1 : Matrix ι ι (InfiniteAdeleRing K)), (a.2 : Matrix ι ι (FiniteAdeleRing R K))) := by
    ext i j <;> simp [TauCeti.coe_prodEquivGL_symm_apply]
  refine Units.ext ?_
  rw [val_det_apply, Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele]
  rw [h, det_prodRingEquiv_symm]
  simp [val_det_apply]

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {R K ι : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Fintype ι] [DecidableEq ι]

/-- Identifying adelic vectors with pairs of infinite and finite vectors, an adelic matrix `g`
acts by its infinite and finite components: `(g v)_∞ = g_∞ v_∞` and `(g v)_f = g_f v_f`. -/
theorem adelicVectorEquiv_symm_mulVec (g : GL ι (InfiniteAdeleRing K × FiniteAdeleRing R K))
    (v : ι → AdeleRing R K) :
    (adelicVectorEquiv R K ι).symm
        ((g : Matrix ι ι (InfiniteAdeleRing K × FiniteAdeleRing R K)) *ᵥ v) =
      Prod.map (((Units.map ((RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K)).mapMatrix
          (m := ι)) g : GL ι (InfiniteAdeleRing K)) : Matrix ι ι (InfiniteAdeleRing K)) *ᵥ ·)
        (((Units.map ((RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K)).mapMatrix
          (m := ι)) g : GL ι (FiniteAdeleRing R K)) : Matrix ι ι (FiniteAdeleRing R K)) *ᵥ ·)
        ((adelicVectorEquiv R K ι).symm v) := by
  have h₁ : ((adelicVectorEquiv R K ι).symm v).1 = Prod.fst ∘ v :=
    funext (adelicVectorEquiv_symm_apply_fst v)
  have h₂ : ((adelicVectorEquiv R K ι).symm v).2 = Prod.snd ∘ v :=
    funext (adelicVectorEquiv_symm_apply_snd v)
  -- Each component is `RingHom.map_mulVec` for the projection of `AdeleRing R K` onto it.
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simpa [h₁] using RingHom.map_mulVec (RingHom.fst (InfiniteAdeleRing K) (FiniteAdeleRing R K))
      (g : Matrix ι ι (InfiniteAdeleRing K × FiniteAdeleRing R K)) v i
  · simpa [h₂] using RingHom.map_mulVec (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeleRing R K))
      (g : Matrix ι ι (InfiniteAdeleRing K × FiniteAdeleRing R K)) v i

end TauCeti

namespace MeasureTheory.Measure

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- Pushing an additive Haar measure on `K_∞^ι × 𝔸_f^ι` forward by the componentwise action of
`(a_∞, a_f) ∈ GL_ι(K_∞) × GL_ι(𝔸_f)` divides it by the idele norm of `(det a_∞, det a_f)`. -/
theorem map_adelicMulVec_addHaar (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K])))
    [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K]) :
    ν.map (Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K]))) =
      (TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0)⁻¹ • ν := by
  -- The adelic action of `(a.1, a.2)` is `Prod.map (a.1 *ᵥ ·) (a.2 *ᵥ ·)`.
  have hA : ⇑(Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K]))) =
      Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) :=
    funext fun v ↦ by rw [Prod.adelicMulVec_apply, Prod.map_apply]
  set e := TauCeti.adelicVectorEquiv (𝓞 K) K ι
  set g := (TauCeti.prodEquivGL ι K∞ 𝔸ᶠ[K]).symm a with hg_def
  -- Transport the action of `g` on adelic vectors along `e`.
  have hcomp : Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) =
      e.symm ∘ ((g : Matrix ι ι (K∞ × 𝔸ᶠ[K])) *ᵥ ·) ∘ e := by
    ext1 v
    rw [Function.comp_apply, Function.comp_apply, TauCeti.adelicVectorEquiv_symm_mulVec,
      hg_def, TauCeti.unitsMap_fst_prodEquivGL_symm, TauCeti.unitsMap_snd_prodEquivGL_symm,
      e.symm_apply_apply]
  have hg : Measurable ((g : Matrix ι ι (K∞ × 𝔸ᶠ[K])) *ᵥ · : (ι → 𝔸[K]) → ι → 𝔸[K]) :=
    (continuous_const (y := (g : Matrix ι ι (K∞ × 𝔸ᶠ[K])))).matrix_mulVec continuous_id
      |>.measurable
  have hν : ν = (ν.map e).map e.symm := by
    rw [map_map (map_continuous e.symm).measurable (map_continuous e).measurable]
    simp
  rw [hA, hcomp, ← Function.comp_assoc,
    ← map_map ((map_continuous e.symm).measurable.comp hg) (map_continuous e).measurable,
    ← map_map (map_continuous e.symm).measurable hg,
    map_mulVec_addHaar_adeleRing (ν.map e) g, Measure.map_smul, ← hν, hg_def,
    GeneralLinearGroup.det_prodEquivGL_symm_adeleRing]
  exact (map_continuous e.symm).aemeasurable

/-- **Change of variables** on `K_∞^ι × 𝔸_f^ι`: for an additive Haar measure `ν`, any `f` and
`(a_∞, a_f) ∈ GL_ι(K_∞) × GL_ι(𝔸_f)`, `∫ f(a_∞ x_∞, a_f x_f) dν(x) = |(det a_∞, det a_f)|⁻¹ ∫ f dν`.
-/
theorem integral_comp_adelicMulVec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ν : Measure ((ι → K∞) × (ι → 𝔸ᶠ[K]))) [ν.IsAddHaarMeasure] (a : GL ι K∞ × GL ι 𝔸ᶠ[K])
    (f : (ι → K∞) × (ι → 𝔸ᶠ[K]) → F) :
    ∫ ξ, f (Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K])) ξ) ∂ν =
      ((TauCeti.GlobalNumberFields.ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (GeneralLinearGroup.det a.1) * IdeleGroup.ofFiniteIdele (𝓞 K) K
          (GeneralLinearGroup.det a.2)) : ℝ≥0) : ℝ)⁻¹ • ∫ ξ, f ξ ∂ν := by
  -- The adelic action of `a` is the homeomorphism `(a.1 • ·) × (a.2 • ·)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → K∞) × (ι → 𝔸ᶠ[K]) ≃ₜ (ι → K∞) × (ι → 𝔸ᶠ[K]),
      ⇑φ = Prod.adelicMulVec ((a.1 : Matrix ι ι K∞), (a.2 : Matrix ι ι 𝔸ᶠ[K])) := by
    refine ⟨(Homeomorph.smul a.1).prodCongr (Homeomorph.smul a.2), funext fun v ↦ ?_⟩
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.adelicMulVec_apply, Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd,
        Homeomorph.smul_apply, Units.smul_def, Matrix.smul_eq_mulVec]
  have h := φ.measurableEmbedding.integral_map (μ := ν) f
  rw [hφ, map_adelicMulVec_addHaar ν a, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv] at h
  exact h.symm

end MeasureTheory.Measure
