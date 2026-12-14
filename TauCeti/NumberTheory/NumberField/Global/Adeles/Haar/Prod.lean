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
vector (`TauCeti.adelicVectorEquiv`), and an invertible adelic matrix as a pair `(a_∞, a_f)`
acting componentwise. Pushing an additive Haar measure on the pairs forward by `(a_∞, a_f)`
divides it by the idele norm of the idele `(det a_∞, det a_f)`, as for adelic vectors
(`MeasureTheory.Measure.map_mulVec_addHaar_adeleRing`).

## Main results

* `Matrix.GeneralLinearGroup.map_fst_prodEquiv_symm`, `map_snd_prodEquiv_symm`: the components of
  the matrix over `R × S` with components `a.1` and `a.2`.
* `Matrix.GeneralLinearGroup.det_prodEquiv_symm_adeleRing`: the determinant of the adelic matrix
  `(a_∞, a_f)` is the idele `(det a_∞, det a_f)`.
* `TauCeti.adelicVectorEquiv_symm_mulVec`: `(a_∞, a_f)` acts on the pairs as the adelic matrix
  acts on adelic vectors.
* `MeasureTheory.Measure.map_prodMap_mulVec_addHaar`: `ν ∘ (a_∞, a_f)⁻¹ = |det a|⁻¹ ν`.
* `MeasureTheory.Measure.integral_comp_prodMap_mulVec`:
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

section Prod

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]

/-- The first component of the invertible matrix over `R × S` with components `a.1` and `a.2` is
`a.1`. -/
@[simp]
theorem map_fst_prodEquiv_symm (a : GL n R × GL n S) :
    map (RingHom.fst R S) ((prodEquiv n R S).symm a) = a.1 := by
  simpa only [prodEquiv_apply] using congrArg Prod.fst ((prodEquiv n R S).apply_symm_apply a)

/-- The second component of the invertible matrix over `R × S` with components `a.1` and `a.2` is
`a.2`. -/
@[simp]
theorem map_snd_prodEquiv_symm (a : GL n R × GL n S) :
    map (RingHom.snd R S) ((prodEquiv n R S).symm a) = a.2 := by
  simpa only [prodEquiv_apply] using congrArg Prod.snd ((prodEquiv n R S).apply_symm_apply a)

end Prod

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- The determinant of the adelic matrix with infinite component `a_∞` and finite component `a_f`
is the idele `(det a_∞, det a_f)`. -/
@[simp]
theorem det_prodEquiv_symm_adeleRing (a : GL ι K∞ × GL ι 𝔸ᶠ[K]) :
    det ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a : GL ι 𝔸[K]) =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K (det a.1) *
        IdeleGroup.ofFiniteIdele (𝓞 K) K (det a.2) := by
  -- The determinants of the components are those of `a.1` and `a.2`.
  have h₁ := congrArg Units.val
    (GeneralLinearGroup.map_det (f := RingHom.fst K∞ 𝔸ᶠ[K]) ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a))
  have h₂ := congrArg Units.val
    (GeneralLinearGroup.map_det (f := RingHom.snd K∞ 𝔸ᶠ[K]) ((prodEquiv ι K∞ 𝔸ᶠ[K]).symm a))
  rw [map_fst_prodEquiv_symm, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_fst] at h₁
  rw [map_snd_prodEquiv_symm, Units.coe_map, MonoidHom.coe_ofClass, RingHom.coe_snd] at h₂
  refine Units.ext (Prod.ext ?_ ?_) <;>
    rw [Units.val_mul, IdeleGroup.coe_ofInfiniteIdele, IdeleGroup.coe_ofFiniteIdele,
      Prod.mk_mul_mk, mul_one, one_mul]
  exacts [h₁.symm, h₂.symm]

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [DecidableEq ι]

/-- Identifying adelic vectors with pairs of infinite and finite vectors, an adelic matrix `g`
acts by its infinite and finite components: `(g v)_∞ = g_∞ v_∞` and `(g v)_f = g_f v_f`. -/
theorem adelicVectorEquiv_symm_mulVec (g : GL ι 𝔸[K]) (v : ι → 𝔸[K]) :
    (adelicVectorEquiv (𝓞 K) K ι).symm ((g : Matrix ι ι 𝔸[K]) *ᵥ v) =
      Prod.map ((GeneralLinearGroup.map (RingHom.fst K∞ 𝔸ᶠ[K]) g : Matrix ι ι K∞) *ᵥ ·)
        ((GeneralLinearGroup.map (RingHom.snd K∞ 𝔸ᶠ[K]) g : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·)
        ((adelicVectorEquiv (𝓞 K) K ι).symm v) := by
  have h₁ : ((adelicVectorEquiv (𝓞 K) K ι).symm v).1 = Prod.fst ∘ v :=
    funext (adelicVectorEquiv_symm_apply_fst v)
  have h₂ : ((adelicVectorEquiv (𝓞 K) K ι).symm v).2 = Prod.snd ∘ v :=
    funext (adelicVectorEquiv_symm_apply_snd v)
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [adelicVectorEquiv_symm_apply_fst, Prod.map_fst, h₁, GeneralLinearGroup.val_map_apply,
      ← RingHom.coe_fst, ← RingHom.map_mulVec]
  · rw [adelicVectorEquiv_symm_apply_snd, Prod.map_snd, h₂, GeneralLinearGroup.val_map_apply,
      ← RingHom.coe_snd, ← RingHom.map_mulVec]

end TauCeti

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
  set e := TauCeti.adelicVectorEquiv (𝓞 K) K ι
  set g : GL ι 𝔸[K] := (GeneralLinearGroup.prodEquiv ι K∞ 𝔸ᶠ[K]).symm a with hg_def
  -- Transport the action of `g` on adelic vectors along `e`.
  have hcomp : Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) =
      e.symm ∘ ((g : Matrix ι ι 𝔸[K]) *ᵥ ·) ∘ e := by
    ext1 v
    rw [Function.comp_apply, Function.comp_apply, TauCeti.adelicVectorEquiv_symm_mulVec,
      hg_def, GeneralLinearGroup.map_fst_prodEquiv_symm, GeneralLinearGroup.map_snd_prodEquiv_symm,
      e.symm_apply_apply]
  have hg : Measurable ((g : Matrix ι ι 𝔸[K]) *ᵥ ·) :=
    (continuous_const (y := (g : Matrix ι ι 𝔸[K]))).matrix_mulVec continuous_id |>.measurable
  have hν : ν = (ν.map e).map e.symm := by
    rw [map_map (map_continuous e.symm).measurable (map_continuous e).measurable]
    simp
  rw [hcomp, ← Function.comp_assoc,
    ← map_map ((map_continuous e.symm).measurable.comp hg) (map_continuous e).measurable,
    ← map_map (map_continuous e.symm).measurable hg,
    map_mulVec_addHaar_adeleRing, Measure.map_smul, ← hν, hg_def,
    GeneralLinearGroup.det_prodEquiv_symm_adeleRing]
  exact (map_continuous e.symm).aemeasurable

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
  -- The componentwise action of `a` is the homeomorphism `(a.1 • ·) × (a.2 • ·)`.
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → K∞) × (ι → 𝔸ᶠ[K]) ≃ₜ (ι → K∞) × (ι → 𝔸ᶠ[K]),
      ⇑φ = Prod.map ((a.1 : Matrix ι ι K∞) *ᵥ ·) ((a.2 : Matrix ι ι 𝔸ᶠ[K]) *ᵥ ·) := by
    refine ⟨(Homeomorph.smul a.1).prodCongr (Homeomorph.smul a.2), funext fun v ↦ ?_⟩
    refine Prod.ext ?_ ?_ <;>
      simp only [Homeomorph.coe_prodCongr, Prod.map_fst, Prod.map_snd, Homeomorph.smul_apply,
        Units.smul_def, Matrix.smul_eq_mulVec]
  have h := φ.measurableEmbedding.integral_map (μ := ν) f
  rw [hφ, map_prodMap_mulVec_addHaar ν a, integral_smul_nnreal_measure, NNReal.smul_def,
    NNReal.coe_inv] at h
  exact h.symm

end MeasureTheory.Measure
