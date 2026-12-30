/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Residual
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SMulRight

/-!
# The inner expression of the barotropic Euler equations

For a barotropic law `p(ρ)` the states are the pairs `U = (ρ, v)`. The two kernels of the symbol and
the inner expression are those of the full system for the pressure law `P(ρ, s) = p(ρ)` with the
entropy component dropped:

* `ℓ = (1, -(ρ / c) N)` spans the left kernel of the symbol at a future null covector, and
  `r = (1, -(c / ρ) N)` its kernel;
* the inner expression is `ℓ · ℰ = (B - c N · ∇) ρ + ρ (div v - c⁻¹ N · Bv)`.

Most proofs compare the barotropic objects with those of the full system. As for the full system,
the inner expression involves only derivatives along a sound-null hypersurface `C`, the remaining
equations determine the transverse derivative up to multiples of `r`, and classical solutions
satisfy the inner equation on `C`.

## Main declarations

* `TauCeti.CompressibleEuler.BarotropicEquationOfState.soundCovector`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.soundVector`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression`: the barotropic objects.
* `BarotropicEquationOfState.materialSymbol_apply_of_isFutureNullCovector`: the symbol at a future
  null covector.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.ker_materialSymbol` and
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.comp_materialSymbol_eq_zero_iff`: the two
  kernels.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression_congr`: the inner expression
  involves only the values of the derivative on `ker ζ`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression_eq_zero_iff` and
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.exists_sub_eq_smulRight_soundVector`: when
  the inner expression vanishes, the equations can be solved for the transverse derivative, uniquely
  modulo `r`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression_fderivWithin_eq` and
  `BarotropicEquationOfState.IsSolution.innerExpression_characteristicHypersurface`:
  the inner expression on a hypersurface, and the inner equation for classical solutions.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the barotropic Euler equations.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

namespace BarotropicEquationOfState

variable (e : BarotropicEquationOfState)

/-- The covector `ℓ = (1, -(ρ / c) N)` on the barotropic states, for a spatial vector `N`. It is the
restriction of the covector of the full system for the law `P(ρ, s) = p(ρ)` to the states of zero
entropy; see `soundCovector_apply` for the formula. -/
noncomputable def soundCovector (U : ℝ × EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n)) : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ :=
  e.toEquationOfState.soundCovector (withZeroEntropy n U) N ∘ₗ
    (withZeroEntropy n : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ)

/-- The formula `ℓ (r, y) = r - (ρ / c) ⟪N, y⟫`. -/
theorem soundCovector_apply (U : ℝ × EuclideanSpace ℝ (Fin n)) (N : EuclideanSpace ℝ (Fin n))
    (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.soundCovector U N Y = Y.1 - U.1 / e.soundSpeed U.1 * ⟪N, Y.2⟫ := by
  simp [soundCovector, EquationOfState.soundCovector_apply]

/-- The covector of the full system for the law `P(ρ, s) = p(ρ)` ignores the entropy component. -/
theorem soundCovector_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n)) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.toEquationOfState.soundCovector (U.1, U.2, s₀) N Y = e.soundCovector U N (Y.1, Y.2.1) := by
  simp only [EquationOfState.soundCovector_apply, soundCovector_apply,
    entropyDerivative_toEquationOfState, soundSpeed_toEquationOfState, zero_div, zero_mul,
    add_zero]

/-- The vector `r = (1, -(c / ρ) N)` of barotropic states, for a spatial vector `N`. -/
noncomputable def soundVector (U : ℝ × EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (1, (-(e.soundSpeed U.1 / U.1)) • N)

/-- The formula `r = (1, -(c / ρ) N)`. -/
theorem soundVector_def (U : ℝ × EuclideanSpace ℝ (Fin n)) (N : EuclideanSpace ℝ (Fin n)) :
    e.soundVector U N = (1, (-(e.soundSpeed U.1 / U.1)) • N) := (rfl)

/-- The vector `r` of the full system for the law `P(ρ, s) = p(ρ)` is the barotropic one. -/
theorem soundVector_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.soundVector (U.1, U.2, s₀) N = withZeroEntropy n (e.soundVector U N) := by
  simp only [EquationOfState.soundVector_def, soundVector_def, soundSpeed_toEquationOfState,
    withZeroEntropy_apply]

/-- The inner expression `ℓ · ℰ` of the barotropic system at the state `U` and the covector `ζ`: the
covector `ℓ = (1, -(ρ / c) N)` applied to the residual, with `N` the wave normal of `ζ`. -/
noncomputable def innerExpression (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ :=
  e.soundCovector U (waveNormal ζ) ∘ₗ e.residual U

/-- The barotropic inner expression is `ℓ` applied to the residual. -/
theorem innerExpression_apply (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.innerExpression U ζ A = e.soundCovector U (waveNormal ζ) (e.residual U A) := (rfl)

/-- The inner expression of the full system for the law `P(ρ, s) = p(ρ)`, at derivatives of zero
entropy component, is the barotropic one. -/
theorem innerExpression_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.innerExpression (U.1, U.2, s₀) ζ ((withZeroEntropy n).comp A) =
      e.innerExpression U ζ A := by
  rw [EquationOfState.innerExpression_apply, residual_toEquationOfState,
    soundCovector_toEquationOfState, withZeroEntropy_apply, innerExpression_apply]

/-- The barotropic inner expression does not change when the covector is multiplied by a positive
number. -/
theorem innerExpression_smul_of_pos {a : ℝ} (ha : 0 < a) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression U (a • ζ) = e.innerExpression U ζ :=
  LinearMap.ext fun A ↦ by
    rw [innerExpression_apply, innerExpression_apply, waveNormal_smul_of_pos ha]

variable {e} {U : ℝ × EuclideanSpace ℝ (Fin n)} {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}

/-- An admissible density is admissible for the full law at every entropy. -/
private theorem mk_mem_domain (hU : U.1 ∈ e.domain) (s₀ : ℝ) :
    (((U.1, U.2, s₀) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ).1,
      ((U.1, U.2, s₀) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ).2.2) ∈ e.toEquationOfState.domain := by
  rw [toEquationOfState_domain]
  exact ⟨hU, mem_univ _⟩

/-- Future null covectors are the same for a barotropic law and for the full law. -/
private theorem isFutureNullCovector_toEquationOfState
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ) (s₀ : ℝ) :
    IsFutureNullCovector (e.toEquationOfState.soundSpeed
      (((U.1, U.2, s₀) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ).1,
        ((U.1, U.2, s₀) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ).2.2),
      ((U.1, U.2, s₀) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ).2.1) ζ := by
  rw [soundSpeed_toEquationOfState]
  exact hζ

/-- At a future null covector the barotropic symbol is `|ζ'|` times the map
`(r, y) ↦ (c r + ρ ⟪N, y⟫, c y + ρ⁻¹ p'(ρ) r N)`. -/
theorem materialSymbol_apply_of_isFutureNullCovector
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialSymbol U ζ Y = ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ •
      (e.soundSpeed U.1 * Y.1 + U.1 * ⟪waveNormal ζ, Y.2⟫,
        e.soundSpeed U.1 • Y.2 + ((U.1)⁻¹ * (deriv e.pressure U.1 * Y.1)) • waveNormal ζ) := by
  refine withZeroEntropy_injective ?_
  rw [← materialSymbol_toEquationOfState e 0,
    EquationOfState.materialSymbol_apply_of_isFutureNullCovector (U := (U.1, U.2, 0))
      (isFutureNullCovector_toEquationOfState hζ 0), map_smul]
  simp [EquationOfState.pressureVariation_def]

/-- **The kernel of the barotropic symbol on the sound sheet** is spanned by
`r = (1, -(c / ρ) N)`. -/
theorem ker_materialSymbol (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ) :
    LinearMap.ker (e.materialSymbol U ζ) =
      Submodule.span ℝ {e.soundVector U (waveNormal ζ)} := by
  have hker := EquationOfState.ker_materialSymbol (U := (U.1, U.2, 0)) (mk_mem_domain hU 0)
    (isFutureNullCovector_toEquationOfState hζ 0)
  ext Y
  have h := SetLike.ext_iff.1 hker (withZeroEntropy n Y)
  rw [LinearMap.mem_ker, materialSymbol_toEquationOfState, Submodule.mem_span_singleton,
    soundVector_toEquationOfState] at h
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hY
    obtain ⟨a, ha⟩ := h.1 (by rw [hY, map_zero])
    refine ⟨a, withZeroEntropy_injective ?_⟩
    rw [map_smul]
    exact ha
  · rintro ⟨a, rfl⟩
    refine withZeroEntropy_injective ?_
    rw [map_zero]
    exact h.2 ⟨a, (map_smul (withZeroEntropy n) a _).symm⟩

/-- **The left kernel of the barotropic symbol on the sound sheet** is spanned by
`ℓ = (1, -(ρ / c) N)`. -/
theorem comp_materialSymbol_eq_zero_iff (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ)
    {l : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ} :
    l ∘ₗ e.materialSymbol U ζ = 0 ↔ l ∈ Submodule.span ℝ {e.soundCovector U (waveNormal ζ)} := by
  have hU' := mk_mem_domain hU 0
  have hζ' := isFutureNullCovector_toEquationOfState hζ 0
  constructor
  · intro h
    -- Extend the functional to the states of the full system by ignoring the entropy component.
    let d : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) := dropEntropy n
    have hσ (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
        d (e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ Y) =
          e.materialSymbol U ζ (Y.1, Y.2.1) := by
      rw [EquationOfState.materialSymbol_apply_of_isFutureNullCovector (U := (U.1, U.2, 0)) hζ',
        materialSymbol_apply_of_isFutureNullCovector hζ, map_smul]
      simp [d, EquationOfState.pressureVariation_def]
    have hl : (l ∘ₗ d) ∘ₗ e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ = 0 := by
      refine LinearMap.ext fun Y ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hσ]
      exact LinearMap.congr_fun h (Y.1, Y.2.1)
    rw [EquationOfState.comp_materialSymbol_eq_zero_iff (U := (U.1, U.2, 0)) hU' hζ',
      Submodule.mem_span_singleton] at hl
    obtain ⟨a, ha⟩ := hl
    refine Submodule.mem_span_singleton.2 ⟨a, LinearMap.ext fun Y ↦ ?_⟩
    have hY := LinearMap.congr_fun ha (Y.1, Y.2, 0)
    rw [LinearMap.smul_apply, soundCovector_toEquationOfState] at hY
    simpa only [d, LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      dropEntropy_apply] using hY
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    refine LinearMap.ext fun Y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.zero_apply]
    have hY := EquationOfState.soundCovector_materialSymbol (U := (U.1, U.2, 0)) hU' hζ'
      (withZeroEntropy n Y)
    rw [materialSymbol_toEquationOfState, soundCovector_toEquationOfState,
      withZeroEntropy_apply] at hY
    exact smul_eq_zero_of_right a hY

/-- **Formula for the barotropic inner expression**,
`(B - c N · ∇) ρ + ρ (div v - c⁻¹ ⟪N, Bv⟫)`. -/
theorem innerExpression_eq (hU : U.1 ∈ e.domain) (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.innerExpression U ζ A = (A (1, U.2 - e.soundSpeed U.1 • waveNormal ζ)).1 +
      U.1 * (∑ i, (A (0, EuclideanSpace.single i 1)).2 i -
        (e.soundSpeed U.1)⁻¹ * ⟪waveNormal ζ, (A (1, U.2)).2⟫) := by
  rw [← innerExpression_toEquationOfState e 0, EquationOfState.innerExpression_eq
    (U := (U.1, U.2, 0)) (mk_mem_domain hU 0)]
  simp only [entropyDerivative_toEquationOfState, soundSpeed_toEquationOfState,
    ContinuousLinearMap.comp_apply, withZeroEntropy_apply, zero_div, zero_mul, add_zero]

/-- **The barotropic inner expression involves only tangential derivatives.** At a future null
covector `ζ`, two derivatives which agree on `ker ζ` have the same inner expression. -/
theorem innerExpression_congr (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ)
    {A A' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
    (h : ∀ w, ζ w = 0 → A w = A' w) : e.innerExpression U ζ A = e.innerExpression U ζ A' := by
  rw [← innerExpression_toEquationOfState e 0, ← innerExpression_toEquationOfState e 0]
  refine EquationOfState.innerExpression_congr (U := (U.1, U.2, 0)) (mk_mem_domain hU 0)
    (isFutureNullCovector_toEquationOfState hζ 0) fun w hw ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h w hw]

/-- The barotropic inner expression vanishes on derivatives `ζ ⊗ Y`, which are the transverse
ones. -/
theorem innerExpression_smulRight (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.innerExpression U ζ (ζ.smulRight Y) = 0 := by
  rw [← innerExpression_toEquationOfState e 0, ContinuousLinearMap.comp_smulRight]
  exact EquationOfState.innerExpression_smulRight (U := (U.1, U.2, 0)) (mk_mem_domain hU 0)
    (isFutureNullCovector_toEquationOfState hζ 0) _

/-- **The inner equation is the solvability condition for the transverse derivative.** At a future
null covector `ζ`, the barotropic inner expression of `A` vanishes exactly when `A + ζ ⊗ Y` has zero
residual for some `Y`. By `exists_sub_eq_smulRight_soundVector` such a `Y` is unique up to multiples
of `r`. -/
theorem innerExpression_eq_zero_iff (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ)
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)} :
    e.innerExpression U ζ A = 0 ↔ ∃ Y, e.residual U (A + ζ.smulRight Y) = 0 := by
  constructor
  · intro h
    rw [← innerExpression_toEquationOfState e 0, EquationOfState.innerExpression_eq_zero_iff
      (U := (U.1, U.2, 0)) (mk_mem_domain hU 0) (isFutureNullCovector_toEquationOfState hζ 0)] at h
    obtain ⟨Y, hY⟩ := h
    -- The entropy equation reads `ζ (1, v) σ = 0`, so the entropy component `σ` of `Y` vanishes.
    have hσ : Y.2.2 = 0 := by
      have h₂ := congrArg (fun Z : ℝ × EuclideanSpace ℝ (Fin n) × ℝ ↦ Z.2.2) hY
      simp only [EquationOfState.residual_apply, add_apply, ContinuousLinearMap.comp_apply,
        withZeroEntropy_apply, ContinuousLinearMap.smulRight_apply, Prod.snd_add, Prod.smul_snd,
        zero_add, smul_eq_mul, Prod.snd_zero] at h₂
      exact (mul_eq_zero.1 h₂).resolve_left (hζ.apply_pos (e.soundSpeed_pos hU)).ne'
    have hY' : Y = withZeroEntropy n (Y.1, Y.2.1) := by
      rw [withZeroEntropy_apply, ← hσ]
    refine ⟨(Y.1, Y.2.1), withZeroEntropy_injective ?_⟩
    rw [← residual_toEquationOfState e 0, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_smulRight, ← hY', map_zero, hY]
  · rintro ⟨Y, hY⟩
    have h : e.innerExpression U ζ (A + ζ.smulRight Y) = 0 := by
      rw [innerExpression_apply, hY, map_zero]
    rwa [map_add, innerExpression_smulRight hU hζ, add_zero] at h

/-- **The transverse derivative is unique modulo `r`.** Two derivatives of equal barotropic
residual, for instance of zero residual, which agree on the kernel of a future null covector `ζ`
differ by `ζ ⊗ (a r)`, where `r = (1, -(c / ρ) N)`. -/
theorem exists_sub_eq_smulRight_soundVector (hU : U.1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed U.1, U.2) ζ)
    {A A' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
    (hres : e.residual U A = e.residual U A') (h : ∀ w, ζ w = 0 → A w = A' w) :
    ∃ a : ℝ, A - A' = ζ.smulRight (a • e.soundVector U (waveNormal ζ)) := by
  obtain ⟨Y, hker, hY⟩ :=
    ContinuousLinearMap.exists_sub_eq_smulRight_of_map_eq (e.residual U) hres h
  rw [← materialSymbol_apply, ← LinearMap.mem_ker, ker_materialSymbol hU hζ,
    Submodule.mem_span_singleton] at hker
  obtain ⟨a, rfl⟩ := hker
  exact ⟨a, hY⟩

/-! ### The barotropic inner equation on a hypersurface -/

section Solution

variable {t₀ : ℝ} {W D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ × EuclideanSpace ℝ (Fin n)}
  {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}

/-- At every point of the domain of a classical barotropic solution, the inner expression of its
derivative vanishes for every covector. -/
theorem IsSolution.innerExpression_eq_zero (h : e.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression (U q) ζ (fderivWithin ℝ U D q) = 0 := by
  rw [innerExpression_apply, h.residual_eq_zero hq, map_zero]

/-- **The barotropic inner expression is defined on the hypersurface alone.** Where `dφ` is future
null, the inner expression of the derivative of `U` within the hypersurface is that of every other
derivative of `U` within the hypersurface. -/
theorem innerExpression_fderivWithin_eq (hW : IsOpen W)
    (hφ : ContDiffOn ℝ 1 φ W) (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hU : (U p).1 ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U p).1, (U p).2) (fderiv ℝ φ p))
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)}
    (hA : HasFDerivWithinAt U A (characteristicHypersurface t₀ W φ) p) :
    e.innerExpression (U p) (fderiv ℝ φ p)
        (fderivWithin ℝ U (characteristicHypersurface t₀ W φ) p) =
      e.innerExpression (U p) (fderiv ℝ φ p) A :=
  innerExpression_congr hU hζ fun _ hw ↦
    apply_eq_of_hasFDerivWithinAt_characteristicHypersurface hW hφ hp hζ.comp_inr_ne_zero
      hA.differentiableWithinAt.hasFDerivWithinAt hA hw

/-- **The barotropic inner equation holds on sound-null hypersurfaces.** Let `U` be a classical
barotropic solution on a set `D` containing the hypersurface. At every point where `dφ` is future
null for the sound cone of `U`, the inner expression of `U` along the hypersurface vanishes. -/
theorem IsSolution.innerExpression_characteristicHypersurface (h : e.IsSolution D U)
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W) (hD : characteristicHypersurface t₀ W φ ⊆ D)
    (hp : p ∈ characteristicHypersurface t₀ W φ)
    (hζ : IsFutureNullCovector (e.soundSpeed (U p).1, (U p).2) (fderiv ℝ φ p)) :
    e.innerExpression (U p) (fderiv ℝ φ p)
      (fderivWithin ℝ U (characteristicHypersurface t₀ W φ) p) = 0 := by
  have hd : HasFDerivWithinAt (fun q ↦ ((U q).1, (U q).2, (0 : ℝ))) ((withZeroEntropy n).comp
      (fderivWithin ℝ U (characteristicHypersurface t₀ W φ) p))
      (characteristicHypersurface t₀ W φ) p := by
    simpa only [Function.comp_def, withZeroEntropy_apply] using
      (withZeroEntropy n).hasFDerivAt.comp_hasFDerivWithinAt p
        ((h.contDiffOn.differentiableOn one_ne_zero p (hD hp)).mono hD).hasFDerivWithinAt
  have hζ' := isFutureNullCovector_toEquationOfState hζ 0
  rw [← innerExpression_toEquationOfState e 0, ← EquationOfState.innerExpression_fderivWithin_eq
    (U := fun q ↦ ((U q).1, (U q).2, 0)) hW hφ hp (mk_mem_domain (h.mem_domain p (hD hp)) 0) hζ' hd]
  exact ((isSolution_toEquationOfState_iff 0).2 h).innerExpression_characteristicHypersurface
    hW hφ hD hp (by rwa [EquationOfState.acousticalCone_apply])

end Solution

end BarotropicEquationOfState

end TauCeti.CompressibleEuler
