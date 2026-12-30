/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.Basic
public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.InnerExpression
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The inner expression of the barotropic Euler equations

For a barotropic law `p(ρ)` the states are the pairs `U = (ρ, v)`. The residual of the system in
material form, the symbol, its two kernels and the inner expression are those of the full system for
the pressure law `P(ρ, s) = p(ρ)` with the entropy component dropped:

* `ℓ = (1, -(ρ / c) N)` spans the left kernel of the symbol at a future null covector, and
  `r = (1, -(c / ρ) N)` its kernel;
* the inner expression is `ℓ · ℰ = (B - c N · ∇) ρ + ρ (div v - c⁻¹ N · Bv)`.

The proofs compare the barotropic objects with those of the full system.

## Main declarations

* `TauCeti.CompressibleEuler.BarotropicEquationOfState.residual`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.materialSymbol`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.soundCovector`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.soundVector`,
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression`: the barotropic objects.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.ker_materialSymbol` and
  `TauCeti.CompressibleEuler.BarotropicEquationOfState.comp_materialSymbol_eq_zero_iff`: the two
  kernels.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.innerExpression_congr`: the inner expression
  involves only the values of the derivative on `ker ζ`.
* `TauCeti.CompressibleEuler.BarotropicEquationOfState.IsSolution.innerExpression_eq_zero`: it
  vanishes along classical solutions.

## References

* D. Christodoulou and S. Miao, *Compressible Flow and Euler's Equations*, Surveys of Modern
  Mathematics 9, 2014, arXiv:1212.2867: the barotropic Euler equations.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

/-- The inclusion `(ρ, v) ↦ (ρ, v, 0)` of the barotropic states in the states of the full
system. -/
noncomputable def withZeroEntropy (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).prod 0)

/-- The formula for the inclusion of the barotropic states. -/
@[simp]
theorem withZeroEntropy_apply (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    withZeroEntropy n Y = (Y.1, Y.2, 0) := (rfl)

/-- The inclusion of the barotropic states is injective. -/
theorem withZeroEntropy_injective : Function.Injective (withZeroEntropy n) := by
  intro Y Z h
  rw [withZeroEntropy_apply, withZeroEntropy_apply, Prod.mk.injEq, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2.1

namespace BarotropicEquationOfState

variable (e : BarotropicEquationOfState)

/-- The residual `(Bρ + ρ div v, Bv + ρ⁻¹ p'(ρ) ∇ρ)` of the barotropic system in material form at a
state `U = (ρ, v)`, as a linear function of the derivative `A` of the field. -/
noncomputable def residual (U : ℝ × EuclideanSpace ℝ (Fin n)) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ]
      ℝ × EuclideanSpace ℝ (Fin n) where
  toFun A := ((A (1, U.2)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2 i,
    (A (1, U.2)).2 + ∑ i, (deriv e.pressure U.1 * (A (0, EuclideanSpace.single i 1)).1 / U.1) •
      EuclideanSpace.single i 1)
  map_add' A A' := by
    refine Prod.ext ?_ ?_
    · simp only [add_apply, Prod.fst_add, Prod.snd_add, PiLp.add_apply, Finset.sum_add_distrib]
      ring
    · simp only [add_apply, Prod.fst_add, Prod.snd_add, mul_add, add_div, add_smul,
        Finset.sum_add_distrib]
      abel
  map_smul' a A := by
    refine Prod.ext ?_ ?_
    · simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, ← Finset.mul_sum]
      ring
    · simp only [smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add,
        Finset.smul_sum, smul_smul, RingHom.id_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      ring

/-- The formula for the barotropic residual. -/
theorem residual_apply (U : ℝ × EuclideanSpace ℝ (Fin n))
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.residual U A =
      ((A (1, U.2)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2 i,
        (A (1, U.2)).2 + ∑ i,
          (deriv e.pressure U.1 * (A (0, EuclideanSpace.single i 1)).1 / U.1) •
            EuclideanSpace.single i 1) := (rfl)

/-- The residual of the full system for the law `P(ρ, s) = p(ρ)`, at derivatives of zero entropy
component, is the barotropic residual. -/
theorem residual_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.residual (U.1, U.2, s₀) ((withZeroEntropy n).comp A) =
      withZeroEntropy n (e.residual U A) := by
  simp only [EquationOfState.residual_apply, residual_apply,
    EquationOfState.pressureVariation_def, densityDerivative_toEquationOfState,
    entropyDerivative_toEquationOfState, ContinuousLinearMap.comp_apply, withZeroEntropy_apply,
    zero_mul, add_zero]

/-- The symbol of the barotropic system in material form at the state `U` and the covector `ζ`: the
residual of the derivative `ζ ⊗ Y`, as a linear function of `Y`. -/
noncomputable def materialSymbol (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) where
  toFun Y := e.residual U (ζ.smulRight Y)
  map_add' Y Z := by
    rw [← map_add]
    exact congrArg (e.residual U) (ContinuousLinearMap.ext fun x ↦ smul_add (ζ x) Y Z)
  map_smul' a Y := by
    rw [RingHom.id_apply, ← map_smul]
    exact congrArg (e.residual U) (ContinuousLinearMap.ext fun x ↦ smul_comm (ζ x) a Y)

/-- The barotropic symbol is the residual of the derivative `ζ ⊗ Y`. -/
theorem materialSymbol_apply (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.materialSymbol U ζ Y = e.residual U (ζ.smulRight Y) := (rfl)

/-- On states of zero entropy component, the symbol of the full system for the law `P(ρ, s) = p(ρ)`
is the barotropic symbol. -/
theorem materialSymbol_toEquationOfState (s₀ : ℝ) (U : ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.toEquationOfState.materialSymbol (U.1, U.2, s₀) ζ (withZeroEntropy n Y) =
      withZeroEntropy n (e.materialSymbol U ζ Y) := by
  have h : ζ.smulRight (withZeroEntropy n Y) = (withZeroEntropy n).comp (ζ.smulRight Y) :=
    ContinuousLinearMap.ext fun x ↦ ((withZeroEntropy n).map_smul (ζ x) Y).symm
  rw [EquationOfState.materialSymbol_apply, h, residual_toEquationOfState, materialSymbol_apply]

/-- The covector `ℓ = (1, -(ρ / c) N)` on the barotropic states, for a spatial vector `N`. -/
noncomputable def soundCovector (U : ℝ × EuclideanSpace ℝ (Fin n))
    (N : EuclideanSpace ℝ (Fin n)) : (ℝ × EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] ℝ where
  toFun Y := Y.1 - U.1 / e.soundSpeed U.1 * ⟪N, Y.2⟫
  map_add' Y Z := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  map_smul' a Y := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

/-- The formula `ℓ (r, y) = r - (ρ / c) ⟪N, y⟫`. -/
theorem soundCovector_apply (U : ℝ × EuclideanSpace ℝ (Fin n)) (N : EuclideanSpace ℝ (Fin n))
    (Y : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.soundCovector U N Y = Y.1 - U.1 / e.soundSpeed U.1 * ⟪N, Y.2⟫ := (rfl)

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
    let d : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
      (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).prod
        (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ ∘ₗ
          LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n) × ℝ))
    have hd (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : d Y = (Y.1, Y.2.1) := rfl
    have hσ (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
        d (e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ Y) =
          e.materialSymbol U ζ (Y.1, Y.2.1) := by
      have h₁ : d (e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ Y) =
          d (e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ
            (withZeroEntropy n (Y.1, Y.2.1))) := by
        rw [EquationOfState.materialSymbol_apply_of_isFutureNullCovector (U := (U.1, U.2, 0)) hζ' Y,
          EquationOfState.materialSymbol_apply_of_isFutureNullCovector (U := (U.1, U.2, 0)) hζ'
            (withZeroEntropy n (Y.1, Y.2.1)), map_smul, map_smul, hd, hd]
        simp only [EquationOfState.pressureVariation_def, entropyDerivative_toEquationOfState,
          withZeroEntropy_apply, zero_mul]
      rw [h₁, materialSymbol_toEquationOfState, hd, withZeroEntropy_apply]
    have hl : (l ∘ₗ d) ∘ₗ e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ = 0 := by
      refine LinearMap.ext fun Y ↦ ?_
      change l (d (e.toEquationOfState.materialSymbol (U.1, U.2, 0) ζ Y)) = 0
      rw [hσ]
      exact LinearMap.congr_fun h (Y.1, Y.2.1)
    rw [EquationOfState.comp_materialSymbol_eq_zero_iff (U := (U.1, U.2, 0)) hU' hζ',
      Submodule.mem_span_singleton] at hl
    obtain ⟨a, ha⟩ := hl
    refine Submodule.mem_span_singleton.2 ⟨a, LinearMap.ext fun Y ↦ ?_⟩
    have hY := LinearMap.congr_fun ha (Y.1, Y.2, 0)
    rw [LinearMap.smul_apply, soundCovector_toEquationOfState] at hY
    exact hY
  · intro h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    refine LinearMap.ext fun Y ↦ ?_
    change a * e.soundCovector U (waveNormal ζ) (e.materialSymbol U ζ Y) = 0
    have hY := EquationOfState.soundCovector_materialSymbol (U := (U.1, U.2, 0)) hU' hζ'
      (withZeroEntropy n Y)
    rw [materialSymbol_toEquationOfState, soundCovector_toEquationOfState,
      withZeroEntropy_apply] at hY
    exact mul_eq_zero_of_right a hY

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

/-- At every point of the domain of a classical barotropic solution, the inner expression of its
derivative vanishes for every covector. -/
theorem IsSolution.innerExpression_eq_zero {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)} (h : e.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression (U q) ζ (fderivWithin ℝ U D q) = 0 := by
  have hA : fderivWithin ℝ (fun q ↦ ((U q).1, (U q).2, (0 : ℝ))) D q =
      (withZeroEntropy n).comp (fderivWithin ℝ U D q) :=
    ContinuousLinearMap.ext fun w ↦ fderivWithin_prodMk_const_apply (h.uniqueDiffOn q hq)
      (h.contDiffOn.differentiableOn one_ne_zero q hq) 0 w
  have h₀ := ((isSolution_toEquationOfState_iff 0).2 h).innerExpression_eq_zero hq ζ
  rw [hA] at h₀
  rw [← innerExpression_toEquationOfState e 0]
  exact h₀

end BarotropicEquationOfState

end TauCeti.CompressibleEuler
