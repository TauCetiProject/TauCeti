/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.NullCovector
public import TauCeti.Analysis.PDE.CompressibleEuler.Residual
import TauCeti.Algebra.GroupWithZero.Action.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.LinearMap
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SMulRight

/-!
# The inner expression of the compressible Euler equations

Let `U = (ρ, v, s)` be an admissible state with sound speed `c`, write `P_s = ∂_sP`, and let `ζ` be
a future null covector: `ζ' ≠ 0` and `ζ (1, v) = c |ζ'|`. With `N = ζ' / |ζ'|` the wave normal, the
symbol `σ(U; ζ)` of the compressible Euler system in material form has

* left kernel spanned by `ℓ = (1, -(ρ / c) N, P_s / c²)`,
* kernel spanned by `r = (1, -(c / ρ) N, 0)`.

The *inner expression* is the combination `ℓ · ℰ` of the equations, where `ℰ` is the residual:

    ℓ · ℰ = (B - c N · ∇) ρ + ρ (div v - c⁻¹ N · Bv) + (P_s / c²) (B - c N · ∇) s.

Because `ℓ` annihilates the symbol, the inner expression depends on the derivative of the field only
through its values on `ker ζ`. On a hypersurface with conormal `ζ` it is therefore a function of the
restriction of the field to the hypersurface. The remaining equations determine the transverse
derivative of the field up to multiples of `r`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.soundCovector`,
  `TauCeti.CompressibleEuler.EquationOfState.soundVector`: `ℓ` and `r`.
* `TauCeti.CompressibleEuler.EquationOfState.continuousOn_soundCovector`,
  `TauCeti.CompressibleEuler.EquationOfState.contDiffWithinAt_soundVector`: their regularity along
  families of states and covectors.
* `TauCeti.CompressibleEuler.EquationOfState.comp_materialSymbol_eq_zero_iff` and
  `TauCeti.CompressibleEuler.EquationOfState.ker_materialSymbol`: the two kernels, and
  `TauCeti.CompressibleEuler.EquationOfState.materialSymbol_eq_zero_iff` for the second one.
* `TauCeti.CompressibleEuler.EquationOfState.innerExpression`: the inner expression, with the
  formula `TauCeti.CompressibleEuler.EquationOfState.innerExpression_eq`.
* `TauCeti.CompressibleEuler.EquationOfState.innerExpression_congr`: it only involves the values of
  the derivative on `ker ζ`.
* `TauCeti.CompressibleEuler.EquationOfState.innerExpression_smulRight_soundVector`: on the
  derivative `η ⊗ r` it is twice the value of `η` on the null generator.
* `TauCeti.CompressibleEuler.EquationOfState.innerExpression_eq_zero_iff` and
  `TauCeti.CompressibleEuler.EquationOfState.exists_sub_eq_smulRight_soundVector`: when the inner
  expression vanishes, the equations can be solved for the transverse derivative, uniquely modulo
  `r`.

## References

* A. D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427, 1990.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308.
-/

public section

open Set
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

variable {n : ℕ}

namespace EquationOfState

variable (e : EquationOfState)

/-! ### The covector and the vector of the sound sheet -/

/-- The covector `ℓ = (1, -(ρ / c) N, P_s / c²)` on the space of states, for a spatial vector `N`.
When `N` is the wave normal of a future null covector `ζ`, it spans the left kernel of the symbol at
`ζ`. -/
noncomputable def soundCovector (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (N : EuclideanSpace ℝ (Fin n)) : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ where
  toFun Y := Y.1 - U.1 / e.soundSpeed (U.1, U.2.2) * ⟪N, Y.2.1⟫ +
    e.entropyDerivative (U.1, U.2.2) / e.soundSpeed (U.1, U.2.2) ^ 2 * Y.2.2
  map_add' Y Z := by
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  map_smul' a Y := by
    simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

/-- The formula `ℓ (r, y, σ) = r - (ρ / c) ⟪N, y⟫ + (P_s / c²) σ`. -/
theorem soundCovector_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (N : EuclideanSpace ℝ (Fin n)) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.soundCovector U N Y = Y.1 - U.1 / e.soundSpeed (U.1, U.2.2) * ⟪N, Y.2.1⟫ +
      e.entropyDerivative (U.1, U.2.2) / e.soundSpeed (U.1, U.2.2) ^ 2 * Y.2.2 := (rfl)

/-- The vector `r = (1, -(c / ρ) N, 0)` of states, for a spatial vector `N`. When `N` is the wave
normal of a future null covector `ζ`, it spans the kernel of the symbol at `ζ`. -/
noncomputable def soundVector (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (N : EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
  (1, (-(e.soundSpeed (U.1, U.2.2) / U.1)) • N, 0)

/-- The formula `r = (1, -(c / ρ) N, 0)`. -/
theorem soundVector_def (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) (N : EuclideanSpace ℝ (Fin n)) :
    e.soundVector U N = (1, (-(e.soundSpeed (U.1, U.2.2) / U.1)) • N, 0) := (rfl)

section Regularity

variable {e} {T : Type*} {U : T → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {ζ : T → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}

/-- Applying `ℓ`, for continuous families of admissible states and of covectors with nonzero spatial
parts, to a continuous family of states gives a continuous function. -/
theorem continuousOn_soundCovector [TopologicalSpace T] {t : Set T}
    {X : T → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hU : ContinuousOn U t)
    (hmU : ∀ q ∈ t, ((U q).1, (U q).2.2) ∈ e.domain) (hζ : ContinuousOn ζ t)
    (hne : ∀ q ∈ t, (ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (hX : ContinuousOn X t) :
    ContinuousOn (fun q ↦ e.soundCovector (U q) (waveNormal (ζ q)) (X q)) t := by
  have hc := hU.soundSpeed hmU
  have hc₀ (q) (hq : q ∈ t) : e.soundSpeed ((U q).1, (U q).2.2) ≠ 0 :=
    (e.soundSpeed_pos (hmU q hq)).ne'
  have hS := e.contDiffOn_entropyDerivative.continuousOn.comp (hU.fst.prodMk hU.snd.snd) hmU
  simp only [soundCovector_apply]
  exact (hX.fst.sub ((hU.fst.div hc hc₀).mul ((hζ.waveNormal hne).inner (𝕜 := ℝ) hX.snd.fst))).add
    ((hS.div (hc.pow 2) fun q hq ↦ pow_ne_zero 2 (hc₀ q hq)).mul hX.snd.snd)

variable [NormedAddCommGroup T] [NormedSpace ℝ T] {D : Set T} {p : T}

/-- The vector `r` of a differentiable family of admissible states, for the wave normals of a
differentiable family of covectors with nonzero spatial parts, is differentiable. -/
theorem differentiableWithinAt_soundVector (hU : DifferentiableWithinAt ℝ U D p)
    (hmU : ((U p).1, (U p).2.2) ∈ e.domain) (hζ : DifferentiableWithinAt ℝ ζ D p)
    (hne : (ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    DifferentiableWithinAt ℝ (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p := by
  have hc : DifferentiableWithinAt ℝ (fun q ↦ e.soundSpeed ((U q).1, (U q).2.2)) D p :=
    (e.differentiableAt_soundSpeed hmU).comp_differentiableWithinAt p (hU.fst.prodMk hU.snd.snd)
  have hN : DifferentiableWithinAt ℝ (fun q ↦ waveNormal (ζ q)) D p :=
    ((contDiffAt_waveNormal (n := 1) hne).differentiableAt one_ne_zero).comp_differentiableWithinAt
      p hζ
  simp only [soundVector_def, div_eq_mul_inv]
  exact (differentiableWithinAt_const _).prodMk
    (((hc.fun_mul (hU.fst.fun_inv (e.domain_subset hmU).1.ne')).fun_neg.fun_smul hN).prodMk
      (differentiableWithinAt_const _))

/-- The vector `r` is a `C^m` function of a `C^m` family of admissible states and a `C^m` family of
covectors with nonzero spatial parts. -/
theorem contDiffWithinAt_soundVector {m : ℕ∞} (hU : ContDiffWithinAt ℝ m U D p)
    (hmU : ((U p).1, (U p).2.2) ∈ e.domain) (hζ : ContDiffWithinAt ℝ m ζ D p)
    (hne : (ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ContDiffWithinAt ℝ m (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p := by
  have hc : ContDiffWithinAt ℝ m (fun q ↦ e.soundSpeed ((U q).1, (U q).2.2)) D p :=
    ((e.contDiffOn_soundSpeed.contDiffAt (e.isOpen_domain.mem_nhds hmU)).of_le
      (by exact_mod_cast le_top)).comp_contDiffWithinAt p (hU.fst.prodMk hU.snd.snd)
  have hN : ContDiffWithinAt ℝ m (fun q ↦ waveNormal (ζ q)) D p :=
    (contDiffAt_waveNormal hne).comp_contDiffWithinAt p hζ
  simp only [soundVector_def]
  exact contDiffWithinAt_const.prodMk
    (((hc.div hU.fst (e.domain_subset hmU).1.ne').neg.smul hN).prodMk contDiffWithinAt_const)

end Regularity

variable {e} {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
  {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}

/-- At a future null covector the symbol is `|ζ'|` times the map
`(r, y, σ) ↦ (c r + ρ ⟪N, y⟫, c y + ρ⁻¹ (∂_ρP r + ∂_sP σ) N, c σ)`. -/
theorem materialSymbol_apply_of_isFutureNullCovector
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.materialSymbol U ζ Y = ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ •
      (e.soundSpeed (U.1, U.2.2) * Y.1 + U.1 * ⟪waveNormal ζ, Y.2.1⟫,
        e.soundSpeed (U.1, U.2.2) • Y.2.1 + ((U.1)⁻¹ * e.pressureVariation U Y) • waveNormal ζ,
        e.soundSpeed (U.1, U.2.2) * Y.2.2) := by
  have hv : ζ (1, U.2.1) = e.soundSpeed (U.1, U.2.2) *
      ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := hζ.apply_eq
  have hk (w : EuclideanSpace ℝ (Fin n)) :
      ⟪‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ • waveNormal ζ, w⟫ =
        ζ (0, w) := by
    rw [real_inner_smul_left, norm_mul_inner_waveNormal]
  rw [e.materialSymbol_apply_of_inner_eq U hk, hv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, real_inner_smul_left, smul_eq_mul]
    ring
  · simp only [Prod.smul_snd, Prod.smul_fst]
    module
  · simp only [Prod.smul_snd, smul_eq_mul]
    ring

/-- The vector `r = (1, -(c / ρ) N, 0)` lies in the kernel of the symbol. -/
theorem materialSymbol_soundVector (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ) :
    e.materialSymbol U ζ (e.soundVector U (waveNormal ζ)) = 0 := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ.comp_inr_ne_zero)
  rw [materialSymbol_apply_of_isFutureNullCovector hζ,
    pressureVariation_eq_soundSpeed_sq_mul_add hU]
  refine smul_eq_zero_of_right _ ?_
  simp only [soundVector_def]
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero]
  refine ⟨?_, ?_, mul_zero _⟩
  · rw [real_inner_smul_right, hN]
    linear_combination (-e.soundSpeed (U.1, U.2.2)) * mul_inv_cancel₀ hρ
  · rw [smul_smul, ← add_smul]
    refine smul_eq_zero_of_left ?_ _
    ring

/-- **The kernel of the symbol on the sound sheet.** At an admissible state, the kernel of the
symbol at a future null covector is the line spanned by `r = (1, -(c / ρ) N, 0)`. -/
theorem ker_materialSymbol (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ) :
    LinearMap.ker (e.materialSymbol U ζ) =
      Submodule.span ℝ {e.soundVector U (waveNormal ζ)} := by
  have hc := (e.soundSpeed_pos hU).ne'
  refine le_antisymm (fun Y hY ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (LinearMap.mem_ker.2 (materialSymbol_soundVector hU hζ)))
  rw [LinearMap.mem_ker, materialSymbol_apply_of_isFutureNullCovector hζ,
    pressureVariation_eq_soundSpeed_sq_mul_add hU] at hY
  have hY' := (smul_eq_zero.1 hY).resolve_left hζ.norm_comp_inr_pos.ne'
  rw [Prod.mk_eq_zero, Prod.mk_eq_zero] at hY'
  obtain ⟨-, hy, hs⟩ := hY'
  -- The entropy component vanishes, and the velocity is a multiple of the wave normal.
  have hs : Y.2.2 = 0 := (mul_eq_zero.1 hs).resolve_left hc
  have hy' : Y.2.1 = (Y.1 * -(e.soundSpeed (U.1, U.2.2) / U.1)) • waveNormal ζ := by
    rw [hs, mul_zero, add_zero] at hy
    calc Y.2.1 = (e.soundSpeed (U.1, U.2.2))⁻¹ • e.soundSpeed (U.1, U.2.2) • Y.2.1 :=
          (inv_smul_smul₀ hc _).symm
      _ = _ := by
          rw [eq_neg_of_add_eq_zero_left hy, ← neg_smul, smul_smul]
          congr 1
          linear_combination (-(Y.1 * e.soundSpeed (U.1, U.2.2) * (U.1)⁻¹)) * mul_inv_cancel₀ hc
  refine Submodule.mem_span_singleton.2 ⟨Y.1, ?_⟩
  rw [soundVector_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp
  · simp only [Prod.smul_snd, Prod.smul_fst, smul_smul]
    exact hy'.symm
  · simp [hs]

/-- At an admissible state and a future null covector, a vector is in the kernel of the symbol
exactly when it is the multiple of `r` by its density component. -/
theorem materialSymbol_eq_zero_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    e.materialSymbol U ζ Y = 0 ↔ Y = Y.1 • e.soundVector U (waveNormal ζ) := by
  rw [← LinearMap.mem_ker, ker_materialSymbol hU hζ, Submodule.mem_span_singleton]
  refine ⟨?_, fun h ↦ ⟨Y.1, h.symm⟩⟩
  rintro ⟨a, rfl⟩
  rw [soundVector_def, Prod.smul_fst, smul_eq_mul, mul_one]

/-- The algebra behind `soundCovector_materialSymbol`, with `m = ⟪N, y⟫`. -/
private theorem soundCovector_algebra {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (S r m σ : ℝ) :
    c * r + ρ * m - ρ / c * (c * m + ρ⁻¹ * (c ^ 2 * r + S * σ)) + S / c ^ 2 * (c * σ) = 0 := by
  linear_combination (-(ρ * m) - c * r + S * σ * c⁻¹) * mul_inv_cancel₀ hc +
    (-(c * r * (c * c⁻¹)) - S * σ * c⁻¹) * mul_inv_cancel₀ hρ

/-- The covector `ℓ = (1, -(ρ / c) N, P_s / c²)` annihilates the symbol. -/
theorem soundCovector_materialSymbol (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.soundCovector U (waveNormal ζ) (e.materialSymbol U ζ Y) = 0 := by
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ.comp_inr_ne_zero)
  rw [materialSymbol_apply_of_isFutureNullCovector hζ, map_smul,
    pressureVariation_eq_soundSpeed_sq_mul_add hU]
  refine smul_eq_zero_of_right _ ?_
  simp only [soundCovector_apply, inner_add_right, real_inner_smul_right, hN]
  linear_combination soundCovector_algebra (e.soundSpeed_pos hU).ne' (e.domain_subset hU).1.ne'
    (e.entropyDerivative (U.1, U.2.2)) Y.1 ⟪waveNormal ζ, Y.2.1⟫ Y.2.2

/-- The algebra behind `comp_materialSymbol_eq_zero_iff`: here `α`, `β` are the density and entropy
components of the covector, `l`, `lN` its values on the velocities `y`, `N`, and `m = ⟪N, y⟫`. -/
private theorem leftKernel_algebra {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) {S α β l lN m : ℝ}
    (hA : ρ * m * α + c * l = 0) (hB : ρ⁻¹ * S * lN + c * β = 0) (hC : ρ * α + c * lN = 0)
    (x z : ℝ) : α * (x - ρ / c * m + S / c ^ 2 * z) = x * α + l + z * β := by
  linear_combination (-c⁻¹) * hA + (l + z * β - z * c⁻¹ * ρ⁻¹ * S * lN) * mul_inv_cancel₀ hc -
    z * c⁻¹ * hB + z * c⁻¹ ^ 2 * ρ⁻¹ * S * hC - z * c⁻¹ ^ 2 * S * α * mul_inv_cancel₀ hρ

/-- A functional on the space of states is determined by its values on the three factors. -/
private theorem apply_mk_eq (l : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ) (x : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    l (x, y, z) = x * l (1, 0, 0) + l (0, y, 0) + z * l (0, 0, 1) := by
  have : (x, y, z) = x • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) +
      ((0 : ℝ), y, (0 : ℝ)) + z • ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
    simp
  rw [this, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **The left kernel of the symbol on the sound sheet.** At an admissible state, the functionals
on the space of states which annihilate the symbol at a future null covector are the multiples of
`ℓ = (1, -(ρ / c) N, P_s / c²)`. -/
theorem comp_materialSymbol_eq_zero_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {l : (ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ} :
    l ∘ₗ e.materialSymbol U ζ = 0 ↔ l ∈ Submodule.span ℝ {e.soundCovector U (waveNormal ζ)} := by
  rw [Submodule.mem_span_singleton]
  constructor
  swap
  · rintro ⟨a, rfl⟩
    refine LinearMap.ext fun Y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.smul_apply, soundCovector_materialSymbol hU hζ, smul_zero,
      LinearMap.zero_apply]
  intro h
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ.comp_inr_ne_zero)
  have hsmul (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) : l (0, a • y, 0) = a * l (0, y, 0) := by
    have : ((0 : ℝ), a • y, (0 : ℝ)) = a • ((0 : ℝ), y, (0 : ℝ)) := by simp
    rw [this, map_smul, smul_eq_mul]
  have h₀ (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
      (e.soundSpeed (U.1, U.2.2) * Y.1 + U.1 * ⟪waveNormal ζ, Y.2.1⟫) * l (1, 0, 0) +
        l (0, e.soundSpeed (U.1, U.2.2) • Y.2.1 +
          ((U.1)⁻¹ * (e.soundSpeed (U.1, U.2.2) ^ 2 * Y.1 +
            e.entropyDerivative (U.1, U.2.2) * Y.2.2)) • waveNormal ζ, 0) +
        e.soundSpeed (U.1, U.2.2) * Y.2.2 * l (0, 0, 1) = 0 := by
    have hY : l (e.materialSymbol U ζ Y) = 0 := LinearMap.congr_fun h Y
    rw [materialSymbol_apply_of_isFutureNullCovector hζ, map_smul,
      pressureVariation_eq_soundSpeed_sq_mul_add hU] at hY
    rw [← apply_mk_eq]
    exact (smul_eq_zero.1 hY).resolve_left hζ.norm_comp_inr_pos.ne'
  -- Velocities and the entropy give the two relations that determine the functional.
  have hy (y : EuclideanSpace ℝ (Fin n)) :
      U.1 * ⟪waveNormal ζ, y⟫ * l (1, 0, 0) + e.soundSpeed (U.1, U.2.2) * l (0, y, 0) = 0 := by
    have := h₀ (0, y, 0)
    simp only [mul_zero, zero_add, add_zero, zero_smul, zero_mul] at this
    rwa [hsmul] at this
  have hz : (U.1)⁻¹ * e.entropyDerivative (U.1, U.2.2) * l (0, waveNormal ζ, 0) +
      e.soundSpeed (U.1, U.2.2) * l (0, 0, 1) = 0 := by
    have := h₀ (0, 0, 1)
    simp only [mul_zero, inner_zero_right, smul_zero, zero_add, add_zero, zero_mul, mul_one]
      at this
    rwa [hsmul] at this
  have hyN := hy (waveNormal ζ)
  rw [hN, mul_one] at hyN
  refine ⟨l (1, 0, 0), LinearMap.ext fun Y ↦ ?_⟩
  obtain ⟨x, y, z⟩ := Y
  rw [apply_mk_eq l x y z, LinearMap.smul_apply, soundCovector_apply, smul_eq_mul]
  exact leftKernel_algebra (e.soundSpeed_pos hU).ne' (e.domain_subset hU).1.ne' (hy y) hz hyN x z

/-- The algebra behind `exists_materialSymbol_eq`: here `a = |ζ'|`, `m = ⟪N, y⟫`, and `(R, y, t)`
is the right-hand side. -/
private theorem range_algebra {a c ρ : ℝ} (ha : a ≠ 0) (hρ : ρ ≠ 0) {S R m t : ℝ}
    (h : R - ρ / c * m + S / c ^ 2 * t = 0) :
    a * (c * 0 + ρ * ((a * c)⁻¹ * m - c⁻¹ * (ρ⁻¹ * (S * ((a * c)⁻¹ * t))))) = R := by
  linear_combination (ρ * c⁻¹ * m - c⁻¹ ^ 2 * S * t) * mul_inv_cancel₀ ha -
    a * a⁻¹ * c⁻¹ ^ 2 * S * t * mul_inv_cancel₀ hρ - h

/-- At an admissible state, every vector of states annihilated by `ℓ` is in the range of the
symbol at a future null covector. -/
theorem exists_materialSymbol_eq (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {R : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hR : e.soundCovector U (waveNormal ζ) R = 0) :
    ∃ Y, e.materialSymbol U ζ Y = R := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hc := (e.soundSpeed_pos hU).ne'
  obtain ⟨a, haeq⟩ :
      ∃ a, a = ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ := ⟨_, rfl⟩
  have ha : a ≠ 0 := by
    rw [haeq]
    exact hζ.norm_comp_inr_pos.ne'
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ.comp_inr_ne_zero)
  rw [soundCovector_apply] at hR
  refine ⟨(0, (a * e.soundSpeed (U.1, U.2.2))⁻¹ • R.2.1 -
    ((e.soundSpeed (U.1, U.2.2))⁻¹ * ((U.1)⁻¹ * (e.entropyDerivative (U.1, U.2.2) *
      ((a * e.soundSpeed (U.1, U.2.2))⁻¹ * R.2.2)))) • waveNormal ζ,
    (a * e.soundSpeed (U.1, U.2.2))⁻¹ * R.2.2), ?_⟩
  rw [materialSymbol_apply_of_isFutureNullCovector hζ,
    pressureVariation_eq_soundSpeed_sq_mul_add hU, ← haeq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.smul_fst, smul_eq_mul, inner_sub_right, real_inner_smul_right, hN, mul_one]
    exact range_algebra ha hρ hR
  · simp only [Prod.smul_snd, Prod.smul_fst, mul_zero, zero_add]
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel_left₀ hc, sub_add_cancel, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero ha hc), one_smul]
  · simp only [Prod.smul_snd, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel_left₀ (mul_ne_zero ha hc)]

/-! ### The inner expression -/

variable (e) in
/-- The inner expression `ℓ · ℰ` of the compressible Euler system at the state `U` and the covector
`ζ`, as a linear function of the derivative of the field: the covector
`ℓ = (1, -(ρ / c) N, P_s / c²)` applied to the residual, with `N` the wave normal of `ζ`. -/
noncomputable def innerExpression (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    ((ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) →ₗ[ℝ] ℝ :=
  e.soundCovector U (waveNormal ζ) ∘ₗ e.residual U

variable (e) in
/-- The inner expression is `ℓ` applied to the residual. -/
theorem innerExpression_apply (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.innerExpression U ζ A = e.soundCovector U (waveNormal ζ) (e.residual U A) := (rfl)

variable (e) in
/-- The inner expression does not change when the covector is multiplied by a positive
number. -/
theorem innerExpression_smul_of_pos {a : ℝ} (ha : 0 < a) (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression U (a • ζ) = e.innerExpression U ζ :=
  LinearMap.ext fun A ↦ by
    rw [innerExpression_apply, innerExpression_apply, waveNormal_smul_of_pos ha]

/-- The algebra behind `innerExpression_eq`. -/
private theorem innerExpression_algebra {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (S x d m a b t : ℝ) :
    x + ρ * d - ρ / c * (m + ρ⁻¹ * (c ^ 2 * a + S * b)) + S / c ^ 2 * t =
      x - c * a + ρ * (d - c⁻¹ * m) + S / c ^ 2 * (t - c * b) := by
  linear_combination (-(c * a) + S * b * c⁻¹) * mul_inv_cancel₀ hc +
    (-(c * a * (c * c⁻¹)) - S * b * c⁻¹) * mul_inv_cancel₀ hρ

/-- **Formula for the inner expression.** With `B = ∂ₜ + v · ∇`, and `B - c N · ∇` the derivative
along `(1, v - c N)`, the inner expression is
`(B - c N · ∇) ρ + ρ (div v - c⁻¹ ⟪N, Bv⟫) + (P_s / c²) (B - c N · ∇) s`. -/
theorem innerExpression_eq (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.innerExpression U ζ A =
      (A (1, U.2.1 - e.soundSpeed (U.1, U.2.2) • waveNormal ζ)).1 +
        U.1 * (∑ i, (A (0, EuclideanSpace.single i 1)).2.1 i -
          (e.soundSpeed (U.1, U.2.2))⁻¹ * ⟪waveNormal ζ, (A (1, U.2.1)).2.1⟫) +
        e.entropyDerivative (U.1, U.2.2) / e.soundSpeed (U.1, U.2.2) ^ 2 *
          (A (1, U.2.1 - e.soundSpeed (U.1, U.2.2) • waveNormal ζ)).2.2 := by
  have hL : A (1, U.2.1 - e.soundSpeed (U.1, U.2.2) • waveNormal ζ) =
      A (1, U.2.1) - e.soundSpeed (U.1, U.2.2) • A (0, waveNormal ζ) := by
    rw [Prod.mk_sub_smul, map_sub, map_smul]
  have hin : ⟪waveNormal ζ, (e.residual U A).2.1⟫ = ⟪waveNormal ζ, (A (1, U.2.1)).2.1⟫ +
      (U.1)⁻¹ * (e.soundSpeed (U.1, U.2.2) ^ 2 * (A (0, waveNormal ζ)).1 +
        e.entropyDerivative (U.1, U.2.2) * (A (0, waveNormal ζ)).2.2) := by
    rw [real_inner_comm (e.residual U A).2.1 (waveNormal ζ), inner_residual_snd_fst,
      pressureVariation_eq_soundSpeed_sq_mul_add hU,
      real_inner_comm (waveNormal ζ) (A (1, U.2.1)).2.1]
  have h₁ : (e.residual U A).1 =
      (A (1, U.2.1)).1 + U.1 * ∑ i, (A (0, EuclideanSpace.single i 1)).2.1 i := by
    rw [residual_apply]
  have h₃ : (e.residual U A).2.2 = (A (1, U.2.1)).2.2 := by rw [residual_apply]
  rw [innerExpression_apply, soundCovector_apply, hin, h₁, h₃, hL]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact innerExpression_algebra (e.soundSpeed_pos hU).ne' (e.domain_subset hU).1.ne' _ _ _ _ _ _ _

/-- The inner expression vanishes on derivatives `ζ ⊗ Y`, which are the transverse ones. -/
theorem innerExpression_smulRight (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.innerExpression U ζ (ζ.smulRight Y) = 0 := by
  rw [innerExpression_apply, ← materialSymbol_apply, soundCovector_materialSymbol hU hζ]

/-- **The inner expression in the direction of `r`.** Let the state be admissible and let the
covector `ζ` have nonzero spatial part. On a derivative `η ⊗ r`, where `r = (1, -(c / ρ) N, 0)` is
the vector of `ζ` and `η` is any covector, the inner expression is `2 η (1, v - c N)`: it
differentiates along the null generator. -/
theorem innerExpression_smulRight_soundVector (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (η : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression U ζ (η.smulRight (e.soundVector U (waveNormal ζ))) =
      2 * η (1, U.2.1 - e.soundSpeed (U.1, U.2.2) • waveNormal ζ) := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hc := (e.soundSpeed_pos hU).ne'
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ)
  have hdiv : ∑ i, η (0, EuclideanSpace.single i 1) *
      (-(e.soundSpeed (U.1, U.2.2) / U.1) * waveNormal ζ i) =
        -(e.soundSpeed (U.1, U.2.2) / U.1) * η (0, waveNormal ζ) := by
    have h : η (0, waveNormal ζ) = ∑ i, waveNormal ζ i • η (0, EuclideanSpace.single i 1) :=
      (η.comp (.inr ℝ ℝ _)).apply_eq_sum_single (waveNormal ζ)
    rw [h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul]; ring
  rw [innerExpression_eq hU, Prod.mk_sub_smul, map_sub, map_smul]
  simp only [ContinuousLinearMap.smulRight_apply, soundVector_def, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, PiLp.smul_apply, real_inner_smul_right, smul_eq_mul, hN, hdiv,
    map_sub, map_smul]
  field_simp
  ring

/-- **The inner expression involves only tangential derivatives.** At a future null covector `ζ`,
two derivatives which agree on `ker ζ` have the same inner expression. -/
theorem innerExpression_congr (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {A A' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (h : ∀ w, ζ w = 0 → A w = A' w) : e.innerExpression U ζ A = e.innerExpression U ζ A' := by
  obtain ⟨Y, hY⟩ := ContinuousLinearMap.exists_eq_smulRight (ζ := ζ) (A := A - A')
    fun w hw ↦ sub_eq_zero.2 (h w hw)
  rw [← sub_eq_zero, ← map_sub, hY, innerExpression_smulRight hU hζ]

/-- **The inner equation is the solvability condition for the transverse derivative.** At a future
null covector `ζ`, the inner expression of `A` vanishes exactly when the transverse derivative can
be changed so that all the equations hold, that is, when `A + ζ ⊗ Y` has zero residual for some `Y`.
By `exists_sub_eq_smulRight_soundVector` such a `Y` is unique up to multiples of `r`. -/
theorem innerExpression_eq_zero_iff (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ} :
    e.innerExpression U ζ A = 0 ↔ ∃ Y, e.residual U (A + ζ.smulRight Y) = 0 := by
  constructor
  · intro h
    obtain ⟨Y, hY⟩ := exists_materialSymbol_eq hU hζ (R := -e.residual U A)
      (by rw [map_neg, ← innerExpression_apply, h, neg_zero])
    exact ⟨Y, by rw [map_add, ← materialSymbol_apply, hY, add_neg_cancel]⟩
  · rintro ⟨Y, hY⟩
    have h : e.innerExpression U ζ (A + ζ.smulRight Y) = 0 := by
      rw [innerExpression_apply, hY, map_zero]
    rwa [map_add, innerExpression_smulRight hU hζ, add_zero] at h

/-- **The transverse derivative is unique modulo `r`.** Two derivatives of equal residual, for
instance of zero residual, which agree on the kernel of a future null covector `ζ` differ by
`ζ ⊗ (a r)`, where `r = (1, -(c / ρ) N, 0)`. -/
theorem exists_sub_eq_smulRight_soundVector (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ)
    {A A' : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hres : e.residual U A = e.residual U A') (h : ∀ w, ζ w = 0 → A w = A' w) :
    ∃ a : ℝ, A - A' = ζ.smulRight (a • e.soundVector U (waveNormal ζ)) := by
  obtain ⟨Y, hker, hY⟩ :=
    ContinuousLinearMap.exists_sub_eq_smulRight_of_map_eq (e.residual U) hres h
  rw [← materialSymbol_apply, ← LinearMap.mem_ker, ker_materialSymbol hU hζ,
    Submodule.mem_span_singleton] at hker
  obtain ⟨a, rfl⟩ := hker
  exact ⟨a, hY⟩

/-- At every point of the domain of a classical solution, the inner expression of its derivative
vanishes for every covector. -/
theorem IsSolution.innerExpression_eq_zero {D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (h : e.IsSolution D U)
    {q : ℝ × EuclideanSpace ℝ (Fin n)} (hq : q ∈ D)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.innerExpression (U q) ζ (fderivWithin ℝ U D q) = 0 := by
  rw [innerExpression_apply, h.residual_eq_zero hq, map_zero]

end EquationOfState

end TauCeti.CompressibleEuler
