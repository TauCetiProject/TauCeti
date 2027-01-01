/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Characteristic.Hypersurface
public import TauCeti.Analysis.PDE.FirstOrder.TransverseDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.ODE.Gronwall

/-!
# Transport equations for transverse derivatives on a sound-null hypersurface

Let `C` be a hypersurface whose conormal `ζ` is future null for the acoustical cone of a field `U`,
let `D` be a region which contains `C`, possibly in its boundary, and let `u` be a transverse vector
field on `D` with `ζ(u) = 1` on `C`. The transverse derivatives of a field along `C` are its
iterated Lie derivatives `L_u^k U`.

The compressible Euler equations do not determine the transverse derivatives of a solution at a
point of `C` from the values of the solution on `C`. What is left open is the component along the
vector `r = (1, -(c / ρ) N, 0)`, and this component solves an ordinary differential equation along
the null generators `L = (1, v - c N)` of `C`:

* for `k = 1` a Riccati equation `L α = a α² + b α + c₀`, with
  `a = |ζ'| (c / ρ + ∂_ρ c) = |ζ'| ρ⁻¹ ∂_ρ (ρ c)`;
* for `k ≥ 2` a linear equation, whose coefficient only depends on the first transverse derivative.

They are stated for two fields `U` and `V` whose transverse derivatives of order less than `k` agree
on `C`, and for the component `β` of `L_u^k V - L_u^k U`. If `U` and `V` are solutions, the
equations are homogeneous. In general `U` is a reference field with the prescribed transverse
derivatives of lower order, and the inhomogeneity is computed from the equations for `U`. For a
single solution, the transverse derivative `α = L_u ρ` of the density itself solves a Riccati
equation whose coefficients are determined by the restriction of the solution to `C`.

It follows that two solutions which agree on `C` and have the same transverse derivatives
on a set which meets every generator, such as the edge of `C`, have the same transverse derivatives
on all of `C`.

## Main declarations

* `TauCeti.CompressibleEuler.EquationOfState.riccatiCoefficient`,
  `TauCeti.CompressibleEuler.EquationOfState.transportCoefficient`: the coefficients `a` and `b`.
* `TauCeti.CompressibleEuler.EquationOfState.sub_eq_smul_soundVector`: the differences of the
  transverse derivatives are multiples of `r`.
* `TauCeti.CompressibleEuler.EquationOfState.riccati_sub`,
  `TauCeti.CompressibleEuler.EquationOfState.transport_sub`: the Riccati equation and the linear
  transport equations for differences.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.riccati`: the Riccati equation for the first
  transverse derivative of a solution.
* `TauCeti.CompressibleEuler.EquationOfState.IsSolution.eqOn_iteratedLieDerivWithin`: the transverse
  derivatives are determined by their values on one point of each generator.
* `TauCeti.CompressibleEuler.isTransverseConormal_characteristicHypersurface`: the hypersurface
  `{φ = 0}`, with conormal `dφ`.

## References

* A. D. Rendall, *Reduction of the characteristic initial value problem to the Cauchy problem and
  its applications to the Einstein equations*, Proc. R. Soc. Lond. A 427, 1990.
* T.-W. Luo and P. Yu, *On the stability of multi-dimensional rarefaction waves II: existence of
  solutions and applications to the Riemann problem*, arXiv:2305.06308.
-/

public section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

namespace TauCeti.CompressibleEuler

/-- The differential of `φ` is a conormal of the hypersurface `{φ = 0}`, normalized by every vector
field `u` with `dφ(u) = 1`. -/
theorem isTransverseConormal_characteristicHypersurface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t₀ : ℝ} {W : Set (ℝ × E)} {φ : ℝ × E → ℝ} {u : ℝ × E → ℝ × E}
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ p ∈ characteristicHypersurface t₀ W φ,
      (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ ℝ E) ≠ 0)
    (hu : ∀ p ∈ characteristicHypersurface t₀ W φ, fderiv ℝ φ p (u p) = 1) :
    IsTransverseConormal (characteristicHypersurface t₀ W φ) u (fderiv ℝ φ) where
  apply_eq_one := hu
  mem_span_tangentConeAt p hp _ hw :=
    mem_span_tangentConeAt_characteristicHypersurface hW hφ hp (hd p hp) hw

namespace EquationOfState

variable {n : ℕ} {e : EquationOfState}

/-! ### The variation of the symbol -/

section Pointwise

variable {U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} {ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}

/-- The covector `ℓ` of the state `U`, applied to the symbol at a nearby state `V` on the vector `r`
of the state `U`. -/
private theorem soundCovector_residual_smulRight_soundVector
    (hζ : ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    {V : ℝ × EuclideanSpace ℝ (Fin n) × ℝ} (hV : (V.1, V.2.2) ∈ e.domain) :
    e.soundCovector U (waveNormal ζ)
        (e.residual V (ζ.smulRight (e.soundVector U (waveNormal ζ)))) =
      ζ (1, V.2.1) +
          V.1 * (-(e.soundSpeed (U.1, U.2.2) / U.1) *
            ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) -
        U.1 / e.soundSpeed (U.1, U.2.2) *
          (ζ (1, V.2.1) * -(e.soundSpeed (U.1, U.2.2) / U.1) +
            (V.1)⁻¹ * e.soundSpeed (V.1, V.2.2) ^ 2 *
              ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) := by
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ)
  rw [← materialSymbol_apply, e.materialSymbol_apply_of_inner_eq _ fun w ↦ by
      rw [real_inner_smul_left, norm_mul_inner_waveNormal],
    pressureVariation_eq_soundSpeed_sq_mul_add hV, soundCovector_apply, soundVector_def]
  simp only [inner_add_right, real_inner_smul_right, real_inner_smul_left, hN]
  ring

/-- The derivative of `ℓ · ℰ(V, A)` in the state `V`, at `U` and in the direction `Y`. -/
private theorem hasDerivAt_soundCovector_residual (hU : (U.1, U.2.2) ∈ e.domain)
    (N : EuclideanSpace ℝ (Fin n)) (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (A : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    HasDerivAt (fun τ : ℝ ↦ e.soundCovector U N (e.residual (U + τ • Y) A))
      (e.soundCovector U N (e.residualVariation U Y A)) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ U + τ • Y) Y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y).const_add U
  have hU₀ : HasFDerivAt (fun V ↦ e.residual V A) ((e.residualVariation U).flip A)
      (U + (0 : ℝ) • Y) := by
    rw [zero_smul, add_zero]
    exact hasFDerivAt_residual hU _
  have hres : HasDerivAt (fun τ : ℝ ↦ e.residual (U + τ • Y) A) (e.residualVariation U Y A) 0 := by
    have := hU₀.comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using this
  exact (LinearMap.toContinuousLinearMap (e.soundCovector U N)).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hres

/-- **The variation of the symbol in the kernel direction.** At a covector `ζ` with nonzero
spatial part, for every variation `Y = (r', y, σ)` of the state, `ℓ` applied to the variation of the
symbol on `r = (1, -(c / ρ) N, 0)` is `2 (ζ (0, y) - |ζ'| dc(r', σ))`. -/
theorem soundCovector_residualVariation_smulRight_soundVector (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) :
    e.soundCovector U (waveNormal ζ)
        (e.residualVariation U Y (ζ.smulRight (e.soundVector U (waveNormal ζ)))) =
      2 * (ζ (0, Y.2.1) - ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
        fderiv ℝ e.soundSpeed (U.1, U.2.2) (Y.1, Y.2.2)) := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have hc := (e.soundSpeed_pos hU).ne'
  -- The density, the velocity and the sound speed on the line through `U` in the direction `Y`.
  have haffine (a₀ a₁ : ℝ) : HasDerivAt (fun τ : ℝ ↦ a₀ + τ * a₁) a₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a₁).const_add a₀
  have hz : HasDerivAt (fun τ : ℝ ↦ (U.1 + τ * Y.1, U.2.2 + τ * Y.2.2)) (Y.1, Y.2.2) 0 :=
    (haffine U.1 Y.1).prodMk (haffine U.2.2 Y.2.2)
  have hspeed : HasDerivAt (fun τ : ℝ ↦ e.soundSpeed (U.1 + τ * Y.1, U.2.2 + τ * Y.2.2))
      (fderiv ℝ e.soundSpeed (U.1, U.2.2) (Y.1, Y.2.2)) 0 := by
    have h : HasFDerivAt e.soundSpeed (fderiv ℝ e.soundSpeed (U.1, U.2.2))
        (U.1 + (0 : ℝ) * Y.1, U.2.2 + (0 : ℝ) * Y.2.2) := by
      simp only [zero_mul, add_zero]
      exact ((e.contDiffOn_soundSpeed.contDiffAt (e.isOpen_domain.mem_nhds hU)).differentiableAt
        (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) hz
  have hdens := haffine U.1 Y.1
  have hvel := haffine (ζ (1, U.2.1)) (ζ (0, Y.2.1))
  have hmem : ∀ᶠ τ : ℝ in 𝓝 0, (U.1 + τ * Y.1, U.2.2 + τ * Y.2.2) ∈ e.domain :=
    hz.continuousAt.eventually_mem (e.isOpen_domain.mem_nhds (by simpa using hU))
  have hformula := hmem.mono fun τ hτ ↦
    soundCovector_residual_smulRight_soundVector (U := U) (V := U + τ • Y) hζ hτ
  have hζτ (τ : ℝ) : ζ (1, U.2.1 + τ • Y.2.1) = ζ (1, U.2.1) + τ * ζ (0, Y.2.1) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hζτ]
    at hformula
  rw [((hasDerivAt_soundCovector_residual hU (waveNormal ζ) Y _).congr_of_eventuallyEq
    (EventuallyEq.symm hformula)).unique ((hvel.add (hdens.mul_const _)).sub
      (((hvel.mul_const _).add (((hdens.inv (by simpa using hρ)).mul (hspeed.pow 2)).mul_const
        _)).const_mul _))]
  simp only [Pi.inv_apply, Pi.pow_apply, zero_mul, add_zero]
  field_simp
  ring

/-- The coefficient `|ζ'| (c / ρ + ∂_ρ c)` of the quadratic term in the Riccati equation for the
first transverse derivative of a solution on a hypersurface with conormal `ζ`. -/
noncomputable def riccatiCoefficient (e : EquationOfState) (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : ℝ :=
  ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
    (e.soundSpeed (U.1, U.2.2) / U.1 + deriv (fun ρ ↦ e.soundSpeed (ρ, U.2.2)) U.1)

/-- The formula for the quadratic coefficient. -/
theorem riccatiCoefficient_def (e : EquationOfState) (U : ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : e.riccatiCoefficient U ζ =
      ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
        (e.soundSpeed (U.1, U.2.2) / U.1 + deriv (fun ρ ↦ e.soundSpeed (ρ, U.2.2)) U.1) := (rfl)

/-- At an admissible state, the derivative of the sound speed in the density is the value of its
differential on `(1, 0)`. -/
private theorem hasDerivAt_soundSpeed_density (hU : (U.1, U.2.2) ∈ e.domain) :
    HasDerivAt (fun ρ ↦ e.soundSpeed (ρ, U.2.2)) (fderiv ℝ e.soundSpeed (U.1, U.2.2) (1, 0))
      U.1 :=
  ((e.contDiffOn_soundSpeed.contDiffAt (e.isOpen_domain.mem_nhds hU)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt U.1
      ((hasDerivAt_id U.1).prodMk (hasDerivAt_const U.1 U.2.2))

/-- **The quadratic coefficient is `|ζ'| ρ⁻¹ ∂_ρ (ρ c)`.** It vanishes for the laws with `ρ c`
constant in the density. -/
theorem riccatiCoefficient_eq_deriv (hU : (U.1, U.2.2) ∈ e.domain)
    (ζ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) :
    e.riccatiCoefficient U ζ =
      ‖ζ.comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
        ((U.1)⁻¹ * deriv (fun ρ ↦ ρ * e.soundSpeed (ρ, U.2.2)) U.1) := by
  have hρ : U.1 ≠ 0 := (e.domain_subset hU).1.ne'
  have h := hasDerivAt_soundSpeed_density hU
  have hmul : HasDerivAt (fun ρ ↦ ρ * e.soundSpeed (ρ, U.2.2))
      (1 * e.soundSpeed (U.1, U.2.2) + U.1 * fderiv ℝ e.soundSpeed (U.1, U.2.2) (1, 0)) U.1 :=
    (hasDerivAt_id U.1).mul h
  rw [riccatiCoefficient_def, hmul.deriv, h.deriv]
  field_simp

/-- The variation of the symbol in the direction `r` on `r` itself is `-2` times the quadratic
coefficient. This is the genuine nonlinearity of the sound waves. -/
theorem soundCovector_residualVariation_soundVector (hU : (U.1, U.2.2) ∈ e.domain)
    (hζ : IsFutureNullCovector (e.soundSpeed (U.1, U.2.2), U.2.1) ζ) :
    e.soundCovector U (waveNormal ζ) (e.residualVariation U (e.soundVector U (waveNormal ζ))
        (ζ.smulRight (e.soundVector U (waveNormal ζ)))) = -2 * e.riccatiCoefficient U ζ := by
  have hN : ⟪waveNormal ζ, waveNormal ζ⟫ = 1 :=
    inner_self_eq_one_of_norm_eq_one (norm_waveNormal hζ.comp_inr_ne_zero)
  rw [soundCovector_residualVariation_smulRight_soundVector hU hζ.comp_inr_ne_zero,
    riccatiCoefficient_def,
    (hasDerivAt_soundSpeed_density hU).deriv, ← norm_mul_inner_waveNormal]
  simp only [soundVector_def, real_inner_smul_right, hN]
  ring

end Pointwise

/-! ### Sound-null hypersurfaces -/

variable {C D : Set (ℝ × EuclideanSpace ℝ (Fin n))}
  {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
  {ζ : ℝ × EuclideanSpace ℝ (Fin n) → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ}
  {U V : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ} {k : ℕ}
  {p : ℝ × EuclideanSpace ℝ (Fin n)}

/-- The setting of the transport equations: `C` is a hypersurface in the region `D`, possibly in its
boundary, `u` is a vector field transverse to `C`, and the covectors `ζ`, of class `C¹` on `D`, are
conormal to `C`, normalized by `ζ(u) = 1`, and future null for the acoustical cone of `U` at the
points of `C`. Every point of `D` is a limit of interior points. -/
structure IsSoundNullHypersurface (e : EquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (C D : Set (ℝ × EuclideanSpace ℝ (Fin n)))
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (ζ : ℝ × EuclideanSpace ℝ (Fin n) → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) : Prop where
  /-- Derivatives within the region are unique. -/
  uniqueDiffOn : UniqueDiffOn ℝ D
  /-- The points of the region are limits of interior points. -/
  subset_closure_interior : D ⊆ closure (interior D)
  /-- The hypersurface lies in the region. -/
  subset : C ⊆ D
  /-- The covectors are conormal to the hypersurface and normalized by the transverse field. -/
  isTransverseConormal : IsTransverseConormal C u ζ
  /-- The covectors are of class `C¹`. -/
  contDiffOn_conormal : ContDiffOn ℝ 1 ζ D
  /-- The hypersurface is null for the acoustical cone of the field. -/
  isFutureNullCovector : ∀ q ∈ C, IsFutureNullCovector (e.acousticalCone U q) (ζ q)

/-- The null condition in terms of the sound speed and the velocity. -/
theorem IsSoundNullHypersurface.isFutureNullCovector_soundSpeed
    (h : e.IsSoundNullHypersurface U C D u ζ) (hp : p ∈ C) :
    IsFutureNullCovector (e.soundSpeed ((U p).1, (U p).2.2), (U p).2.1) (ζ p) := by
  simpa only [acousticalCone_apply] using h.isFutureNullCovector p hp

/-- Nullity only depends on the values of the field on the hypersurface. -/
theorem IsSoundNullHypersurface.congr (h : e.IsSoundNullHypersurface U C D u ζ)
    (hUV : EqOn V U C) : e.IsSoundNullHypersurface V C D u ζ :=
  { h with
    isFutureNullCovector := fun q hq ↦ by
      rw [acousticalCone_apply, hUV hq, ← acousticalCone_apply (U := U)]
      exact h.isFutureNullCovector q hq }

/-- **The hypersurface `{φ = 0}` of characteristic data.** If `φ` is `C²` on an open set `W` and
`dφ` is future null on the part `t₀ ≤ t` of `{φ = 0}`, then this part is a sound-null hypersurface
in every region `D ⊆ W` which contains it, with conormal `dφ`. -/
theorem isSoundNullHypersurface_characteristicHypersurface {t₀ : ℝ}
    {W : Set (ℝ × EuclideanSpace ℝ (Fin n))} {φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W) (hD : UniqueDiffOn ℝ D)
    (hDi : D ⊆ closure (interior D)) (hDW : D ⊆ W) (hC : characteristicHypersurface t₀ W φ ⊆ D)
    (hnull : ∀ q ∈ characteristicHypersurface t₀ W φ,
      IsFutureNullCovector (e.acousticalCone U q) (fderiv ℝ φ q))
    (hu : ∀ q ∈ characteristicHypersurface t₀ W φ, fderiv ℝ φ q (u q) = 1) :
    e.IsSoundNullHypersurface U (characteristicHypersurface t₀ W φ) D u (fderiv ℝ φ) where
  uniqueDiffOn := hD
  subset_closure_interior := hDi
  subset := hC
  isTransverseConormal := isTransverseConormal_characteristicHypersurface hW
    (hφ.of_le one_le_two) (fun q hq ↦ (hnull q hq).comp_inr_ne_zero) hu
  contDiffOn_conormal := (hφ.fderiv_of_isOpen hW (by norm_num)).mono hDW
  isFutureNullCovector := hnull

/-! ### The coefficient of the linear term -/

/-- The coefficient of the linear term in the transport equation for the transverse derivatives of
order `k` along a hypersurface with conormal `ζ`, for the field `U` on the region `D` and the
transverse vector field `u`. With `L` the null generator and `r` the kernel of the symbol, it is
`k (ζ (D_L u) - ζ (0, y) + |ζ'| dc(Y)) - (ℓ · ℰ(D r) + ℓ · (ℰ'(U) r) (D U)) / 2`, where
`Y = L_u U` has the velocity component `y`. The only transverse derivative of `U` which it involves
is `L_u U`, by `transportCoefficient_congr`. -/
noncomputable def transportCoefficient (e : EquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : ℝ × EuclideanSpace ℝ (Fin n) → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n))) (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  k * (ζ p (fderivWithin ℝ u D p
        (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p))) -
      (ζ p (0, (lieDerivWithin ℝ U u D p).2.1) -
        ‖(ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
          fderiv ℝ e.soundSpeed ((U p).1, (U p).2.2)
            ((lieDerivWithin ℝ U u D p).1, (lieDerivWithin ℝ U u D p).2.2))) -
    (e.innerExpression (U p) (ζ p)
        (fderivWithin ℝ (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p) +
      e.soundCovector (U p) (waveNormal (ζ p)) (e.residualVariation (U p)
        (e.soundVector (U p) (waveNormal (ζ p))) (fderivWithin ℝ U D p))) / 2

/-- The formula for the coefficient of the linear term. -/
theorem transportCoefficient_def (e : EquationOfState)
    (U : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ)
    (ζ : ℝ × EuclideanSpace ℝ (Fin n) → (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n))
    (D : Set (ℝ × EuclideanSpace ℝ (Fin n))) (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    e.transportCoefficient U ζ u D k p =
      k * (ζ p (fderivWithin ℝ u D p
            (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p))) -
          (ζ p (0, (lieDerivWithin ℝ U u D p).2.1) -
            ‖(ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
              fderiv ℝ e.soundSpeed ((U p).1, (U p).2.2)
                ((lieDerivWithin ℝ U u D p).1, (lieDerivWithin ℝ U u D p).2.2))) -
        (e.innerExpression (U p) (ζ p)
            (fderivWithin ℝ (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p) +
          e.soundCovector (U p) (waveNormal (ζ p)) (e.residualVariation (U p)
            (e.soundVector (U p) (waveNormal (ζ p))) (fderivWithin ℝ U D p))) / 2 := (rfl)

/-- The vector `r` is a `C¹` function of a `C¹` state and a `C¹` covector. -/
private theorem contDiffWithinAt_soundVector (hU : ContDiffWithinAt ℝ 1 U D p)
    (hmU : ((U p).1, (U p).2.2) ∈ e.domain) (hζ : ContDiffWithinAt ℝ 1 ζ D p)
    (hne : (ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ContDiffWithinAt ℝ 1 (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p := by
  have hc : ContDiffWithinAt ℝ 1 (fun q ↦ e.soundSpeed ((U q).1, (U q).2.2)) D p :=
    ((e.contDiffOn_soundSpeed.contDiffAt (e.isOpen_domain.mem_nhds hmU)).of_le
      (by simp)).comp_contDiffWithinAt p (hU.fst.prodMk hU.snd.snd)
  have hN : ContDiffWithinAt ℝ 1 (fun q ↦ waveNormal (ζ q)) D p :=
    (contDiffAt_waveNormal hne).comp_contDiffWithinAt p hζ
  simp only [soundVector_def]
  exact contDiffWithinAt_const.prodMk
    (((hc.div hU.fst (e.domain_subset hmU).1.ne').neg.smul hN).prodMk contDiffWithinAt_const)

/-- The vector `r` of a sound-null hypersurface is differentiable. -/
theorem IsSoundNullHypersurface.differentiableWithinAt_soundVector
    (h : e.IsSoundNullHypersurface U C D u ζ) (hU : ContDiffOn ℝ 1 U D)
    (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) (hp : p ∈ C) :
    DifferentiableWithinAt ℝ (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p :=
  (contDiffWithinAt_soundVector (hU p (h.subset hp)) (hmU p (h.subset hp))
    (h.contDiffOn_conormal p (h.subset hp))
    (h.isFutureNullCovector p hp).comp_inr_ne_zero).differentiableWithinAt one_ne_zero

/-- **The inner expression on a sound-null hypersurface only sees the values on the
hypersurface**, for fields of states which are differentiable on the region. -/
theorem IsSoundNullHypersurface.innerExpression_fderivWithin_congr
    (h : e.IsSoundNullHypersurface U C D u ζ) (hmU : ((U p).1, (U p).2.2) ∈ e.domain) (hp : p ∈ C)
    {X Y : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hX : DifferentiableWithinAt ℝ X D p) (hY : DifferentiableWithinAt ℝ Y D p)
    (hXY : EqOn X Y C) :
    e.innerExpression (U p) (ζ p) (fderivWithin ℝ X D p) =
      e.innerExpression (U p) (ζ p) (fderivWithin ℝ Y D p) := by
  refine innerExpression_congr hmU (h.isFutureNullCovector_soundSpeed hp) fun w hw ↦ ?_
  have hz := h.isTransverseConormal.fderivWithin_apply_eq_zero (g := fun q ↦ X q - Y q) h.subset
    (fun q hq ↦ sub_eq_zero.2 (hXY hq)) hp (hX.sub hY) hw
  rw [fderivWithin_fun_sub (h.uniqueDiffOn p (h.subset hp)) hX hY, sub_apply] at hz
  exact sub_eq_zero.1 hz

/-- **The coefficient of the linear term is determined by the first transverse derivative.** It is
the same for two fields which agree on the hypersurface and have the same Lie derivative along `u`
at the point. -/
theorem transportCoefficient_congr (h : e.IsSoundNullHypersurface U C D u ζ)
    (hU : ContDiffOn ℝ 1 U D) (hV : ContDiffOn ℝ 1 V D)
    (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hmV : ∀ q ∈ D, ((V q).1, (V q).2.2) ∈ e.domain) (hUV : EqOn V U C) (hp : p ∈ C)
    (hL : lieDerivWithin ℝ V u D p = lieDerivWithin ℝ U u D p) :
    e.transportCoefficient V ζ u D k p = e.transportCoefficient U ζ u D k p := by
  have hr := h.innerExpression_fderivWithin_congr (hmU p (h.subset hp)) hp
    ((h.congr hUV).differentiableWithinAt_soundVector hV hmV hp)
    (h.differentiableWithinAt_soundVector hU hmU hp) fun q hq ↦ by rw [hUV hq]
  rw [transportCoefficient_def, transportCoefficient_def,
    h.isTransverseConormal.fderivWithin_congr h.subset h.uniqueDiffOn hUV hp
      (hV.differentiableOn one_ne_zero p (h.subset hp))
      (hU.differentiableOn one_ne_zero p (h.subset hp)) hL, hL, hUV hp, hr]

/-! ### The equations for differences -/

/-- The kernel component can be taken out of a rank one derivative. -/
private theorem smulRight_smul_eq (η : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ) (a : ℝ)
    (Y : ℝ × EuclideanSpace ℝ (Fin n) × ℝ) : η.smulRight (a • Y) = a • η.smulRight Y := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_comm a]

/-- **The differences of transverse derivatives are multiples of `r`.** Let `U` and `V` have the
same transverse derivatives of order at most `k` on a sound-null hypersurface, and let the `k`-th
transverse derivatives of their residuals agree at a point `p` of it, for instance because both are
solutions. Then `L_u^(k+1) V - L_u^(k+1) U` is a multiple of `r` at `p`, and the factor is its
density component. -/
theorem sub_eq_smul_soundVector (h : e.IsSoundNullHypersurface U C D u ζ)
    (hU : ContDiffOn ℝ (k + 1 : ℕ) U D) (hV : ContDiffOn ℝ (k + 1 : ℕ) V D)
    (hu : ContDiffOn ℝ k u D) (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hmV : ∀ q ∈ D, ((V q).1, (V q).2.2) ∈ e.domain)
    (h₀ : ∀ j < k + 1,
      EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C) (hp : p ∈ C)
    (hres : iteratedLieDerivWithin ℝ k (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
      e.residual (U q) (fderivWithin ℝ U D q)) u D p = 0) :
    iteratedLieDerivWithin ℝ (k + 1) V u D p - iteratedLieDerivWithin ℝ (k + 1) U u D p =
      (iteratedLieDerivWithin ℝ (k + 1) V u D p - iteratedLieDerivWithin ℝ (k + 1) U u D p).1 •
        e.soundVector (U p) (waveNormal (ζ p)) := by
  have hker := h.isTransverseConormal.iteratedLieDerivWithin_quasilinear_sub_eq_symbol
    h.uniqueDiffOn h.subset_closure_interior h.subset e.isOpen_setOf_mem_domain
    (e.contDiffOn_residualL.of_le (by exact_mod_cast le_top)) hU hV hu hmU hmV h₀ hp
  simp only [residualL_apply] at hker
  rw [hres, ← materialSymbol_apply] at hker
  have hmem := LinearMap.mem_ker.2 hker.symm
  rw [ker_materialSymbol (hmU p (h.subset hp)) (h.isFutureNullCovector_soundSpeed hp),
    Submodule.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  rw [← ha, soundVector_def, Prod.smul_fst, smul_eq_mul, mul_one]

/-- The common form of the equations for the differences of transverse derivatives of order
`k + 1`, before the difference of `D V` and `D U` is computed. -/
private theorem transport_aux (h : e.IsSoundNullHypersurface U C D u ζ)
    (hU : ContDiffOn ℝ (k + 1 + 1 : ℕ) U D) (hV : ContDiffOn ℝ (k + 1 + 1 : ℕ) V D)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u D) (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hmV : ∀ q ∈ D, ((V q).1, (V q).2.2) ∈ e.domain)
    (h₀ : ∀ j < k + 1,
      EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C)
    (hres : ∀ q ∈ C, iteratedLieDerivWithin ℝ k (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
      e.residual (U q) (fderivWithin ℝ U D q)) u D q = 0) (hp : p ∈ C) {β : ℝ}
    (hβ : β = (iteratedLieDerivWithin ℝ (k + 1) V u D p -
      iteratedLieDerivWithin ℝ (k + 1) U u D p).1) :
    fderivWithin ℝ (fun q ↦ (iteratedLieDerivWithin ℝ (k + 1) V u D q -
        iteratedLieDerivWithin ℝ (k + 1) U u D q).1) D p
        (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p)) =
      e.transportCoefficient U ζ u D (k + 1) p * β -
        e.soundCovector (U p) (waveNormal (ζ p)) (e.residualVariation (U p)
          (e.soundVector (U p) (waveNormal (ζ p)))
          (fderivWithin ℝ V D p - fderivWithin ℝ U D p)) * β / 2 +
        e.soundCovector (U p) (waveNormal (ζ p)) (iteratedLieDerivWithin ℝ (k + 1)
          (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
            e.residual (U q) (fderivWithin ℝ U D q)) u D p) / 2 := by
  have hpD := h.subset hp
  have hnull := h.isFutureNullCovector_soundSpeed hp
  have hk₁ : ((k + 1 : ℕ) : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (k + 1).le_succ
  have hk₂ : ((1 + (k + 1) : ℕ) : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by
    exact_mod_cast (by omega : 1 + (k + 1) ≤ k + 1 + 1)
  have hone : (1 : ℕ∞ω) ≤ ((k + 1 + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast (by omega : 1 ≤ k + 1 + 1)
  set W : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ := fun q ↦
    iteratedLieDerivWithin ℝ (k + 1) V u D q - iteratedLieDerivWithin ℝ (k + 1) U u D q
  set r : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q ↦ e.soundVector (U q) (waveNormal (ζ q))
  have hWr (q) (hq : q ∈ C) : W q = (W q).1 • r q :=
    sub_eq_smul_soundVector h (hU.of_le hk₁) (hV.of_le hk₁)
      (hu.of_le (by exact_mod_cast k.le_succ)) hmU hmV h₀ hq (hres q hq)
  have hWd : DifferentiableWithinAt ℝ W D p :=
    (((contDiffOn_iteratedLieDerivWithin (m := 1) (hV.of_le hk₂) hu h.uniqueDiffOn
      (by omega)).sub (contDiffOn_iteratedLieDerivWithin (m := 1) (hU.of_le hk₂) hu h.uniqueDiffOn
        (by omega))).differentiableOn (by simp)) p hpD
  have hrd : DifferentiableWithinAt ℝ r D p :=
    h.differentiableWithinAt_soundVector (hU.of_le hone) hmU hp
  have hDW : e.innerExpression (U p) (ζ p) (fderivWithin ℝ W D p) =
      (W p).1 * e.innerExpression (U p) (ζ p) (fderivWithin ℝ r D p) +
        2 * fderivWithin ℝ (fun q ↦ (W q).1) D p
          (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p)) := by
    rw [h.innerExpression_fderivWithin_congr (Y := fun q ↦ (W q).1 • r q) (hmU p hpD) hp hWd
        (hWd.fst.smul hrd) hWr,
      fderivWithin_fun_smul (h.uniqueDiffOn p hpD) hWd.fst hrd, map_add, map_smul, smul_eq_mul,
      innerExpression_smulRight_soundVector (hmU p hpD) hnull.comp_inr_ne_zero]
  have hmain := h.isTransverseConormal.iteratedLieDerivWithin_quasilinear_sub
    h.uniqueDiffOn h.subset_closure_interior h.subset e.isOpen_setOf_mem_domain
    (e.contDiffOn_residualL.of_le (by exact_mod_cast le_top)) hU hV hu hmU hmV k.succ_ne_zero h₀ hp
  simp only [residualL_apply, ← residualVariation_def] at hmain
  have hWp : iteratedLieDerivWithin ℝ (k + 1) V u D p - iteratedLieDerivWithin ℝ (k + 1) U u D p =
      β • r p := by
    rw [hβ]
    exact hWr p hp
  have hl := congrArg (e.soundCovector (U p) (waveNormal (ζ p))) hmain
  rw [hWp, smulRight_smul_eq, smulRight_smul_eq, map_add, map_add, ← innerExpression_apply, map_sub,
    hDW, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, smul_apply, map_smul,
    innerExpression_smulRight_soundVector (hmU p hpD) hnull.comp_inr_ne_zero,
    soundCovector_residualVariation_smulRight_soundVector (hmU p hpD) hnull.comp_inr_ne_zero,
    ← add_sub_cancel (fderivWithin ℝ U D p) (fderivWithin ℝ V D p), map_add, map_add] at hl
  have hβ' : (W p).1 = β := hβ.symm
  simp only [smul_eq_mul, hβ', ContinuousLinearMap.comp_apply] at hl
  rw [transportCoefficient_def, hl]
  ring

/-- **The Riccati equation for the first transverse derivative.** Let `U` and `V` agree on a
sound-null hypersurface, and let their residuals agree there. Then `L_u V - L_u U = β r` on the
hypersurface, by `sub_eq_smul_soundVector`, and the derivative of `β` along the null generator
`(1, v - c N)` is `a β² + b β` plus half of `ℓ · L_u (ℰ(V) - ℰ(U))`. If `V` is a solution, then `U`
is a reference field with the values of `V` and with vanishing residual on the hypersurface, and the
last term is `-ℓ · L_u ℰ(U) / 2`. -/
theorem riccati_sub (h : e.IsSoundNullHypersurface U C D u ζ) (hU : ContDiffOn ℝ 2 U D)
    (hV : ContDiffOn ℝ 2 V D) (hu : ContDiffOn ℝ 1 u D)
    (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hmV : ∀ q ∈ D, ((V q).1, (V q).2.2) ∈ e.domain) (hUV : EqOn V U C)
    (hres : ∀ q ∈ C, e.residual (V q) (fderivWithin ℝ V D q) =
      e.residual (U q) (fderivWithin ℝ U D q)) (hp : p ∈ C) :
    fderivWithin ℝ (fun q ↦ (lieDerivWithin ℝ V u D q - lieDerivWithin ℝ U u D q).1) D p
        (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p)) =
      e.riccatiCoefficient (U p) (ζ p) *
          (lieDerivWithin ℝ V u D p - lieDerivWithin ℝ U u D p).1 ^ 2 +
        e.transportCoefficient U ζ u D 1 p *
          (lieDerivWithin ℝ V u D p - lieDerivWithin ℝ U u D p).1 +
        e.soundCovector (U p) (waveNormal (ζ p)) (lieDerivWithin ℝ
          (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
            e.residual (U q) (fderivWithin ℝ U D q)) u D p) / 2 := by
  have hpD := h.subset hp
  have hU₁ := hU.of_le one_le_two
  have hV₁ := hV.of_le one_le_two
  have h₀ : ∀ j < 0 + 1,
      EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C := by
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa only [iteratedLieDerivWithin_zero] using hUV
  have hres₀ (q) (hq : q ∈ C) : iteratedLieDerivWithin ℝ 0
      (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
        e.residual (U q) (fderivWithin ℝ U D q)) u D q = 0 := by
    simp only [iteratedLieDerivWithin_zero, hres q hq, sub_self]
  have hsmul := sub_eq_smul_soundVector h (k := 0) (by simpa using hU₁) (by simpa using hV₁)
    (by simpa using hu.continuousOn) hmU hmV h₀ hp (hres₀ p hp)
  have hmain := transport_aux h (k := 0) (by simpa using hU) (by simpa using hV) (by simpa using hu)
    hmU hmV h₀ hres₀ hp rfl
  simp only [zero_add, iteratedLieDerivWithin_one] at hsmul hmain
  -- The derivatives of `U` and `V` differ by `ζ ⊗ (L_u V - L_u U)`.
  have hd : fderivWithin ℝ V D p - fderivWithin ℝ U D p =
      (ζ p).smulRight (lieDerivWithin ℝ V u D p - lieDerivWithin ℝ U u D p) := by
    have hdV := hV₁.differentiableOn one_ne_zero p hpD
    have hdU := hU₁.differentiableOn one_ne_zero p hpD
    rw [← fderivWithin_fun_sub (h.uniqueDiffOn p hpD) hdV hdU,
      ← lieDerivWithin_sub (h.uniqueDiffOn p hpD) hdV hdU]
    exact h.isTransverseConormal.fderivWithin_eq_smulRight h.subset
      (fun q hq ↦ sub_eq_zero.2 (hUV hq)) hp (hdV.sub hdU)
  rw [hmain, hd, hsmul, smulRight_smul_eq, map_smul, map_smul, smul_eq_mul,
    soundCovector_residualVariation_soundVector (hmU p hpD) (h.isFutureNullCovector_soundSpeed hp),
    ← hsmul]
  ring

/-- **The linear transport equations for the higher transverse derivatives.** Let `k ≥ 1`, let `U`
and `V` have the same transverse derivatives of order at most `k` on a sound-null hypersurface, and
let the `k`-th transverse derivatives of their residuals agree there. Then
`L_u^(k+1) V - L_u^(k+1) U = β r` on the hypersurface, by `sub_eq_smul_soundVector`, and the
derivative of `β` along the null generator `(1, v - c N)` is `b β` plus half of
`ℓ · L_u^(k+1) (ℰ(V) - ℰ(U))`. The coefficient `b` only depends on the first transverse derivative
of `U`, by `transportCoefficient_congr`. -/
theorem transport_sub (h : e.IsSoundNullHypersurface U C D u ζ) (hk : k ≠ 0)
    (hU : ContDiffOn ℝ (k + 1 + 1 : ℕ) U D) (hV : ContDiffOn ℝ (k + 1 + 1 : ℕ) V D)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u D) (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hmV : ∀ q ∈ D, ((V q).1, (V q).2.2) ∈ e.domain)
    (h₀ : ∀ j < k + 1,
      EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C)
    (hres : ∀ q ∈ C, iteratedLieDerivWithin ℝ k (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
      e.residual (U q) (fderivWithin ℝ U D q)) u D q = 0) (hp : p ∈ C) :
    fderivWithin ℝ (fun q ↦ (iteratedLieDerivWithin ℝ (k + 1) V u D q -
        iteratedLieDerivWithin ℝ (k + 1) U u D q).1) D p
        (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p)) =
      e.transportCoefficient U ζ u D (k + 1) p * (iteratedLieDerivWithin ℝ (k + 1) V u D p -
          iteratedLieDerivWithin ℝ (k + 1) U u D p).1 +
        e.soundCovector (U p) (waveNormal (ζ p)) (iteratedLieDerivWithin ℝ (k + 1)
          (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
            e.residual (U q) (fderivWithin ℝ U D q)) u D p) / 2 := by
  have h1 : ((k + 1 + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
  have hL : lieDerivWithin ℝ V u D p = lieDerivWithin ℝ U u D p := by
    simpa only [iteratedLieDerivWithin_one] using h₀ 1 (by omega) hp
  have hUV : EqOn V U C := by simpa only [iteratedLieDerivWithin_zero] using h₀ 0 k.succ_pos
  rw [transport_aux h hU hV hu hmU hmV h₀ hres hp rfl,
    h.isTransverseConormal.fderivWithin_congr h.subset h.uniqueDiffOn hUV hp
      (hV.differentiableOn h1 p (h.subset hp)) (hU.differentiableOn h1 p (h.subset hp)) hL,
    sub_self, map_zero, map_zero, zero_mul, zero_div, sub_zero]

/-! ### The Riccati equation for a solution -/

/-- **The Riccati equation for the first transverse derivative of a solution.** On a sound-null
hypersurface, write the transverse derivative of a solution as `L_u U = Z + α r`. Then the
derivative of `α` along the null generator `L = (1, v - c N)` is `a α² + b α + c₀`. Here `A₀` is the
derivative of `U` with the component `α r` removed, and

* `b = ζ (D_L u) - ζ (0, z) + |ζ'| dc(Z) - (ℓ · ℰ(D r) + ℓ · (ℰ'(U) r) A₀) / 2`, with `z` the
  velocity component of `Z`;
* `c₀ = (ℓ · ℰ(A₀ ∘ D u) - ℓ · ℰ(D Z) - ℓ · (ℰ'(U) Z) A₀) / 2`.

One can take for `α` the transverse derivative of the density. Then `Z` and `A₀` are determined by
the restriction of `U` to the hypersurface, by
`IsSolution.fderivWithin_sub_smulRight_eq`. -/
theorem IsSolution.riccati (hsol : e.IsSolution D U) (h : e.IsSoundNullHypersurface U C D u ζ)
    (hU : ContDiffOn ℝ 2 U D) (hu : ContDiffOn ℝ 1 u D) (hp : p ∈ C)
    {α : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {Z : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hα : DifferentiableWithinAt ℝ α D p) (hZ : DifferentiableWithinAt ℝ Z D p)
    (hdec : ∀ q ∈ C, lieDerivWithin ℝ U u D q =
      Z q + α q • e.soundVector (U q) (waveNormal (ζ q)))
    {A₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hA₀ : A₀ = fderivWithin ℝ U D p -
      (ζ p).smulRight (α p • e.soundVector (U p) (waveNormal (ζ p)))) :
    fderivWithin ℝ α D p
        (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p)) =
      e.riccatiCoefficient (U p) (ζ p) * α p ^ 2 +
        (ζ p (fderivWithin ℝ u D p
            (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p))) -
          (ζ p (0, (Z p).2.1) -
            ‖(ζ p).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖ *
              fderiv ℝ e.soundSpeed ((U p).1, (U p).2.2) ((Z p).1, (Z p).2.2)) -
          (e.innerExpression (U p) (ζ p)
              (fderivWithin ℝ (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D p) +
            e.soundCovector (U p) (waveNormal (ζ p)) (e.residualVariation (U p)
              (e.soundVector (U p) (waveNormal (ζ p))) A₀)) / 2) * α p +
        (e.innerExpression (U p) (ζ p) (A₀.comp (fderivWithin ℝ u D p)) -
          e.innerExpression (U p) (ζ p) (fderivWithin ℝ Z D p) -
          e.soundCovector (U p) (waveNormal (ζ p)) (e.residualVariation (U p) (Z p) A₀)) / 2 := by
  have hpD := h.subset hp
  have hm := hsol.mem_domain p hpD
  have hnull := h.isFutureNullCovector_soundSpeed hp
  have hs := h.uniqueDiffOn p hpD
  set r : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ :=
    fun q ↦ e.soundVector (U q) (waveNormal (ζ q)) with hrdef
  have hrd : DifferentiableWithinAt ℝ r D p :=
    h.differentiableWithinAt_soundVector hsol.contDiffOn hsol.mem_domain hp
  have hLd : DifferentiableWithinAt ℝ (lieDerivWithin ℝ U u D) D p :=
    (contDiffOn_lieDerivWithin hU hu h.uniqueDiffOn (by norm_num)).differentiableOn one_ne_zero p
      hpD
  -- Differentiate the equations along `u`.
  have hzero : lieDerivWithin ℝ (fun q ↦ e.residualL (U q) (fderivWithin ℝ U D q)) u D p = 0 := by
    rw [lieDerivWithin_congr (h := 0) (fun q hq ↦ by
        rw [residualL_apply, hsol.residual_eq_zero hq, Pi.zero_apply]) hpD,
      lieDerivWithin_zero_left, Pi.zero_apply]
  rw [lieDerivWithin_quasilinear h.uniqueDiffOn h.subset_closure_interior
    ((e.contDiffOn_residualL.contDiffAt (e.isOpen_setOf_mem_domain.mem_nhds hm)).differentiableAt
      (by simp)) hU (hu.differentiableOn one_ne_zero p hpD) hpD, residualL_apply,
    ← residualVariation_def] at hzero
  have hDL : e.innerExpression (U p) (ζ p) (fderivWithin ℝ (lieDerivWithin ℝ U u D) D p) =
      e.innerExpression (U p) (ζ p) (fderivWithin ℝ Z D p) +
        (α p * e.innerExpression (U p) (ζ p) (fderivWithin ℝ r D p) +
          2 * fderivWithin ℝ α D p
            (1, (U p).2.1 - e.soundSpeed ((U p).1, (U p).2.2) • waveNormal (ζ p))) := by
    rw [h.innerExpression_fderivWithin_congr (Y := fun q ↦ Z q + α q • r q) hm hp hLd
        (hZ.add (hα.smul hrd)) hdec, fderivWithin_fun_add (g := fun q ↦ α q • r q) hs hZ
        (hα.smul hrd), fderivWithin_fun_smul hs hα hrd, map_add, map_add,
      map_smul, smul_eq_mul, innerExpression_smulRight_soundVector hm hnull.comp_inr_ne_zero]
  have hDU : fderivWithin ℝ U D p = A₀ + α p • (ζ p).smulRight (r p) := by
    rw [hA₀, smulRight_smul_eq, sub_add_cancel]
  have hcomp : (α p • (ζ p).smulRight (r p)).comp (fderivWithin ℝ u D p) =
      α p • ((ζ p).comp (fderivWithin ℝ u D p)).smulRight (r p) := by
    refine ContinuousLinearMap.ext fun w ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hl := congrArg (e.soundCovector (U p) (waveNormal (ζ p))) hzero
  rw [map_add, ← innerExpression_apply, map_sub, hDL, hDU, ContinuousLinearMap.add_comp, hcomp,
    hdec p hp] at hl
  simp only [hrdef, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, map_zero,
    ContinuousLinearMap.comp_apply,
    innerExpression_smulRight_soundVector hm hnull.comp_inr_ne_zero,
    soundCovector_residualVariation_smulRight_soundVector hm hnull.comp_inr_ne_zero] at hl
  have hquad := soundCovector_residualVariation_soundVector hm hnull
  rw [soundCovector_residualVariation_smulRight_soundVector hm hnull.comp_inr_ne_zero] at hquad
  linear_combination hl / 2 - α p ^ 2 / 2 * hquad

/-- **The part of the derivative that the values on the hypersurface determine.** If two solutions
agree on a sound-null hypersurface, then their derivatives `D U - ζ ⊗ (L_u ρ) r` agree at its
points, and so do the transverse derivatives `L_u U - (L_u ρ) r`. -/
theorem IsSolution.fderivWithin_sub_smulRight_eq (hU : e.IsSolution D U) (hV : e.IsSolution D V)
    (h : e.IsSoundNullHypersurface U C D u ζ) (hu : ContinuousOn u D) (hUV : EqOn V U C)
    (hp : p ∈ C) :
    fderivWithin ℝ V D p - (ζ p).smulRight ((lieDerivWithin ℝ V u D p).1 •
          e.soundVector (V p) (waveNormal (ζ p))) =
        fderivWithin ℝ U D p - (ζ p).smulRight ((lieDerivWithin ℝ U u D p).1 •
          e.soundVector (U p) (waveNormal (ζ p))) ∧
      lieDerivWithin ℝ V u D p -
          (lieDerivWithin ℝ V u D p).1 • e.soundVector (V p) (waveNormal (ζ p)) =
        lieDerivWithin ℝ U u D p -
          (lieDerivWithin ℝ U u D p).1 • e.soundVector (U p) (waveNormal (ζ p)) := by
  have hpD := h.subset hp
  have hsmul := sub_eq_smul_soundVector h (k := 0) (by simpa using hU.contDiffOn)
    (by simpa using hV.contDiffOn) (by simpa using hu) hU.mem_domain hV.mem_domain
    (fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa only [iteratedLieDerivWithin_zero] using hUV) hp
    (by simp only [iteratedLieDerivWithin_zero, hU.residual_eq_zero hpD, hV.residual_eq_zero hpD,
      sub_self])
  simp only [zero_add, iteratedLieDerivWithin_one, Prod.fst_sub, sub_smul] at hsmul
  have hL : lieDerivWithin ℝ V u D p -
        (lieDerivWithin ℝ V u D p).1 • e.soundVector (V p) (waveNormal (ζ p)) =
      lieDerivWithin ℝ U u D p -
        (lieDerivWithin ℝ U u D p).1 • e.soundVector (U p) (waveNormal (ζ p)) := by
    rw [hUV hp, sub_eq_sub_iff_sub_eq_sub]
    exact hsmul
  have hdV := hV.contDiffOn.differentiableOn one_ne_zero p hpD
  have hdU := hU.contDiffOn.differentiableOn one_ne_zero p hpD
  have hd := h.isTransverseConormal.fderivWithin_eq_smulRight (g := fun q ↦ V q - U q) h.subset
    (fun q hq ↦ sub_eq_zero.2 (hUV hq)) hp (hdV.sub hdU)
  rw [fderivWithin_fun_sub (h.uniqueDiffOn p hpD) hdV hdU,
    lieDerivWithin_sub (h.uniqueDiffOn p hpD) hdV hdU] at hd
  refine ⟨?_, hL⟩
  rw [sub_eq_sub_iff_sub_eq_sub, hd]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp only [sub_apply, ContinuousLinearMap.smulRight_apply, ← smul_sub]
  rw [← sub_eq_sub_iff_sub_eq_sub.1 hL]

/-! ### Transverse derivatives are determined along the generators -/

/-- Applying `ℓ` to a continuous field of states gives a continuous function. -/
private theorem continuousOn_soundCovector
    {X : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) × ℝ}
    (hU : ContinuousOn U D) (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain)
    (hζ : ContinuousOn ζ D)
    (hne : ∀ q ∈ D, (ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (hX : ContinuousOn X D) :
    ContinuousOn (fun q ↦ e.soundCovector (U q) (waveNormal (ζ q)) (X q)) D := by
  have hz : ContinuousOn (fun q ↦ ((U q).1, (U q).2.2)) D := hU.fst.prodMk hU.snd.snd
  have hc := e.contDiffOn_soundSpeed.continuousOn.comp hz hmU
  have hc₀ (q) (hq : q ∈ D) : e.soundSpeed ((U q).1, (U q).2.2) ≠ 0 :=
    (e.soundSpeed_pos (hmU q hq)).ne'
  have hS := e.contDiffOn_entropyDerivative.continuousOn.comp hz hmU
  have hN : ContinuousOn (fun q ↦ waveNormal (ζ q)) D := fun q hq ↦
    (contDiffAt_waveNormal (n := 0) (hne q hq)).continuousAt.comp_continuousWithinAt (hζ q hq)
  simp only [soundCovector_apply]
  exact (hX.fst.sub ((hU.fst.div hc hc₀).mul (hN.inner (𝕜 := ℝ) hX.snd.fst))).add
    ((hS.div (hc.pow 2) fun q hq ↦ pow_ne_zero 2 (hc₀ q hq)).mul hX.snd.snd)

/-- The coefficients of the transport equations are continuous on the region. -/
private theorem continuousOn_coefficients (hD : UniqueDiffOn ℝ D) (hU : ContDiffOn ℝ 2 U D)
    (hmU : ∀ q ∈ D, ((U q).1, (U q).2.2) ∈ e.domain) (hu : ContDiffOn ℝ 1 u D)
    (hζ : ContDiffOn ℝ 1 ζ D)
    (hne : ∀ q ∈ D, (ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0) :
    ContinuousOn (fun q ↦ e.riccatiCoefficient (U q) (ζ q)) D ∧
      ContinuousOn (e.transportCoefficient U ζ u D k) D := by
  have hU₀ := hU.continuousOn
  have hz : ContinuousOn (fun q ↦ ((U q).1, (U q).2.2)) D := hU₀.fst.prodMk hU₀.snd.snd
  have hc := e.contDiffOn_soundSpeed.continuousOn.comp hz hmU
  have hdc : ContinuousOn (fun q ↦ fderiv ℝ e.soundSpeed ((U q).1, (U q).2.2)) D :=
    (e.contDiffOn_soundSpeed.continuousOn_fderiv_of_isOpen e.isOpen_domain (by simp)).comp hz hmU
  have hN : ContinuousOn (fun q ↦ waveNormal (ζ q)) D := fun q hq ↦
    (contDiffAt_waveNormal (n := 0) (hne q hq)).continuousAt.comp_continuousWithinAt
      (hζ.continuousOn q hq)
  have hnorm : ContinuousOn (fun q ↦
      ‖(ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))‖) D :=
    (hζ.continuousOn.clm_comp continuousOn_const).norm
  have hr : ContDiffOn ℝ 1 (fun q ↦ e.soundVector (U q) (waveNormal (ζ q))) D := fun q hq ↦
    contDiffWithinAt_soundVector (hU.of_le one_le_two q hq) (hmU q hq) (hζ q hq) (hne q hq)
  have hLU : ContinuousOn (lieDerivWithin ℝ U u D) D :=
    (contDiffOn_lieDerivWithin hU hu hD (by norm_num)).continuousOn
  have hDU := hU.continuousOn_fderivWithin hD one_le_two
  have hDr := hr.continuousOn_fderivWithin hD le_rfl
  have hDu := hu.continuousOn_fderivWithin hD le_rfl
  have hres : ContinuousOn (fun q ↦ e.residualL (U q)) D :=
    e.contDiffOn_residualL.continuousOn.comp hU₀ hmU
  constructor
  · refine (hnorm.mul ((hc.div hU₀.fst fun q hq ↦ (e.domain_subset (hmU q hq)).1.ne').add
      (hdc.clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))))).congr fun q hq ↦ ?_
    rw [riccatiCoefficient_def, (hasDerivAt_soundSpeed_density (hmU q hq)).deriv]
    rfl
  · have hgen : ContinuousOn (fun q ↦ ((1 : ℝ), (U q).2.1 -
        e.soundSpeed ((U q).1, (U q).2.2) • waveNormal (ζ q))) D :=
      continuousOn_const.prodMk (hU₀.snd.fst.sub (hc.smul hN))
    have h₁ := hζ.continuousOn.clm_apply (hDu.clm_apply hgen)
    have h₂ := hζ.continuousOn.clm_apply ((continuousOn_const (c := (0 : ℝ))).prodMk hLU.snd.fst)
    have h₃ := hnorm.mul (hdc.clm_apply (hLU.fst.prodMk hLU.snd.snd))
    have h₄ := continuousOn_soundCovector hU₀ hmU hζ.continuousOn hne (hres.clm_apply hDr)
    have h₅ := continuousOn_soundCovector hU₀ hmU hζ.continuousOn hne
      (continuousOn_residualVariation hU₀ hmU hr.continuousOn hDU)
    refine (((continuousOn_const (c := (k : ℝ))).mul (h₁.sub (h₂.sub h₃))).sub
      ((h₄.add h₅).div_const 2)).congr fun q _ ↦ ?_
    simp only [transportCoefficient_def, innerExpression_apply, residualL_apply, Pi.add_apply,
      Pi.sub_apply, Pi.mul_apply]

/-- **The homogeneous equation for the difference of two solutions.** If the transverse derivatives
of order at most `k` of two solutions agree on the hypersurface, then the density component `β` of
the difference of their derivatives of order `k + 1` solves an equation `L β = M β` with a
continuous coefficient `M`. For `k = 0` the coefficient depends on `β`. -/
private theorem exists_continuousOn_fderivWithin_eq_mul (hU : e.IsSolution D U)
    (hV : e.IsSolution D V) (h : e.IsSoundNullHypersurface U C D u ζ)
    (hne : ∀ q ∈ D, (ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    (hUk : ContDiffOn ℝ (k + 1 + 1 : ℕ) U D) (hVk : ContDiffOn ℝ (k + 1 + 1 : ℕ) V D)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) u D)
    (hlow : ∀ i < k + 1,
      EqOn (iteratedLieDerivWithin ℝ i V u D) (iteratedLieDerivWithin ℝ i U u D) C) :
    ∃ M : ℝ × EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn M D ∧ ∀ q ∈ C,
      fderivWithin ℝ (fun q ↦ (iteratedLieDerivWithin ℝ (k + 1) V u D q -
          iteratedLieDerivWithin ℝ (k + 1) U u D q).1) D q
        (1, (U q).2.1 - e.soundSpeed ((U q).1, (U q).2.2) • waveNormal (ζ q)) =
      M q * (iteratedLieDerivWithin ℝ (k + 1) V u D q -
          iteratedLieDerivWithin ℝ (k + 1) U u D q).1 := by
  have hU₂ : ContDiffOn ℝ 2 U D := hUk.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
  have hV₂ : ContDiffOn ℝ 2 V D := hVk.of_le (by exact_mod_cast (by omega : 2 ≤ k + 1 + 1))
  have hu₁ : ContDiffOn ℝ 1 u D := hu.of_le (by exact_mod_cast (by omega : 1 ≤ k + 1))
  have hres (i : ℕ) (q) (hq : q ∈ C) : iteratedLieDerivWithin ℝ i
      (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
        e.residual (U q) (fderivWithin ℝ U D q)) u D q = 0 :=
    iteratedLieDerivWithin_eq_zero (fun y hy ↦ by
      rw [hV.residual_eq_zero hy, hU.residual_eq_zero hy, sub_self]) i (h.subset hq)
  obtain ⟨hca, hcb⟩ := continuousOn_coefficients (k := k + 1) h.uniqueDiffOn hU₂ hU.mem_domain hu₁
    h.contDiffOn_conormal hne
  rcases eq_or_ne k 0 with rfl | hk
  · have hUV : EqOn V U C := by simpa only [iteratedLieDerivWithin_zero] using hlow 0 one_pos
    have hβ : ContinuousOn (fun q ↦ (lieDerivWithin ℝ V u D q - lieDerivWithin ℝ U u D q).1) D :=
      ((contDiffOn_lieDerivWithin hV₂ hu₁ h.uniqueDiffOn (by norm_num)).continuousOn.sub
        (contDiffOn_lieDerivWithin hU₂ hu₁ h.uniqueDiffOn (by norm_num)).continuousOn).fst
    refine ⟨fun q ↦ e.riccatiCoefficient (U q) (ζ q) *
        (lieDerivWithin ℝ V u D q - lieDerivWithin ℝ U u D q).1 +
          e.transportCoefficient U ζ u D 1 q, (hca.mul hβ).add hcb, fun q hq ↦ ?_⟩
    have hric := riccati_sub h hU₂ hV₂ hu₁ hU.mem_domain hV.mem_domain hUV
      (fun q hq ↦ by rw [hV.residual_eq_zero (h.subset hq), hU.residual_eq_zero (h.subset hq)]) hq
    have hzero := hres 1 q hq
    rw [iteratedLieDerivWithin_one] at hzero
    rw [hzero, map_zero, zero_div, add_zero] at hric
    simp only [zero_add, iteratedLieDerivWithin_one]
    rw [hric]
    ring
  · refine ⟨_, hcb, fun q hq ↦ ?_⟩
    have htr := transport_sub h hk hUk hVk hu hU.mem_domain hV.mem_domain hlow (hres k) hq
    rwa [hres (k + 1) q hq, map_zero, zero_div, add_zero] at htr

/-- A function which solves a homogeneous linear equation with a continuous coefficient along a
vector field vanishes on an integral curve if it vanishes at one of its points. -/
private theorem eq_zero_of_fderivWithin_eq_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C D : Set E} {β M : E → ℝ} {L : E → E} (hβ : DifferentiableOn ℝ β D) (hM : ContinuousOn M C)
    (hβM : ∀ q ∈ C, fderivWithin ℝ β D q (L q) = M q * β q) (hCD : C ⊆ D) {a b : ℝ} {γ : ℝ → E}
    (hγC : MapsTo γ (Icc a b) C)
    (hγ : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (L (γ τ)) (Icc a b) τ) {τ₀ τ₁ : ℝ}
    (hτ₀ : τ₀ ∈ Icc a b) (hτ₁ : τ₁ ∈ Icc a b) (h₀ : β (γ τ₀) = 0) : β (γ τ₁) = 0 := by
  have hγc : ContinuousOn γ (Icc a b) := fun τ hτ ↦ (hγ τ hτ).continuousWithinAt
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hM.comp hγc hγC)
  exact eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (f := β ∘ γ) (K := K) (c := τ₀)
    (f' := fun τ ↦ M (γ τ) * β (γ τ))
    (fun τ hτ ↦ by
      rw [← hβM (γ τ) (hγC hτ)]
      exact (hβ (γ τ) (hCD (hγC hτ))).hasFDerivWithinAt.comp_hasDerivWithinAt τ (hγ τ hτ)
        (hγC.mono_right hCD))
    (fun τ hτ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hK τ hτ) (norm_nonneg _)) hτ₀ h₀ τ₁ hτ₁

/-- **The transverse derivatives of a solution are determined along the null generators.** Let `U`
and `V` be classical solutions which agree on a sound-null hypersurface `C`, and let every point of
`C` lie on a null generator, a curve in `C` with velocity `(1, v - c N)`, which meets a set `C₀`. If
the transverse derivatives of `U` and `V` of order at most `m` agree on `C₀`, then they agree on
`C`. For characteristic data `C₀` is the edge, from which the generators issue. The spatial part of
the covectors `ζ` is assumed to be nonzero on the whole region; near `C` this follows from
nullity. -/
theorem IsSolution.eqOn_iteratedLieDerivWithin (hU : e.IsSolution D U) (hV : e.IsSolution D V)
    (h : e.IsSoundNullHypersurface U C D u ζ)
    (hne : ∀ q ∈ D, (ζ q).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))) ≠ 0)
    {m : ℕ} (hUm : ContDiffOn ℝ (m + 1 : ℕ) U D) (hVm : ContDiffOn ℝ (m + 1 : ℕ) V D)
    (hu : ContDiffOn ℝ m u D) (hUV : EqOn V U C) {C₀ : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    (hgen : ∀ q ∈ C, ∃ (a b : ℝ) (γ : ℝ → ℝ × EuclideanSpace ℝ (Fin n)), MapsTo γ (Icc a b) C ∧
      (∀ τ ∈ Icc a b, HasDerivWithinAt γ (1, (U (γ τ)).2.1 -
        e.soundSpeed ((U (γ τ)).1, (U (γ τ)).2.2) • waveNormal (ζ (γ τ))) (Icc a b) τ) ∧
      (∃ τ ∈ Icc a b, γ τ ∈ C₀) ∧ ∃ τ ∈ Icc a b, γ τ = q)
    (h₀ : ∀ j ≤ m,
      EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C₀) :
    ∀ j ≤ m, EqOn (iteratedLieDerivWithin ℝ j V u D) (iteratedLieDerivWithin ℝ j U u D) C := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hjm
  rcases Nat.eq_zero_or_eq_succ_pred j with hj | hj
  · rw [hj]
    simpa only [iteratedLieDerivWithin_zero] using hUV
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨_, hj⟩
  have hk₁ : ((k + 1 + 1 : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast by omega
  have hk₂ : ((k + 1 : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast by omega
  have hk₃ : ((1 + (k + 1) : ℕ) : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by exact_mod_cast by omega
  have hk₄ : ((k + 1 : ℕ) : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast hjm
  have hk₅ : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := by exact_mod_cast by omega
  have hlow : ∀ i < k + 1,
      EqOn (iteratedLieDerivWithin ℝ i V u D) (iteratedLieDerivWithin ℝ i U u D) C :=
    fun i hi ↦ ih i hi (by omega)
  have hres (q) (hq : q ∈ C) : iteratedLieDerivWithin ℝ k
      (fun q ↦ e.residual (V q) (fderivWithin ℝ V D q) -
        e.residual (U q) (fderivWithin ℝ U D q)) u D q = 0 :=
    iteratedLieDerivWithin_eq_zero (fun y hy ↦ by
      rw [hV.residual_eq_zero hy, hU.residual_eq_zero hy, sub_self]) k (h.subset hq)
  have hsmul (q) (hq : q ∈ C) := sub_eq_smul_soundVector h (hUm.of_le hk₂) (hVm.of_le hk₂)
    (hu.of_le hk₅) hU.mem_domain hV.mem_domain hlow hq (hres q hq)
  set β : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun q ↦ (iteratedLieDerivWithin ℝ (k + 1) V u D q -
    iteratedLieDerivWithin ℝ (k + 1) U u D q).1 with hβdef
  have hβ : ContDiffOn ℝ 1 β D :=
    ((contDiffOn_iteratedLieDerivWithin (m := 1) (hVm.of_le hk₃) hu h.uniqueDiffOn
      (by omega)).sub (contDiffOn_iteratedLieDerivWithin (m := 1) (hUm.of_le hk₃) hu h.uniqueDiffOn
        (by omega))).fst
  obtain ⟨M, hM, hβM⟩ := exists_continuousOn_fderivWithin_eq_mul hU hV h hne (hUm.of_le hk₁)
    (hVm.of_le hk₁) (hu.of_le hk₄) hlow
  intro q hq
  obtain ⟨a, b, γ, hγC, hγ, ⟨τ₀, hτ₀, hτ₀C⟩, τ₁, hτ₁, rfl⟩ := hgen q hq
  have hzero : β (γ τ₁) = 0 :=
    eq_zero_of_fderivWithin_eq_mul (hβ.differentiableOn one_ne_zero) (hM.mono h.subset) hβM
      h.subset hγC hγ hτ₀ hτ₁
      (by simp only [hβdef, h₀ (k + 1) hjm hτ₀C, sub_self, Prod.fst_zero])
  rw [← sub_eq_zero, hsmul (γ τ₁) hq]
  exact smul_eq_zero_of_left hzero _

end EquationOfState

end TauCeti.CompressibleEuler
