/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convolution
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.Sobolev.WeakDeriv.ConvolutionLp

/-!
# Convolutions of weak solutions of the linear Stokes system

Let `E` be a finite-dimensional real inner product space with Lebesgue measure and let `k` be an
integrable real kernel that is even, `k(-x) = k(x)`. Convolution with `k` maps `H¹_σ(E)` into
itself and commutes with the weak gradient (`TauCeti.SolenoidalW1p.convolution`). It is
self-adjoint on `L²` (`TauCeti.inner_convolutionLp_left`) and, with the Hilbert–Schmidt pairing,
on matrix fields. So it commutes with the functionals `TauCeti.SolenoidalW1p.divergenceL` and
`TauCeti.SolenoidalW1p.gradientForm` of the weak form of the linear Stokes system, and the
convolution `k ⋆ u` of a weak solution `u` with data `f` and `F` is a weak solution with data
`k ⋆ f` and `k ⋆ F` (`TauCeti.IsLinearStokesSolution.convolution`).

On the Fourier side convolution with `k` is the multiplier with symbol `𝓕 k`, so the energy
equality of `k ⋆ u` weighs the energy of `u` at each frequency by `|𝓕 k|²`. This is how
`TauCeti.Analysis.PDE.Incompressible.LinearStokes.SobolevEnergy` derives energy estimates in the
Sobolev spaces `Hˢ`.

## Main declarations

* `TauCeti.inner_convolutionLp_left`: convolution with an even kernel is self-adjoint on `L²`.
* `TauCeti.SolenoidalW1p.convolution`: convolution on `H¹_σ(E)`, with
  `TauCeti.SolenoidalW1p.coe_toLpL_convolution` and `TauCeti.SolenoidalW1p.weakFDerivL_convolution`.
* `TauCeti.SolenoidalW1p.divergenceL_convolution`, `TauCeti.SolenoidalW1p.gradientForm_convolution`:
  the convolution can be moved to the other side of both forms.
* `TauCeti.IsLinearStokesSolution.convolution`: the convolution of a weak solution is a weak
  solution.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : E → ℝ}

/-- **Convolution with an even kernel is self-adjoint on `L²`**:
`⟪k ⋆ f, g⟫ = ⟪f, k ⋆ g⟫` when `k(-x) = k(x)`. -/
theorem inner_convolutionLp_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (hke : ∀ x, k (-x) = k x) (f g : Lp H 2 (volume : Measure E)) :
    ⟪convolutionLp ENNReal.ofNat_ne_top k volume f, g⟫_ℝ =
      ⟪f, convolutionLp ENNReal.ofNat_ne_top k volume g⟫_ℝ := by
  have h := adjoint_convolutionLp (H := H) (μ := (volume : Measure E)) k
  rw [show (fun y ↦ k (-y)) = k from funext hke] at h
  calc _ = ⟪f, adjoint (convolutionLp (F := H) (p := 2) ENNReal.ofNat_ne_top k volume) g⟫_ℝ :=
        (adjoint_inner_right _ f g).symm
    _ = _ := by rw [h]

/-- The Hilbert–Schmidt pairing of two `L²` matrix fields is the sum of the `L²` pairings of their
columns along an orthonormal basis. -/
theorem integral_hilbertSchmidtInner_eq_sum {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (G₁ G₂ : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    ∫ x, (G₁ x).hilbertSchmidtInner (G₂ x) =
      ∑ i, ⟪(apply ℝ E (b i)).compLp G₁, (apply ℝ E (b i)).compLp G₂⟫_ℝ := by
  have hae (i : ι) : (fun x ↦ ⟪(apply ℝ E (b i)).compLp G₁ x, (apply ℝ E (b i)).compLp G₂ x⟫_ℝ)
      =ᵐ[volume] fun x ↦ ⟪G₁ x (b i), G₂ x (b i)⟫_ℝ := by
    filter_upwards [(apply ℝ E (b i)).coeFn_compLp' G₁, (apply ℝ E (b i)).coeFn_compLp' G₂]
      with x h₁ h₂
    rw [h₁, h₂, apply_apply, apply_apply]
  simp_rw [hilbertSchmidtInner_eq_sum _ _ b, L2.inner_def]
  rw [integral_finsetSum _ fun i _ ↦ (L2.integrable_inner _ _).congr (hae i)]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_congr_ae (hae i)).symm

/-- **Convolution with an even kernel is self-adjoint for the Hilbert–Schmidt pairing** of `L²`
matrix fields: `∫ ⟪k ⋆ G₁, G₂⟫_HS = ∫ ⟪G₁, k ⋆ G₂⟫_HS`. -/
theorem integral_hilbertSchmidtInner_convolutionLp (hke : ∀ x, k (-x) = k x)
    (G₁ G₂ : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    ∫ x, (convolutionLp ENNReal.ofNat_ne_top k volume G₁ x).hilbertSchmidtInner (G₂ x) =
      ∫ x, (G₁ x).hilbertSchmidtInner (convolutionLp ENNReal.ofNat_ne_top k volume G₂ x) := by
  set b := stdOrthonormalBasis ℝ E
  rw [integral_hilbertSchmidtInner_eq_sum b, integral_hilbertSchmidtInner_eq_sum b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
      (apply ℝ E (b i)).compLp (convolutionLp ENNReal.ofNat_ne_top k volume G) =
        convolutionLp ENNReal.ofNat_ne_top k volume ((apply ℝ E (b i)).compLp G) := by
    exact
      compLpL_convolutionLp (μ := (volume : Measure E)) ENNReal.ofNat_ne_top k (apply ℝ E (b i)) G
  rw [hc, hc]
  exact inner_convolutionLp_left hke _ _

namespace SolenoidalW1p

/-- The convolution of a field of `H¹_σ(E)` with an integrable kernel is a field of `H¹_σ(E)` whose
weak gradient is the convolution of the gradient. -/
theorem exists_convolution (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    ∃ v : SolenoidalW1p E 2 (volume : Measure E),
      (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =
          convolutionLp ENNReal.ofNat_ne_top k volume (toLpL E 2 volume u : Lp E 2 volume) ∧
        weakFDerivL E 2 volume v =
          convolutionLp ENNReal.ofNat_ne_top k volume (weakFDerivL E 2 volume u) :=
  exists_toLpL_eq_and_weakFDerivL_eq
    (convolutionLp_mem_solenoidalLp ENNReal.ofNat_ne_top k (toLpL E 2 volume u).property)
    ((hasWeakFDerivOn u).convolutionLp ENNReal.ofNat_ne_top hk)

/-- The field of `H¹_σ(E)` chosen by `TauCeti.SolenoidalW1p.exists_convolution`. -/
def convolutionAux (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    SolenoidalW1p E 2 (volume : Measure E) :=
  (exists_convolution hk u).choose

theorem coe_toLpL_convolutionAux (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (convolutionAux hk u) : Lp E 2 (volume : Measure E)) =
      convolutionLp ENNReal.ofNat_ne_top k volume (toLpL E 2 volume u : Lp E 2 volume) :=
  (exists_convolution hk u).choose_spec.1

theorem weakFDerivL_convolutionAux (hk : Integrable k)
    (u : SolenoidalW1p E 2 (volume : Measure E)) :
    weakFDerivL E 2 volume (convolutionAux hk u) =
      convolutionLp ENNReal.ofNat_ne_top k volume (weakFDerivL E 2 volume u) :=
  (exists_convolution hk u).choose_spec.2

/-- The norm of the convolution in `H¹_σ(E)` is at most `∫ |k|` times the norm of the field. -/
theorem norm_convolutionAux_le (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    ‖convolutionAux hk u‖ ≤ (∫ y, ‖k y‖) * ‖u‖ := by
  have h₁ : ‖(toLpL E 2 volume (convolutionAux hk u) : Lp E 2 (volume : Measure E))‖ ≤
      (∫ y, ‖k y‖) * ‖(toLpL E 2 volume u : Lp E 2 (volume : Measure E))‖ := by
    rw [coe_toLpL_convolutionAux]
    exact (convolutionLp (F := E) (p := 2) ENNReal.ofNat_ne_top k volume).le_of_opNorm_le
      (norm_convolutionLp_le (F := E) (μ := volume) ENNReal.ofNat_ne_top k) _
  have h₂ : ‖weakFDerivL E 2 volume (convolutionAux hk u)‖ ≤
      (∫ y, ‖k y‖) * ‖weakFDerivL E 2 volume u‖ := by
    rw [weakFDerivL_convolutionAux]
    exact (convolutionLp (F := E →L[ℝ] E) (p := 2) ENNReal.ofNat_ne_top k volume).le_of_opNorm_le
      (norm_convolutionLp_le (F := E →L[ℝ] E) (μ := volume) ENNReal.ofNat_ne_top k) _
  have e₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have e₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [mul_pow, Submodule.norm_coe, Submodule.norm_coe] at e₁
  rw [mul_pow] at e₂
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq, mul_pow,
    norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq u, mul_add]
  exact add_le_add e₁ e₂

variable (E) in
/-- **Convolution on `H¹_σ(E)`** with an integrable kernel `k`: the field `k ⋆ u` for
`u ∈ H¹_σ(E)`, whose class in `L²` is the convolution of the class of `u`
(`TauCeti.SolenoidalW1p.coe_toLpL_convolution`) and whose weak gradient is the convolution of the
gradient (`TauCeti.SolenoidalW1p.weakFDerivL_convolution`). -/
def convolution (hk : Integrable k) :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := convolutionAux hk
      map_add' u v := toLpL_injective (Subtype.ext (by
        simp only [map_add, Submodule.coe_add, coe_toLpL_convolutionAux]))
      map_smul' c u := toLpL_injective (Subtype.ext (by
        simp only [map_smul, Submodule.coe_smul, coe_toLpL_convolutionAux, RingHom.id_apply])) }
    (∫ y, ‖k y‖) fun u ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk] using norm_convolutionAux_le hk u

/-- The class in `L²` of the convolution on `H¹_σ(E)` is the convolution of the class. -/
theorem coe_toLpL_convolution (hk : Integrable k) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (convolution E hk u) : Lp E 2 (volume : Measure E)) =
      convolutionLp ENNReal.ofNat_ne_top k volume (toLpL E 2 volume u : Lp E 2 volume) :=
  coe_toLpL_convolutionAux hk u

/-- The weak gradient of the convolution on `H¹_σ(E)` is the convolution of the gradient. -/
theorem weakFDerivL_convolution (hk : Integrable k)
    (u : SolenoidalW1p E 2 (volume : Measure E)) :
    weakFDerivL E 2 volume (convolution E hk u) =
      convolutionLp ENNReal.ofNat_ne_top k volume (weakFDerivL E 2 volume u) :=
  weakFDerivL_convolutionAux hk u

/-- Convolution with an even kernel is self-adjoint on `L²`: `⟪k ⋆ u, v⟫ = ⟪u, k ⋆ v⟫` for
`u, v ∈ H¹_σ(E)`. -/
theorem inner_convolution (hk : Integrable k) (hke : ∀ x, k (-x) = k x)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    ⟪(toLpL E 2 volume (convolution E hk u) : Lp E 2 (volume : Measure E)),
        (toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ =
      ⟪(toLpL E 2 volume u : Lp E 2 (volume : Measure E)),
        (toLpL E 2 volume (convolution E hk v) : Lp E 2 volume)⟫_ℝ := by
  rw [coe_toLpL_convolution, coe_toLpL_convolution]
  exact inner_convolutionLp_left hke _ _

/-- Convolution with an even kernel moves across `TauCeti.SolenoidalW1p.divergenceL`:
`-∫ ⟪F, ∇(k ⋆ v)⟫ = -∫ ⟪k ⋆ F, ∇v⟫`. -/
theorem divergenceL_convolution (hk : Integrable k) (hke : ∀ x, k (-x) = k x)
    (F : Lp (E →L[ℝ] E) 2 (volume : Measure E)) (v : SolenoidalW1p E 2 (volume : Measure E)) :
    divergenceL volume F (convolution E hk v) =
      divergenceL volume (convolutionLp ENNReal.ofNat_ne_top k volume F) v := by
  rw [divergenceL_apply_apply, divergenceL_apply_apply, weakFDerivL_convolution,
    integral_hilbertSchmidtInner_convolutionLp hke]

/-- Convolution with an even kernel moves across the gradient form:
`∫ ⟪∇(k ⋆ u), ∇v⟫ = ∫ ⟪∇u, ∇(k ⋆ v)⟫`. -/
theorem gradientForm_convolution (hk : Integrable k) (hke : ∀ x, k (-x) = k x)
    (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume (convolution E hk u) v = gradientForm volume u (convolution E hk v) := by
  rw [gradientForm_apply_apply, gradientForm_apply_apply, weakFDerivL_convolution,
    weakFDerivL_convolution, integral_hilbertSchmidtInner_convolutionLp hke]

end SolenoidalW1p

open SolenoidalW1p

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- **The convolution of a weak solution of the linear Stokes system.** If `u` is a weak solution
on `(a, b)` with data `f` and `F`, and `k` is an even integrable kernel, then `k ⋆ u` is a weak
solution with data `k ⋆ f` and `k ⋆ F`. -/
theorem IsLinearStokesSolution.convolution (h : IsLinearStokesSolution ν f F a b u)
    (hk : Integrable k) (hke : ∀ x, k (-x) = k x) :
    IsLinearStokesSolution ν (fun r ↦ convolutionLp ENNReal.ofNat_ne_top k volume (f r))
      (fun r ↦ convolutionLp ENNReal.ofNat_ne_top k volume (F r)) a b
      (fun r ↦ SolenoidalW1p.convolution E hk (u r)) where
  memLp := (SolenoidalW1p.convolution E hk).comp_memLp' h.memLp
  hasWeakLineDerivOn v := by
    have hv := h.hasWeakLineDerivOn (SolenoidalW1p.convolution E hk v)
    have h₁ : (fun r ↦ ⟪(toLpL E 2 volume (SolenoidalW1p.convolution E hk (u r)) :
          Lp E 2 (volume : Measure E)), (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ) =
        fun r ↦ ⟪(toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)),
          (toLpL E 2 volume (SolenoidalW1p.convolution E hk v) :
            Lp E 2 (volume : Measure E))⟫_ℝ :=
      funext fun r ↦ inner_convolution hk hke (u r) v
    have h₂ : (fun r ↦ ⟪convolutionLp ENNReal.ofNat_ne_top k volume (f r),
          (toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ +
        divergenceL volume (convolutionLp ENNReal.ofNat_ne_top k volume (F r)) v -
          ν * gradientForm volume (SolenoidalW1p.convolution E hk (u r)) v) =
        fun r ↦ ⟪f r, (toLpL E 2 volume (SolenoidalW1p.convolution E hk v) :
            Lp E 2 volume)⟫_ℝ +
          divergenceL volume (F r) (SolenoidalW1p.convolution E hk v) -
            ν * gradientForm volume (u r) (SolenoidalW1p.convolution E hk v) := by
      funext r
      rw [divergenceL_convolution hk hke, gradientForm_convolution hk hke,
        coe_toLpL_convolution]
      congr 2
      exact inner_convolutionLp_left hke _ _
    rw [h₁, h₂]
    exact hv

end TauCeti
