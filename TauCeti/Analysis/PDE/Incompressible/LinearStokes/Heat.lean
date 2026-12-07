/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.WeakFDeriv
public import TauCeti.Analysis.PDE.Incompressible.LinearStokes
public import TauCeti.Analysis.PDE.Incompressible.StokesSemigroup

/-!
# The heat flow of weak solutions of the linear Stokes system

Let `E` be a finite-dimensional real inner product space with Lebesgue measure. The heat semigroup
`e^{tΔ}` maps `H¹_σ(E)` into itself and commutes with the weak gradient
(`TauCeti.SolenoidalW1p.heat`). It is self-adjoint on `L²` and, with the Hilbert–Schmidt pairing,
on matrix fields (`TauCeti.integral_hilbertSchmidtInner_heatSemigroup`). So it commutes with the
functionals `TauCeti.SolenoidalW1p.divergenceL` and `TauCeti.SolenoidalW1p.gradientForm` that make
up the weak form of the linear Stokes system. As a consequence, the heat flow `e^{tΔ} u` of a weak
solution `u` with data `f` and `F` is a weak solution with data `e^{tΔ} f` and `e^{tΔ} F`
(`TauCeti.IsLinearStokesSolution.heat`).

The heat flow is a frequency cutoff: on the Fourier side it is the multiplier
`exp(-4π² t ‖ξ‖²)`. Comparing the energy equality of `u` with that of `e^{tΔ} u` measures how much
of the energy of `u` sits at frequencies `‖ξ‖ ≳ t^{-1/2}`. This is how
`TauCeti.Analysis.PDE.Incompressible.LinearStokes.HalfEnergy` derives an energy estimate in the
homogeneous Sobolev space `\dot H^{1/2}`.

## Main declarations

* `TauCeti.integral_hilbertSchmidtInner_eq_sum_inner`: the Hilbert–Schmidt pairing of two `L²`
  matrix fields is the sum of the `L²` pairings of their columns.
* `TauCeti.SolenoidalW1p.heat`: the heat semigroup on `H¹_σ(E)`, with
  `TauCeti.SolenoidalW1p.coe_toLpL_heat` and `TauCeti.SolenoidalW1p.weakFDerivL_heat`.
* `TauCeti.SolenoidalW1p.heat_add`: the semigroup law.
* `TauCeti.SolenoidalW1p.divergenceL_heat`, `TauCeti.SolenoidalW1p.gradientForm_heat`: the heat
  flow can be moved to the other side of both forms.
* `TauCeti.IsLinearStokesSolution.heat`: the heat flow of a weak solution is a weak solution.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The Hilbert–Schmidt pairing of `L²` matrix fields in columns.** For an orthonormal basis
`(bᵢ)` of `E`, `∫ ⟪G₁, G₂⟫_HS = ∑ᵢ ⟪G₁ bᵢ, G₂ bᵢ⟫_{L²}`. -/
theorem integral_hilbertSchmidtInner_eq_sum_inner {ι : Type*} [Fintype ι]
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

/-- **The heat semigroup is self-adjoint for the Hilbert–Schmidt pairing** of `L²` matrix fields:
`∫ ⟪e^{tΔ} G₁, G₂⟫_HS = ∫ ⟪G₁, e^{tΔ} G₂⟫_HS`. -/
theorem integral_hilbertSchmidtInner_heatSemigroup (t : ℝ≥0)
    (G₁ G₂ : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
    ∫ x, (heatSemigroup ENNReal.ofNat_ne_top t G₁ x).hilbertSchmidtInner (G₂ x) =
      ∫ x, (G₁ x).hilbertSchmidtInner (heatSemigroup ENNReal.ofNat_ne_top t G₂ x) := by
  set b := stdOrthonormalBasis ℝ E
  rw [integral_hilbertSchmidtInner_eq_sum_inner b, integral_hilbertSchmidtInner_eq_sum_inner b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc (G : Lp (E →L[ℝ] E) 2 (volume : Measure E)) :
      (apply ℝ E (b i)).compLp (heatSemigroup ENNReal.ofNat_ne_top t G) =
        heatSemigroup ENNReal.ofNat_ne_top t ((apply ℝ E (b i)).compLp G) :=
    compLpL_heatSemigroup _ t _ G
  rw [hc, hc]
  exact (isSelfAdjoint_heatSemigroup t).isSymmetric _ _

/-- The heat semigroup on `L²` does not increase norms. -/
theorem norm_heatSemigroup_apply_le {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (t : ℝ≥0) (x : Lp G 2 (volume : Measure E)) :
    ‖heatSemigroup (p := 2) ENNReal.ofNat_ne_top t x‖ ≤ ‖x‖ :=
  ((heatSemigroup (p := 2) ENNReal.ofNat_ne_top t).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _)
      ((heatSemigroup (E := E) (F := G) (p := 2) ENNReal.ofNat_ne_top).contracting t))

namespace SolenoidalW1p

/-- The heat flow of a field of `H¹_σ(E)` is a field of `H¹_σ(E)` whose weak gradient is the heat
flow of the gradient. -/
theorem exists_heat (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    ∃ v : SolenoidalW1p E 2 (volume : Measure E),
      (toLpL E 2 volume v : Lp E 2 (volume : Measure E)) =
          heatSemigroup ENNReal.ofNat_ne_top t (toLpL E 2 volume u : Lp E 2 volume) ∧
        weakFDerivL E 2 volume v =
          heatSemigroup ENNReal.ofNat_ne_top t (weakFDerivL E 2 volume u) :=
  exists_toLpL_eq_and_weakFDerivL_eq
    (heatSemigroup_mem_solenoidalLp ENNReal.ofNat_ne_top t (toLpL E 2 volume u).property)
    ((hasWeakFDerivOn u).heatSemigroup ENNReal.ofNat_ne_top t)

/-- The field of `H¹_σ(E)` chosen by `TauCeti.SolenoidalW1p.exists_heat`. -/
def heatAux (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    SolenoidalW1p E 2 (volume : Measure E) :=
  (exists_heat t u).choose

theorem coe_toLpL_heatAux (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (heatAux t u) : Lp E 2 (volume : Measure E)) =
      heatSemigroup ENNReal.ofNat_ne_top t (toLpL E 2 volume u : Lp E 2 volume) :=
  (exists_heat t u).choose_spec.1

theorem weakFDerivL_heatAux (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    weakFDerivL E 2 volume (heatAux t u) =
      heatSemigroup ENNReal.ofNat_ne_top t (weakFDerivL E 2 volume u) :=
  (exists_heat t u).choose_spec.2

/-- Fields of `H¹_σ(E)` with the same class in `L²` are equal. -/
theorem eq_of_coe_toLpL_eq {u v : SolenoidalW1p E 2 (volume : Measure E)}
    (h : (toLpL E 2 volume u : Lp E 2 (volume : Measure E)) = toLpL E 2 volume v) : u = v :=
  toLpL_injective (Subtype.ext h)

/-- The norm of the heat flow in `H¹_σ(E)` is at most the norm of the field. -/
theorem norm_heatAux_le (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    ‖heatAux t u‖ ≤ ‖u‖ := by
  have h₁ : ‖toLpL E 2 volume (heatAux t u)‖ ≤ ‖toLpL E 2 volume u‖ := by
    rw [← Submodule.norm_coe, ← Submodule.norm_coe, coe_toLpL_heatAux]
    exact norm_heatSemigroup_apply_le t _
  have h₂ : ‖weakFDerivL E 2 volume (heatAux t u)‖ ≤ ‖weakFDerivL E 2 volume u‖ := by
    rw [weakFDerivL_heatAux]
    exact norm_heatSemigroup_apply_le t _
  have h := norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq (heatAux t u)
  have h' := norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq u
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h, h']
  gcongr

variable (E) in
/-- **The heat semigroup on `H¹_σ(E)`**: `e^{tΔ} u` for `u ∈ H¹_σ(E)`, whose class in `L²` is the
heat flow of `u` (`TauCeti.SolenoidalW1p.coe_toLpL_heat`) and whose weak gradient is the heat flow
of the gradient (`TauCeti.SolenoidalW1p.weakFDerivL_heat`). -/
def heat (t : ℝ≥0) :
    SolenoidalW1p E 2 (volume : Measure E) →L[ℝ] SolenoidalW1p E 2 (volume : Measure E) :=
  LinearMap.mkContinuous
    { toFun := heatAux t
      map_add' u v := eq_of_coe_toLpL_eq (by
        simp only [map_add, Submodule.coe_add, coe_toLpL_heatAux])
      map_smul' c u := eq_of_coe_toLpL_eq (by
        simp only [map_smul, Submodule.coe_smul, coe_toLpL_heatAux, RingHom.id_apply]) }
    1 fun u ↦ by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_heatAux_le t u

/-- The class in `L²` of the heat flow on `H¹_σ(E)` is the heat flow of the class. -/
theorem coe_toLpL_heat (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    (toLpL E 2 volume (heat E t u) : Lp E 2 (volume : Measure E)) =
      heatSemigroup ENNReal.ofNat_ne_top t (toLpL E 2 volume u : Lp E 2 volume) :=
  coe_toLpL_heatAux t u

/-- The weak gradient of the heat flow on `H¹_σ(E)` is the heat flow of the gradient. -/
theorem weakFDerivL_heat (t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    weakFDerivL E 2 volume (heat E t u) =
      heatSemigroup ENNReal.ofNat_ne_top t (weakFDerivL E 2 volume u) :=
  weakFDerivL_heatAux t u

/-- **The semigroup law** on `H¹_σ(E)`: `e^{(s + t)Δ} u = e^{tΔ} e^{sΔ} u`. -/
theorem heat_add (s t : ℝ≥0) (u : SolenoidalW1p E 2 (volume : Measure E)) :
    heat E (s + t) u = heat E t (heat E s u) := by
  refine eq_of_coe_toLpL_eq ?_
  rw [coe_toLpL_heat, coe_toLpL_heat, coe_toLpL_heat, add_comm s t]
  exact (heatSemigroup (E := E) (F := E) (p := 2)
    ENNReal.ofNat_ne_top).toStronglyContinuousSemigroup.map_add_apply t s _

/-- At time `0` the heat flow on `H¹_σ(E)` is the identity. -/
theorem heat_zero (u : SolenoidalW1p E 2 (volume : Measure E)) : heat E 0 u = u :=
  eq_of_coe_toLpL_eq (by rw [coe_toLpL_heat, heatSemigroup_zero, ContinuousLinearMap.id_apply])

/-- The heat flow is self-adjoint on `L²`: `⟪e^{tΔ} u, v⟫ = ⟪u, e^{tΔ} v⟫` for `u, v ∈ H¹_σ(E)`. -/
theorem inner_heat (t : ℝ≥0) (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    ⟪(toLpL E 2 volume (heat E t u) : Lp E 2 (volume : Measure E)),
        (toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ =
      ⟪(toLpL E 2 volume u : Lp E 2 (volume : Measure E)),
        (toLpL E 2 volume (heat E t v) : Lp E 2 volume)⟫_ℝ := by
  rw [coe_toLpL_heat, coe_toLpL_heat]
  exact (isSelfAdjoint_heatSemigroup t).isSymmetric _ _

/-- The heat flow moves across `TauCeti.SolenoidalW1p.divergenceL`:
`-∫ ⟪F, ∇ e^{tΔ} v⟫ = -∫ ⟪e^{tΔ} F, ∇v⟫`. -/
theorem divergenceL_heat (t : ℝ≥0) (F : Lp (E →L[ℝ] E) 2 (volume : Measure E))
    (v : SolenoidalW1p E 2 (volume : Measure E)) :
    divergenceL volume F (heat E t v) =
      divergenceL volume (heatSemigroup ENNReal.ofNat_ne_top t F) v := by
  rw [divergenceL_apply_apply, divergenceL_apply_apply, weakFDerivL_heat,
    integral_hilbertSchmidtInner_heatSemigroup]

/-- The heat flow moves across the gradient form: `∫ ⟪∇ e^{tΔ} u, ∇v⟫ = ∫ ⟪∇u, ∇ e^{tΔ} v⟫`. -/
theorem gradientForm_heat (t : ℝ≥0) (u v : SolenoidalW1p E 2 (volume : Measure E)) :
    gradientForm volume (heat E t u) v = gradientForm volume u (heat E t v) := by
  rw [gradientForm_apply_apply, gradientForm_apply_apply, weakFDerivL_heat, weakFDerivL_heat,
    integral_hilbertSchmidtInner_heatSemigroup]

end SolenoidalW1p

open SolenoidalW1p

variable {ν a b : ℝ} {f : ℝ → Lp E 2 (volume : Measure E)}
  {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}

/-- **The heat flow of a weak solution of the linear Stokes system.** If `u` is a weak solution on
`(a, b)` with data `f` and `F`, then for every `t ≥ 0` the heat flow `e^{tΔ} u` is a weak solution
with data `e^{tΔ} f` and `e^{tΔ} F`. -/
theorem IsLinearStokesSolution.heat (h : IsLinearStokesSolution ν f F a b u) (t : ℝ≥0) :
    IsLinearStokesSolution ν (fun r ↦ heatSemigroup ENNReal.ofNat_ne_top t (f r))
      (fun r ↦ heatSemigroup ENNReal.ofNat_ne_top t (F r)) a b
      (fun r ↦ SolenoidalW1p.heat E t (u r)) where
  memLp := (SolenoidalW1p.heat E t).comp_memLp' h.memLp
  hasWeakLineDerivOn v := by
    have hv := h.hasWeakLineDerivOn (SolenoidalW1p.heat E t v)
    have h₁ : (fun r ↦ ⟪(toLpL E 2 volume (SolenoidalW1p.heat E t (u r)) :
          Lp E 2 (volume : Measure E)), (toLpL E 2 volume v : Lp E 2 (volume : Measure E))⟫_ℝ) =
        fun r ↦ ⟪(toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)),
          (toLpL E 2 volume (SolenoidalW1p.heat E t v) : Lp E 2 (volume : Measure E))⟫_ℝ :=
      funext fun r ↦ inner_heat t (u r) v
    have h₂ : (fun r ↦ ⟪heatSemigroup ENNReal.ofNat_ne_top t (f r),
          (toLpL E 2 volume v : Lp E 2 volume)⟫_ℝ +
        divergenceL volume (heatSemigroup ENNReal.ofNat_ne_top t (F r)) v -
          ν * gradientForm volume (SolenoidalW1p.heat E t (u r)) v) =
        fun r ↦ ⟪f r, (toLpL E 2 volume (SolenoidalW1p.heat E t v) : Lp E 2 volume)⟫_ℝ +
          divergenceL volume (F r) (SolenoidalW1p.heat E t v) -
            ν * gradientForm volume (u r) (SolenoidalW1p.heat E t v) := by
      funext r
      rw [divergenceL_heat, gradientForm_heat, coe_toLpL_heat]
      congr 2
      exact (isSelfAdjoint_heatSemigroup t).isSymmetric _ _
    rw [h₁, h₂]
    exact hv

end TauCeti
