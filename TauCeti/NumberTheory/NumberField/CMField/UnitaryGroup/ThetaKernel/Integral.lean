/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Theta integrals

Let `Θ = (ω, θ)` be a theta kernel for hermitian spaces `S` and `T` with adelic unitary groups
`G(s)` and `G(t)`, and let `ν` be a measure on `G(t)`. The **theta integral** of a datum `φ` is the
function

  `I(φ)(g) = ∫ θ (ω (g, h) φ) dν(h)`

on `G(s)`. It is meant for the quotient measure of `Γ_T \ G(t)`, the cutoff measure
`Γ_T.cutoffMeasure μ` of a Haar measure `μ`; it is then the theta lift of the constant function
`1` for the kernel with the two groups exchanged (`ThetaKernel.thetaIntegral_eq_swap_lift`).

A datum is **target-bounded** if the kernel is bounded by a power of the height of the first
variable, uniformly in the second: `|θ (ω (g, h) φ)| ≤ C ht_S(g) ^ A` for all `g` and `h`. For a
finite measure the theta integral of such a datum converges, and it is continuous and left
invariant under `Γ_S`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral Θ ν φ`: the theta integral `I(φ)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded Θ φ`: the growth bound
  `|θ (ω (g, h) φ)| ≤ C ht_S(g) ^ A`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.targetBounded Θ`: the subspace of target-bounded data.
* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegralLinearMap Θ ν`: the theta integral as a
  linear map on that subspace.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_omega`: over `Γ_T \ G(t)`,
  `I(ω (k, k') φ)(g) = I(φ)(g k)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_linearMap_eq_thetaIntegral`: a linear map of the
  datum agrees with the theta integral on target-bounded data.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.isAutomorphicFunction_thetaIntegral`:
  the theta integral of a target-bounded datum is automorphic for `S`.

## Attribution

Ported from `New.Exchange.IsTargetBounded`, `New.Exchange.exists_linear_thetaIntegral`,
`New.Exchange.thetaIntegral_pairWeil` and `New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`
in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the kernel is the one of a pair of hermitian
spaces and target-boundedness quantifies over its characters; here the kernel is any theta kernel,
and the measure is a parameter.
-/

public section

noncomputable section

open MeasureTheory Filter Topology NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι κ : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {s : ι → ℤˣ} {t : κ → ℤˣ}

namespace ThetaKernel

variable {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E t} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℂ X] (Θ : ThetaKernel S T X)

/-! ### Target-bounded data -/

/-- A datum `φ` is **target-bounded** if there are `C` and `A` with
`|θ (ω (g, h) φ)| ≤ C ht_S(g) ^ A` for all `g ∈ G(s)` and `h ∈ G(t)`: the kernel has moderate
growth in `g`, uniformly in `h`. -/
def IsTargetBounded (φ : X) : Prop :=
  ∃ (C : ℝ) (A : ℕ), ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ C * S.height g ^ A

theorem isTargetBounded_iff (φ : X) :
    Θ.IsTargetBounded φ ↔ ∃ (C : ℝ) (A : ℕ), ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ C * S.height g ^ A :=
  Iff.rfl

/-- The datum `0` is target-bounded. -/
theorem isTargetBounded_zero : Θ.IsTargetBounded 0 :=
  ⟨0, 0, fun g h ↦ by simp⟩

/-- The sum of two target-bounded data is target-bounded. -/
theorem IsTargetBounded.add {φ φ' : X} (hφ : Θ.IsTargetBounded φ) (hφ' : Θ.IsTargetBounded φ') :
    Θ.IsTargetBounded (φ + φ') := by
  obtain ⟨C, A, hC⟩ := hφ
  obtain ⟨C', A', hC'⟩ := hφ'
  -- As `1 ≤ ht_S(g)`, both bounds are at most a multiple of `ht_S(g) ^ max A A'`.
  refine ⟨max C 0 + max C' 0, max A A', fun g h ↦ ?_⟩
  have hg := S.one_le_height g
  have hpow (B : ℕ) (hB : B ≤ max A A') : S.height g ^ B ≤ S.height g ^ max A A' :=
    pow_le_pow_right₀ hg hB
  have hle (D : ℝ) (B : ℕ) (hB : B ≤ max A A') : D * S.height g ^ B ≤
      max D 0 * S.height g ^ max A A' :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hpow B hB) (le_max_right _ _))
  calc ‖Θ.θ (Θ.ω (g, h) (φ + φ'))‖
      ≤ ‖Θ.θ (Θ.ω (g, h) φ)‖ + ‖Θ.θ (Θ.ω (g, h) φ')‖ := by
        rw [map_add, map_add]
        exact norm_add_le _ _
    _ ≤ max C 0 * S.height g ^ max A A' + max C' 0 * S.height g ^ max A A' :=
        add_le_add ((hC g h).trans (hle C A (le_max_left _ _)))
          ((hC' g h).trans (hle C' A' (le_max_right _ _)))
    _ = (max C 0 + max C' 0) * S.height g ^ max A A' := by ring

/-- A multiple of a target-bounded datum is target-bounded. -/
theorem IsTargetBounded.smul {φ : X} (hφ : Θ.IsTargetBounded φ) (c : ℂ) :
    Θ.IsTargetBounded (c • φ) := by
  obtain ⟨C, A, hC⟩ := hφ
  refine ⟨‖c‖ * C, A, fun g h ↦ ?_⟩
  rw [map_smul, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC g h) (norm_nonneg c)

/-- The subspace of target-bounded data. -/
def targetBounded : Submodule ℂ X where
  carrier := {φ | Θ.IsTargetBounded φ}
  add_mem' := IsTargetBounded.add Θ
  zero_mem' := Θ.isTargetBounded_zero
  smul_mem' c _ hφ := IsTargetBounded.smul Θ hφ c

@[simp]
theorem mem_targetBounded {φ : X} : φ ∈ Θ.targetBounded ↔ Θ.IsTargetBounded φ :=
  Iff.rfl

/-! ### The theta integral -/

variable [MeasurableSpace (adelicUnitaryGroup E t)] (ν : Measure (adelicUnitaryGroup E t))

/-- The **theta integral** `I(φ)(g) = ∫ θ (ω (g, h) φ) dν(h)` of a datum `φ`, for a measure `ν` on
`G(t)`. For the quotient measure `ν` of `Γ_T \ G(t)` it is the integral of the theta kernel over
`[T]`. -/
def thetaIntegral (φ : X) (g : adelicUnitaryGroup E s) : ℂ :=
  ∫ h, Θ.θ (Θ.ω (g, h) φ) ∂ν

theorem thetaIntegral_def (φ : X) (g : adelicUnitaryGroup E s) :
    Θ.thetaIntegral ν φ g = ∫ h, Θ.θ (Θ.ω (g, h) φ) ∂ν :=
  (rfl)

/-- The theta integral is the theta lift of the constant function `1` for the kernel with the two
groups exchanged. -/
theorem thetaIntegral_eq_swap_lift (φ : X) : Θ.thetaIntegral ν φ = Θ.swap.lift ν φ 1 := by
  ext g
  simp [thetaIntegral_def, lift_def]

/-- The theta integral is homogeneous in the datum. -/
theorem thetaIntegral_smul (c : ℂ) (φ : X) :
    Θ.thetaIntegral ν (c • φ) = c • Θ.thetaIntegral ν φ := by
  ext g
  simp only [thetaIntegral_def, map_smul, smul_eq_mul, integral_const_mul, Pi.smul_apply]

/-- **Translation law.** Over `Γ_T \ G(t)`, for the cutoff measure of a right invariant measure
`μ`, acting on the datum by `(k, k')` translates the theta integral on the right by `k`:
`I(ω (k, k') φ)(g) = I(φ)(g k)`. -/
theorem thetaIntegral_omega [OpensMeasurableSpace (adelicUnitaryGroup E t)]
    [MeasurableMul₂ (adelicUnitaryGroup E t)] [Countable T.rationalPoints]
    {μ : Measure (adelicUnitaryGroup E t)} [SFinite μ] [μ.IsMulRightInvariant]
    [SMulInvariantMeasure T.rationalPoints (adelicUnitaryGroup E t) μ]
    [HasOrbitCutoff (Measure.count : Measure T.rationalPoints) (adelicUnitaryGroup E t)]
    (φ : X) (k : adelicUnitaryGroup E s) (k' : adelicUnitaryGroup E t)
    (g : adelicUnitaryGroup E s) :
    Θ.thetaIntegral (T.rationalPoints.cutoffMeasure μ) (Θ.ω (k, k') φ) g =
      Θ.thetaIntegral (T.rationalPoints.cutoffMeasure μ) φ (g * k) := by
  -- The lift of `1` for the exchanged kernel is equivariant, and `1` is unchanged by translation.
  have h := Θ.swap.lift_omega_comp_mul_right (μ := μ) (y := 1) measurable_const
    (fun _ _ _ ↦ rfl) φ k' k g
  simp only [swap_omega_apply] at h
  rw [thetaIntegral_eq_swap_lift, thetaIntegral_eq_swap_lift]
  exact h

section Finite

variable [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure ν]

variable {Θ} in
/-- For a finite measure, the integrand `h ↦ θ (ω (g, h) φ)` of the theta integral of a
target-bounded datum is integrable. -/
theorem IsTargetBounded.integrable {φ : X} (hφ : Θ.IsTargetBounded φ)
    (g : adelicUnitaryGroup E s) : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν := by
  obtain ⟨C, A, hC⟩ := hφ
  exact .of_bound (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable _
    (.of_forall fun h ↦ hC g h)

/-- For a finite measure, the theta integral as a linear map on the target-bounded data. -/
def thetaIntegralLinearMap : Θ.targetBounded →ₗ[ℂ] adelicUnitaryGroup E s → ℂ where
  toFun φ := Θ.thetaIntegral ν φ
  map_add' φ φ' := by
    ext g
    simp only [Submodule.coe_add, thetaIntegral_def, map_add, Pi.add_apply]
    exact integral_add (φ.property.integrable ν g) (φ'.property.integrable ν g)
  map_smul' c φ := by
    simp only [Submodule.coe_smul, thetaIntegral_smul, RingHom.id_apply]

@[simp]
theorem thetaIntegralLinearMap_apply (φ : Θ.targetBounded) :
    Θ.thetaIntegralLinearMap ν φ = Θ.thetaIntegral ν φ :=
  (rfl)

/-- For a finite measure, there is a linear map of the datum that agrees with the theta integral on
the target-bounded data. -/
theorem exists_linearMap_eq_thetaIntegral :
    ∃ Λ : X →ₗ[ℂ] adelicUnitaryGroup E s → ℂ,
      ∀ φ, Θ.IsTargetBounded φ → Λ φ = Θ.thetaIntegral ν φ := by
  obtain ⟨Λ, hΛ⟩ := (Θ.thetaIntegralLinearMap ν).exists_extend
  exact ⟨Λ, fun φ hφ ↦ LinearMap.congr_fun hΛ ⟨φ, hφ⟩⟩

variable {Θ} in
/-- **Automorphy.** For a finite measure, the theta integral of a target-bounded datum is
continuous and left invariant under the rational points of `S`. -/
theorem IsTargetBounded.isAutomorphicFunction_thetaIntegral {φ : X}
    (hφ : Θ.IsTargetBounded φ) : S.IsAutomorphicFunction (Θ.thetaIntegral ν φ) := by
  obtain ⟨C, A, hC⟩ := hφ
  have : LocallyCompactSpace (adelicUnitaryGroup E s) :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).locallyCompactSpace
  refine ⟨continuous_iff_continuousAt.2 fun g₀ ↦ ?_, fun γ hγ g ↦ ?_⟩
  · -- On a compact neighbourhood `K` of `g₀` the height is bounded by some `H`, so the kernel is
    -- dominated by the constant `max C 0 * H ^ A`, integrable for the finite measure `ν`.
    obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds g₀
    obtain ⟨H, hH⟩ := S.exists_height_le_of_isCompact hK
    refine continuousAt_of_dominated (bound := fun _ ↦ max C 0 * H ^ A)
      (.of_forall fun g ↦
        (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable)
      (eventually_of_mem hK₀ fun g hg ↦ .of_forall fun h ↦ (hC g h).trans ?_)
      (integrable_const _) (.of_forall fun h ↦ by fun_prop)
    have hpos := (S.height_pos g).le
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hpos (hH g hg) A) (by positivity)
      (le_max_right _ _)
  · simp only [thetaIntegral_def, Θ.theta_omega_rationalPoints_mul hγ]

end Finite

end ThetaKernel

end TauCeti.FramedHermitianSpace
