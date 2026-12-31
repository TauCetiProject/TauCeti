/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Lift
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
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

A datum is **target-bounded** if the kernel is bounded, uniformly in the second variable, by a
function of moderate growth of the first: `|θ (ω (g, h) φ)| ≤ m(g)` for all `g` and `h`, with
`|m(g)| ≤ C ht_S(g) ^ A`. For a finite measure the theta integral of such a datum converges, and
it is continuous and left invariant under `Γ_S`.

## Main definitions

* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral Θ ν φ`: the theta integral `I(φ)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded Θ φ`: the bound
  `|θ (ω (g, h) φ)| ≤ m(g)` by a function `m` of moderate growth.
* `TauCeti.FramedHermitianSpace.ThetaKernel.targetBounded Θ`: the subspace of target-bounded data.
* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegralLinearMap Θ ν`: the theta integral as a
  linear map on that subspace.

## Main results

* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.of_norm_le_mul_height_pow`: a datum
  whose kernel is at most `c ht_S(g) ^ B` is target-bounded.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.exists_norm_le_of_isCompact`: the
  kernel of a target-bounded datum is bounded on the translates by rational points of a compact
  set.
* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_omega`: over `Γ_T \ G(t)`,
  `I(ω (k, k') φ)(g) = I(φ)(g k)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_integral`: for an integrable family
  `φ_y` whose kernel is integrable on `G(t) × Y`, `I(∫ φ_y dρ(y))(g) = ∫ I(φ_y)(g) dρ(y)`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_linearMap_eq_thetaIntegral`: a linear map of the
  datum agrees with the theta integral on target-bounded data.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_thetaIntegral_of_integrable`:
  at a source point where the kernel is integrable for every datum, the theta integral agrees
  with a continuous linear form of the datum.
* `TauCeti.FramedHermitianSpace.ThetaKernel.exists_continuousLinearMap_thetaIntegral`: if the
  constant function `1` decays rapidly on `G(t)`, the values of the theta integral are continuous
  linear forms of the datum.
* `TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.isAutomorphicFunction_thetaIntegral`:
  the theta integral of a target-bounded datum is automorphic for `S`.
* `TauCeti.FramedHermitianSpace.ThetaKernel.integral_thetaIntegral_eq_integral_swap_thetaIntegral`:
  for finite measures on groups on which the constant functions decay rapidly, the theta integrals
  over the two groups have the same integral over the other group.
* `TauCeti.FramedHermitianSpace.ThetaKernel.measureReal_univ_mul_eq_of_thetaIntegral_ae_eq`:
  under the same hypotheses, if both theta integrals are constant almost everywhere, the constants
  agree up to the volumes of the two groups.

## Attribution

Ported from `New.Exchange.IsTargetBounded`, `New.Exchange.exists_linear_thetaIntegral`,
`New.Exchange.thetaIntegral_pairWeil` and `New.Exchange.IsTargetBounded.isAutFunction_thetaIntegral`
in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). There the kernel is the one of a pair of hermitian
spaces and target-boundedness quantifies over its characters; here the kernel is any theta kernel,
and the measure is a parameter. The bound on compact sets modulo rational points
(`TauCeti.FramedHermitianSpace.ThetaKernel.IsTargetBounded.exists_norm_le_of_isCompact`) follows the
bound in `New.Exchange.integral_thetaIntegral_lineRadical` in
`src/Lib/SiegelWeil/Tower/ConstantTerm.lean` of the same repository and revision. The theta
integral of an integral of data (`TauCeti.FramedHermitianSpace.ThetaKernel.thetaIntegral_integral`)
is adapted from `New.Exchange.integral_coneKernel` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` there, where the data are the local data of
the cone integrand.
The comparison of two constant theta integrals
(`TauCeti.FramedHermitianSpace.ThetaKernel.measureReal_univ_mul_eq_of_thetaIntegral_ae_eq`) is
adapted from `New.Exchange.eq_mul_of_integral_pairTheta` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of the same repository and revision, where
the two spaces are the same definite space.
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

/-- A datum `φ` is **target-bounded** if the kernel `θ (ω (g, h) φ)` is bounded, uniformly in
`h ∈ G(t)`, by a function of `g ∈ G(s)` of moderate growth: `|θ (ω (g, h) φ)| ≤ m(g)` with
`|m(g)| ≤ C ht_S(g) ^ A`. -/
def IsTargetBounded (φ : X) : Prop :=
  ∃ m : adelicUnitaryGroup E s → ℝ, S.HasModerateGrowth m ∧ ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ m g

theorem isTargetBounded_iff (φ : X) :
    Θ.IsTargetBounded φ ↔
      ∃ m : adelicUnitaryGroup E s → ℝ, S.HasModerateGrowth m ∧ ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ m g :=
  Iff.rfl

variable {Θ} in
/-- A datum whose kernel is bounded by a multiple of a power of the height, `|θ (ω (g, h) φ)| ≤
c ht_S(g) ^ B` for all `g` and `h`, is target-bounded. -/
theorem IsTargetBounded.of_norm_le_mul_height_pow {φ : X} {c : ℝ} {B : ℕ}
    (hφ : ∀ g h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ c * S.height g ^ B) : Θ.IsTargetBounded φ :=
  ⟨fun g ↦ c * S.height g ^ B, S.hasModerateGrowth_iff.2 ⟨‖c‖, B, fun g ↦ by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (S.height_pos g).le B)]⟩, hφ⟩

/-- The datum `0` is target-bounded. -/
theorem isTargetBounded_zero : Θ.IsTargetBounded 0 :=
  ⟨0, hasModerateGrowth_zero, fun g h ↦ by simp⟩

/-- The sum of two target-bounded data is target-bounded. -/
theorem IsTargetBounded.add {φ φ' : X} (hφ : Θ.IsTargetBounded φ) (hφ' : Θ.IsTargetBounded φ') :
    Θ.IsTargetBounded (φ + φ') := by
  obtain ⟨m, hm, hb⟩ := hφ
  obtain ⟨m', hm', hb'⟩ := hφ'
  refine ⟨m + m', hm.add hm', fun g h ↦ ?_⟩
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (hb g h) (hb' g h))

/-- A multiple of a target-bounded datum is target-bounded. -/
theorem IsTargetBounded.smul {φ : X} (hφ : Θ.IsTargetBounded φ) (c : ℂ) :
    Θ.IsTargetBounded (c • φ) := by
  obtain ⟨m, hm, hb⟩ := hφ
  refine ⟨‖c‖ • m, hm.const_smul ‖c‖, fun g h ↦ ?_⟩
  rw [map_smul, map_smul, norm_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hb g h) (norm_nonneg c)

variable {Θ} in
/-- **Target-bounded kernels are bounded on compact sets modulo rational points.** For a
target-bounded datum `φ` and a compact set `K ⊆ G(s)`, there is `C` with `‖θ (ω (g, h) φ)‖ ≤ C`
for all `h ∈ G(t)` and all `g ∈ G(s)` that a rational point of `S` moves into `K`. -/
theorem IsTargetBounded.exists_norm_le_of_isCompact {φ : X} (hφ : Θ.IsTargetBounded φ)
    {K : Set (adelicUnitaryGroup E s)} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ γ ∈ S.rationalPoints, ∀ g, γ * g ∈ K → ∀ h, ‖Θ.θ (Θ.ω (g, h) φ)‖ ≤ C := by
  obtain ⟨m, hm, hb⟩ := hφ
  obtain ⟨C, hC₀, A, hC⟩ := hm.exists_nonneg
  obtain ⟨H, hH⟩ := S.exists_height_le_of_isCompact hK
  refine ⟨C * H ^ A, fun γ hγ g hg h ↦ ?_⟩
  rw [← Θ.theta_omega_rationalPoints_mul hγ]
  exact ((hb _ h).trans (Real.le_norm_self _)).trans ((hC _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.height_pos _).le (hH _ hg) A) hC₀))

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

/-- The theta integral of the datum `0` is zero. -/
@[simp]
theorem thetaIntegral_zero : Θ.thetaIntegral ν 0 = 0 := by
  ext g
  simp [thetaIntegral_def]

/-- The theta integral is homogeneous in the datum. -/
theorem thetaIntegral_smul (c : ℂ) (φ : X) :
    Θ.thetaIntegral ν (c • φ) = c • Θ.thetaIntegral ν φ := by
  ext g
  rw [thetaIntegral_eq_swap_lift, thetaIntegral_eq_swap_lift, Pi.smul_apply, smul_eq_mul]
  exact Θ.swap.lift_smul_datum ν c φ 1 g

/-- The theta integral is additive in the datum, for integrable kernels. -/
theorem thetaIntegral_add {φ φ' : X} {g : adelicUnitaryGroup E s}
    (hφ : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν)
    (hφ' : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ')) ν) :
    Θ.thetaIntegral ν (φ + φ') g = Θ.thetaIntegral ν φ g + Θ.thetaIntegral ν φ' g := by
  simp only [thetaIntegral_eq_swap_lift]
  exact Θ.swap.lift_add_datum ν (by simpa [swap_omega_apply, swap_theta] using hφ)
    (by simpa [swap_omega_apply, swap_theta] using hφ')

/-- At a source point where the theta kernel is integrable for every datum, the theta integral
agrees with a continuous linear form on the complete space of data. -/
theorem exists_continuousLinearMap_thetaIntegral_of_integrable [CompleteSpace X]
    {g : adelicUnitaryGroup E s}
    (h_int : ∀ φ, Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν) :
    ∃ L : X →L[ℂ] ℂ, ∀ φ, Θ.thetaIntegral ν φ g = L φ := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.exists_apply_eq_integral
    (F := fun h ↦ Θ.θ.comp (Θ.ω.toContRepresentation (g, h))) fun φ ↦ by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply]
        using h_int φ
  refine ⟨L, fun φ ↦ ?_⟩
  simpa only [thetaIntegral_def, ContinuousLinearMap.comp_apply,
    ContinuousRep.toContRepresentation_apply] using (hL φ).symm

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

section Integral

variable [CompleteSpace X] [SFinite ν] {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} [SFinite ρ]
  {φ : Y → X}

/-- **The theta integral of an integral of data, over the product.** Let `ν` and `ρ` be s-finite,
`φ_y` an integrable family of data over `(Y, ρ)`, and `(h, y) ↦ θ(ω(g, h) φ_y)` integrable on
`G(t) × Y`. Then `I(∫ φ_y dρ(y))(g)` is the integral of this kernel over `G(t) × Y`. -/
theorem thetaIntegral_integral_eq_integral_prod (hφ : Integrable φ ρ) {g : adelicUnitaryGroup E s}
    (hK : Integrable (fun p : adelicUnitaryGroup E t × Y ↦ Θ.θ (Θ.ω (g, p.1) (φ p.2))) (ν.prod ρ)) :
    Θ.thetaIntegral ν (∫ y, φ y ∂ρ) g = ∫ p, Θ.θ (Θ.ω (g, p.1) (φ p.2)) ∂ν.prod ρ := by
  rw [integral_prod _ hK, thetaIntegral_def]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousRep.toContRepresentation_apply] using
    ((Θ.θ.comp (Θ.ω.toContRepresentation (g, h))).integral_comp_comm hφ).symm

/-- **The theta integral of an integral of data** is the integral of the theta integrals. Let `ν`
and `ρ` be s-finite, `φ_y` an integrable family of data over `(Y, ρ)`, and
`(h, y) ↦ θ(ω(g, h) φ_y)` integrable on `G(t) × Y`. Then
`I(∫ φ_y dρ(y))(g) = ∫ I(φ_y)(g) dρ(y)`. -/
theorem thetaIntegral_integral (hφ : Integrable φ ρ) {g : adelicUnitaryGroup E s}
    (hK : Integrable (fun p : adelicUnitaryGroup E t × Y ↦ Θ.θ (Θ.ω (g, p.1) (φ p.2))) (ν.prod ρ)) :
    Θ.thetaIntegral ν (∫ y, φ y ∂ρ) g = ∫ y, Θ.thetaIntegral ν (φ y) g ∂ρ := by
  rw [Θ.thetaIntegral_integral_eq_integral_prod ν hφ hK, integral_prod_symm _ hK]
  simp only [thetaIntegral_def]

end Integral

section Finite

variable [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure ν]

variable {Θ} in
/-- For a finite measure, the integrand `h ↦ θ (ω (g, h) φ)` of the theta integral of a
target-bounded datum is integrable. -/
theorem IsTargetBounded.integrable {φ : X} (hφ : Θ.IsTargetBounded φ)
    (g : adelicUnitaryGroup E s) : Integrable (fun h ↦ Θ.θ (Θ.ω (g, h) φ)) ν := by
  obtain ⟨m, -, hb⟩ := hφ
  exact .of_bound (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable _
    (.of_forall fun h ↦ hb g h)

variable {Θ} in
/-- For a finite measure, the theta integral is additive on target-bounded data. -/
theorem IsTargetBounded.thetaIntegral_add {φ φ' : X} (hφ : Θ.IsTargetBounded φ)
    (hφ' : Θ.IsTargetBounded φ') :
    Θ.thetaIntegral ν (φ + φ') = Θ.thetaIntegral ν φ + Θ.thetaIntegral ν φ' := by
  ext g
  exact Θ.thetaIntegral_add ν (hφ.integrable ν g) (hφ'.integrable ν g)

/-- For a finite measure, the theta integral as a linear map on the target-bounded data. -/
def thetaIntegralLinearMap : Θ.targetBounded →ₗ[ℂ] adelicUnitaryGroup E s → ℂ where
  toFun φ := Θ.thetaIntegral ν φ
  map_add' φ φ' := φ.property.thetaIntegral_add ν φ'.property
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

/-- **Continuity in the datum.** Let `ν` be finite and let the constant function `1` decay rapidly
on `G(t)`, as it does if `T` is definite (`FramedHermitianSpace.hasRapidDecay_iff_of_definite`).
Then for each `g` the value `I(φ)(g)` of the theta integral is a continuous linear form of the
datum `φ`. -/
theorem exists_continuousLinearMap_thetaIntegral
    (hT : T.HasRapidDecay (1 : adelicUnitaryGroup E t → ℂ)) :
    ∃ L : adelicUnitaryGroup E s → X →L[ℂ] ℂ, ∀ φ g, Θ.thetaIntegral ν φ g = L g φ := by
  simp only [thetaIntegral_eq_swap_lift]
  exact Θ.swap.exists_continuousLinearMap_lift ν hT aestronglyMeasurable_const

variable {Θ} in
/-- **Automorphy.** For a finite measure, the theta integral of a target-bounded datum is
continuous and left invariant under the rational points of `S`. -/
theorem IsTargetBounded.isAutomorphicFunction_thetaIntegral {φ : X}
    (hφ : Θ.IsTargetBounded φ) : S.IsAutomorphicFunction (Θ.thetaIntegral ν φ) := by
  have : LocallyCompactSpace (adelicUnitaryGroup E s) :=
    (adelicUnitaryGroup.isClosedEmbedding_toMatrixProd (E := E) s).locallyCompactSpace
  refine ⟨continuous_iff_continuousAt.2 fun g₀ ↦ ?_, fun γ hγ g ↦ ?_⟩
  · -- On a compact neighbourhood `K` of `g₀` the kernel is dominated by a constant, integrable
    -- for the finite measure `ν`.
    obtain ⟨K, hK, hK₀⟩ := exists_compact_mem_nhds g₀
    obtain ⟨C, hC⟩ := hφ.exists_norm_le_of_isCompact hK
    refine continuousAt_of_dominated (bound := fun _ ↦ C)
      (.of_forall fun g ↦
        (by fun_prop : Continuous fun h ↦ Θ.θ (Θ.ω (g, h) φ)).aestronglyMeasurable)
      (eventually_of_mem hK₀ fun g hg ↦ .of_forall fun h ↦
        hC 1 (one_mem _) g (by rwa [one_mul]) h)
      (integrable_const _) (.of_forall fun h ↦ by fun_prop)
  · simp only [thetaIntegral_def, Θ.theta_omega_rationalPoints_mul hγ]

end Finite

/-! ### Exchanging the two groups -/

section Swap

variable [OpensMeasurableSpace (adelicUnitaryGroup E t)] [IsFiniteMeasure ν]
  [MeasurableSpace (adelicUnitaryGroup E s)] [OpensMeasurableSpace (adelicUnitaryGroup E s)]
  (μ : Measure (adelicUnitaryGroup E s)) [IsFiniteMeasure μ]

/-- **Fubini for the theta kernel.** Let `μ` and `ν` be finite measures on `G(s)` and `G(t)`, and
let the constant functions decay rapidly on both groups, as they do for positive definite spaces.
Then the theta kernel has the same integral over `G(s) × G(t)` in both orders: the integral over
`G(s)` of the theta integral over `G(t)` is the integral over `G(t)` of the theta integral over
`G(s)`. -/
theorem integral_thetaIntegral_eq_integral_swap_thetaIntegral
    (hS : S.HasRapidDecay (1 : adelicUnitaryGroup E s → ℂ))
    (hT : T.HasRapidDecay (1 : adelicUnitaryGroup E t → ℂ)) (φ : X) :
    ∫ g, Θ.thetaIntegral ν φ g ∂μ = ∫ h, Θ.swap.thetaIntegral μ φ h ∂ν := by
  have h := Θ.integral_mul_lift_eq_integral_mul_swap_lift μ ν hS aestronglyMeasurable_const hT
    aestronglyMeasurable_const φ
  simpa [thetaIntegral_eq_swap_lift] using h.symm

/-- Let `μ` and `ν` be finite measures on `G(s)` and `G(t)`, and let the constant functions decay
rapidly on both groups. If the theta integral over `G(t)` is a constant `a` almost everywhere on
`G(s)` and the theta integral over `G(s)` is a constant `b` almost everywhere on `G(t)`, then `a`
and `b` agree up to the volumes: `μ(G(s)) a = ν(G(t)) b`. -/
theorem measureReal_univ_mul_eq_of_thetaIntegral_ae_eq
    (hS : S.HasRapidDecay (1 : adelicUnitaryGroup E s → ℂ))
    (hT : T.HasRapidDecay (1 : adelicUnitaryGroup E t → ℂ)) {φ : X} {a b : ℂ}
    (ha : Θ.thetaIntegral ν φ =ᵐ[μ] fun _ ↦ a) (hb : Θ.swap.thetaIntegral μ φ =ᵐ[ν] fun _ ↦ b) :
    μ.real Set.univ * a = ν.real Set.univ * b := by
  have h := Θ.integral_thetaIntegral_eq_integral_swap_thetaIntegral ν μ hS hT φ
  rw [integral_congr_ae ha, integral_congr_ae hb] at h
  simpa using h

end Swap

end ThetaKernel

end TauCeti.FramedHermitianSpace
