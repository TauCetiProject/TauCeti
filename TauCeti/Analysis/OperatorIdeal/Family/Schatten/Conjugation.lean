/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density

/-!
# Conjugating Schatten classes by unitaries

For linear isometric equivalences `V : F ≃ F'` and `W : E ≃ E'` of Hilbert spaces, two-sided
multiplication `X ↦ V X W⁻¹` is a linear isometric equivalence
`S_p(E, F) ≃ S_p(E', F')` of Schatten classes (`LinearIsometryEquiv.schattenClassCongr`, in the
file on invariances of the Schatten gauge), for every `1 ≤ p ≤ ∞`. This covers the trace class
`S_1` and, at `p = ∞`, the compact operators. For `V = W` it is the conjugation `X ↦ V X V⁻¹`,
which preserves the trace (`LinearIsometryEquiv.trace_toContinuousLinearMap_schattenClassCongr`).

The main result is continuity in the ideal norm. If `a ↦ V a` and `a ↦ W a` are strongly continuous,
that is `a ↦ V a y` and `a ↦ W a x` are continuous for all vectors, then every orbit
`a ↦ V a X (W a)⁻¹` is continuous in `‖·‖_p`
(`LinearIsometryEquiv.continuous_schattenClassCongr_apply`), and since each map is an isometry the
action is jointly continuous in `(a, X)` (`LinearIsometryEquiv.continuous_schattenClassCongr`).
For the unitary group in the strong operator topology this says that conjugation is a jointly
continuous action of `TauCeti.StrongUnitary 𝕜 H` on each Schatten class
(`TauCeti.StrongUnitary.continuous_schattenClassCongr`). For a general `X ∈ B(H)` the orbit need
not be continuous in the operator norm; compactness of the elements of `S_p` is what makes their
orbits continuous, in `‖·‖_p` and in particular in the operator norm at `p = ∞`. This is the
continuity that lets one integrate the conjugation action of a strongly continuous unitary
representation against integrable functions.

The convergence `V_i X W_i⁻¹ → V X W⁻¹` is the case of uniformly bounded factors of
`TauCeti.tendsto_schattenGauge_comp_comp_sub_comp_comp`: an operator of finite Schatten gauge is
compact, so a uniformly bounded strongly convergent net multiplied by it converges in `‖·‖_p`.
Joint continuity then follows from Mathlib's criterion for maps that are continuous in one
variable and uniformly Lipschitz in the other.

## Main definitions and results

* `ContinuousLinearMap.trace_conjContinuousAlgEquiv` (in the trace file): `Tr (e T e⁻¹) = Tr T`.
* `LinearIsometryEquiv.trace_toContinuousLinearMap_schattenClassCongr`: conjugation preserves the
  trace.
* `LinearIsometryEquiv.tendsto_schattenClassCongr_apply`: strong convergence of `V_i` and `W_i`
  gives convergence of `V_i X W_i⁻¹` in `S_p`.
* `LinearIsometryEquiv.continuous_schattenClassCongr`: joint continuity for strongly continuous
  families.

## References

* R. F. Werner, *Quantum harmonic analysis on phase space*, J. Math. Phys. 25 (1984), 1404–1411,
  Section 3.
* F. Luef and E. Skrettingland, *Convolutions for localization operators*, J. Math. Pures Appl. 118
  (2018), 288–316, Section 3.
-/

public section

noncomputable section

open Filter ContinuousLinearMap TauCeti TauCeti.SchattenClass
open scoped ENNReal NNReal Topology

namespace LinearIsometryEquiv

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {E F E' F' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']

omit [CompleteSpace E] [CompleteSpace F] in
/-- A linear isometric equivalence has operator norm at most one. -/
private theorem nnnorm_coe_le_one (U : E ≃ₗᵢ[𝕜] F) : ‖(U : E →L[𝕜] F)‖₊ ≤ 1 := by
  rw [← toContinuousLinearMap_toLinearIsometry, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_one]
  exact U.toLinearIsometry.norm_toContinuousLinearMap_le

/-- **Conjugation preserves the trace**: `Tr (V X V⁻¹) = Tr X`. -/
theorem trace_toContinuousLinearMap_schattenClassCongr (V : E ≃ₗᵢ[𝕜] F)
    (X : SchattenClass 𝕜 p E E) :
    (V.schattenClassCongr V X).toContinuousLinearMap.trace = X.toContinuousLinearMap.trace := by
  simpa only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
    ← LinearIsometryEquiv.toContinuousLinearEquiv_symm, toContinuousLinearMap_schattenClassCongr]
    using ContinuousLinearMap.trace_conjContinuousAlgEquiv V.toContinuousLinearEquiv
      X.toContinuousLinearMap

/-! ### Continuity in the ideal norm -/

/-- **Continuity of conjugation in the ideal norm.** If `V_i → V` and `W_i → W` strongly, then
`V_i X W_i⁻¹ → V X W⁻¹` in `S_p` for every `X ∈ S_p`, including the compact operators at
`p = ∞`. -/
theorem tendsto_schattenClassCongr_apply {ι : Type*} {l : Filter ι} {V : ι → F ≃ₗᵢ[𝕜] F'}
    {W : ι → E ≃ₗᵢ[𝕜] E'} {V₀ : F ≃ₗᵢ[𝕜] F'} {W₀ : E ≃ₗᵢ[𝕜] E'}
    (hV : ∀ y, Tendsto (fun i ↦ V i y) l (𝓝 (V₀ y)))
    (hW : ∀ x, Tendsto (fun i ↦ W i x) l (𝓝 (W₀ x))) (X : SchattenClass 𝕜 p E F) :
    Tendsto (fun i ↦ (V i).schattenClassCongr (W i) X) l (𝓝 (V₀.schattenClassCongr W₀ X)) := by
  rw [tendsto_iff_tendsto_schattenGauge_sub]
  simpa only [toContinuousLinearMap_schattenClassCongr] using
    tendsto_schattenGauge_comp_comp_sub_comp_comp p (by simpa using X.gauge_lt_top)
      (fun i ↦ nnnorm_coe_le_one (V i)) (fun i ↦ nnnorm_coe_le_one (W i).symm)
      (fun y ↦ by simpa using hV y) fun x ↦ by simpa [adjoint_eq_symm] using hW x

/-- **Norm-continuous orbits.** If `a ↦ V a` and `a ↦ W a` are strongly continuous, then for
every `X ∈ S_p` the orbit `a ↦ V a X (W a)⁻¹` is continuous in `S_p`. -/
theorem continuous_schattenClassCongr_apply {α : Type*} [TopologicalSpace α]
    {V : α → F ≃ₗᵢ[𝕜] F'} {W : α → E ≃ₗᵢ[𝕜] E'} (hV : ∀ y, Continuous fun a ↦ V a y)
    (hW : ∀ x, Continuous fun a ↦ W a x) (X : SchattenClass 𝕜 p E F) :
    Continuous fun a ↦ (V a).schattenClassCongr (W a) X :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_schattenClassCongr_apply (fun y ↦ (hV y).continuousAt)
      (fun x ↦ (hW x).continuousAt) X

/-- **Joint continuity.** If `a ↦ V a` and `a ↦ W a` are strongly continuous, then
`(a, X) ↦ V a X (W a)⁻¹` is jointly continuous on `α × S_p(E, F)`. -/
theorem continuous_schattenClassCongr {α : Type*} [TopologicalSpace α]
    {V : α → F ≃ₗᵢ[𝕜] F'} {W : α → E ≃ₗᵢ[𝕜] E'} (hV : ∀ y, Continuous fun a ↦ V a y)
    (hW : ∀ x, Continuous fun a ↦ W a x) :
    Continuous fun q : α × SchattenClass 𝕜 p E F ↦ (V q.1).schattenClassCongr (W q.1) q.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun a ↦ ((V a).schattenClassCongr (W a)).lipschitzWith)
    (continuous_schattenClassCongr_apply hV hW)

end LinearIsometryEquiv

namespace TauCeti.StrongUnitary

variable {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Conjugation is a continuous action of the strong unitary group.** The map
`(u, X) ↦ u X u⁻¹` is jointly continuous on `StrongUnitary 𝕜 H × S_p(H)`. -/
theorem continuous_schattenClassCongr :
    Continuous fun q : StrongUnitary 𝕜 H × SchattenClass 𝕜 p H H ↦
      (linearIsometryEquiv q.1).schattenClassCongr (linearIsometryEquiv q.1) q.2 := by
  have h (ξ : H) : Continuous fun u : StrongUnitary 𝕜 H ↦ linearIsometryEquiv u ξ := by
    simpa only [linearIsometryEquiv_apply] using continuous_eval_const ξ
  exact LinearIsometryEquiv.continuous_schattenClassCongr h h

end TauCeti.StrongUnitary
