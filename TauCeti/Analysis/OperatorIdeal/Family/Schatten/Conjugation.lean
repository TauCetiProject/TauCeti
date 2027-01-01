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
`S_p(E, F) ≃ S_p(E', F')` of Schatten classes (`LinearIsometryEquiv.schattenClassCongr`), for every
`1 ≤ p ≤ ∞`. This covers the trace class `S_1` and, at `p = ∞`, the compact operators. For
`V = W` it is the conjugation `X ↦ V X V⁻¹`, which preserves the trace
(`LinearIsometryEquiv.trace_toContinuousLinearMap_schattenClassCongr`).

The main result is continuity in the ideal norm. If `a ↦ V a` and `a ↦ W a` are strongly continuous,
that is `a ↦ V a y` and `a ↦ W a x` are continuous for all vectors, then every orbit
`a ↦ V a X (W a)⁻¹` is continuous in `‖·‖_p`
(`LinearIsometryEquiv.continuous_schattenClassCongr_apply`), and since each map is an isometry the
action is jointly continuous in `(a, X)` (`LinearIsometryEquiv.continuous_schattenClassCongr`).
For the unitary group in the strong operator topology this says that conjugation is a jointly
continuous action of `TauCeti.StrongUnitary 𝕜 H` on each Schatten class
(`TauCeti.StrongUnitary.continuous_schattenClassCongr`). Strong continuity does not give
continuity in the operator norm on all of `B(H)`: the Schatten norm topology is what makes
conjugation orbits continuous. This is the continuity that lets one integrate the conjugation
action of a strongly continuous unitary representation against integrable functions.

The proof splits `V_a X W_a⁻¹ - V_b X W_b⁻¹` as `(V_a - V_b) X W_a⁻¹ + V_b X (W_a⁻¹ - W_b⁻¹)`.
An operator of finite Schatten gauge is compact, so a uniformly bounded strongly null net
multiplied by it tends to zero in `‖·‖_p`
(`TauCeti.tendsto_schattenGauge_comp_of_tendsto_apply`).

## Main definitions and results

* `LinearIsometryEquiv.schattenClassCongr`: the isometric equivalence `X ↦ V X W⁻¹` of Schatten
  classes, with `symm`, `refl` and `trans` lemmas and compatibility with the inclusions
  `S_p ⊆ S_q`.
* `ContinuousLinearMap.trace_conjContinuousAlgEquiv` (in the trace file): `Tr (e T e⁻¹) = Tr T`.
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
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-! ### The isometric equivalence -/

/-- Linear isometric equivalences `V : F ≃ F'` and `W : E ≃ E'` identify the Schatten classes
`S_p(E, F)` and `S_p(E', F')` isometrically by `X ↦ V X W⁻¹`. For `V = W` this is conjugation by a
unitary. -/
def schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    SchattenClass 𝕜 p E F ≃ₗᵢ[𝕜] SchattenClass 𝕜 p E' F' where
  toLinearEquiv := .ofLinearMap (compCompₗ (V : F →L[𝕜] F') (W.symm : E' →L[𝕜] E))
    (compCompₗ (V.symm : F' →L[𝕜] F) (W : E →L[𝕜] E'))
    (LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext <| by ext; simp)
    (LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext <| by ext; simp)
  norm_map' X := by
    rw [← toReal_eNorm, ← toReal_eNorm X, enorm_eq_schattenGauge, enorm_eq_schattenGauge,
      LinearEquiv.coe_ofLinearMap, toContinuousLinearMap_compCompₗ]
    exact congrArg ENNReal.toReal
      (schattenGauge_linearIsometryEquiv_comp_comp_symm p V X.toContinuousLinearMap W)

/-- The operator underlying the image of `X` is `V X W⁻¹`. -/
@[simp]
theorem toContinuousLinearMap_schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E')
    (X : SchattenClass 𝕜 p E F) :
    (V.schattenClassCongr W X).toContinuousLinearMap =
      (V : F →L[𝕜] F') ∘L X.toContinuousLinearMap ∘L (W.symm : E' →L[𝕜] E) :=
  toContinuousLinearMap_compCompₗ _ _ X

/-- The inverse of `X ↦ V X W⁻¹` is `Y ↦ V⁻¹ Y W`. -/
@[simp]
theorem symm_schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    (V.schattenClassCongr W).symm = V.symm.schattenClassCongr (p := p) W.symm :=
  LinearIsometryEquiv.ext fun _ ↦ OperatorGauge.Carrier.ext (rfl)

/-- The identities induce the identity of `S_p(E, F)`. -/
@[simp]
theorem schattenClassCongr_refl :
    (refl 𝕜 F).schattenClassCongr (refl 𝕜 E) = refl 𝕜 (SchattenClass 𝕜 p E F) :=
  LinearIsometryEquiv.ext fun X ↦ OperatorGauge.Carrier.ext <| by ext; simp

/-- The identifications along composed equivalences compose. -/
theorem schattenClassCongr_trans (V : F ≃ₗᵢ[𝕜] F') (V' : F' ≃ₗᵢ[𝕜] F'') (W : E ≃ₗᵢ[𝕜] E')
    (W' : E' ≃ₗᵢ[𝕜] E'') :
    (V.trans V').schattenClassCongr (W.trans W') =
      (V.schattenClassCongr (p := p) W).trans (V'.schattenClassCongr W') :=
  LinearIsometryEquiv.ext fun X ↦ OperatorGauge.Carrier.ext <| by ext; simp

/-- As an isometric embedding, `X ↦ V X W⁻¹` is the embedding `X ↦ V X W†` along the underlying
isometries. -/
theorem toLinearIsometry_schattenClassCongr (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') :
    (V.schattenClassCongr W).toLinearIsometry =
      V.toLinearIsometry.schattenClassMap (p := p) W.toLinearIsometry :=
  LinearIsometry.ext fun X ↦ OperatorGauge.Carrier.ext <| by
    have hV : V.toLinearIsometry.toContinuousLinearMap = (V : F →L[𝕜] F') := by ext; simp
    have hW : W.toLinearIsometry.toContinuousLinearMap = (W : E →L[𝕜] E') := by ext; simp
    simp [hV, hW, W.adjoint_eq_symm]

/-- The identification commutes with the inclusions `S_p ⊆ S_q`. -/
@[simp]
theorem inclusion_schattenClassCongr {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (V : F ≃ₗᵢ[𝕜] F') (W : E ≃ₗᵢ[𝕜] E') (X : SchattenClass 𝕜 p E F) :
    inclusion hpq (V.schattenClassCongr W X) = V.schattenClassCongr W (inclusion hpq X) :=
  OperatorGauge.Carrier.ext <| by simp

/-- **Conjugation preserves the trace**: `Tr (V X V⁻¹) = Tr X`. -/
theorem trace_toContinuousLinearMap_schattenClassCongr (V : E ≃ₗᵢ[𝕜] F)
    (X : SchattenClass 𝕜 p E E) :
    (V.schattenClassCongr V X).toContinuousLinearMap.trace = X.toContinuousLinearMap.trace := by
  rw [toContinuousLinearMap_schattenClassCongr]
  exact ContinuousLinearMap.trace_conjContinuousAlgEquiv V.toContinuousLinearEquiv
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
  set T := X.toContinuousLinearMap
  have hT : schattenGauge p T < ∞ := by
    rw [← enorm_eq_schattenGauge]
    exact eNorm_lt_top
  -- the left factor: `‖(V_i - V₀) T‖_p → 0`
  have h₁ := tendsto_schattenGauge_comp_of_tendsto_apply p hT
    (A := fun i ↦ (V i : F →L[𝕜] F') - (V₀ : F →L[𝕜] F')) (C := 2)
    (fun i ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
      exact (norm_sub_le _ _).trans <|
        (add_le_add (V i).toLinearIsometry.norm_toContinuousLinearMap_le
          V₀.toLinearIsometry.norm_toContinuousLinearMap_le).trans_eq one_add_one_eq_two)
    fun y ↦ by simpa using (hV y).sub_const (V₀ y)
  -- the right factor: `‖T (W_i⁻¹ - W₀⁻¹)‖_p → 0`, the adjoint of `W_i⁻¹ - W₀⁻¹` being `W_i - W₀`
  have h₂ := tendsto_schattenGauge_comp_right_of_tendsto_adjoint_apply p hT
    (B := fun i ↦ ((W i).symm : E' →L[𝕜] E) - (W₀.symm : E' →L[𝕜] E)) (C := 2)
    (fun i ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_ofNat]
      exact (norm_sub_le _ _).trans <|
        (add_le_add (W i).symm.toLinearIsometry.norm_toContinuousLinearMap_le
          W₀.symm.toLinearIsometry.norm_toContinuousLinearMap_le).trans_eq one_add_one_eq_two)
    fun x ↦ by simpa [map_sub, adjoint_eq_symm] using (hW x).sub_const (W₀ x)
  rw [tendsto_iff_tendsto_schattenGauge_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h₁.add h₂)
    (fun _ ↦ bot_le) fun i ↦ ?_
  have hsplit : (V i : F →L[𝕜] F') ∘L T ∘L ((W i).symm : E' →L[𝕜] E) -
      (V₀ : F →L[𝕜] F') ∘L T ∘L (W₀.symm : E' →L[𝕜] E) =
      ContinuousLinearMap.id 𝕜 F' ∘L (((V i : F →L[𝕜] F') - (V₀ : F →L[𝕜] F')) ∘L T) ∘L
          ((W i).symm : E' →L[𝕜] E) +
        (V₀ : F →L[𝕜] F') ∘L (T ∘L (((W i).symm : E' →L[𝕜] E) - (W₀.symm : E' →L[𝕜] E))) ∘L
          ContinuousLinearMap.id 𝕜 E' := by
    simp only [id_comp, comp_id, sub_comp, comp_sub, comp_assoc]
    abel
  simp only [toContinuousLinearMap_schattenClassCongr]
  rw [hsplit]
  refine (schattenGauge_add_le p _ _).trans (add_le_add ?_ ?_) <;>
    refine schattenGauge_comp_comp_le_of_norm_le_one p ?_ ?_ _
  · exact norm_id_le
  · exact (W i).symm.toLinearIsometry.norm_toContinuousLinearMap_le
  · exact V₀.toLinearIsometry.norm_toContinuousLinearMap_le
  · exact norm_id_le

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
    Continuous fun q : α × SchattenClass 𝕜 p E F ↦ (V q.1).schattenClassCongr (W q.1) q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ tendsto_iff_dist_tendsto_zero.2 ?_
  -- `dist (g_a X) (g_{a₀} X₀) ≤ dist X X₀ + dist (g_a X₀) (g_{a₀} X₀)`, each `g_a` an isometry
  have horbit := ((continuous_schattenClassCongr_apply hV hW q₀.2).tendsto q₀.1).comp
    (continuous_fst.tendsto q₀)
  have hX : Tendsto (fun q : α × SchattenClass 𝕜 p E F ↦ dist q.2 q₀.2) (𝓝 q₀) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 (continuous_snd.tendsto q₀)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ ?_)
    (by simpa using hX.add (tendsto_iff_dist_tendsto_zero.1 horbit))
  refine (dist_triangle _ ((V q.1).schattenClassCongr (W q.1) q₀.2) _).trans_eq ?_
  rw [LinearIsometryEquiv.dist_map]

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
