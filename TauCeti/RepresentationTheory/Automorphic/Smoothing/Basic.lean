/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Operations
public import TauCeti.MeasureTheory.Group.Height
public import TauCeti.RepresentationTheory.Automorphic.DerivedAction
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Geometry.Lie.Interior
import TauCeti.Geometry.Lie.InvariantVectorField.ParametricIntegral
import TauCeti.Geometry.Lie.SchwartzFunction.Adelic.Integrable
import TauCeti.RepresentationTheory.Automorphic.SchwartzFunction

/-!
# Smoothing a function of moderate growth by an adelic Schwartz function

Let `K` be a height on `G × Gf`, where `G` is a real Lie group and `Gf` a locally profinite group,
with left-invariant measures `μ` and `m`. An adelic Schwartz function `Φ` acts on a measurable
function `φ` of moderate growth on `G × Gf` by right convolution,
`(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`.

If some negative power of `K (·, 1)` is `μ`-integrable, then the integral converges absolutely and
`R(Φ) φ` is smooth of finite level, although `φ` is only measurable. For the smoothness, substitute
`p ↦ x⁻¹ * p` to move the variable `x` into `Φ` and differentiate under the integral sign: a right
derivative of `R(Φ) φ` falls on `Φ` as the negative of a left derivative,
`R_X (R(Φ) φ) = R(-L_X Φ) φ`. The operator `R(Φ)` does not raise the growth exponent: if
`φ = O(K ^ N)`, then `R(Φ) φ = O(K ^ N)`, for every real `N`.

If `φ` is left invariant under a subgroup `Γ`, for instance under the rational points, then so is
`R(Φ) φ`.

## Main definitions

* `TauCeti.GroupHeight.measurableModerateGrowth K ν`: the space of almost everywhere strongly
  measurable functions of moderate growth.
* `TauCeti.AdelicSchwartzFunction.smoothing hK`: the operators `R(Φ)`, a bilinear map into the
  smooth functions of finite level.

## Main results

* `TauCeti.AdelicSchwartzFunction.integrable_mul_comp_mul_left`: absolute convergence.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_level`: the level of `R(Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.derivedAction_one_tmul_smoothing`: the first derivative.
* `TauCeti.AdelicSchwartzFunction.exists_forall_norm_smoothing_le`,
  `TauCeti.AdelicSchwartzFunction.isBigO_smoothing`: the growth of `R(Φ) φ`.
* `TauCeti.AdelicSchwartzFunction.rightTranslate_smoothing`: `R(y) R(Φ) φ = R(Φ (y⁻¹ ·)) φ`.
* `TauCeti.AdelicSchwartzFunction.smoothing_mem_leftInvariant`: preservation of left invariance.
* `TauCeti.AdelicSchwartzFunction.smoothing_const`: the action on constants.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §2.
-/

public section

noncomputable section

open Asymptotics Function MeasureTheory Set
open scoped ContDiff Manifold TensorProduct Topology

namespace TauCeti

/-! ### Measurable functions of moderate growth -/

namespace GroupHeight

variable {X : Type*} [TopologicalSpace X] [Group X] [MeasurableSpace X]

/-- The space of almost everywhere strongly measurable functions of moderate growth relative to the
height `K`. The growth bound holds at every point. -/
def measurableModerateGrowth (K : GroupHeight X) (ν : Measure X) : Submodule ℂ (X → ℂ) where
  carrier := {φ | AEStronglyMeasurable φ ν ∧ HasModerateGrowth K φ}
  zero_mem' := ⟨aestronglyMeasurable_zero, .const 0⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2 K.one_le⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.const_smul c⟩

@[simp]
theorem mem_measurableModerateGrowth {K : GroupHeight X} {ν : Measure X} {φ : X → ℂ} :
    φ ∈ K.measurableModerateGrowth ν ↔ AEStronglyMeasurable φ ν ∧ HasModerateGrowth K φ :=
  Iff.rfl

theorem const_mem_measurableModerateGrowth (K : GroupHeight X) (ν : Measure X) (c : ℂ) :
    (fun _ ↦ c) ∈ K.measurableModerateGrowth ν :=
  ⟨aestronglyMeasurable_const, .const c⟩

end GroupHeight

namespace AdelicSchwartzFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [Group Gf] [TopologicalSpace Gf]

/-! ### Derivatives of the integrand -/

section Integrand

variable {H : GroupHeight G}

/-- The integrand `Φ (x⁻¹ * p) * c` is smooth in the archimedean variable `x`. -/
private theorem contMDiff_inv_mul (Φ : AdelicSchwartzFunction I H Gf) (h : Gf) (p : G × Gf)
    (c : ℂ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x : G ↦ Φ ((x, h)⁻¹ * p) * c :=
  ((Φ.contMDiff_slice (h⁻¹ * p.2)).comp ((contMDiff_inv I ∞).mul contMDiff_const)).mul
    contMDiff_const

/-- Right differentiation in `x` of `Φ (x⁻¹ * p)` is minus left differentiation of `Φ`. -/
private theorem frameDeriv_inv_mul [CompleteSpace E] (Φ : AdelicSchwartzFunction I H Gf) (h : Gf)
    (p : G × Gf) (c : ℂ) (X : GroupLieAlgebra I G) :
    frameDeriv I mulInvariantVectorField X (fun x : G ↦ Φ ((x, h)⁻¹ * p) * c) =
      fun x ↦ (-leftDeriv X Φ) ((x, h)⁻¹ * p) * c := by
  let g (u : G) : ℂ := Φ (u, h⁻¹ * p.2)
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g := Φ.contMDiff_slice _
  have hg' : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun u ↦ g (u * p.1) := hg.comp contMDiff_mul_right
  have h₁ := invariantDeriv_const_smul (hg'.comp (contMDiff_inv I ∞)) [] [X] c
  have h₂ := invariantDeriv_comp_inv hg' [] [X]
  have h₃ := invariantDeriv_comp_mul_right hg [-X] [] p.1
  simp only [invariantDeriv_def, List.map_cons, List.map_nil, frameDerivWord_cons,
    frameDerivWord_nil] at h₁ h₂ h₃
  have he : (fun x : G ↦ Φ ((x, h)⁻¹ * p) * c) = c • ((fun u ↦ g (u * p.1)) ∘ (·⁻¹)) :=
    funext fun x ↦ mul_comm _ _
  rw [he, h₁, comp_def, h₂]
  simp only [h₃]
  funext x
  have hX := congrFun (frameDeriv_mulRightInvariantVectorField_smul (-1 : ℝ) X g) (x⁻¹ * p.1)
  rw [neg_one_smul, neg_one_smul] at hX
  rw [Pi.smul_apply, hX, neg_apply, leftDeriv_apply, smul_eq_mul, mul_comm]
  simp only [Pi.neg_apply, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul, g]

/-- The iterated right derivatives in `x` of `Φ (x⁻¹ * p)`. -/
private theorem frameDerivWord_inv_mul [CompleteSpace E] (Φ : AdelicSchwartzFunction I H Gf)
    (h : Gf) (p : G × Gf) (c : ℂ) (v : List (GroupLieAlgebra I G)) :
    frameDerivWord I mulInvariantVectorField v (fun x : G ↦ Φ ((x, h)⁻¹ * p) * c) =
      fun x ↦ (v.foldr (fun X Ψ ↦ -leftDeriv X Ψ) Φ) ((x, h)⁻¹ * p) * c := by
  induction v with
  | nil => simp
  | cons X v ih => rw [frameDerivWord_cons, ih, frameDeriv_inv_mul, List.foldr_cons]

end Integrand

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsTopologicalGroup Gf] [MeasurableSpace Gf] [BorelSpace Gf] {m : Measure Gf} [SFinite m]
  {K : GroupHeight (G × Gf)} (hK : K.restrictFst.HasIntegrableInvPow μ)

/-! ### Convergence -/

section Convergence

variable [μ.IsMulLeftInvariant] [m.IsMulLeftInvariant]

include hK in
/-- The substitution `p ↦ x⁻¹ * p` in the integral defining `R(Φ) φ`. -/
private theorem integral_mul_comp_mul_left
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) (φ : G × Gf → ℂ) (x : G × Gf) :
    ∫ p, Φ p * φ (x * p) ∂μ.prod m = ∫ p, Φ (x⁻¹ * p) * φ p ∂μ.prod m := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  simpa using integral_mul_left_eq_self (μ := μ.prod m) (fun p ↦ Φ (x⁻¹ * p) * φ p) x

include hK in
/-- **Absolute convergence** of the integral defining `R(Φ) φ`, for a measurable function `φ` of
moderate growth. -/
theorem integrable_mul_comp_mul_left [IsFiniteMeasureOnCompacts m]
    (Φ : AdelicSchwartzFunction I K.restrictFst Gf) {φ : G × Gf → ℂ}
    (hφ : φ ∈ K.measurableModerateGrowth (μ.prod m)) (x : G × Gf) :
    Integrable (fun p ↦ Φ p * φ (x * p)) (μ.prod m) := by
  have := hK.sigmaFinite
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  obtain ⟨N, -, hN⟩ := hφ.2.isBigO
  have h := (integrable_mul hK hN hφ.1 (leftTranslate x Φ)).comp_mul_left x
  simpa using h

end Convergence

/-! ### The operators -/

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsFiniteMeasureOnCompacts m]

include hK in
/-- Smoothness and the first derivatives of `R(Φ) φ` in the archimedean variable. -/
private theorem contMDiff_integral_and_frameDeriv (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    {φ : G × Gf → ℂ} (hφ : φ ∈ K.measurableModerateGrowth (μ.prod m)) (h : Gf) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂μ.prod m) ∧
      ∀ X, frameDeriv I mulInvariantVectorField X
        (fun x : G ↦ ∫ p, Φ ((x, h)⁻¹ * p) * φ p ∂μ.prod m) =
          fun x ↦ ∫ p, (-leftDeriv X Φ) ((x, h)⁻¹ * p) * φ p ∂μ.prod m := by
  have := FiniteDimensional.completeSpace ℝ E
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have := Manifold.locallyCompact_of_finiteDimensional (M := G) I
  obtain ⟨N, -, hN⟩ := hφ.2.isBigO
  have hf : ∀ᵐ p ∂μ.prod m, ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x : G ↦ Φ ((x, h)⁻¹ * p) * φ p :=
    .of_forall fun p ↦ contMDiff_inv_mul Φ h p _
  have hm (x : G) : AEStronglyMeasurable (fun p ↦ Φ ((x, h)⁻¹ * p) * φ p) (μ.prod m) :=
    (Φ.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hφ.1
  have hb (v : List (GroupLieAlgebra I G)) (x₀ : G) : ∃ b : G × Gf → ℝ, Integrable b (μ.prod m) ∧
      ∃ u ∈ 𝓝 x₀, ∀ᵐ p ∂μ.prod m, ∀ x ∈ u, ‖frameDerivWord I mulInvariantVectorField v
        (fun x : G ↦ Φ ((x, h)⁻¹ * p) * φ p) x‖ ≤ b p := by
    simp only [frameDerivWord_inv_mul]
    obtain ⟨Q, hQ, hx₀⟩ := exists_compact_mem_nhds x₀
    obtain ⟨b, hbi, hb⟩ := exists_integrable_forall_norm_mul_le hK hN
      (v.foldr (fun X Ψ ↦ -leftDeriv X Ψ) Φ) (hQ.prod (isCompact_singleton (x := h))) (ν := m)
    exact ⟨b, hbi, Q, hx₀, .of_forall fun p x hx ↦ hb (x, h) ⟨hx, rfl⟩ p⟩
  refine ⟨contMDiff_integral_of_dominated_mulInvariantVectorField hf hm hb, fun X ↦ ?_⟩
  have := frameDerivWord_mulInvariantVectorField_integral_of_dominated hf hm hb [X]
  simpa only [frameDerivWord_cons, frameDerivWord_nil, frameDeriv_inv_mul] using this

variable [μ.IsMulLeftInvariant] [m.IsMulLeftInvariant]

include hK in
/-- `R(Φ) φ` is smooth of the level of `Φ`. -/
private theorem integral_mem_level (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
    {φ : G × Gf → ℂ} (hφ : φ ∈ K.measurableModerateGrowth (μ.prod m)) {J : Subgroup Gf}
    (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h)) :
    (fun x ↦ ∫ p, Φ p * φ (x * p) ∂μ.prod m) ∈ adelicSmoothFunctions.level I G J := by
  simp only [integral_mul_comp_mul_left hK]
  refine adelicSmoothFunctions.mem_level_iff.2
    ⟨fun h ↦ (contMDiff_integral_and_frameDeriv hK Φ hφ h).1, fun g u hu ↦
      mem_rightTranslationStabilizer.2 fun h ↦ integral_congr_ae (.of_forall fun p ↦ ?_)⟩
  simp only [Prod.inv_mk, Prod.mul_def, mul_inv_rev, mul_assoc, hJ u⁻¹ (inv_mem hu)]

/-- **Smoothing by adelic Schwartz functions.** The operator `R(Φ)`, given by
`(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`, maps the measurable functions of moderate growth to
the smooth functions of finite level. It is bilinear in `Φ` and `φ`. -/
def smoothing : AdelicSchwartzFunction I K.restrictFst Gf →ₗ[ℂ]
    K.measurableModerateGrowth (μ.prod m) →ₗ[ℂ] adelicSmoothFunctions I G Gf :=
  LinearMap.mk₂ ℂ
    (fun Φ φ ↦ ⟨fun x ↦ ∫ p, Φ p * φ.val (x * p) ∂μ.prod m,
      have ⟨J, hJ⟩ := Φ.exists_openSubgroup_forall_eq
      adelicSmoothFunctions.level_le J
        (integral_mem_level hK Φ φ.property fun u hu g h ↦ (hJ u hu g h).1)⟩)
    (fun Φ Φ' φ ↦ Subtype.ext <| funext fun x ↦ by
      simpa [add_mul] using integral_add (integrable_mul_comp_mul_left hK Φ φ.property x)
        (integrable_mul_comp_mul_left hK Φ' φ.property x))
    (fun c Φ φ ↦ Subtype.ext <| funext fun x ↦ by simp [mul_assoc, integral_const_mul])
    (fun Φ φ φ' ↦ Subtype.ext <| funext fun x ↦ by
      simpa [mul_add] using integral_add (integrable_mul_comp_mul_left hK Φ φ.property x)
        (integrable_mul_comp_mul_left hK Φ φ'.property x))
    (fun c Φ φ ↦ Subtype.ext <| funext fun x ↦ by
      simp [mul_left_comm _ c, integral_const_mul])

variable (Φ : AdelicSchwartzFunction I K.restrictFst Gf)
  (φ : K.measurableModerateGrowth (μ.prod m))

/-- `(R(Φ) φ) x = ∫ p, Φ p * φ (x * p) ∂(μ.prod m)`. -/
theorem smoothing_apply (x : G × Gf) :
    (smoothing hK Φ φ).val x = ∫ p, Φ p * φ.val (x * p) ∂μ.prod m :=
  (rfl)

/-- `(R(Φ) φ) x = ∫ p, Φ (x⁻¹ * p) * φ p ∂(μ.prod m)`. -/
theorem smoothing_apply' (x : G × Gf) :
    (smoothing hK Φ φ).val x = ∫ p, Φ (x⁻¹ * p) * φ.val p ∂μ.prod m :=
  integral_mul_comp_mul_left hK Φ φ.val x

/-- **The level of `R(Φ) φ`.** If `Φ` is left invariant in the finite variable under a subgroup `J`,
then `R(Φ) φ` has level `J`, whatever `φ` is. -/
theorem smoothing_mem_level {J : Subgroup Gf} (hJ : ∀ u ∈ J, ∀ g h, Φ (g, u * h) = Φ (g, h)) :
    (smoothing hK Φ φ).val ∈ adelicSmoothFunctions.level I G J :=
  integral_mem_level hK Φ φ.property hJ

/-- `R(Φ)` maps the constant function `c` to the constant function `(∫ Φ) c`. -/
theorem smoothing_const (c : ℂ) :
    smoothing hK Φ ⟨fun _ ↦ c, K.const_mem_measurableModerateGrowth (μ.prod m) c⟩ =
      algebraMap ℂ (adelicSmoothFunctions I G Gf) ((∫ p, Φ p ∂μ.prod m) * c) :=
  Subtype.ext <| funext fun x ↦ (smoothing_apply hK Φ _ x).trans (integral_mul_const c Φ)

/-- **Translation**: `R(y) (R(Φ) φ) = R(Φ (y⁻¹ ·)) φ`. -/
theorem rightTranslate_smoothing (y : G × Gf) :
    adelicSmoothFunctions.rightTranslate I G Gf y (smoothing hK Φ φ) =
      smoothing hK (leftTranslate y Φ) φ :=
  Subtype.ext <| funext fun x ↦ by
    rw [adelicSmoothFunctions.rightTranslate_apply, ← Prod.mul_def, smoothing_apply',
      smoothing_apply']
    simp [mul_assoc]

/-- If `φ` is left invariant under `Γ`, then so is `R(Φ) φ`. -/
theorem smoothing_mem_leftInvariant {Γ : Subgroup (G × Gf)}
    (hφ : ∀ γ ∈ Γ, ∀ x, φ.val (γ * x) = φ.val x) :
    smoothing hK Φ φ ∈ adelicSmoothFunctions.leftInvariant I Γ :=
  adelicSmoothFunctions.mem_leftInvariant_iff.2 fun γ hγ x ↦ by
    simp only [smoothing_apply, mul_assoc, hφ γ hγ]

/-- **The first derivative of `R(Φ) φ` falls on `Φ`**: `R_X (R(Φ) φ) = R(-L_X Φ) φ`. -/
theorem derivedAction_one_tmul_smoothing [CompleteSpace E] (X : GroupLieAlgebra I G) :
    adelicSmoothFunctions.derivedAction I G Gf (1 ⊗ₜ[ℝ] X) (smoothing hK Φ φ) =
      smoothing hK (-leftDeriv X Φ) φ := by
  refine Subtype.ext <| funext fun ⟨x, h⟩ ↦ ?_
  rw [adelicSmoothFunctions.derivedAction_one_tmul_apply, smoothing_apply', ← frameDeriv_apply]
  have h' := congrFun ((contMDiff_integral_and_frameDeriv hK Φ φ.property h).2 X) x
  rw [← h']
  congr 1
  exact funext fun x ↦ (adelicSmoothFunctions.slice_apply _ _ _).trans
    (smoothing_apply' hK Φ φ (x, h))

/-! ### Growth -/

/-- **Growth of `R(Φ) φ`, with uniform constants.** For every real exponent `N` there is a constant
`C`, depending on `Φ` and `N` but not on `φ`, such that `‖φ‖ ≤ A * K ^ N` implies
`‖R(Φ) φ‖ ≤ C * A * K ^ N`. -/
theorem exists_forall_norm_smoothing_le (N : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : K.measurableModerateGrowth (μ.prod m)) (A : ℝ),
      (∀ p, ‖φ.val p‖ ≤ A * K p ^ N) →
        ∀ x, ‖(smoothing hK Φ φ).val x‖ ≤ C * A * K x ^ N := by
  obtain ⟨C, k, hC, hmul⟩ := K.exists_rpow_mul_le N
  have hi := integrable_pow_mul_norm hK Φ k (ν := m)
  have hint : 0 ≤ ∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m :=
    integral_nonneg fun p ↦ mul_nonneg (pow_nonneg (K.nonneg p) k) (norm_nonneg _)
  refine ⟨C * ∫ p, K p ^ k * ‖Φ p‖ ∂μ.prod m, by positivity, fun φ A hA x ↦ ?_⟩
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hA 1))
    (Real.rpow_pos_of_pos (K.pos 1) N)
  rw [smoothing_apply]
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * A * K x ^ N))
    (.of_forall fun p ↦ ?_)).trans_eq ?_
  · calc ‖Φ p * φ.val (x * p)‖ ≤ ‖Φ p‖ * (A * (C * (K x ^ N * K p ^ k))) := by
          rw [norm_mul]
          gcongr
          exact (hA _).trans (by gcongr; exact hmul x p)
      _ = C * A * K x ^ N * (K p ^ k * ‖Φ p‖) := by ring
  · rw [integral_const_mul]
    ring

/-- **`R(Φ)` does not raise the growth exponent.** If `φ = O(K ^ N)`, then `R(Φ) φ = O(K ^ N)`. -/
theorem isBigO_smoothing {N : ℝ} (hφ : φ.val =O[⊤] fun p ↦ K p ^ N) :
    (smoothing hK Φ φ).val =O[⊤] fun p ↦ K p ^ N := by
  obtain ⟨A, hA⟩ := isBigO_top.1 hφ
  obtain ⟨C, -, hC⟩ := exists_forall_norm_smoothing_le hK Φ N (m := m)
  have hn (p) : ‖K p ^ N‖ = K p ^ N := Real.norm_of_nonneg (Real.rpow_nonneg (K.nonneg p) N)
  simp only [hn] at hA
  exact isBigO_top.2 ⟨C * A, fun x ↦ by simpa only [hn] using hC φ A hA x⟩

/-- `R(Φ) φ` is again a measurable function of moderate growth. -/
theorem smoothing_mem_measurableModerateGrowth :
    (smoothing hK Φ φ).val ∈ K.measurableModerateGrowth (μ.prod m) := by
  obtain ⟨N, hN, h⟩ := φ.property.2.isBigO
  exact ⟨(adelicSmoothFunctions.continuous _).aestronglyMeasurable,
    (HasModerateGrowth.iff_isBigO K.nonneg).2 ⟨N, hN, isBigO_smoothing hK Φ φ h⟩⟩

end AdelicSchwartzFunction

end TauCeti
