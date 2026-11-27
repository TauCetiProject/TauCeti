/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.Pushforward
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Algebra.Order.Ring.Basic
import TauCeti.Analysis.Convex.Cone.InfDist
import TauCeti.Analysis.Distribution.TestFunction.DominatedSeries
import TauCeti.Analysis.Distribution.TestFunction.FourierSeries
import TauCeti.Analysis.Distribution.TestFunction.LatticeSeries
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.Analysis.Normed.Module.Cone

/-!
# Continuity of the pushforward along a smooth map in the normal topology

Let `Φ : E → E'` be smooth on an open set `Ω` of a finite-dimensional real inner product space,
`Ω'` an open set of `E'`, and `χ` a test function on `Ω`. The pushforward `T ↦ Φ_* (χ T)`,
`f ↦ T (χ (f ∘ Φ))` (`Distribution.cutoffPushforwardCLM`), sends a distribution `T` with wave front
set in a set `Γ` to a distribution with wave front set in the fixed set
`TauCeti.pushforwardCone (supp χ) Φ Γ` of the covectors `(Φ x, η)`, `x ∈ supp χ`, with
`(x, DΦ(x)ᵀ η) ∈ Γ`, or `η ≠ 0` and `DΦ(x)ᵀ η = 0`
(`Distribution.waveFrontSet_cutoffPushforwardCLM_subset_pushforwardCone`). When `Γ` is a closed
cone of nonzero covectors over `Ω`, this file proves that the pushforward is continuous for the
normal topologies of Hörmander's spaces
(`TauCeti.WaveFrontSpace.cutoffPushforwardCLMOfContDiffOn`):

`Φ_* (χ ·) : 𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{Γ'}(Ω')`, `Γ' = TauCeti.pushforwardCone (supp χ) Φ Γ`.

For a linear map the localized Fourier transforms of the pushforward are those of `T` at the
transposed frequency, and a single seminorm of the source controls each seminorm of the target
(`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`, which needs no assumption on `Γ`). For a smooth
map the phase `⟪Φ x, η⟫` is not linear.

## The estimates

Fix a seminorm `‖·‖_{f,V,N}` of the target, and let `ψ₀ = χ (f ∘ Φ)`. Its localized Fourier
transform at `η` is the pairing of `T` with `ψ₀ 𝐞 (-⟪Φ ·, η⟫)`
(`Distribution.localFourier_cutoffPushforwardCLM_eq_complexPairing`). Since the cone `V` of the
seminorm avoids `Γ'` over the support of `f`, at every point `x₀` of `supp ψ₀` the pulled-back
covectors `DΦ(x₀)ᵀ η`, `η ∈ V \ {0}`, are nonzero and avoid `Γ`. As `Γ` is a closed cone, the
covectors within `δ ‖ξ‖` of the closed cone `W = DΦ(x₀)ᵀ V` form a closed cone `A` that avoids `Γ`
over a neighbourhood `U` of `x₀`, and for `x ∈ U` and `η ∈ V` the conic ball around `DΦ(x)ᵀ η` of
radius proportional to its norm lies in `A`. A partition of unity splits `ψ₀` into finitely many
pieces `φ` supported in such neighbourhoods.

For one piece `φ`, the function `χ₁ 𝐞 (-⟪Φ ·, η⟫)`, with `χ₁` equal to one near `supp φ`, is
expanded in a Fourier series of modulated cutoffs on a compact set
(`Distribution.exists_hasSum_fourier_smul_modulate_of_eq_mul`), which writes the pairing as

`T (φ 𝐞 (-⟪Φ ·, η⟫)) = ∑ m, κ 𝓕 (χ₁ 𝐞 (-⟪Φ ·, η⟫)) (m) T (φ e_(-m))`.

The terms with `-m ∈ A` are controlled by the seminorm `‖T‖_{φ,A,N+r}` of the source: when
`‖m‖ ≳ ‖η‖` by the decay of `T (φ e_(-m))`, and otherwise by the joint decay of the coefficients
(`TauCeti.exists_one_add_norm_add_norm_pow_mul_norm_fourier_le`), the phase being non-stationary.
The terms with `-m ∉ A` sum to the pairing of `T` with one test function, whose coefficients decay
rapidly in `m` and `η` jointly (`TauCeti.offConeCoeff`). Weighted by `(1 + ‖η‖) ^ N`, these test
functions depend continuously on `η ∈ V` and tend to zero at infinity, so together with `0` they
form a compact set
(`ContDiffMapSupportedIn.isCompact_insert_range_tsum_one_add_pow_mul_smul_modulate`). On it `T`
is bounded by a continuous seminorm of `𝓓'(Ω)`
(`TauCeti.WaveFrontSpace.exists_continuous_seminorm_norm_complexPairing_le`). This follows the
proof of the continuity of the pullback to `E × {0}`
(`TauCeti.WaveFrontSpace.pullbackInlCLM`).

## Main declarations

* `TauCeti.WaveFrontSpace.cutoffPushforwardCLMOfContDiffOn`: the pushforward along a smooth map,
  `𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{Γ'}(Ω')`.
* `TauCeti.WaveFrontSpace.toDistribution_cutoffPushforwardCLMOfContDiffOn`: it is
  `Distribution.cutoffPushforwardCLM`.
* `TauCeti.WaveFrontSpace.cutoffPushforwardCLMOfContDiffOn_eq_cutoffPushforwardCLM`: for a linear
  map it is the pushforward `TauCeti.WaveFrontSpace.cutoffPushforwardCLM`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on
  distributions having a specified wave front set (with a counterexample by Semyon Alesker)*,
  Studia Math. 232 (2016), arXiv:1409.7662v2, §§3–5 (the normal topology and the continuity of
  pullback and pushforward in it).
-/

public section

noncomputable section

open Complex Filter Function Metric Set TopologicalSpace TestFunction
open scoped Distributions Topology FourierTransform ContDiff Real RealInnerProductSpace InnerProduct
  Pointwise

namespace TauCeti

open Distribution

namespace WaveFrontSpace

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {Ω : Opens E} {Ω' : Opens E'} {Γ : Set (E × E)}

/-! ### Cones adapted to the pulled-back covectors -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- If `‖D - B‖ ≤ κ δ / 4`, `κ ‖η‖ ≤ ‖B η‖` and `0 < δ ≤ 1 / 4`, then `ξ = D η` satisfies
`c ‖η‖ ≤ ‖ξ‖`, and its conic ball `closedBall ξ (c ‖ξ‖)` lies in the cone `nearCone id W δ` of
the covectors within `δ ‖ξ‖` of `W`, for every `W` containing `B η`, where
`c = min (κ / 2) (δ / 4)`. -/
private theorem closedBall_subset_nearCone {B D : E' →L[ℝ] E} {κ δ : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hDB : ‖D - B‖ ≤ κ * δ / 4) {η : E'}
    (hη : κ * ‖η‖ ≤ ‖B η‖) {W : Set E} (hW : B η ∈ W) :
    min (κ / 2) (δ / 4) * ‖η‖ ≤ ‖D η‖ ∧
      closedBall (D η) (min (κ / 2) (δ / 4) * ‖D η‖) ⊆
        nearCone (ContinuousLinearMap.id ℝ E) W δ := by
  set ζ := D η
  have h1 : ‖ζ - B η‖ ≤ κ * δ / 4 * ‖η‖ :=
    calc ‖ζ - B η‖ = ‖(D - B) η‖ := by rw [sub_apply]
      _ ≤ ‖D - B‖ * ‖η‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ κ * δ / 4 * ‖η‖ := by gcongr
  have h3 : κ / 2 * ‖η‖ ≤ ‖ζ‖ := by
    have := norm_sub_norm_le (B η) ζ
    rw [norm_sub_rev] at this
    have hθη : κ * δ / 4 * ‖η‖ ≤ κ / 2 * ‖η‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg η)
    linarith
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans h3,
    fun ζ' hζ' ↦ ?_⟩
  -- `ζ'` lies within `δ ‖ζ'‖` of the covector `B η` of `W`.
  have hd : dist ζ' ζ ≤ δ / 4 * ‖ζ‖ :=
    (mem_closedBall.1 hζ').trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have he : ‖ζ - B η‖ ≤ δ / 2 * ‖ζ‖ :=
    calc ‖ζ - B η‖ ≤ κ * δ / 4 * ‖η‖ := h1
      _ = δ / 2 * (κ / 2 * ‖η‖) := by ring
      _ ≤ δ / 2 * ‖ζ‖ := by gcongr
  have hζ'n : ‖ζ‖ - dist ζ' ζ ≤ ‖ζ'‖ := by
    have := norm_sub_norm_le ζ ζ'
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  have htri : dist ζ' (B η) ≤ dist ζ' ζ + ‖ζ - B η‖ := by
    rw [← dist_eq_norm]
    exact dist_triangle _ _ _
  have hd16 : dist ζ' ζ ≤ 1 / 16 * ‖ζ‖ :=
    hd.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg ζ))
  have h15 : δ * (15 / 16 * ‖ζ‖) ≤ δ * ‖ζ'‖ := by
    gcongr
    linarith
  have hδζ := mul_nonneg hδ.le (norm_nonneg ζ)
  rw [mem_nearCone, ContinuousLinearMap.id_apply]
  calc infDist ζ' W ≤ dist ζ' (B η) := infDist_le_dist_of_mem hW
    _ ≤ δ * ‖ζ'‖ := by linarith

/-- **A cone adapted to the pulled-back covectors near a point.** Let `Γ` be a closed cone of
nonzero covectors over `Ω`, `V` a closed cone, and `x₀ ∈ Ω` a point at which the pulled-back
covectors `DΦ(x₀)ᵀ η`, `η ∈ V \ {0}`, are nonzero and avoid `Γ`. Then there are a neighbourhood
`U` of `x₀`, a closed cone `A` with no point of `Γ` over `U` in a direction of `A`, and `c > 0`
such that for `x ∈ U` and `η ∈ V` the covector `ξ = DΦ(x)ᵀ η` satisfies `c ‖η‖ ≤ ‖ξ‖` and has its
conic ball `closedBall ξ (c ‖ξ‖)` in `A`. -/
private theorem exists_nhds_cone_forall_closedBall_subset
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω) {V : Set E'} (hV : IsClosed V) (hV0 : (0 : E') ∈ V)
    (hVcone : ∀ t : ℝ, 0 < t → ∀ η ∈ V, t • η ∈ V) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    (hx₀V : ∀ η ∈ V, η ≠ 0 → ((fderiv ℝ Φ x₀)†) η ≠ 0 ∧ (x₀, ((fderiv ℝ Φ x₀)†) η) ∉ Γ) :
    ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∃ A : Set E, IsClosed A ∧
      (∀ t : ℝ, 0 < t → ∀ ξ ∈ A, t • ξ ∈ A) ∧ Disjoint (U ×ˢ A) Γ ∧ ∃ c, 0 < c ∧
        ∀ x ∈ U, ∀ η ∈ V, c * ‖η‖ ≤ ‖((fderiv ℝ Φ x)†) η‖ ∧
          closedBall (((fderiv ℝ Φ x)†) η) (c * ‖((fderiv ℝ Φ x)†) η‖) ⊆ A := by
  set B := (fderiv ℝ Φ x₀)†
  have hB : ∀ η ∈ V, B η = 0 → η = 0 := fun η hη h0 ↦
    by_contra fun hη0 ↦ (hx₀V η hη hη0).1 h0
  -- The closed cone `W = Bᵀ V`.
  set W := B '' V
  have hW : IsClosed W := B.isClosed_image_of_isClosed_cone_of_apply_eq_zero_imp hV hVcone hB
  have hWcone : ∀ t : ℝ, 0 < t → ∀ w ∈ W, t • w ∈ W := by
    rintro t ht _ ⟨η, hη, rfl⟩
    exact ⟨t • η, hVcone t ht η hη, map_smul B t η⟩
  -- No point of `Γ` lies over a ball around `x₀` in a direction close to `W`.
  obtain ⟨ρ, hρ, hρΓ⟩ := exists_forall_notMem_of_infDist_le Ω.isOpen hΓ hcone hΓ0 hx₀
    (ContinuousLinearMap.id ℝ E) hW ⟨0, hV0, map_zero B⟩ hWcone fun ξ ⟨η, hη, hBη⟩ hΓξ ↦ by
      rw [ContinuousLinearMap.id_apply] at hBη
      rcases eq_or_ne η 0 with rfl | hη0
      · exact hΓ0 _ hΓξ (by rw [← hBη, map_zero])
      · exact (hx₀V η hη hη0).2 (hBη ▸ hΓξ)
  set δ := min ρ (1 / 4)
  have hδ : 0 < δ := by positivity
  have hδ4 : δ ≤ 1 / 4 := min_le_right _ _
  -- The lower bound `κ ‖η‖ ≤ ‖B η‖` on `V`.
  obtain ⟨c', hc', hle⟩ := B.exists_norm_le_mul_norm_apply_of_isClosed_cone_of_apply_eq_zero_imp
    hV hVcone hB
  set κ := (c' + 1)⁻¹
  have hκ : 0 < κ := by positivity
  have hκB (η : E') (hη : η ∈ V) : κ * ‖η‖ ≤ ‖B η‖ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [hle η hη, norm_nonneg (B η)]
  -- The transposed derivative stays within `θ` of `B` near `x₀`.
  set θ := κ * δ / 4
  have hθ : 0 < θ := by positivity
  have hcont : ContinuousOn (fun x ↦ (fderiv ℝ Φ x)†) Ω :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E')).continuous.comp_continuousOn
      (hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp))
  set U := ball x₀ ρ ∩ ((Ω : Set E) ∩ (fun x ↦ (fderiv ℝ Φ x)†) ⁻¹' ball B θ)
  have hUo : IsOpen U := isOpen_ball.inter (hcont.isOpen_inter_preimage Ω.isOpen isOpen_ball)
  refine ⟨U, hUo, ⟨mem_ball_self hρ, hx₀, mem_ball_self hθ⟩,
    nearCone (ContinuousLinearMap.id ℝ E) W δ, isClosed_nearCone _ W δ,
    smul_mem_nearCone _ hWcone, ?_, min (κ / 2) (δ / 4), by positivity, ?_⟩
  · -- `nearCone W δ ⊆ nearCone W ρ`, since `δ ≤ ρ`.
    refine disjoint_left.2 fun ⟨x, ξ⟩ ⟨hx, hξ⟩ ↦ hρΓ x (mem_ball.1 hx.1) ξ (mem_nearCone.2 ?_)
    exact (mem_nearCone.1 hξ).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  · -- The conic balls around the pulled-back covectors lie in `A`.
    intro x hx η hη
    have hxθ : ‖(fderiv ℝ Φ x)† - B‖ < θ := by
      simpa only [mem_preimage, mem_ball, dist_eq_norm] using hx.2.2
    exact closedBall_subset_nearCone hκ hδ hδ4 hxθ.le (hκB η hη) ⟨η, hη, rfl⟩

/-! ### The estimate on one piece -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A term of the expansion in the cone `-A`: if `t ‖a m‖ ≤ M (1 + ‖m‖) ^ N` and
`(1 + ‖ξ‖) ^ (N + r) ‖F ξ‖ ≤ s` on `A`, then `t ‖1_{-m ∈ A} κ a m F (-m)‖` is at most
`‖κ‖ M s (1 + ‖m‖) ^ (-r)`. -/
private theorem one_add_pow_mul_norm_indicator_mul_le {L : Submodule ℤ E} {A : Set E}
    {a F : E → ℂ} {κ : ℂ} {N r : ℕ} {M s t : ℝ} (ha : ∀ m : E, t * ‖a m‖ ≤ M * (1 + ‖m‖) ^ N)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hF : ∀ ξ ∈ A, (1 + ‖ξ‖) ^ (N + r) * ‖F ξ‖ ≤ s) (m : L) :
    t * ‖{m : L | -(m : E) ∈ A}.indicator (fun m ↦ κ * a m) m * F (-(m : E))‖ ≤
      ‖κ‖ * M * s * ((1 + ‖(m : E)‖) ^ r)⁻¹ := by
  by_cases hm : -(m : E) ∈ A
  · rw [indicator_of_mem (show m ∈ {m : L | -(m : E) ∈ A} from hm), norm_mul, norm_mul]
    exact TauCeti.mul_mul_mul_le_of_le_mul_one_add_pow (norm_nonneg _) (norm_nonneg κ) hM
      (norm_nonneg _) (ha m) (by simpa only [norm_neg] using hF _ hm)
  · rw [indicator_of_notMem (show m ∉ {m : L | -(m : E) ∈ A} from hm), zero_mul, norm_zero,
      mul_zero]
    positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **The terms in the cone `-A`.** If `t ‖a m‖ ≤ M (1 + ‖m‖) ^ N` and
`(1 + ‖ξ‖) ^ (N + r) ‖F ξ‖ ≤ s` on `A`, the sum `x` of the series
`∑ m, 1_{-m ∈ A} κ a m F (-m)` over a subgroup `L` satisfies
`t ‖x‖ ≤ ‖κ‖ M s ∑ m, (1 + ‖m‖) ^ (-r)`. -/
private theorem mul_norm_le_of_hasSum_indicator {L : Submodule ℤ E} {A : Set E} {a F : E → ℂ}
    {κ : ℂ} {N r : ℕ} {M s t : ℝ} (ht : 0 < t) (ha : ∀ m : E, t * ‖a m‖ ≤ M * (1 + ‖m‖) ^ N)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hF : ∀ ξ ∈ A, (1 + ‖ξ‖) ^ (N + r) * ‖F ξ‖ ≤ s)
    (hr : Summable fun m : L ↦ ((1 + ‖(m : E)‖) ^ r)⁻¹) {x : ℂ}
    (hx : HasSum (fun m : L ↦ {m : L | -(m : E) ∈ A}.indicator (fun m ↦ κ * a m) m *
      F (-(m : E))) x) :
    t * ‖x‖ ≤ ‖κ‖ * M * s * ∑' m : L, ((1 + ‖(m : E)‖) ^ r)⁻¹ := by
  have h := hx.norm_le_of_bounded ((hr.hasSum.mul_left (‖κ‖ * M * s)).div_const t) fun m ↦ by
    rw [le_div_iff₀ ht, mul_comm]
    exact one_add_pow_mul_norm_indicator_mul_le ha hM hs hF m
  rw [le_div_iff₀ ht] at h
  linarith

section Measurable

variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E'] in
/-- The Fourier coefficients `𝓕 (χ₁ 𝐞 (-⟪Φ ·, η⟫)) (m)` depend continuously on `η`. -/
private theorem continuous_fourier_mul_fourierChar {χ₁ : E → ℝ} (hχ₁ : Continuous χ₁)
    (hχ₁c : HasCompactSupport χ₁) {Φ : E → E'}
    (hg : ∀ η : E', Continuous fun x ↦ (χ₁ x : ℂ) * 𝐞 (-⟪Φ x, η⟫)) (m : E) :
    Continuous fun η : E' ↦ 𝓕 (fun x ↦ (χ₁ x : ℂ) * 𝐞 (-⟪Φ x, η⟫)) m := by
  simp_rw [Real.fourier_eq]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x ↦ ‖(χ₁ x : ℂ)‖) (fun η ↦ ?_) (fun η ↦ .of_forall fun x ↦ ?_)
    ((continuous_ofReal.comp hχ₁).integrable_of_hasCompactSupport
      (hχ₁c.comp_left ofReal_zero)).norm (.of_forall fun x ↦ ?_)
  · exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
      (continuous_id.prodMk continuous_const)).neg).smul (hg η)).aestronglyMeasurable
  · simp [Circle.smul_def]
  · exact continuous_const.smul (continuous_const.mul
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_inner.comp (continuous_const.prodMk continuous_id)).neg)))

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The terms off the decay cone.** Let `c η m` be coefficients indexed by the dual of a full
lattice `L`, continuous in `η`, which decay rapidly in `1 + ‖η‖ + ‖m‖` for `η` in a closed set
`V`. Then the series `∑ m, c η m • χ.modulate m` converges in `𝓓_K`, and
`(1 + ‖η‖) ^ N ‖T (Λ (∑ m, c η m • χ.modulate m))‖ ≤ p T` on `V` for a continuous seminorm `p` of
`𝓓'_Γ(Ω)`: weighted by `(1 + ‖η‖) ^ N`, these series together with `0` form a compact set
(`ContDiffMapSupportedIn.isCompact_insert_range_tsum_one_add_pow_mul_smul_modulate`). -/
private theorem exists_seminorm_complexPairing_tsum_le {K : Compacts E} (χ : 𝓓_{K}(E, ℂ))
    (Λ : 𝓓_{K}(E, ℂ) →L[ℂ] 𝓓(Ω, ℂ)) (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {V : Set E'} (hV : IsClosed V) (N : ℕ) {c : E' → ZLattice.dual L → ℂ}
    (hcont : ∀ m, Continuous fun η ↦ c η m)
    (hdecay : ∀ M : ℕ, ∃ C, ∀ (η : V) (m : ZLattice.dual L),
      (1 + ‖(η : E')‖ + ‖(m : E)‖) ^ M * ‖c η m‖ ≤ C) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ), Continuous p ∧ ∀ η ∈ V,
      (Summable fun m ↦ c η m • χ.modulate (m : E)) ∧ ∀ u : WaveFrontSpace Ω Γ,
        (1 + ‖η‖) ^ N * ‖u.toDistribution.complexPairing
          (Λ (∑' m, c η m • χ.modulate (m : E)))‖ ≤ p u := by
  obtain ⟨p, hp, hple⟩ := exists_continuous_seminorm_norm_complexPairing_le (Γ := Γ)
    ((ContDiffMapSupportedIn.isCompact_insert_range_tsum_one_add_pow_mul_smul_modulate
      (ZLattice.dual L) (w := fun η : V ↦ ‖(η : E')‖) (a := fun η m ↦ c η m)
      (fun _ ↦ norm_nonneg _) (continuous_norm.comp continuous_subtypeVal)
      (tendsto_norm_cocompact_atTop.comp hV.isClosedEmbedding_subtypeVal.tendsto_cocompact)
      (fun m ↦ (hcont m).comp continuous_subtypeVal) hdecay χ N).image Λ.continuous)
  obtain ⟨b, hb, -, hbound⟩ :=
    ContDiffMapSupportedIn.exists_summable_one_add_pow_mul_norm_mul_seminorm_modulate_le
      (ZLattice.dual L) (w := fun η : V ↦ ‖(η : E')‖) (fun _ ↦ norm_nonneg _) hdecay χ 0
  refine ⟨p, hp, fun η hη ↦ ?_⟩
  have hS : Summable fun m ↦ c η m • χ.modulate (m : E) :=
    ContDiffMapSupportedIn.summable_smul_of_le hb fun k m ↦ by simpa using hbound ⟨η, hη⟩ k m
  refine ⟨hS, fun u ↦ ?_⟩
  have h := hple u _ (mem_image_of_mem _ (mem_insert_of_mem _ ⟨⟨η, hη⟩, rfl⟩))
  have hF : ∑' m, ((((1 + ‖η‖) ^ N : ℝ) : ℂ) * c η m) • χ.modulate (m : E) =
      (((1 + ‖η‖) ^ N : ℝ) : ℂ) • ∑' m, c η m • χ.modulate (m : E) := by
    simp only [mul_smul]
    exact hS.tsum_const_smul _
  beta_reduce at h
  rwa [hF, map_smul, map_smul, smul_eq_mul, norm_mul, norm_real,
    Real.norm_of_nonneg (by positivity)] at h

/-- **The decay estimate on one piece.** Let `φ` be a test function supported in an open set `U`
over which no point of `Γ` lies in a direction of a closed cone `A`, and suppose that for `x ∈ U`
and `η` in a closed set `V` the pulled-back covector `ξ = DΦ(x)ᵀ η` satisfies `c ‖η‖ ≤ ‖ξ‖` and has
its conic ball `closedBall ξ (c ‖ξ‖)` in `A`. Then
`(1 + ‖η‖) ^ N ‖T (φ 𝐞 (-⟪Φ ·, η⟫))‖ ≤ p T` for `η ∈ V` and a continuous seminorm `p` of
`𝓓'_Γ(Ω)`. -/
private theorem exists_seminorm_complexPairing_le_of_phase {φ : 𝓓(Ω, ℂ)} {U : Set E}
    (hU : IsOpen U) (hφU : tsupport φ ⊆ U) {A : Set E} (hA : IsClosed A)
    (hAcone : ∀ t : ℝ, 0 < t → ∀ ξ ∈ A, t • ξ ∈ A) (hUA : Disjoint (U ×ˢ A) Γ)
    {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω) {V : Set E'} (hV : IsClosed V) {c : ℝ} (hc : 0 < c)
    (hUV : ∀ x ∈ U, ∀ η ∈ V, c * ‖η‖ ≤ ‖((fderiv ℝ Φ x)†) η‖ ∧
      closedBall (((fderiv ℝ Φ x)†) η) (c * ‖((fderiv ℝ Φ x)†) η‖) ⊆ A) (N : ℕ) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ, ∀ η ∈ V,
      ∀ ψ : 𝓓(Ω, ℂ), (∀ x, ψ x = φ x * 𝐞 (-⟪Φ x, η⟫)) →
        (1 + ‖η‖) ^ N * ‖u.toDistribution.complexPairing ψ‖ ≤ p u := by
  obtain ⟨χ₁, K, χ, Λ, L, _, _, hχ₁, hχ₁c, hχ₁UΩ, hΛχ, hΛmod, hexp⟩ :=
    exists_hasSum_fourier_smul_modulate_of_eq_mul φ hU hφU
  have hphase (η : E') : ContDiffOn ℝ ∞ (fun x ↦ (𝐞 (-⟪Φ x, η⟫) : ℂ)) Ω :=
    (hΦ.inner ℝ contDiffOn_const).neg.fourierChar
  obtain ⟨M, hM, hgood, hbad⟩ := exists_bounds_fourier_mul_fourierChar hχ₁ hχ₁c hχ₁UΩ hΦ hc hUV N
  set g : E' → E → ℂ := fun η x ↦ (χ₁ x : ℂ) * 𝐞 (-⟪Φ x, η⟫)
  have hgc (η : E') : Continuous (g η) := (hexp (hphase η)).1.continuous
  set κ : ℂ := (ZLattice.covolume L : ℂ)⁻¹
  set r := Module.finrank ℤ (ZLattice.dual L) + 1
  have hr := ZLattice.summable_one_add_norm_pow_inv (ZLattice.dual L) (r := r) (by omega)
  -- The terms of the expansion off and in the cone `-A`.
  set a : E' → E → ℂ := fun η m ↦ 𝓕 (g η) m
  set bad : E' → ZLattice.dual L → ℂ := offConeCoeff L A a
  set good : E' → ZLattice.dual L → ℂ := fun η m ↦
    {m : ZLattice.dual L | -(m : E) ∈ A}.indicator (fun m ↦ κ * 𝓕 (g η) m) m
  obtain ⟨p', hp', hbadle⟩ := exists_seminorm_complexPairing_tsum_le (Γ := Γ) χ Λ L hV N
    (c := bad) (fun m ↦ continuous_offConeCoeff L (a := fun _ ↦ a) (ξ := id)
      (continuous_fourier_mul_fourierChar hχ₁.continuous hχ₁c hgc m))
    (exists_one_add_add_pow_mul_norm_offConeCoeff_le L hbad)
  -- The seminorm of the source on the cone `A`.
  let i : WaveFrontSeminormIndex Ω Γ :=
    ⟨φ, A, N + r, hA, hAcone, hUA.mono_left (prod_mono hφU subset_rfl)⟩
  set CG := ‖κ‖ * M * ∑' m : ZLattice.dual L, ((1 + ‖(m : E)‖) ^ r)⁻¹
  refine ⟨CG.toNNReal • WaveFrontSpace.seminorm i + p',
    ((continuous_seminorm i).const_smul _).add hp', fun u η hη ψ hψ ↦ ?_⟩
  set T := u.toDistribution
  have hCG : 0 ≤ CG := mul_nonneg (mul_nonneg (norm_nonneg _) hM)
    (tsum_nonneg fun _ ↦ by positivity)
  obtain ⟨f, hΛf, hf⟩ := (hexp (hphase η)).2 hψ
  -- Split the expansion of `f` into the terms in `-A` and off `-A`.
  obtain ⟨hbadS, hbadle⟩ := hbadle η hη
  have hgoodS : Summable fun m ↦ good η m • χ.modulate (m : E) :=
    (hf.summable.sub hbadS).congr fun m ↦ by
      by_cases hm : -(m : E) ∈ A <;> simp [good, bad, a, g, hm, κ]
  have hfη : f = ∑' m, good η m • χ.modulate (m : E) + ∑' m, bad η m • χ.modulate (m : E) := by
    rw [← hgoodS.tsum_add hbadS, ← hf.tsum_eq]
    congr 1
    ext1 m
    by_cases hm : -(m : E) ∈ A <;> simp [good, bad, a, g, hm, κ]
  rw [← hΛf, hfη, map_add, map_add]
  -- The terms in `-A`, bounded by the seminorm `‖T‖_{φ,A,N+r}`.
  have hgoodSum : HasSum (fun m ↦ good η m * T.localFourier φ (-(m : E)))
      (T.complexPairing (Λ (∑' m, good η m • χ.modulate (m : E)))) := by
    simpa only [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul, hΛmod, hΛχ] using
      hgoodS.hasSum.mapL (T.complexPairing ∘L Λ)
  have hgoodle := mul_norm_le_of_hasSum_indicator (by positivity) (hgood η hη) hM
    (apply_nonneg _ u) (fun ξ hξ ↦ le_seminorm i u hξ) hr hgoodSum
  calc (1 + ‖η‖) ^ N * ‖T.complexPairing (Λ (∑' m, good η m • χ.modulate (m : E))) +
        T.complexPairing (Λ (∑' m, bad η m • χ.modulate (m : E)))‖
      ≤ (1 + ‖η‖) ^ N * ‖T.complexPairing (Λ (∑' m, good η m • χ.modulate (m : E)))‖ +
          (1 + ‖η‖) ^ N * ‖T.complexPairing (Λ (∑' m, bad η m • χ.modulate (m : E)))‖ := by
        rw [← mul_add]
        gcongr
        exact norm_add_le _ _
    _ ≤ CG * WaveFrontSpace.seminorm i u + p' u :=
        add_le_add (hgoodle.trans_eq (by simp only [CG]; ring)) (hbadle u)
    _ = (CG.toNNReal • WaveFrontSpace.seminorm i + p') u := by
        simp [NNReal.smul_def, Real.coe_toNNReal _ hCG]

end Measurable

/-! ### The seminorms of the pushforward -/

/-- **The seminorms of the pushforward.** For the data `(f, V, N)` of a seminorm of
`𝓓'_{Γ'}(Ω')`, `Γ' = pushforwardCone (supp χ) Φ Γ`, the decay estimate
`(1 + ‖η‖) ^ N ‖Φ_* (χ T) (f e_η)‖ ≤ p T` on `V` holds for a continuous seminorm `p` of
`𝓓'_Γ(Ω)`. -/
private theorem exists_seminorm_localFourier_cutoffPushforward_le
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (χ : 𝓓(Ω, ℝ)) {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (j : WaveFrontSeminormIndex Ω' (pushforwardCone (tsupport χ) Φ Γ)) :
    ∃ p : Seminorm ℂ (WaveFrontSpace Ω Γ), Continuous p ∧ ∀ u : WaveFrontSpace Ω Γ, ∀ η ∈ j.cone,
      (1 + ‖η‖) ^ j.order *
        ‖(Distribution.cutoffPushforwardCLM χ Φ hΦ u.toDistribution : 𝓓'(Ω', ℂ)).localFourier
          j.cutoff η‖ ≤
          p u := by
  borelize E
  rcases j.cone.eq_empty_or_nonempty with hV | ⟨η₀, hη₀⟩
  · exact ⟨0, continuous_const, fun u η hη ↦ by simp [hV] at hη⟩
  have hV0 := j.isClosed_cone.zero_mem_of_smul_mem j.smul_mem_cone hη₀
  set ψ₀ := cutoffCompCLM χ Φ hΦ j.cutoff
  -- At every point of `supp ψ₀`, the pulled-back covectors of `V \ {0}` are nonzero and avoid `Γ`.
  have hpt (x : E) (hx : x ∈ tsupport ψ₀) : x ∈ Ω ∧ ∀ η ∈ j.cone, η ≠ 0 →
      ((fderiv ℝ Φ x)†) η ≠ 0 ∧ (x, ((fderiv ℝ Φ x)†) η) ∉ Γ := by
    obtain ⟨hxχ, hΦx⟩ := tsupport_cutoffCompCLM_subset _ hx
    refine ⟨χ.tsupport_subset hxχ, fun η hη hη0 ↦ ?_⟩
    have hn := disjoint_left.1 j.disjoint (mk_mem_prod hΦx hη)
    exact ⟨fun h0 ↦ hη0 (eq_zero_of_adjoint_apply_eq_zero_of_notMem_pushforwardCone hxχ hn h0),
      notMem_of_notMem_pushforwardCone hxχ hn⟩
  choose U hU hxU A hA hAcone hUA c hc hUV using fun x : tsupport ψ₀ ↦
    exists_nhds_cone_forall_closedBall_subset hΓ hcone hΓ0 hΦ j.isClosed_cone hV0 j.smul_mem_cone
      (hpt x x.property).1 (hpt x x.property).2
  -- Finitely many of these neighbourhoods cover `supp ψ₀`; split `ψ₀` among them.
  obtain ⟨t, ht⟩ := ψ₀.hasCompactSupport.isCompact.elim_finite_subcover U hU
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxU _⟩
  obtain ⟨φ₀, φs, hφ₀, hφs, hsum⟩ := ψ₀.exists_add_sum_eq_of_tsupport_subset_biUnion_union
    (t := t) hU isOpen_empty (subset_union_of_subset_left ht ∅)
  have hφ₀0 : φ₀ = 0 := by
    ext x
    by_contra hx
    exact hφ₀ (subset_tsupport _ hx)
  choose p hp hpφ using fun i : t ↦ exists_seminorm_complexPairing_le_of_phase (hU i) (hφs i)
    (hA i) (hAcone i) (hUA i) hΦ j.isClosed_cone (hc i) (hUV i) j.order
  refine ⟨∑ i, p i, Seminorm.continuous_finsetSum fun i _ ↦ hp i, fun u η hη ↦ ?_⟩
  -- The localized Fourier transform at `η` pairs `T` with `ψ₀ 𝐞 (-⟪Φ ·, η⟫)`, the sum of the
  -- pieces `φᵢ 𝐞 (-⟪Φ ·, η⟫)`.
  have he : ContDiffOn ℝ ∞ (fun x ↦ (𝐞 (-⟪Φ x, η⟫) : ℂ)) Ω :=
    (hΦ.inner ℝ contDiffOn_const).neg.fourierChar
  obtain ⟨ψ, hψ⟩ := exists_coe_eq_smul_of_contDiffOn he ψ₀
  choose ψs hψs using fun i : t ↦ exists_coe_eq_smul_of_contDiffOn he (φs i)
  have hψsum : ψ = ∑ i, ψs i := by
    ext x
    simp only [hψ, sum_apply, hψs, ← Finset.smul_sum, ← hsum, hφ₀0, zero_add]
  rw [localFourier_cutoffPushforwardCLM_eq_complexPairing (ψ := ψ) _ _ _ fun x ↦ by
    rw [hψ]; exact mul_comm _ _, hψsum, map_sum]
  calc (1 + ‖η‖) ^ j.order * ‖∑ i, u.toDistribution.complexPairing (ψs i)‖
      ≤ ∑ i, (1 + ‖η‖) ^ j.order * ‖u.toDistribution.complexPairing (ψs i)‖ := by
        rw [← Finset.mul_sum]
        gcongr
        exact norm_sum_le _ _
    _ ≤ ∑ i, p i u := Finset.sum_le_sum fun i _ ↦ hpφ i u η hη (ψs i) fun x ↦ by
        rw [hψs]; exact mul_comm _ _
    _ = (∑ i, p i) u := by simp

/-! ### The pushforward on `𝓓'_Γ(Ω)` -/

/-- The pushforward `T ↦ Φ_* (χ T)` along a smooth map as a linear map
`𝓓'_Γ(Ω) → 𝓓'_{Γ'}(Ω')`, `Γ' = pushforwardCone (supp χ) Φ Γ`, before its continuity is proved. -/
private def cutoffPushforwardOfContDiffOnₗ (χ : 𝓓(Ω, ℝ)) {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω) :
    WaveFrontSpace Ω Γ →ₗ[ℂ] WaveFrontSpace Ω' (pushforwardCone (tsupport χ) Φ Γ) where
  toFun u := mk (Distribution.cutoffPushforwardCLM χ Φ hΦ u.toDistribution)
    (waveFrontSet_cutoffPushforwardCLM_subset_pushforwardCone χ hΦ
      u.waveFrontSet_toDistribution_subset)
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by ext; simp)

/-- **Continuity of the pushforward along a smooth map in the normal topology.** Let `Γ` be a
closed cone of nonzero covectors over `Ω`, `Φ` a map smooth on `Ω` and `χ` a test function. The
pushforward `T ↦ Φ_* (χ T)` is a continuous linear map `𝓓'_Γ(Ω) →L[ℂ] 𝓓'_{Γ'}(Ω')` into
Hörmander's space for the fixed set `Γ' = pushforwardCone (supp χ) Φ Γ` of the covectors
`(Φ x, η)`, `x ∈ supp χ`, with `(x, DΦ(x)ᵀ η) ∈ Γ`, or `η ≠ 0` and `DΦ(x)ᵀ η = 0`. -/
def cutoffPushforwardCLMOfContDiffOn (χ : 𝓓(Ω, ℝ)) {Φ : E → E'} (hΦ : ContDiffOn ℝ ∞ Φ Ω)
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) :
    WaveFrontSpace Ω Γ →L[ℂ] WaveFrontSpace Ω' (pushforwardCone (tsupport χ) Φ Γ) :=
  ⟨cutoffPushforwardOfContDiffOnₗ χ hΦ, continuous_linearMap_of_le _
    (by
      have h : ⇑(toDistribution ∘ₗ cutoffPushforwardOfContDiffOnₗ (Γ := Γ) (Ω' := Ω') χ hΦ) =
          Distribution.cutoffPushforwardCLM χ Φ hΦ ∘ toDistribution := by
        funext u
        exact toDistribution_mk _ _
      rw [h]
      exact (Distribution.cutoffPushforwardCLM χ Φ hΦ).continuous.comp
        continuous_toDistribution) fun i ↦ by
      obtain ⟨p, hp, h⟩ := exists_seminorm_localFourier_cutoffPushforward_le hΓ hcone hΓ0 χ hΦ i
      exact ⟨p, hp, fun u ↦ seminorm_le_bound i _ (apply_nonneg _ _) fun η hη ↦ by
        simpa only [cutoffPushforwardOfContDiffOnₗ, LinearMap.coe_mk, AddHom.coe_mk,
          toDistribution_mk] using h u η hη⟩⟩

@[simp]
theorem toDistribution_cutoffPushforwardCLMOfContDiffOn (χ : 𝓓(Ω, ℝ)) {Φ : E → E'}
    (hΦ : ContDiffOn ℝ ∞ Φ Ω) (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0)
    (u : WaveFrontSpace Ω Γ) :
    (cutoffPushforwardCLMOfContDiffOn (Ω' := Ω') χ hΦ hΓ hcone hΓ0 u).toDistribution =
      Distribution.cutoffPushforwardCLM χ Φ hΦ u.toDistribution :=
  toDistribution_mk _ _

/-- For a linear map `A`, the pushforward along `A` as a smooth map is
`TauCeti.WaveFrontSpace.cutoffPushforwardCLM`, which needs no assumption on `Γ`. -/
theorem cutoffPushforwardCLMOfContDiffOn_eq_cutoffPushforwardCLM (χ : 𝓓(Ω, ℝ)) (A : E →L[ℝ] E')
    (hΓ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ))
    (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ) (hΓ0 : ∀ p ∈ Γ, p.2 ≠ 0) :
    cutoffPushforwardCLMOfContDiffOn (Ω' := Ω') χ A.contDiff.contDiffOn hΓ hcone hΓ0 =
      cutoffPushforwardCLM χ A :=
  ContinuousLinearMap.ext fun u ↦ ext (by simp)

end WaveFrontSpace

end TauCeti
