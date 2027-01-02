/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Stabilization
public import TauCeti.Geometry.Manifold.Current.Positive.ConeDefect
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Symplectic.Manifold.LimitZeroCharge
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.AveragedPositivity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
import TauCeti.Topology.VectorBundle.ZeroSection

/-!
# Positivity of the limit charges of discs

Let `L → M` be a Hermitian line over a Riemannian four-manifold with an almost complex structure
`j` compatible with the metric and the orientation, and let `∇_k`, `α_k` be unitary connections and
smooth sections of `L` along a filter, as in a sequence of Seiberg–Witten solutions with large
parameter. Let `Θ_k` be the closed cutoff currents
`CovariantDerivative.cutoffCurrent` of `(∇_k, α_k)`, two-forms that vanish where `α_k` is close to
the vacuum. Suppose that, off a closed set `Z`, the sections are eventually in the vacuum on compact
sets, and that the zero charges of discs have a limit
(`TauCeti.IsSectionZeroChargeLimit`). The limit charge of a disc `σ` is then the eventual number of
zeros of `α_k` on `σ`, counted with sign. This file proves that it is *positive* on
pseudoholomorphic discs, under the two conditions satisfied by solutions of the equations:

* the cone defects of `Θ_k`, the distances to the positive `(1,1)`-forms, tend to zero in `L¹` on
  compact sets; and
* the currents `∫ Θ_k ∧ ·` converge weakly to a current `T`, and `Z` is contained in its support.

The first step is exact: for a disc `w` that maps the annulus `R ≤ |z| ≤ b` into the vacuum, the
integral of `w^* Θ` over `|z| < R` is `2π` times the zero charge of `w` cut off at radius `b`
(`CovariantDerivative.IsHermitianLine.`
`setIntegral_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_sectionZeroCharge`).

Let `u` be a `j`-holomorphic disc with `u(0)` in the support of `T`, and consider a small disc
`z ↦ u(ρ z)` with compact preimage of `Z`. By
`TauCeti.exists_forall_eventually_exists_isPseudoholomorphicOn_integral_pos` there is, for all `k`
far along the filter, a `j`-holomorphic disc `w_k` close to it on which `Θ_k` has positive integral.
So the zero charge of `w_k` is positive. Since `w_k` is close to `z ↦ u(ρ z)`, whose annulus
`R ≤ |z| ≤ b` is mapped to the complement of `Z`, the two discs are homotopic through discs that
map this annulus into the vacuum, and have the same charge
(`CovariantDerivative.IsHermitianLine.exists_pos_forall_limitSectionZeroCharge_pos`).

For a disc `σ` of any size with countable compact `σ⁻¹(Z)`, positivity follows by covering `σ⁻¹(Z)`
by finitely many disjoint small discs
(`CovariantDerivative.IsHermitianLine.limitSectionZeroCharge_pos_of_countable`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Sections 5 and 6.
-/

public section

open Bundle Filter Function MeasureTheory Set TauCeti
open Metric Topology TopologicalSpace
open TauCeti.Complex.UnitDisc
open scoped ContDiff Manifold Real Topology Complex.UnitDisc

noncomputable section

/-! ### The charge of a disc as an integral of the cutoff current -/

/-- A map that is smooth on a disc of radius `s` agrees, near the closed disc of radius `b < s`,
with a smooth map on `ℂ`. -/
private theorem exists_contMDiff_eqOn_ball {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {w : ℂ → M} {b s : ℝ} (hb : 0 ≤ b) (hbs : b < s)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w (ball 0 s)) :
    ∃ G : ℂ → M, ContMDiff 𝓘(ℝ, ℂ) I ∞ G ∧ ∃ b' > b, EqOn G w (ball 0 b') := by
  obtain ⟨b', hbb', hb's⟩ := exists_between hbs
  let β : ContDiffBump (0 : ℂ) := ⟨b', s, hb.trans_lt hbb', hb's⟩
  have hβs (z : ℂ) : β z • z ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg β.nonneg]
    rcases lt_or_ge ‖z‖ s with hz | hz
    · exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt hz
    · rw [β.zero_of_le_dist (by simpa using hz), zero_mul]
      exact hb.trans_lt hbs
  refine ⟨fun z ↦ w (β z • z), hw.comp_contMDiff (β.contDiff.smul contDiff_id).contMDiff hβs, b',
    hbb', fun z hz ↦ ?_⟩
  simp only [β.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]

/-- The integral of a two-form over an open disc depends only on the disc near it, and is the
integral over the closed disc. -/
private theorem setIntegral_apply_mfderiv_ball_eq_closedBall {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (Θ : RoughForm I M ℝ 2) {w G : ℂ → M} {R b' : ℝ}
    (hRb' : R ≤ b') (hGw : EqOn G w (ball 0 b')) :
    ∫ z in ball (0 : ℂ) R, Θ (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      ∫ z in closedBall (0 : ℂ) R, Θ (G z)
        ![mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I G z Complex.I] := by
  have h3 : ∫ z in ball (0 : ℂ) R, Θ (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      ∫ z in ball (0 : ℂ) R, Θ (G z)
        ![mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I G z Complex.I] := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hz' : z ∈ ball (0 : ℂ) b' := ball_subset_ball hRb' hz
    have hev : G =ᶠ[𝓝 z] w := hGw.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz')
    have h4 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := I)
    simp only [h4]
    rw [hGw hz']
    rfl
  rw [h3]
  exact setIntegral_congr_set (volume.addHaar_closedBall_ae_eq_ball 0 R).symm

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [IsContMDiffRiemannianBundle I ∞ ℂ V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ ℂ V] {J : Π x : M, V x →L[ℝ] V x}

/-- The zero charge of a disc `G`, cut off at radius `b`, is the degree of the coordinate of the
section in a unit frame `e` along `G` on a circle of radius `R < b` outside which the section does
not vanish. -/
private theorem sectionZeroCharge_discRetraction_eq_degree
    {cov : CovariantDerivative I ℂ V} (hL : cov.IsHermitianLine J)
    (hJ : ∀ x (v : V x), J x v = Complex.I • v) {α : Π x : M, V x}
    (hα : Continuous fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x)) {G : ℂ → M} (hG : Continuous G)
    {R b : ℝ} (hR : 0 < R) (hRb : R < b) (hb : 0 ≤ b) (hb₁ : b < 1)
    (hvac : ∀ z ∈ closedBall (0 : ℂ) b, R ≤ ‖z‖ → α (G z) ≠ 0) {e : Π z : ℂ, V (G z)}
    (he : Continuous fun z ↦ TotalSpace.mk' ℂ (E := V) (G z) (e z))
    (he₁ : ∀ z ∈ closedBall (0 : ℂ) b, ‖e z‖ = 1) {d : C(Circle, Circle)}
    (hd : ∀ ζ : Circle, (d ζ : ℂ) = frameCoord (J (G ((R : ℂ) * ζ))) (e ((R : ℂ) * ζ))
      (‖α (G ((R : ℂ) * ζ))‖⁻¹ • α (G ((R : ℂ) * ζ)))) {τ : C(𝔻, M)}
    (hτ : ∀ z, τ z = G (discRetraction b hb hb₁ z)) :
    ContinuousMap.sectionZeroCharge ⟨_, hα⟩ τ = Circle.degree d.toBasedLoop := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := ℂ)
    (V := V)
  have hball (z : 𝔻) : (discRetraction b hb hb₁ z : ℂ) ∈ closedBall (0 : ℂ) b :=
    mem_closedBall_zero_iff.2 (norm_coe_discRetraction_apply_le z)
  have hD : Continuous fun z : 𝔻 ↦ (discRetraction b hb hb₁ z : ℂ) :=
    Complex.UnitDisc.continuous_coe.comp (discRetraction b hb hb₁).continuous
  obtain rfl : τ = ⟨fun z ↦ G (discRetraction b hb hb₁ z), hG.comp hD⟩ := ContinuousMap.ext hτ
  refine ContinuousMap.sectionZeroCharge_eq_degree_toBasedLoop hJ hL.inner_apply_left hα
    (e := fun z ↦ e (discRetraction b hb hb₁ z)) (he.comp hD) (fun z ↦ he₁ _ (hball z))
    hR (hRb.trans hb₁) (d := d) (fun z hz ↦ ?_) fun ζ hζ ↦ ?_
  · by_contra! hz'
    refine hvac _ (hball z) ?_ hz
    rcases le_total ‖(z : ℂ)‖ b with h | h
    · rwa [discRetraction_apply_of_norm_le h]
    · simpa only [discRetraction_apply, norm_coe_radialRetractionToUnitDisc_apply,
        min_eq_right h] using hRb.le
  · have hp : discRetraction b hb hb₁ (Complex.UnitDisc.mk _ hζ) = Complex.UnitDisc.mk _ hζ :=
      discRetraction_apply_of_norm_le (by simpa [abs_of_pos hR] using hRb.le)
    have key (p : 𝔻) (h : p = Complex.UnitDisc.mk _ hζ) :
        frameCoord (J (G ((R : ℂ) * ζ))) (e ((R : ℂ) * ζ))
            (‖α (G ((R : ℂ) * ζ))‖⁻¹ • α (G ((R : ℂ) * ζ))) =
          frameCoord (J (G p)) (e p) (‖α (G p)‖⁻¹ • α (G p)) := by
      subst h
      rfl
    exact (hd ζ).trans (key _ hp)

/-- **The integral of the cutoff current over a disc is the zero charge.** Let `w : ℂ → M` be a
disc, smooth on the open disc of radius `s`, in the base of a Hermitian line whose complex structure
is multiplication by `i`, and let `0 < R < b < s` with `b < 1`. Suppose that `w` maps the annulus
`R ≤ ‖z‖ ≤ b` into the vacuum of the smooth section `α`, where `α ≠ 0` and `χ = 1` near `|α|²`.
Then the integral `∫_{‖z‖ < R} Θ(w z)(∂ₛw, ∂ₜw) dz` of the cutoff current is `2π` times the
zero charge for `α` of the disc `w` cut off at radius `b`. -/
theorem setIntegral_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_sectionZeroCharge
    [FiniteDimensional ℝ E] [T2Space M] {cov : CovariantDerivative I ℂ V}
    [ContMDiffCovariantDerivative cov ∞] (hL : cov.IsHermitianLine J)
    (hJ : ∀ x (v : V x), J x v = Complex.I • v) {α : Π x : M, V x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {w : ℂ → M} {R b s : ℝ}
    (hR : 0 < R) (hRb : R < b) (hbs : b < s) (hb : 0 ≤ b) (hb₁ : b < 1)
    (hw : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w (ball 0 s))
    (hvac : ∀ z ∈ closedBall (0 : ℂ) b, R ≤ ‖z‖ → α (w z) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (w z)‖ ^ 2)] 1)
    {τ : C(𝔻, M)} (hτ : ∀ z, τ z = w (discRetraction b hb hb₁ z)) :
    ∫ z in ball (0 : ℂ) R, cov.cutoffCurrent J χ α (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      2 * π * ContinuousMap.sectionZeroCharge ⟨_, hα.continuous⟩ τ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := ℂ)
    (V := V)
  -- A smooth disc `G : ℂ → M` that agrees with `w` near the closed disc of radius `b`.
  obtain ⟨G, hG, b', hbb', hGw⟩ := exists_contMDiff_eqOn_ball hb hbs hw
  have hcb : closedBall (0 : ℂ) b ⊆ ball 0 b' := closedBall_subset_ball hbb'
  have hGvac (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) b) (hzR : R ≤ ‖z‖) :
      α (G z) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (G z)‖ ^ 2)] 1 := by
    rw [hGw (hcb hz)]
    exact hvac z hz hzR
  -- A unit section along `G` near the closed disc of radius `b`.
  have hF : 0 < Module.finrank ℝ ℂ := by simp
  have : ContractibleSpace (closedBall (0 : ℂ) b) :=
    (convex_closedBall 0 b).contractibleSpace ⟨0, by simpa using hb⟩
  obtain ⟨e, he, W, hW, hbW, he₁⟩ :=
    TauCeti.VectorBundle.exists_contMDiff_along_norm_eq_one_of_isCompact_of_contractibleSpace
      (V := V) hF hG (isCompact_closedBall 0 b)
  have hcirc (ζ : Circle) : (R : ℂ) * ζ ∈ closedBall (0 : ℂ) b ∧ ‖(R : ℂ) * ζ‖ = R := by
    simp [abs_of_pos hR, hRb.le]
  obtain ⟨d, hd⟩ := exists_continuousMap_frameCoord hL hα hG he
    (γ := fun ζ : Circle ↦ (R : ℂ) * ζ) (continuous_const.mul continuous_subtypeVal)
    (fun ζ ↦ (hGvac _ (hcirc ζ).1 (hcirc ζ).2.ge).1) fun ζ ↦ he₁ _ (hbW (hcirc ζ).1)
  -- The smoothed charge of `G`.
  let ψ : ContDiffBump (0 : ℂ) := ⟨R, (R + b) / 2, hR, by linarith⟩
  have hψR : ∀ z ∈ closedBall (0 : ℂ) R, ψ z = 1 := fun z hz ↦ ψ.one_of_mem_closedBall hz
  have hψb : tsupport ψ ⊆ ball 0 b := by
    rw [ψ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [ψ]; linarith)
  have h1 := hL.integral_mul_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_degree hG hR ψ.contDiff hψR
    hψb hα hχ hχ₀ (fun z hz hzR ↦ ⟨(hGvac z hz hzR).1, (hGvac z hz hzR).2.self_of_nhds⟩)
    he hW hbW he₁ d hd
  rw [hL.integral_mul_cutoffCurrent_apply_mfderiv_eq_setIntegral hψR hψb hα
    fun z hz hzR ↦ hGvac z hz hzR.le] at h1
  rw [setIntegral_apply_mfderiv_ball_eq_closedBall _ (hRb.trans hbb').le hGw, h1,
    sectionZeroCharge_discRetraction_eq_degree hL hJ hα.continuous hG.continuous hR hRb hb hb₁
      (fun z hz hzR ↦ (hGvac z hz hzR).1) he.continuous (fun z hz ↦ he₁ z (hbW hz)) hd
      fun z ↦ by rw [hτ, hGw (hcb (mem_closedBall_zero_iff.2
        (norm_coe_discRetraction_apply_le z)))]]

end CovariantDerivative.IsHermitianLine

/-! ### Nearby discs -/

/-- Let `V` be a disc in the domain `U` of a parametrization `g`, which maps the annulus
`R ≤ |z| ≤ b` to the complement of a closed set `Z`. Then the points within some `δ` of `V z` are in
`U`, and for `z` in the annulus `g` maps them to a compact set disjoint from `Z`. -/
private theorem exists_pos_exists_isCompact_forall {E M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] {V : ℂ → E} {U : Set E}
    (hU : IsOpen U) {g : E → M} (hg : ContinuousOn g U) {Z : Set M} (hZ : IsClosed Z) {R b : ℝ}
    (hV : ContinuousOn V (closedBall 0 b)) (hVU : ∀ z ∈ closedBall (0 : ℂ) b, V z ∈ U)
    (hVZ : ∀ z ∈ closedBall (0 : ℂ) b, R ≤ ‖z‖ → g (V z) ∉ Z) :
    ∃ δ > 0, ∃ K, IsCompact K ∧ Disjoint K Z ∧ ∀ z ∈ closedBall (0 : ℂ) b, ∀ x, dist x (V z) ≤ δ →
      x ∈ U ∧ (R ≤ ‖z‖ → g x ∈ K) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨δ₁, hδ₁, h₁⟩ := ((isCompact_closedBall (0 : ℂ) b).image_of_continuousOn
    hV).exists_cthickening_subset_open hU (image_subset_iff.2 hVU)
  have hS : IsCompact (V '' (closedBall (0 : ℂ) b ∩ {z | R ≤ ‖z‖})) :=
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const
      continuous_norm)).image_of_continuousOn (hV.mono inter_subset_left)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hS.exists_cthickening_subset_open
    (hg.isOpen_inter_preimage hU hZ.isOpen_compl)
    (image_subset_iff.2 fun z hz ↦ ⟨hVU z hz.1, hVZ z hz.1 hz.2⟩)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, g '' cthickening δ₂ _,
    hS.cthickening.image_of_continuousOn (hg.mono (h₂.trans inter_subset_left)),
    disjoint_left.2 (forall_mem_image.2 fun x hx ↦ (h₂ hx).2), fun z hz x hx ↦
      ⟨h₁ (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem V hz)
        (hx.trans (min_le_left _ _))), fun hRz ↦ mem_image_of_mem g
          (mem_cthickening_of_dist_le _ _ _ _ (mem_image_of_mem V ⟨hz, hRz⟩)
            (hx.trans (min_le_right _ _)))⟩⟩

/-- Two discs that are close to each other in a chart, and map the annulus `R ≤ |z| ≤ b` to a set
`K` where the section `β` has no zeros, have the same zero charge when cut off at radius `b`: the
straight-line homotopy in the chart keeps the annulus in `K`. -/
private theorem sectionZeroCharge_eq_of_forall_norm_le {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {L : M → Type*} [TopologicalSpace (TotalSpace ℂ L)]
    [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)] [∀ y, TopologicalSpace (L y)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [∀ y, IsTopologicalAddGroup (L y)]
    [∀ y, ContinuousSMul ℂ (L y)] {β : C(M, TotalSpace ℂ L)} {y : M}
    {K : Set M} (hβ : ∀ x ∈ K, (β x).snd ≠ 0) {V' : ℂ → E} {w : ℂ → M} {R b δ : ℝ} (hRb : R < b)
    (hb : 0 ≤ b) (hb₁ : b < 1)
    (hV : ContinuousOn V' (closedBall 0 b)) (hw : ContinuousOn w (closedBall 0 b))
    (hwV : ∀ z ∈ closedBall (0 : ℂ) b, w z ∈ (extChartAt I y).source ∧
      ‖extChartAt I y (w z) - V' z‖ ≤ δ)
    (hK : ∀ z ∈ closedBall (0 : ℂ) b, ∀ x, dist x (V' z) ≤ δ →
      x ∈ (extChartAt I y).target ∧ (R ≤ ‖z‖ → (extChartAt I y).symm x ∈ K))
    {τ τ' : C(𝔻, M)} (hτ : ∀ z, τ z = (extChartAt I y).symm (V' (discRetraction b hb hb₁ z)))
    (hτ' : ∀ z, τ' z = w (discRetraction b hb hb₁ z)) :
    β.sectionZeroCharge τ = β.sectionZeroCharge τ' := by
  have hD : Continuous fun z : 𝔻 ↦ (discRetraction b hb hb₁ z : ℂ) :=
    Complex.UnitDisc.continuous_coe.comp (discRetraction b hb hb₁).continuous
  have hDb (z : 𝔻) : (discRetraction b hb hb₁ z : ℂ) ∈ closedBall (0 : ℂ) b :=
    mem_closedBall_zero_iff.2 (norm_coe_discRetraction_apply_le z)
  have hVc := hV.comp_continuous hD hDb
  have hwc := ((continuousOn_extChartAt y).comp hw fun z hz ↦ (hwV z hz).1).comp_continuous hD hDb
  have hseg (t : unitInterval) (z : 𝔻) := hK _ (hDb z) (V' (discRetraction b hb hb₁ z) +
    (t : ℝ) • (extChartAt I y (w (discRetraction b hb hb₁ z)) -
      V' (discRetraction b hb hb₁ z))) (by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (hwV _ (hDb z)).2)
  let F : τ.Homotopy τ' :=
    { toFun := fun p ↦ (extChartAt I y).symm (V' (discRetraction b hb hb₁ p.2) + (p.1 : ℝ) •
        (extChartAt I y (w (discRetraction b hb hb₁ p.2)) - V' (discRetraction b hb hb₁ p.2)))
      continuous_toFun := (continuousOn_extChartAt_symm y).comp_continuous
        ((hVc.comp continuous_snd).add ((continuous_subtypeVal.comp continuous_fst).smul
          ((hwc.comp continuous_snd).sub (hVc.comp continuous_snd)))) fun p ↦ (hseg p.1 p.2).1
      map_zero_left := fun z ↦ by simp [hτ]
      map_one_left := fun z ↦ by
        simpa [hτ'] using (extChartAt I y).left_inv (hwV _ (hDb z)).1 }
  refine β.sectionZeroCharge_eq_of_homotopy F ((isCompact_univ.prod
    (Complex.UnitDisc.isCompact_setOf_norm_le (hRb.trans hb₁))).of_isClosed_subset ?_ ?_)
  · exact (β.continuous.comp F.continuous).isClosed_setOf_snd_eq_zero ℂ
  · rintro ⟨t, z⟩ hz
    refine ⟨mem_univ _, le_of_not_gt (a := ‖(z : ℂ)‖) (b := R) fun hlt ↦ ?_⟩
    refine hβ _ ((hseg t z).2 ?_) hz
    rw [discRetraction_apply, norm_coe_radialRetractionToUnitDisc_apply]
    exact le_min hlt.le hRb.le

/-! ### Positivity of the limit charge -/

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {j : SmoothAlmostComplexStructure I M} {o : Manifold.Orientation I M (Fin (2 + 2))}
  {V : M → Type*} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℝ ℂ V] [ContMDiffVectorBundle ∞ ℂ V I]
  [IsContMDiffRiemannianBundle I ∞ ℂ V]
  [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [VectorBundle ℂ ℂ V] {J : Π x : M, V x →L[ℝ] V x}

omit [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- The zero charge of a disc `W` in a chart is positive if the cutoff current has positive integral
over a disc `w` close to it, and both map the annulus `R ≤ |z| ≤ b` into the vacuum. -/
private theorem sectionZeroCharge_pos_of_integral_pos {cov : CovariantDerivative I ℂ V}
    [ContMDiffCovariantDerivative cov ∞] (hL : cov.IsHermitianLine J)
    (hJ : ∀ x (v : V x), J x v = Complex.I • v) {α : Π x : M, V x}
    (hα : ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := V) x (α x))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {y : M} {K : Set M}
    (hK : ∀ x ∈ K, α x ≠ 0 ∧ χ =ᶠ[𝓝 (‖α x‖ ^ 2)] 1) {W : ℂ → E} {w : ℂ → M} {R b s δ : ℝ}
    (hR : 0 < R) (hRb : R < b) (hbs : b < s) (hb : 0 ≤ b) (hb₁ : b < 1)
    (hW : ContinuousOn W (closedBall 0 b)) (hw : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ w (ball 0 s))
    (hwW : ∀ z ∈ ball (0 : ℂ) s, w z ∈ (extChartAt I y).source ∧
      ‖extChartAt I y (w z) - W z‖ ≤ δ)
    (hWK : ∀ z ∈ closedBall (0 : ℂ) b, ∀ x, dist x (W z) ≤ δ →
      x ∈ (extChartAt I y).target ∧ (R ≤ ‖z‖ → (extChartAt I y).symm x ∈ K))
    (hpos : 0 < ∫ z in ball (0 : ℂ) R, cov.cutoffCurrent J χ α (w z)
      ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I])
    {τ : C(𝔻, M)} (hτ : ∀ z, τ z = (extChartAt I y).symm (W (discRetraction b hb hb₁ z))) :
    0 < ContinuousMap.sectionZeroCharge ⟨_, hα.continuous⟩ τ := by
  have hbs' : closedBall (0 : ℂ) b ⊆ ball 0 s := closedBall_subset_ball hbs
  let τ' : C(𝔻, M) := ⟨fun z ↦ w (discRetraction b hb hb₁ z),
    (hw.continuousOn.mono hbs').comp_continuous (Complex.UnitDisc.continuous_coe.comp
      (discRetraction b hb hb₁).continuous) fun z ↦
        mem_closedBall_zero_iff.2 (norm_coe_discRetraction_apply_le z)⟩
  rw [sectionZeroCharge_eq_of_forall_norm_le (τ' := τ') (fun x hx ↦ (hK x hx).1) hRb hb hb₁
    hW (hw.continuousOn.mono hbs') (fun z hz ↦ hwW z (hbs' hz)) hWK hτ fun _ ↦ rfl]
  have hint := hL.setIntegral_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_sectionZeroCharge hJ
    hα hχ hχ₀ hR hRb hbs hb hb₁ hw (fun z hz hRz ↦ hK _ (by
      have h1 := hwW z (hbs' hz)
      rw [← (extChartAt I y).left_inv h1.1]
      exact (hWK z hz _ (by rw [dist_eq_norm]; exact h1.2)).2 hRz)) (τ := τ') fun _ ↦ rfl
  rw [hint] at hpos
  exact_mod_cast pos_of_mul_pos_right hpos (by positivity)

variable {ι : Type*} {l : Filter ι} {cov : ι → CovariantDerivative I ℂ V}
  [∀ k, ContMDiffCovariantDerivative (cov k) ∞] (hL : ∀ k, (cov k).IsHermitianLine J)
  (hJ : ∀ x (v : V x), J x v = Complex.I • v) {α : ι → Π x : M, V x}
  (hα : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, ℂ)) ∞ fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x))
  {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {Z : Set M} (hZ : IsClosed Z)
  (hvac : ∀ K, IsCompact K → Disjoint K Z →
    ∀ᶠ k in l, ∀ y ∈ K, α k y ≠ 0 ∧ χ =ᶠ[𝓝 (‖α k y‖ ^ 2)] 1)
  (hlim : IsSectionZeroChargeLimit l
    (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x), (hα k).continuous⟩) Z)
  (hjo : j.IsCompatibleOrientation o)
  (hdef : ∀ K : Set M, IsCompact K → Tendsto (fun k ↦ ∫⁻ x in K,
    ENNReal.ofReal (RoughForm.coneDefect j o ((cov k).cutoffCurrent J χ (α k)) x)
      ∂riemannianVolume I M) l (𝓝 0))
  {T : Current I M 2}
  (hT : ∀ ζ, Tendsto (fun k ↦ o.formCurrent (j := 2) (l := 2)
    ((cov k).cutoffCurrent J χ (α k)) ζ) l (𝓝 (T ζ)))

include hL hJ hχ hχ₀ hZ hvac hlim hjo hdef hT

/-- **Small discs centred on the support have positive charge.** Let `u` be a `C¹` `j`-holomorphic
disc with `u 0` in the support of the limit current `T`. Then there is `ρ₀ > 0` such that, for every
`0 < ρ ≤ ρ₀` for which the disc `τ z = u (ρ z)` has compact preimage of `Z`, the limit zero charge
of `τ` is positive. -/
theorem exists_pos_forall_limitSectionZeroCharge_pos [l.NeBot] {u : ℂ → M} {r : ℝ}
    (hr : 0 < r) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 r))
    (hju : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth j u
      (ball 0 r)) (hu₀ : u 0 ∈ BundleTest.dsupport T) :
    ∃ ρ₀ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ τ : C(𝔻, M), (∀ z : 𝔻, τ z = u (ρ • (z : ℂ))) →
      IsCompact (τ ⁻¹' Z) → 0 < limitSectionZeroCharge l
        (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x), (hα k).continuous⟩) Z τ := by
  obtain ⟨ρ₀, hρ₀, H⟩ := exists_forall_eventually_exists_isPseudoholomorphicOn_integral_pos hjo
    (fun k ↦ ((isSmoothForm_def ∞ _).1 ((hL k).isSmoothForm_cutoffCurrent (hα k) hχ
      hχ₀)).continuous) hdef hT hr hu hju hu₀
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ τ hτ hτZ ↦ ?_⟩
  obtain ⟨hsrc, H⟩ := H ρ hρ hρρ₀
  -- Radii `s₀ < R < b < s < 1`, with the preimage of `Z` in the disc of radius `s₀`.
  obtain ⟨s₀, ⟨hs₀, hs₀1⟩, hs₀Z⟩ := exists_pos_lt_subset_ball one_pos
    (hτZ.image Complex.UnitDisc.continuous_coe).isClosed
    (image_subset_iff.2 fun z _ ↦ mem_ball_zero_iff.2 z.norm_lt_one)
  have hs₀Z' (z : 𝔻) (hz : τ z ∈ Z) : ‖(z : ℂ)‖ < s₀ :=
    mem_ball_zero_iff.1 (hs₀Z (mem_image_of_mem _ hz))
  obtain ⟨R, hs₀R, hR1⟩ := exists_between hs₀1
  obtain ⟨b, hRb, hb1⟩ := exists_between hR1
  obtain ⟨s, hbs, hs1⟩ := exists_between hb1
  have hR : 0 < R := hs₀.trans hs₀R
  have hb : 0 ≤ b := (hR.trans hRb).le
  have hb' : closedBall (0 : ℂ) b ⊆ ball 0 1 := closedBall_subset_ball hb1
  -- The disc in the chart at its centre.
  let W : ℂ → E := fun z ↦ extChartAt I (u 0) (u (ρ • z))
  have hW : ContinuousOn W (closedBall 0 b) := (continuousOn_extChartAt _).comp
    (hu.continuousOn.comp (continuous_const_smul ρ).continuousOn fun z hz ↦ (hsrc z (hb' hz)).1)
    fun z hz ↦ (hsrc z (hb' hz)).2
  have hWsymm (z) (hz : z ∈ ball (0 : ℂ) 1) : (extChartAt I (u 0)).symm (W z) = u (ρ • z) :=
    (extChartAt I (u 0)).left_inv (hsrc z hz).2
  obtain ⟨δ, hδ, K, hK, hKZ, hWK⟩ := exists_pos_exists_isCompact_forall
    (isOpen_extChartAt_target (I := I) (u 0)) (continuousOn_extChartAt_symm (u 0)) hZ hW
    (fun z hz ↦ (extChartAt I (u 0)).map_source (hsrc z (hb' hz)).2) (R := R) fun z hz hRz hzZ ↦ by
      rw [hWsymm z (hb' hz)] at hzZ
      exact (hs₀R.trans_le hRz).not_gt (hs₀Z' (.mk z (mem_ball_zero_iff.1 (hb' hz)))
        (by rwa [hτ, Complex.UnitDisc.coe_mk]))
  obtain ⟨k, ⟨w, -, hw, hwW, hpos⟩, hvk, hk⟩ := ((H R s hR (hRb.trans hbs) hs1 δ hδ).and
    ((hvac K hK hKZ).and (hlim.eventually_sectionZeroCharge_eq_limitSectionZeroCharge hb hb1
      (hs₀R.trans hRb) hs₀Z'))).exists
  rw [← hk]
  exact sectionZeroCharge_pos_of_integral_pos (hL k) hJ (hα k) hχ hχ₀ hvk hR hRb hbs hb hb1 hW hw
    hwW hWK hpos fun z ↦ by rw [hWsymm _ (hb' (mem_closedBall_zero_iff.2
      (norm_coe_discRetraction_apply_le z))), ContinuousMap.comp_apply, hτ]

/-- **The limit charge is positive on pseudoholomorphic discs with countable preimage of `Z`.** Let
`σ` be a `C¹` `j`-holomorphic disc such that `σ⁻¹(Z)` is compact, countable and nonempty, and let
`Z` be contained in the support of the limit current `T`. Then the limit zero charge of `σ` is
positive. -/
theorem limitSectionZeroCharge_pos_of_countable [l.NeBot] {σ : C(𝔻, M)} {u : ℂ → M}
    (hσu : ∀ z : 𝔻, u z = σ z) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u (ball 0 1))
    (hju : IsPseudoholomorphicOn (AlmostComplexStructure.ofComplexModule ℂ).constSmooth j u
      (ball 0 1)) (hσ : IsCompact (σ ⁻¹' Z)) (hcount : (σ ⁻¹' Z).Countable)
    (hne : (σ ⁻¹' Z).Nonempty) (hZT : Z ⊆ BundleTest.dsupport T) :
    0 < limitSectionZeroCharge l
      (fun k ↦ ⟨fun x ↦ TotalSpace.mk' ℂ (E := V) x (α k x), (hα k).continuous⟩) Z σ := by
  refine hlim.limitSectionZeroCharge_pos_of_countable hσ hcount hne fun a ha ↦ ?_
  have hr : 0 < 1 - ‖(a : ℂ)‖ := sub_pos.2 a.norm_lt_one
  have hball : ball (a : ℂ) (1 - ‖(a : ℂ)‖) ⊆ ball 0 1 := ball_subset_ball' (by simp)
  have hmaps : MapsTo (fun z : ℂ ↦ (a : ℂ) + (1 - ‖(a : ℂ)‖ : ℝ) * z) (ball 0 1) (ball 0 1) :=
    fun z hz ↦ hball (by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz))
  obtain ⟨ρ₀, hρ₀, H⟩ := exists_pos_forall_limitSectionZeroCharge_pos hL hJ hα hχ hχ₀ hZ hvac hlim
    hjo hdef hT (u := fun z ↦ u (a + (1 - ‖(a : ℂ)‖ : ℝ) * z)) one_pos
    (hu.comp (by fun_prop : ContDiff ℝ 1 fun z : ℂ ↦
      (a : ℂ) + (1 - ‖(a : ℂ)‖ : ℝ) * z).contMDiff.contMDiffOn hmaps)
    (hju.comp_add_mul hr hball) (hZT (by simpa [hσu] using ha))
  refine ⟨ρ₀ * (1 - ‖(a : ℂ)‖), mul_pos hρ₀ hr, fun ρ hρ haρ hρρ₀ hK ↦
    H (ρ / (1 - ‖(a : ℂ)‖)) (div_pos hρ hr) ((div_le_iff₀ hr).2 hρρ₀) _ (fun z ↦ ?_) hK⟩
  have hr' : ((1 - ‖(a : ℂ)‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [ContinuousMap.comp_apply, ← hσu, coe_subdisc_apply, Complex.real_smul, Complex.ofReal_div]
  congr 2
  field_simp

end CovariantDerivative.IsHermitianLine
