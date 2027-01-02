/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.Retraction
public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Stabilization
public import TauCeti.Geometry.Symplectic.Manifold.SectionZeroCharge
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection.Contractible
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The zero charge of a disc as an integral of the cutoff current

Let `L → M` be a Hermitian line with a unitary connection `∇` and a smooth section `α`, and let `Θ`
be the closed cutoff current `CovariantDerivative.cutoffCurrent` of `(∇, α)`, a two-form that
vanishes in the vacuum, where the cutoff `χ` is `1` near `|α|²`. Let `w` be a smooth disc in `M`
that maps the annulus `R ≤ |z| ≤ b` into the vacuum. Then the integral of `w^* Θ` over `|z| < R` is
exactly `2π` times the number of zeros of `α` on the disc `w` cut off at radius `b`, counted with
sign, the zero charge `ContinuousMap.sectionZeroCharge`
(`CovariantDerivative.IsHermitianLine.`
`setIntegral_cutoffCurrent_apply_mfderiv_eq_two_pi_mul_sectionZeroCharge`).

No almost complex structure on `M` is used. For pseudoholomorphic discs the formula turns positivity
of integrals of `Θ` into positivity of charges, see
`TauCeti.Analysis.PDE.SeibergWitten.Bundle.DiscCharge.Positivity`.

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

/-- A section has no zero where a cutoff `χ` with `χ 0 = 0` takes the value `1` at its norm
squared. -/
theorem TauCeti.ne_zero_of_apply_norm_sq_eq_one {V : Type*} [SeminormedAddGroup V] {χ : ℝ → ℝ}
    (hχ₀ : χ 0 = 0) {v : V} (hv : χ (‖v‖ ^ 2) = 1) : v ≠ 0 := by
  rintro rfl
  simp [hχ₀] at hv

/-- The integral of a two-form over an open disc depends only on the disc near it, and is the
integral over the closed disc. -/
private theorem setIntegral_apply_mfderiv_ball_eq_closedBall {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (Θ : RoughForm I M ℝ 2) {w G : ℂ → M} {R : ℝ}
    (hGw : ∀ z ∈ ball (0 : ℂ) R, G =ᶠ[𝓝 z] w) :
    ∫ z in ball (0 : ℂ) R, Θ (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      ∫ z in closedBall (0 : ℂ) R, Θ (G z)
        ![mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I G z Complex.I] := by
  have h3 : ∫ z in ball (0 : ℂ) R, Θ (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      ∫ z in ball (0 : ℂ) R, Θ (G z)
        ![mfderiv 𝓘(ℝ, ℂ) I G z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I G z Complex.I] := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have h4 := (hGw z hz).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := I)
    simp only [h4]
    rw [(hGw z hz).self_of_nhds]
    -- The two sides differ only in the base points of the tangent spaces, which are all `E`.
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
`R ≤ ‖z‖ ≤ b` into the vacuum of the smooth section `α`, where `χ = 1` near `|α|²`; in particular
`α ≠ 0` there, since `χ` vanishes near `0`.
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
    (hvac : ∀ z ∈ closedBall (0 : ℂ) b, R ≤ ‖z‖ → χ =ᶠ[𝓝 (‖α (w z)‖ ^ 2)] 1)
    {τ : C(𝔻, M)} (hτ : ∀ z, τ z = w (discRetraction b hb hb₁ z)) :
    ∫ z in ball (0 : ℂ) R, cov.cutoffCurrent J χ α (w z)
        ![mfderiv 𝓘(ℝ, ℂ) I w z (1 : ℂ), mfderiv 𝓘(ℝ, ℂ) I w z Complex.I] =
      2 * π * ContinuousMap.sectionZeroCharge ⟨_, hα.continuous⟩ τ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := ℂ)
    (V := V)
  -- A smooth disc `G : ℂ → M` that agrees with `w` near the closed disc of radius `b`.
  obtain ⟨G, hG, hGw⟩ := hw.exists_contMDiff_eventuallyEq_of_starConvex isOpen_ball
    ((convex_ball 0 s).starConvex (mem_ball_self (hb.trans_lt hbs))) isClosed_closedBall
    (closedBall_subset_ball hbs)
  have hGvac (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) b) (hzR : R ≤ ‖z‖) :
      α (G z) ≠ 0 ∧ χ =ᶠ[𝓝 (‖α (G z)‖ ^ 2)] 1 := by
    rw [(hGw z hz).self_of_nhds]
    exact ⟨ne_zero_of_apply_norm_sq_eq_one hχ₀.self_of_nhds (hvac z hz hzR).self_of_nhds,
      hvac z hz hzR⟩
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
  rw [setIntegral_apply_mfderiv_ball_eq_closedBall _ (fun z hz ↦ hGw z (ball_subset_closedBall
      (ball_subset_ball hRb.le hz))), h1,
    sectionZeroCharge_discRetraction_eq_degree hL hJ hα.continuous hG.continuous hR hRb hb hb₁
      (fun z hz hzR ↦ (hGvac z hz hzR).1) he.continuous (fun z hz ↦ he₁ z (hbW hz)) hd
      fun z ↦ by rw [hτ, (hGw _ (mem_closedBall_zero_iff.2
        (norm_coe_discRetraction_apply_le z))).self_of_nhds]]

end CovariantDerivative.IsHermitianLine
