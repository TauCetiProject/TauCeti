/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Geometry.Symplectic.JHolomorphic.RemovableSingularity.Boundary
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.EvenReflection
import TauCeti.Analysis.Complex.ReImTopology
import TauCeti.Geometry.Symplectic.CompatibleMetric
import TauCeti.Geometry.Symplectic.StandardCompatible
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.Geometry.Symplectic.Transport

/-!
# Removal of a boundary puncture at a curved totally real boundary, in one chart

Let `L = γ (U)` be the image of a `C^(ℓ+2)` map `γ`, from an open subset `U` of a
finite-dimensional real inner product space `V` into a real Banach space `W`, which induces the
topology of `U`, and let `J` be a `C^(ℓ+1)` field of endomorphisms of `W` with `J² = -1` on an
open set `Ω` containing `L`, with `2 ≤ ℓ`. Suppose that at `x₁ ∈ U` the tangent map `Dγ x₁` is
injective with image maximal totally real for `J (γ x₁)`, so that `L` is a totally real
submanifold near `γ x₁`. Then there is a neighbourhood `N` of `γ x₁` such that
every finite-energy `C³` solution `u` of `∂ₜu = J(u) ∂ₛu` on a punctured closed half-disc
`{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, with `x₀` real, mapping the real axis into `L` and the whole
punctured half-disc into `N`, has a limit `q ∈ L` at the puncture, and its filling
`Function.update u x₀ q` is a `C^ℓ` solution of the Cauchy–Riemann equation on the whole
half-disc, up to the real axis and at the puncture
(`TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`). In particular,
a finite-energy solution with boundary on `L` that converges at the puncture to a point of `L`
extends as a `C^ℓ` solution across it
(`TauCeti.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`).

Unlike the flat removal theorem
`TauCeti.SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy`, neither a symplectic
form nor any compatibility between `J` and a metric is assumed: near a
totally real submanifold, `J` is tamed in a suitable chart by a constant symplectic form for which
the submanifold is flat and Lagrangian.

The proof reads `u` in an adapted chart. The adapted extension
`(x, y) ↦ γ x + J (γ x) (Dγ x y)` inverts, near `(x₁, 0)`, to a chart of `W` onto an open subset
of `V × V`, read here on the Euclidean product `WithLp 2 (V × V)`, which sends `L` onto the zero
section `{y = 0}` and in which the pulled-back structure `J'` is the standard structure
`J₀ (x, y) = (-y, x)` along the zero section (`TauCeti.exists_adaptedChart_of_isInducing`,
`OpenPartialHomeomorph.pullbackEnd_of_coe_eq_adaptedNormalExtension`). The standard symplectic
form `ω₀` vanishes on the zero section and `ω₀(·, J₀ ·)` is the inner product, so `ω₀` tames
`J'` with constant `1 / 2` on a closed ball `K` about `(x₁, 0)` on which `J'` stays within `1 / 2`
of `J₀`. The neighbourhood `N` is the part of the chart's target that the chart sends into `K`.
In the chart `u` becomes a finite-energy solution for `J'` with boundary on the zero section and
image in `K`, so the flat theorem applies, and the filling is carried back by the chart. The
chart costs one derivative: it is `C^(ℓ+1)` and `J'` is `C^ℓ`.

That the punctured half-disc maps into `N`, or that `u` converges at the puncture, is a hypothesis
here. For a compact totally real `L` the energy of a finite-energy solution decays at the puncture
like a power of the radius
(`TauCeti.exists_forall_integral_norm_fderivWithin_one_sq_inter_ball_le_rpow`), which is the input
for showing that the half-circles about the puncture shrink to a point.

## Main results

* `TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`: removal of a
  finite-energy boundary puncture whose punctured half-disc maps into a fixed neighbourhood of a
  point of the boundary submanifold.
* `TauCeti.exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy`: a finite-energy
  solution converging at the puncture to a point of the boundary submanifold extends as a `C^ℓ`
  solution on a smaller half-disc.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Section 4.5 (removal of singularities at boundary punctures with totally real boundary
  conditions) and Exercise B.4.10 (charts adapted to a totally real submanifold).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {γ : V → W} {J : W → W →L[ℝ] W} {U : Set V} {Ω : Set W} {x₁ : V} {ℓ : ℕ∞}

/-- **An adapted chart on the Euclidean product.** The inverse of the adapted extension of `γ`
near `(x₁, 0)`, read on `WithLp 2 (V × V)`: a `C^(ℓ+1)` chart with `C^(ℓ+1)` inverse, with target
in `Ω`, sending `γ (U)` onto the zero section, in which the pulled-back structure is the standard
structure `(x, y) ↦ (-y, x)` along the zero section. -/
private theorem exists_flatChart (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U)
    (hγ : ContDiffOn ℝ (ℓ + 2) γ U) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) :
    ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      WithLp.toLp 2 (x₁, 0) ∈ e.source ∧ e (WithLp.toLp 2 (x₁, 0)) = γ x₁ ∧ e.target ⊆ Ω ∧
      ContDiffOn ℝ (ℓ + 1) e e.source ∧ ContDiffOn ℝ (ℓ + 1) e.symm e.target ∧
      (∀ p ∈ e.source, e p ∈ γ '' U ↔ p.snd = 0) ∧
      ∀ p ∈ e.source, p.snd = 0 → ∀ a, e.pullbackEnd J p a = WithLp.toLp 2 (-a.snd, a.fst) := by
  have hγ' : ContDiffOn ℝ ((ℓ : WithTop ℕ∞) + 1 + 1) γ U := by
    rwa [add_assoc, one_add_one_eq_two]
  obtain ⟨e, hecoe, hx₁e, hesrc, hetgt, hecd, hescd, heimg⟩ :=
    exists_adaptedChart_of_isInducing hU hΩ hx₁ le_add_self hγ' hJ hγΩ (hsq _ (hγΩ hx₁)) hinj
      htr hind
  set T := WithLp.prodContinuousLinearEquiv 2 ℝ V V
  refine ⟨T.toHomeomorph.transOpenPartialHomeomorph e, hx₁e, ?_, hetgt,
    hecd.comp T.contDiff.contDiffOn fun _ hp ↦ hp, T.symm.contDiff.comp_contDiffOn hescd,
    fun p hp ↦ heimg.apply_mem_iff hp, fun p hp hp0 a ↦ ?_⟩
  · change e (x₁, 0) = γ x₁
    rw [hecoe, adaptedNormalExtension_zero]
  · -- At a point `(x, 0)` of the zero section the pulled-back structure is standard.
    have hp' : T p ∈ e.source := hp
    have hxU : (T p).1 ∈ U := (hesrc hp').1
    have hTp : T p = ((T p).1, 0) := Prod.ext rfl hp0
    have hγt : γ (T p).1 ∈ e.target := by
      rw [← adaptedNormalExtension_zero γ J, ← hecoe, ← hTp]
      exact e.map_source hp'
    have hstd := e.pullbackEnd_of_coe_eq_adaptedNormalExtension hecoe (hTp ▸ hp')
      ((hγ.contDiffAt (hU.mem_nhds hxU)).of_le (le_add_left (by norm_num)))
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ hxU))) (hsq _ (hγΩ hxU))
      ((hescd.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hγt))
    rw [OpenPartialHomeomorph.pullbackEnd_transOpenPartialHomeomorph, hTp, hstd]
    simp [T]

/-- **Taming near a point where the structure is standard.** If the inner product of `E` is the
metric `ω(·, J₀ ·)` and a field `J'`, continuous at `p₁`, equals `J₀` there, then `ω` tames `J'`
with constant `1 / 2` on a closed ball about `p₁` inside any given neighbourhood of `p₁`. -/
private theorem exists_pos_closedBall_subset_forall_tame {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ω : SymplecticForm E} {J₀ : AlmostComplexStructure E}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) {J' : E → E →L[ℝ] E} {p₁ : E} {S : Set E} (hS : S ∈ 𝓝 p₁)
    (hJ' : ContinuousAt J' p₁) (hJ'₁ : ∀ v, J' p₁ v = J₀ v) :
    ∃ r > 0, closedBall p₁ r ⊆ S ∧ ∀ p ∈ closedBall p₁ r, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤ ω v (J' p v) := by
  obtain ⟨ε, hε, hεS⟩ :=
    Metric.mem_nhds_iff.1 (inter_mem hS (Metric.tendsto_nhds.1 hJ' (1 / 2) (by norm_num)))
  have hball : closedBall p₁ (ε / 2) ⊆ ball p₁ ε := closedBall_subset_ball (half_lt_self hε)
  refine ⟨ε / 2, half_pos hε, fun p hp ↦ (hεS (hball hp)).1, fun p hp v ↦ ?_⟩
  have hd : ‖J' p - J' p₁‖ < 1 / 2 := by simpa [dist_eq_norm] using (hεS (hball hp)).2
  -- `ω(v, J' p v) = ‖v‖² + ω(v, (J' p - J' p₁) v)`, and the error is at most `‖v‖² / 2`.
  have hsplit : ω v (J' p v) = ‖v‖ ^ 2 + ω v ((J' p - J' p₁) v) := by
    rw [sub_apply, hJ'₁, ← real_inner_self_eq_norm_sq, ← hg]
    simp [map_sub]
  have hb : |ω v ((J' p - J' p₁) v)| ≤ ‖v‖ * (1 / 2 * ‖v‖) :=
    (SymplecticForm.abs_apply_le_norm_mul_norm hg _ _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _))) (norm_nonneg _))
  rw [hsplit]
  nlinarith [neg_abs_le (ω v ((J' p - J' p₁) v))]

/-- **Comparing energies.** If the derivatives of `f` along `∂ₛ` are bounded by `C` times those
of `g` on a punctured half-disc, and `f` is `C¹` there, then finite energy of `g` gives finite
energy of `f`. -/
private theorem integrableOn_norm_fderivWithin_sq_of_norm_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : ℂ → X} {g : ℂ → Y} {x₀ : ℂ}
    {R C : ℝ} (hf : ContDiffOn ℝ 1 f ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hfg : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      ‖fderivWithin ℝ f {z | 0 ≤ z.im} z 1‖ ≤ C * ‖fderivWithin ℝ g {z | 0 ≤ z.im} z 1‖)
    (hg : IntegrableOn (fun z ↦ ‖fderivWithin ℝ g {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    IntegrableOn (fun z ↦ ‖fderivWithin ℝ f {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  have hSo : IsOpen (ball x₀ R \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hSm : MeasurableSet (H ∩ (ball x₀ R \ {x₀})) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter
      (measurableSet_ball.diff (measurableSet_singleton _))
  -- The puncture is a null set.
  have hnull : volume.restrict (H ∩ (ball x₀ R \ {x₀})) = volume.restrict (H ∩ ball x₀ R) := by
    refine Measure.restrict_congr_set ?_
    rw [← inter_sdiff_assoc]
    exact sdiff_null_ae_eq_self (measure_singleton x₀)
  rw [IntegrableOn, ← hnull] at hg ⊢
  refine (hg.const_mul (C ^ 2)).mono'
    ((((continuousOn_fderivWithin_setOfPred_le_im_inter hSo hf le_rfl).clm_apply
      continuousOn_const).norm.pow 2).aestronglyMeasurable hSm)
    ((ae_restrict_mem hSm).mono fun z hz ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hfg z hz) 2

omit [FiniteDimensional ℝ V] [CompleteSpace W] in
/-- On the Euclidean product `WithLp 2 (V × V)`, the standard symplectic form paired with the
standard structure `(x, y) ↦ (-y, x)` is the inner product. -/
private theorem stdL2_apply_stdL2 (a b : WithLp 2 (V × V)) :
    stdSymplecticForm.transport (WithLp.linearEquiv 2 ℝ (V × V)).symm a
      ((AlmostComplexStructure.product V).transport (WithLp.linearEquiv 2 ℝ (V × V)).symm b) =
      ⟪a, b⟫ := by
  simp [WithLp.prod_inner_apply]

omit [FiniteDimensional ℝ V] [CompleteSpace W] in
/-- The standard structure `(x, y) ↦ (-y, x)` of `WithLp 2 (V × V)` sends the zero section into
its orthogonal complement. -/
private theorem inner_apply_eq_zero_of_snd_eq_zero {A : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)}
    (hA : ∀ a, A a = WithLp.toLp 2 (-a.snd, a.fst)) {a b : WithLp 2 (V × V)} (ha : a.snd = 0)
    (hb : b.snd = 0) : ⟪a, A b⟫ = 0 := by
  simp [hA, WithLp.prod_inner_apply, ha, hb]

omit [FiniteDimensional ℝ V] [CompleteSpace W] in
/-- The standard structure `(x, y) ↦ (-y, x)` of `WithLp 2 (V × V)` sends the orthogonal
complement of the zero section into the zero section. -/
private theorem inner_apply_eq_zero_of_mem_orthogonal
    {A : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)} (hA : ∀ a, A a = WithLp.toLp 2 (-a.snd, a.fst))
    {a b : WithLp 2 (V × V)} (ha : a ∈ (LinearMap.ker (WithLp.sndₗ 2 ℝ V V))ᗮ)
    (hb : b ∈ (LinearMap.ker (WithLp.sndₗ 2 ℝ V V))ᗮ) : ⟪a, A b⟫ = 0 := by
  -- A vector orthogonal to the zero section has no component along it.
  have hfst (c : WithLp 2 (V × V)) (hc : c ∈ (LinearMap.ker (WithLp.sndₗ 2 ℝ V V))ᗮ) :
      c.fst = 0 := by
    simpa [WithLp.prod_inner_apply] using Submodule.inner_right_of_mem_orthogonal
      (u := WithLp.toLp 2 (c.fst, 0)) (by simp) hc
  simp [hA, WithLp.prod_inner_apply, hfst a ha, hfst b hb]

omit [FiniteDimensional ℝ V] [CompleteSpace W] in
/-- **Carrying a filling back by a chart.** Let `u` map the punctured half-disc into the target of
`e`, and let the filling of `e⁻¹ ∘ u` at `x₀` by a point `q` of the zero section in the source of
`e` map the half-disc into the source of `e`, tend to `q` at the puncture, be `C^ℓ`, and solve the
Cauchy–Riemann equation for the pulled-back structure. Then the filling of `u` by `e q ∈ γ (U)`
has the same properties for `J`. -/
private theorem exists_contDiffOn_update_inter_of_symm_comp
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} (hℓ : 2 ≤ ℓ)
    (hecd : ContDiffOn ℝ (ℓ + 1) e e.source) (hescd : ContDiffOn ℝ (ℓ + 1) e.symm e.target)
    (hflat : ∀ p ∈ e.source, e p ∈ γ '' U ↔ p.snd = 0) {u : ℂ → W} {x₀ : ℂ} {R : ℝ}
    {q : WithLp 2 (V × V)} (hR : 0 < R)
    (hut : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) e.target) (hqs : q ∈ e.source)
    (hq : q.snd = 0) (hlim : Tendsto (fun z ↦ e.symm (u z)) (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q))
    (hmaps : MapsTo (Function.update (fun z ↦ e.symm (u z)) x₀ q) ({z | 0 ≤ z.im} ∩ ball x₀ R)
      e.source)
    (hcd : ContDiffOn ℝ ℓ (Function.update (fun z ↦ e.symm (u z)) x₀ q)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
      fderivWithin ℝ (Function.update (fun z ↦ e.symm (u z)) x₀ q) {z | 0 ≤ z.im} z I =
        e.pullbackEnd J (Function.update (fun z ↦ e.symm (u z)) x₀ q z)
          (fderivWithin ℝ (Function.update (fun z ↦ e.symm (u z)) x₀ q) {z | 0 ≤ z.im} z 1)) :
    ∃ q' ∈ γ '' U, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q') ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q') ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
        fderivWithin ℝ (Function.update u x₀ q') {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q' z)
            (fderivWithin ℝ (Function.update u x₀ q') {z | 0 ≤ z.im} z 1) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set v : ℂ → WithLp 2 (V × V) := fun z ↦ e.symm (u z)
  have hℓ0 : (ℓ : WithTop ℕ∞) ≠ 0 := (two_pos.trans_le (WithTop.coe_le_coe.2 hℓ)).ne'
  have heq (z : ℂ) (hz : z ∈ H ∩ (ball x₀ R \ {x₀})) : e (v z) = u z := e.right_inv (hut hz)
  -- On the half-disc, the filling of `u` is `e` applied to the filling of `v`.
  have hEq : EqOn (Function.update u x₀ (e q)) (fun z ↦ e (Function.update v x₀ q z))
      (H ∩ ball x₀ R) := fun z hz ↦ by
    rcases eq_or_ne z x₀ with rfl | hz0
    · simp
    · simp only [Function.update_of_ne hz0, heq z ⟨hz.1, hz.2, hz0⟩]
  refine ⟨e q, (hflat q hqs).2 hq, ((e.continuousAt hqs).tendsto.comp hlim).congr' ?_,
    ((hecd.of_le le_self_add).comp hcd fun z hz ↦ hmaps hz).congr hEq, fun z hz ↦ ?_⟩
  · filter_upwards [inter_mem_nhdsWithin (H \ {x₀}) (isOpen_ball.mem_nhds (mem_ball_self hR))]
      with z hz
    exact heq z ⟨hz.1.1, hz.2, hz.1.2⟩
  · have hzs : Function.update v x₀ q z ∈ e.source := hmaps hz
    have hd := e.differentiableAt_and_differentiableAt_symm_of_contDiffOn hecd hescd (by simp) hzs
    have hnhds : H ∩ ball x₀ R ∈ 𝓝[H] z := inter_mem_nhdsWithin H (isOpen_ball.mem_nhds hz.2)
    rw [(hEq.eventuallyEq_of_mem hnhds).fderivWithin_eq (hEq hz), hEq hz]
    exact e.fderivWithin_comp_apply_eq_of_pullbackEnd hzs
      (((hcd.differentiableOn hℓ0) z hz).mono_of_mem_nhdsWithin hnhds)
      (uniqueDiffOn_setOfPred_le_im 0 z hz.1) hd.1 hd.2 (hCR z hz)

omit [CompleteSpace W] in
/-- **Removal through a flat chart.** Let `e` be a `C^(ℓ+1)` chart from the Euclidean product
`WithLp 2 (V × V)` into `W`, with `C^(ℓ+1)` inverse, sending `γ (U)` onto the zero section, in
which the pulled-back structure is standard along the zero section. Let `K` be a compact subset of
its source on which the standard symplectic form tames the pulled-back structure with constant
`1 / 2`, and `C` a bound for the derivative of the inverse chart on `e (K)`. Then every
finite-energy solution on a punctured half-disc with boundary on `γ (U)`, which the inverse chart
sends into `K`, extends across the puncture. -/
private theorem exists_contDiffOn_update_inter_of_flatChart
    {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W} {K : Set (WithLp 2 (V × V))} {C : ℝ}
    (hℓ : 2 ≤ ℓ) (hecd : ContDiffOn ℝ (ℓ + 1) e e.source)
    (hescd : ContDiffOn ℝ (ℓ + 1) e.symm e.target) (hJ : ContDiffOn ℝ ℓ J e.target)
    (hsq : ∀ y ∈ e.target, ∀ w, J y (J y w) = -w)
    (hflat : ∀ p ∈ e.source, e p ∈ γ '' U ↔ p.snd = 0)
    (hstd : ∀ p ∈ e.source, p.snd = 0 → ∀ a, e.pullbackEnd J p a = WithLp.toLp 2 (-a.snd, a.fst))
    (hK : IsCompact K) (hKs : K ⊆ e.source)
    (htame : ∀ p ∈ K, ∀ v, 1 / 2 * ‖v‖ ^ 2 ≤
      stdSymplecticForm.transport (WithLp.linearEquiv 2 ℝ (V × V)).symm v (e.pullbackEnd J p v))
    (hC : ∀ y ∈ e '' K, ‖fderiv ℝ e.symm y‖ ≤ C)
    {u : ℂ → W} {x₀ : ℂ} {R : ℝ} (hR : 0 < R) (hx₀ : x₀.im = 0)
    (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ γ '' U)
    (huK : MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) (e.target ∩ e.symm ⁻¹' K))
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R)) :
    ∃ q ∈ γ '' U, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
        fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ q z)
            (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  set H : Set ℂ := {z | 0 ≤ z.im}
  set S := H ∩ (ball x₀ R \ {x₀})
  set L₀ : Submodule ℝ (WithLp 2 (V × V)) := LinearMap.ker (WithLp.sndₗ 2 ℝ V V)
  set v : ℂ → WithLp 2 (V × V) := fun z ↦ e.symm (u z)
  have hdiff (p : WithLp 2 (V × V)) (hp : p ∈ e.source) :=
    e.differentiableAt_and_differentiableAt_symm_of_contDiffOn hecd hescd (by simp) hp
  have hSo : IsOpen (ball x₀ R \ {x₀}) := isOpen_ball.sdiff isClosed_singleton
  have hvs (z : ℂ) (hz : z ∈ S) : v z ∈ e.source := e.map_target (huK hz).1
  have heq (z : ℂ) (hz : z ∈ S) : e (v z) = u z := e.right_inv (huK hz).1
  have hL₀ (p : WithLp 2 (V × V)) : p ∈ L₀ ↔ p.snd = 0 := by simp [L₀]
  have h3 : (3 : WithTop ℕ∞) ≤ ℓ + 1 :=
    calc (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr; exact WithTop.coe_le_coe.2 hℓ
  have hv : ContDiffOn ℝ 3 v S := (hescd.of_le h3).comp hu fun z hz ↦ (huK hz).1
  have hDu (z : ℂ) (hz : z ∈ S) : DifferentiableWithinAt ℝ u H z :=
    ((hu.differentiableOn (by norm_num)) z hz).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin H (hSo.mem_nhds hz.2))
  have hds (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ e.symm (u z) :=
    heq z hz ▸ (hdiff _ (hvs z hz)).2
  -- In the chart, `v = e⁻¹ ∘ u` solves the Cauchy–Riemann equation for the pulled-back structure.
  have hCRv (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ v H z I = e.pullbackEnd J (v z) (fderivWithin ℝ v H z 1) :=
    e.fderivWithin_symm_comp_apply_eq_pullbackEnd (huK hz).1 (hDu z hz)
      (uniqueDiffOn_setOfPred_le_im 0 z hz.1) (hdiff _ (hvs z hz)).1 (hds z hz) (hCR z hz)
  -- The derivative of `v` is that of `u` through the inverse chart, of norm at most `C`.
  have hbound (z : ℂ) (hz : z ∈ S) :
      ‖fderivWithin ℝ v H z 1‖ ≤ C * ‖fderivWithin ℝ u H z 1‖ := by
    rw [show fderivWithin ℝ v H z = (fderiv ℝ e.symm (u z)).comp (fderivWithin ℝ u H z) from
      fderiv_comp_fderivWithin z (hds z hz) (hDu z hz) (uniqueDiffOn_setOfPred_le_im 0 z hz.1)]
    exact ((fderiv ℝ e.symm (u z)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hC _ ⟨v z, (huK hz).2, heq z hz⟩) (norm_nonneg _))
  obtain ⟨q, hq, hlim, hmaps, hcd, hCR'⟩ :=
    SymplecticForm.exists_contDiffOn_update_inter_of_finite_energy (L := L₀) hℓ
      stdL2_apply_stdL2 (by norm_num : (0 : ℝ) < 1 / 2) hR e.open_source
      (e.contDiffOn_pullbackEnd hecd hescd hJ le_rfl) hK hKs
      (fun p hp ↦ e.pullbackEnd_apply_pullbackEnd_apply (hKs hp) (hdiff p (hKs hp)).1
        (hdiff p (hKs hp)).2 (hsq _ (e.map_source (hKs hp))))
      (fun p ⟨hp0, hp⟩ a ha b hb ↦ inner_apply_eq_zero_of_snd_eq_zero (hstd p hp ((hL₀ p).1 hp0))
        ((hL₀ a).1 ha) ((hL₀ b).1 hb))
      (fun p ⟨hp0, hp⟩ a ha b hb ↦
        inner_apply_eq_zero_of_mem_orthogonal (hstd p hp ((hL₀ p).1 hp0)) ha hb)
      (fun a ha b hb ↦ by simp [(hL₀ a).1 ha, (hL₀ b).1 hb]) hx₀
      hv hCRv (fun z hz him ↦ (hL₀ _).2 ((hflat _ (hvs z ⟨him.ge, hz⟩)).1
        ((heq z ⟨him.ge, hz⟩).symm ▸ huL z hz him)))
      (fun z hz ↦ (huK hz).2) (fun z hz ↦ htame _ (huK hz).2)
      (integrableOn_norm_fderivWithin_sq_of_norm_le (hv.of_le (by norm_num)) hbound henergy)
  exact exists_contDiffOn_update_inter_of_symm_comp hℓ hecd hescd hflat hR (fun z hz ↦ (huK hz).1)
    (hKs hq.1) ((hL₀ q).1 hq.2) hlim (fun z hz ↦ hKs (hmaps hz)) hcd hCR'

/-- **Removal of a finite-energy boundary puncture at a curved totally real boundary.** Let `γ`
be a `C^(ℓ+2)` map from an open subset `U` of a finite-dimensional real inner product space into a
real Banach space `W`, inducing the topology of `U`, and `J` a `C^(ℓ+1)` field
of endomorphisms of `W` with `J² = -1` on an open set `Ω ⊇ γ (U)`, with `2 ≤ ℓ`. If at `x₁ ∈ U`
the tangent map `Dγ x₁` is injective with image maximal totally real for `J (γ x₁)`, there is a
neighbourhood `N` of `γ x₁` with the following property. Let `x₀` be real and `u` a `C³`
solution of `∂ₜu = J(u) ∂ₛu` on the punctured closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`,
with derivatives within the closed upper half-plane, mapping the real axis into `γ (U)` and the
punctured half-disc into `N`, with finite energy `∫ ‖∂ₛu‖²`. Then `u` has a limit `q ∈ γ (U)` at
the puncture, and the filling `Function.update u x₀ q` is `C^ℓ` on the half-disc
`{0 ≤ im z} ∩ B_R(x₀)`, up to the real axis and at the puncture, and solves the Cauchy–Riemann
equation at each of its points. -/
theorem exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy (hℓ : 2 ≤ ℓ)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U) (hγ : ContDiffOn ℝ (ℓ + 2) γ U)
    (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω) (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) :
    ∃ N ∈ 𝓝 (γ x₁), ∀ {u : ℂ → W} {x₀ : ℂ} {R : ℝ}, 0 < R → x₀.im = 0 →
      ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
        fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1)) →
      (∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ γ '' U) →
      MapsTo u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})) N →
      IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
        ({z | 0 ≤ z.im} ∩ ball x₀ R) →
      ∃ q ∈ γ '' U, Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 q) ∧
        ContDiffOn ℝ ℓ (Function.update u x₀ q) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ R) ∧
        ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ R,
          fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z I =
            J (Function.update u x₀ q z)
              (fderivWithin ℝ (Function.update u x₀ q) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨e, hx₁e, hex₁, hetgt, hecd, hescd, hflat, hstd⟩ :=
    exists_flatChart hU hΩ hx₁ hγ hJ hγΩ hsq hinj htr hind
  set p₁ : WithLp 2 (V × V) := WithLp.toLp 2 (x₁, 0)
  have hJt : ContDiffOn ℝ ℓ J e.target := (hJ.of_le le_self_add).mono hetgt
  -- A closed ball `K` about `(x₁, 0)` on which the standard form tames the pulled-back structure.
  obtain ⟨r, hr, hrs, htame⟩ := exists_pos_closedBall_subset_forall_tame stdL2_apply_stdL2
    (e.open_source.mem_nhds hx₁e) ((e.contDiffOn_pullbackEnd hecd hescd hJt le_rfl).continuousOn
      |>.continuousAt (e.open_source.mem_nhds hx₁e)) fun a ↦ by rw [hstd p₁ hx₁e rfl]; simp
  have hK : IsCompact (closedBall p₁ r) := isCompact_closedBall p₁ r
  obtain ⟨C, hC⟩ :=
    (hK.image_of_continuousOn (e.continuousOn.mono hrs)).exists_bound_of_continuousOn
      ((hescd.continuousOn_fderiv_of_isOpen e.open_target le_add_self).mono
        (image_subset_iff.2 fun p hp ↦ e.map_source (hrs hp)))
  have hγt : γ x₁ ∈ e.target := hex₁ ▸ e.map_source hx₁e
  refine ⟨e.target ∩ e.symm ⁻¹' closedBall p₁ r, inter_mem (e.open_target.mem_nhds hγt)
    ((e.continuousAt_symm hγt).preimage_mem_nhds ?_),
    fun hR hx₀ hu hCR huL huN henergy ↦ exists_contDiffOn_update_inter_of_flatChart hℓ hecd hescd
      hJt (fun y hy ↦ hsq y (hetgt hy)) hflat hstd hK hrs htame hC hR hx₀ hu hCR huL huN henergy⟩
  rw [← hex₁, e.left_inv hx₁e]
  exact closedBall_mem_nhds p₁ hr

/-- **A finite-energy solution converging to a point of a totally real boundary extends.** Under
the hypotheses of `TauCeti.exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy`
on `γ` and `J`, let `u` be a finite-energy `C³` solution of `∂ₜu = J(u) ∂ₛu` on the punctured
closed half-disc `{0 ≤ im z} ∩ B_R(x₀) \ {x₀}`, `x₀` real, mapping the real axis into `γ (U)`.
If `u` tends to `γ x₁` at the puncture, then on some smaller half-disc `{0 ≤ im z} ∩ B_r(x₀)` the
filling `Function.update u x₀ (γ x₁)` is `C^ℓ`, up to the real axis and at the puncture, and
solves the Cauchy–Riemann equation at each of its points. -/
theorem exists_pos_contDiffOn_update_inter_of_tendsto_of_finite_energy (hℓ : 2 ≤ ℓ)
    (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U) (hγ : ContDiffOn ℝ (ℓ + 2) γ U)
    (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω) (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) {u : ℂ → W} {x₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hx₀ : x₀.im = 0) (hu : ContDiffOn ℝ 3 u ({z | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ (ball x₀ R \ {x₀}),
      fderivWithin ℝ u {z | 0 ≤ z.im} z I = J (u z) (fderivWithin ℝ u {z | 0 ≤ z.im} z 1))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ γ '' U)
    (henergy : IntegrableOn (fun z ↦ ‖fderivWithin ℝ u {z | 0 ≤ z.im} z 1‖ ^ 2)
      ({z | 0 ≤ z.im} ∩ ball x₀ R))
    (hlim : Tendsto u (𝓝[{z | 0 ≤ z.im} \ {x₀}] x₀) (𝓝 (γ x₁))) :
    ∃ r > 0, r ≤ R ∧
      ContDiffOn ℝ ℓ (Function.update u x₀ (γ x₁)) ({z : ℂ | 0 ≤ z.im} ∩ ball x₀ r) ∧
      ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball x₀ r,
        fderivWithin ℝ (Function.update u x₀ (γ x₁)) {z | 0 ≤ z.im} z I =
          J (Function.update u x₀ (γ x₁) z)
            (fderivWithin ℝ (Function.update u x₀ (γ x₁)) {z | 0 ≤ z.im} z 1) := by
  obtain ⟨N, hN, hrem⟩ := exists_mem_nhds_forall_exists_contDiffOn_update_inter_of_finite_energy
    hℓ hU hΩ hx₁ hγ hJ hγΩ hsq hinj htr hind
  -- Near the puncture the punctured half-disc maps into `N`.
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhdsWithin_iff.1 (hlim hN)
  have hr : 0 < min ε R := lt_min hε hR
  have hsub : ball x₀ (min ε R) ⊆ ball x₀ R := ball_subset_ball (min_le_right _ _)
  obtain ⟨q, -, hq, hcd, hCR'⟩ := hrem hr hx₀
    (hu.mono (inter_subset_inter_right _ (sdiff_subset_sdiff_left hsub)))
    (fun z hz ↦ hCR z ⟨hz.1, hsub hz.2.1, hz.2.2⟩) (fun z hz ↦ huL z ⟨hsub hz.1, hz.2⟩)
    (fun z hz ↦ hεN ⟨ball_subset_ball (min_le_left _ _) hz.2.1, hz.1, hz.2.2⟩)
    (henergy.mono_set (inter_subset_inter_right _ hsub))
  -- The limit at the puncture is `γ x₁`.
  have : (𝓝[{z : ℂ | 0 ≤ z.im} \ {x₀}] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <| by
    simpa using subset_closure_inter_setOf_im_nonneg_diff_singleton isOpen_univ x₀
      ⟨mem_univ _, hx₀.ge⟩
  obtain rfl : q = γ x₁ := tendsto_nhds_unique hq hlim
  exact ⟨min ε R, hr, min_le_right _ _, hcd, hCR'⟩

end TauCeti
