/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Analysis.Complex.Wirtinger.Regularity.Lipschitz
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Topology.EMetricSpace.Lipschitz
import TauCeti.Topology.MetricSpace.Holder
import TauCeti.Geometry.Symplectic.JHolomorphic.InvariantTangentPlane

/-!
# Lipschitz graphs with invariant tangent planes are pseudoholomorphic curves

Let `J` be a field of endomorphisms of `ℂ × F` with `J² = -1`, which at the point `(c, f c)` is
multiplication by `i`, and let `f : ℂ → F` be Lipschitz near `c`. Suppose that the tangent plane of
the graph of `f` is `J`-invariant at almost every point where it exists. This file shows that the
graph is then, near `(c, f c)`, an immersed `J`-holomorphic disc, as regular as `J`
(`TauCeti.exists_openPartialHomeomorph_of_ae_graph_invariant`). No bound on the Lipschitz constant
of `f` is needed, and `f` is not assumed to be differentiable anywhere.

**The equation.** Put `T z = J (z, f z) - i`. If the graph of `A = Df_z` is invariant under
`i + T z`, comparing the two components of the image of `(1, A 1)` gives

`\bar∂f = (i / 2) (T_F (1, A 1) - A (T_ℂ (1, A 1)))`,

where `T_ℂ` and `T_F` are the components of `T z`. The right side is Lipschitz in `A`, for
`‖A‖ ≤ L`, with constant at most a multiple of `‖T z‖`, which is small near `c`. So `f` is `C^{1,α}`
near `c` for every `α < 1` (`TauCeti.exists_holderOnWith_fderiv_of_ae_graph_invariant`), by the
regularity of Lipschitz solutions of such equations
(`TauCeti.exists_forall_holderOnWith_fderiv_of_ae_conjWirtingerDeriv_eq`).

**The parametrization.** Now all tangent planes near `c` exist and are `J`-invariant, by continuity,
and the structure `j` they induce on the parameter plane is Hölder continuous. In an isothermal
chart of `j` the graph is a `C¹` solution of the Cauchy–Riemann equation for `J`, and elliptic
regularity makes it as smooth as `J`.

## Main results

* `TauCeti.exists_holderOnWith_fderiv_of_ae_graph_invariant`: a Lipschitz graph whose tangent planes
  are almost everywhere `J`-invariant is `C^{1,α}`, for every `α < 1`.
* `TauCeti.exists_openPartialHomeomorph_of_ae_graph_invariant`: such a graph is locally the image of
  an immersion of the unit disc solving the Cauchy–Riemann equation, of class `C^n` when `J` is.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix B.
-/

public section

open Complex Filter Metric MeasureTheory Set Topology
open scoped ContDiff NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The right-hand side of the equation `\bar∂f = G(z, Df)` for graphs with invariant tangent
planes, as a function of the difference `T = J - i` and of the derivative `A`. -/
private noncomputable def graphDefect (T : ℂ × F →L[ℝ] ℂ × F) (A : ℂ →L[ℝ] F) : F :=
  (I / 2) • ((T (1, A 1)).2 - A (T (1, A 1)).1)

/-- If the graph of `A` is invariant under `i + T`, then the antilinear part of `A` is
`graphDefect T A`. -/
private theorem two_inv_smul_eq_graphDefect {T : ℂ × F →L[ℝ] ℂ × F} {A : ℂ →L[ℝ] F} {w : ℂ}
    (h : I • ((1 : ℂ), A 1) + T (1, A 1) = (w, A w)) :
    (2 : ℂ)⁻¹ • (A 1 + I • A I) = graphDefect T A := by
  have h1 : (T (1, A 1)).1 = w - I := by
    have := congrArg Prod.fst h
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one] at this
    rw [← this, add_sub_cancel_left]
  have h2 : (T (1, A 1)).2 = A w - I • A 1 := by
    have := congrArg Prod.snd h
    simp only [Prod.snd_add, Prod.smul_snd] at this
    rw [← this, add_sub_cancel_left]
  have hI : (I / 2 * I : ℂ) = -(2 : ℂ)⁻¹ := by
    rw [div_mul_eq_mul_div, I_mul_I]
    ring
  rw [graphDefect, h1, h2, map_sub]
  -- After expanding, the coefficient of `A 1` on the right is `-(I / 2 * I)`, which is `1 / 2`.
  calc (2 : ℂ)⁻¹ • (A 1 + I • A I) = -(I / 2 * I) • A 1 + (I / 2) • A I := by
        rw [hI, neg_neg]
        module
    _ = (I / 2) • (A w - I • A 1 - (A w - A I)) := by module

/-- For small `T` the defect depends on the derivative with a small Lipschitz constant. -/
private theorem norm_graphDefect_sub_le {T S : ℂ × F →L[ℝ] ℂ × F} {A B : ℂ →L[ℝ] F}
    {η δ L : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ η) (hS : ‖S‖ ≤ η) (hTS : ‖T - S‖ ≤ δ) (hA : ‖A‖ ≤ L)
    (hB : ‖B‖ ≤ L) :
    ‖graphDefect T A - graphDefect S B‖ ≤ (1 + L) * η * ‖A - B‖ + (1 + L) ^ 2 * δ := by
  have : 0 ≤ η := T.opNorm_nonneg.trans hT
  have hδ : 0 ≤ δ := (T - S).opNorm_nonneg.trans hTS
  have hA1 {C : ℂ →L[ℝ] F} {r : ℝ} (hC : ‖C‖ ≤ r) : ‖C 1‖ ≤ r := by
    simpa using C.le_of_opNorm_le hC 1
  have hy : ‖((1 : ℂ), B 1)‖ ≤ 1 + L := by
    rw [Prod.norm_def, norm_one]
    exact max_le (by linarith) ((hA1 hB).trans (by linarith))
  set a := T (1, A 1)
  set b := S (1, B 1)
  have hab : ‖a - b‖ ≤ η * ‖A - B‖ + δ * (1 + L) := by
    have he : a - b = T (0, (A - B) 1) + (T - S) (1, B 1) := by
      simp only [a, b, sub_apply]
      rw [← sub_add_sub_cancel (T (1, A 1)) (T (1, B 1)), ← map_sub]
      simp
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine T.le_of_opNorm_le_of_le hT ?_
      rw [Prod.norm_def, norm_zero]
      exact max_le (norm_nonneg _) (hA1 le_rfl)
    · exact (T - S).le_of_opNorm_le_of_le hTS hy
  have hb : ‖b‖ ≤ η * (1 + L) := S.le_of_opNorm_le_of_le hS hy
  have he : graphDefect T A - graphDefect S B =
      (I / 2) • ((a - b).2 - (A (a - b).1 + (A - B) b.1)) := by
    simp only [graphDefect, ← smul_sub, a, b, Prod.fst_sub, Prod.snd_sub, map_sub, sub_apply]
    congr 1
    abel
  have h1 : ‖(a - b).2‖ ≤ η * ‖A - B‖ + δ * (1 + L) := (norm_snd_le _).trans hab
  have h2 : ‖A (a - b).1‖ ≤ L * (η * ‖A - B‖ + δ * (1 + L)) :=
    A.le_of_opNorm_le_of_le hA ((norm_fst_le _).trans hab)
  have h3 : ‖(A - B) b.1‖ ≤ ‖A - B‖ * (η * (1 + L)) :=
    (A - B).le_opNorm_of_le ((norm_fst_le _).trans hb)
  have h4 := (norm_sub_le (a - b).2 (A (a - b).1 + (A - B) b.1)).trans
    (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3)))
  rw [he, norm_smul, norm_div, norm_I, Complex.norm_ofNat]
  nlinarith [mul_nonneg hδ (sq_nonneg (1 + L))]

variable [FiniteDimensional ℂ F] {J : ℂ × F → ℂ × F →L[ℝ] ℂ × F} {f : ℂ → F} {c : ℂ}

/-- **A Lipschitz graph with `J`-invariant tangent planes is `C^{1,α}`.** Let `J` be a field of
endomorphisms of `ℂ × F`, Lipschitz on a neighbourhood `t` of `(c, f c)`, with `J (c, f c) = i`,
and let `f : ℂ → F` be Lipschitz near `c`, with any constant. If for almost every `z` near `c` at
which `f` is differentiable `J` maps the tangent plane of the graph of `f` at `(z, f z)` to itself,
then `f` is continuously differentiable near `c`, with `α`-Hölder derivative, for every
`0 < α < 1`. -/
theorem exists_holderOnWith_fderiv_of_ae_graph_invariant {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {U : Set ℂ} {L : ℝ≥0} (hU : U ∈ 𝓝 c) (hf : LipschitzOnWith L f U) {K : ℝ≥0}
    {t : Set (ℂ × F)} (ht : t ∈ 𝓝 (c, f c)) (hK : LipschitzOnWith K J t)
    (hJc : ∀ v, J (c, f c) v = I • v)
    (hinv : ∀ᵐ z, z ∈ U → DifferentiableAt ℝ f z → ∀ v, ∃ w,
      J (z, f z) (v, fderiv ℝ f z v) = (w, fderiv ℝ f z w)) :
    ∃ r > 0, ball c r ⊆ U ∧ ContDiffOn ℝ 1 f (ball c r) ∧
      ∃ H : ℝ≥0, HolderOnWith H α (fderiv ℝ f) (ball c r) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  obtain ⟨ε, hε, hreg⟩ := exists_forall_holderOnWith_fderiv_of_ae_conjWirtingerDeriv_eq F hα0 hα1
  have hfc : ContinuousAt f c := hf.continuousOn.continuousAt hU
  have hgr : Tendsto (fun z ↦ (z, f z)) (𝓝 c) (𝓝 (c, f c)) := continuousAt_id.prodMk hfc
  set T : ℂ → ℂ × F →L[ℝ] ℂ × F := fun z ↦ J (z, f z) - J (c, f c) with hTdef
  have hη : 0 < ε / (1 + L) := by positivity
  have hTs : ∀ᶠ z in 𝓝 c, ‖T z‖ ≤ ε / (1 + L) :=
    (hgr.eventually ((hK.continuousOn.continuousAt ht) (closedBall_mem_nhds _ hη))).mono fun _ h ↦
      mem_closedBall_iff_norm.1 h
  set U' := interior U ∩ ({z | ‖T z‖ ≤ ε / (1 + L)} ∩ {z | (z, f z) ∈ t})
  have hU'c : U' ∈ 𝓝 c := inter_mem (interior_mem_nhds.2 hU) (inter_mem hTs (hgr ht))
  have hUU : U' ⊆ U := inter_subset_left.trans interior_subset
  obtain ⟨r, hr, hrU, h⟩ := hreg (M := (1 + L) ^ 2 * (K * (1 + L)))
    (G := fun z ↦ graphDefect (T z)) hU'c (hf.mono hUU)
    (fun z hz w hw A B hA hB ↦ by
      have hzw : ‖(z, f z) - (w, f w)‖ ≤ (1 + L) * ‖z - w‖ := by
        rw [Prod.mk_sub_mk, Prod.norm_def]
        refine max_le ?_ ((hf.norm_sub_le (hUU hz) (hUU hw)).trans ?_)
        · nlinarith [mul_nonneg L.coe_nonneg (norm_nonneg (z - w))]
        · gcongr
          linarith
      have hTT : ‖T z - T w‖ ≤ K * ((1 + L) * ‖z - w‖) := by
        rw [hTdef, sub_sub_sub_cancel_right]
        exact (hK.norm_sub_le hz.2.2 hw.2.2).trans (by gcongr)
      refine (norm_graphDefect_sub_le L.coe_nonneg hz.2.1 hw.2.1 hTT hA hB).trans_eq ?_
      rw [mul_div_cancel₀ _ (by positivity)]
      push_cast
      ring)
    (by
      filter_upwards [hinv, (hf.mono interior_subset).locallyLipschitzOn.ae_differentiableAt_of_mem
        isOpen_interior] with z hz hd hzU
      obtain ⟨w, hw⟩ := hz (hUU hzU) (hd hzU.1) 1
      rw [conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
      refine two_inv_smul_eq_graphDefect (w := w) ?_
      rw [hTdef, sub_apply, hJc, add_sub_cancel, hw])
  exact ⟨r, hr, hrU.trans hUU, h⟩

/-- The structure induced on the plane by the graph parametrization, as a function of the point of
the graph and of the derivative. -/
private noncomputable def graphStructure (J : ℂ × F → ℂ × F →L[ℝ] ℂ × F)
    (q : (ℂ × F) × (ℂ →L[ℝ] F)) : ℂ →L[ℝ] ℂ :=
  .fst ℝ ℂ F ∘L J q.1 ∘L (.inl ℝ ℂ F + .inr ℝ ℂ F ∘L q.2)

omit [FiniteDimensional ℂ F] in
private theorem graphStructure_apply (q : (ℂ × F) × (ℂ →L[ℝ] F)) (v : ℂ) :
    graphStructure J q v = (J q.1 (v, q.2 v)).1 := by
  simp only [graphStructure, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_fst',
    Prod.mk_add_mk, add_zero, zero_add]

omit [FiniteDimensional ℂ F] in
private theorem contDiffAt_graphStructure {x : ℂ × F} (hJ : ContDiffAt ℝ 1 J x) (A : ℂ →L[ℝ] F) :
    ContDiffAt ℝ 1 (graphStructure J) (x, A) := by
  unfold graphStructure
  have h1 : ContDiffAt ℝ 1 (fun q : (ℂ × F) × (ℂ →L[ℝ] F) ↦ J q.1) (x, A) :=
    ContDiffAt.comp _ hJ contDiffAt_fst
  have h2 : ContDiffAt ℝ 1 (fun q : (ℂ × F) × (ℂ →L[ℝ] F) ↦
      ContinuousLinearMap.inl ℝ ℂ F + .inr ℝ ℂ F ∘L q.2) (x, A) :=
    contDiffAt_const.add (contDiffAt_const.clm_comp contDiffAt_snd)
  exact contDiffAt_const.clm_comp (h1.clm_comp h2)

/-- The invariance of the tangent planes extends by continuity to all points near `c`, and the
induced structure is Hölder. -/
private theorem exists_holderOnWith_graphStructure {U : Set ℂ} {L : ℝ≥0} (hU : U ∈ 𝓝 c)
    (hf : LipschitzOnWith L f U) (hJ : ContDiffAt ℝ 1 J (c, f c))
    (hJc : ∀ v, J (c, f c) v = I • v)
    (hinv : ∀ᵐ z, z ∈ U → DifferentiableAt ℝ f z → ∀ v, ∃ w,
      J (z, f z) (v, fderiv ℝ f z v) = (w, fderiv ℝ f z w)) :
    ∃ r > 0, ball c r ⊆ U ∧ ContDiffOn ℝ 1 f (ball c r) ∧
      (∃ H : ℝ≥0, HolderOnWith H (1 / 2) (fun z ↦ graphStructure J ((z, f z), fderiv ℝ f z))
        (ball c r)) ∧
      ∀ z ∈ ball c r, ∀ v, J (z, f z) (v, fderiv ℝ f z v) =
        (graphStructure J ((z, f z), fderiv ℝ f z) v,
          fderiv ℝ f z (graphStructure J ((z, f z), fderiv ℝ f z) v)) := by
  obtain ⟨K₀, t₀, ht₀, hK₀⟩ := hJ.exists_lipschitzOnWith
  obtain ⟨r, hr, hrU, hf1, H, hH⟩ := exists_holderOnWith_fderiv_of_ae_graph_invariant
    (α := 1 / 2) (by norm_num) (by norm_num) hU hf ht₀ hK₀ hJc hinv
  have hDc : ContinuousOn (fderiv ℝ f) (ball c r) := hH.continuousOn (by norm_num)
  have hfc : ContinuousOn f (ball c r) := hf1.continuousOn
  obtain ⟨K, t, ht, hK⟩ := (contDiffAt_graphStructure hJ (fderiv ℝ f c)).exists_lipschitzOnWith
  have hgc : ContinuousOn (fun z ↦ ((z, f z), fderiv ℝ f z)) (ball c r) :=
    (continuousOn_id.prodMk hfc).prodMk hDc
  have hev : ∀ᶠ z in 𝓝 c, ((z, f z), fderiv ℝ f z) ∈ t ∧ ContinuousAt J (z, f z) :=
    ((hgc.continuousAt (ball_mem_nhds c hr)).eventually ht).and
      (((continuousOn_id.prodMk hfc).continuousAt (ball_mem_nhds c hr)).eventually
        ((hJ.eventually (by simp)).mono fun _ h ↦ h.continuousAt))
  obtain ⟨ρ, hρ, hρt⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set δ := min r (min ρ 1)
  have hδr : ball c δ ⊆ ball c r := ball_subset_ball (min_le_left _ _)
  have hδρ : ball c δ ⊆ ball c ρ := ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨δ, by positivity, hδr.trans hrU, hf1.mono hδr, ?_, fun z hz v ↦ ?_⟩
  · -- The graph and its derivative are Hölder; the induced structure is a `C¹` function of them.
    have hg : LipschitzOnWith (max 1 L) (fun z ↦ (z, f z)) (ball c δ) :=
      LipschitzWith.id.lipschitzOnWith.prodMk (hf.mono (hδr.trans hrU))
    have hgH := hg.holderOnWith.of_le (D := 2) (s := 1 / 2) (fun x hx y hy ↦ by
      rw [edist_dist]
      refine ENNReal.ofReal_le_of_le_toReal ?_
      have h1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      rw [mem_ball] at hx hy
      simpa using (dist_triangle_right x y c).trans (by linarith)) (by norm_num)
    have h := (holderOnWith_one.2 hK).comp (hgH.prodMk (hH.mono hδr))
      fun z hz ↦ (hρt z (hδρ hz)).1
    rw [one_mul] at h
    exact ⟨_, h⟩
  · -- Both sides of the invariance relation are continuous, and they agree almost everywhere.
    have hJv : ContinuousOn (fun z ↦ J (z, f z) (v, fderiv ℝ f z v)) (ball c δ) := by
      refine ContinuousOn.clm_apply (fun z hz ↦ ?_)
        (continuousOn_const.prodMk ((hDc.mono hδr).clm_apply continuousOn_const))
      exact ContinuousAt.comp_continuousWithinAt (f := fun z ↦ (z, f z)) (hρt z (hδρ hz)).2
        ((continuousOn_id.prodMk hfc).mono hδr z hz)
    have he : EqOn (fun z ↦ (J (z, f z) (v, fderiv ℝ f z v)).2)
        (fun z ↦ fderiv ℝ f z (J (z, f z) (v, fderiv ℝ f z v)).1) (ball c δ) := by
      refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_ball hJv.snd
        ((hDc.mono hδr).clm_apply hJv.fst)
      refine (ae_restrict_iff' measurableSet_ball).2 (hinv.mono fun z hz hzδ ↦ ?_)
      obtain ⟨w, hw⟩ := hz (hrU (hδr hzδ))
        ((hf1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds (hδr hzδ))) v
      simp only [hw]
    rw [graphStructure_apply]
    exact Prod.ext rfl (he hz)

/-- **A Lipschitz graph with `J`-invariant tangent planes is a `J`-holomorphic curve.** Let `J` be a
field of endomorphisms of `ℂ × F`, of class `C^n` with `1 ≤ n` on an open set `W` containing
`(c, f c)`, with `J² = -1` and `J (c, f c) = i`. Let `f : ℂ → F` be Lipschitz near `c`, with any
constant, and suppose that for almost every `z` near `c` at which `f` is differentiable the tangent
plane of the graph of `f` at `(z, f z)` is mapped to itself by `J`. Then inside every neighbourhood
`s` of `c` there is a chart `e` of the plane onto the unit disc, with `e⁻¹ 0 = c`, for which
`u w = (e⁻¹ w, f (e⁻¹ w))` is a `C^n` immersion of the unit disc solving the Cauchy–Riemann equation
`du_w (i v) = J (u w) (du_w v)`. In particular the graph of `f` near `(c, f c)` is as regular as
`J`. -/
theorem exists_openPartialHomeomorph_of_ae_graph_invariant {n : ℕ∞} (hn : 1 ≤ n) {W : Set (ℂ × F)}
    (hW : IsOpen W) (hcW : (c, f c) ∈ W) (hJ : ContDiffOn ℝ n J W)
    (hJJ : ∀ x ∈ W, ∀ v, J x (J x v) = -v) (hJc : ∀ v, J (c, f c) v = I • v) {U : Set ℂ}
    {L : ℝ≥0} (hU : U ∈ 𝓝 c) (hf : LipschitzOnWith L f U)
    (hinv : ∀ᵐ z, z ∈ U → DifferentiableAt ℝ f z → ∀ v, ∃ w,
      J (z, f z) (v, fderiv ℝ f z v) = (w, fderiv ℝ f z w)) {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.symm 0 = c ∧ e.source ⊆ s ∧ e.target = ball 0 1 ∧
      ContDiffOn ℝ n ((fun z ↦ (z, f z)) ∘ e.symm) (ball 0 1) ∧ ∀ w ∈ ball (0 : ℂ) 1,
        Function.Injective (fderiv ℝ ((fun z ↦ (z, f z)) ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ ((fun z ↦ (z, f z)) ∘ e.symm) w (I * v) =
          J (e.symm w, f (e.symm w)) (fderiv ℝ ((fun z ↦ (z, f z)) ∘ e.symm) w v) := by
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hJ1 : ContDiffAt ℝ 1 J (c, f c) := (hJ.contDiffAt (hW.mem_nhds hcW)).of_le hn1
  obtain ⟨r, hr, -, hf1, ⟨H, hH⟩, hjJ⟩ := exists_holderOnWith_graphStructure hU hf hJ1 hJc hinv
  set g : ℂ → ℂ × F := fun z ↦ (z, f z)
  set j : ℂ → ℂ →L[ℝ] ℂ := fun z ↦ graphStructure J ((z, f z), fderiv ℝ f z)
  -- The derivative of the graph parametrization.
  have hgd {z : ℂ} (hz : z ∈ ball c r) :
      HasFDerivAt g ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ f z)) z :=
    (hasFDerivAt_id z).prodMk
      ((hf1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hz)).hasFDerivAt
  have hgv {z : ℂ} (hz : z ∈ ball c r) (v : ℂ) : fderiv ℝ g z v = (v, fderiv ℝ f z v) := by
    rw [(hgd hz).fderiv]
    simp
  have hginj {z : ℂ} (hz : z ∈ ball c r) : Function.Injective (fderiv ℝ g z) := fun v w h ↦ by
    rw [hgv hz, hgv hz] at h
    exact congrArg Prod.fst h
  have hgj {z : ℂ} (hz : z ∈ ball c r) (v : ℂ) :
      fderiv ℝ g z (j z v) = J (g z) (fderiv ℝ g z v) := by
    rw [hgv hz, hgv hz, hjJ z hz]
  -- An isothermal chart for the induced structure.
  have hgc : ContinuousAt g c := (hgd (mem_ball_self hr)).continuousAt
  have hN : ball c r ∩ (s ∩ g ⁻¹' W) ∈ 𝓝 c :=
    inter_mem (ball_mem_nhds c hr) (inter_mem hs (hgc (hW.mem_nhds hcW)))
  have hsq (z : ℂ) (hz : z ∈ ball c r ∩ (s ∩ g ⁻¹' W)) (v : ℂ) : j z (j z v) = -v :=
    hginj hz.1 (by rw [hgj hz.1, hgj hz.1, hJJ _ hz.2.2, map_neg])
  obtain ⟨e₀, he₀c, -, he₀N, he₀, hes₀, -, -, hlin⟩ :=
    Beltrami.exists_isothermal_chart_ckHolder 0 (α := 1 / 2) (by norm_num) (by norm_num) hN
      (contDiffOn_zero.2 ((hH.mono inter_subset_left).continuousOn (by norm_num)))
      (holderOnWith_iteratedFDeriv_zero_iff.2 (hH.mono inter_subset_left)) hsq
  have hmem (w : ℂ) (hw : w ∈ e₀.target) := he₀N (e₀.map_target hw)
  have hu₁ : ContDiffOn ℝ 1 (g ∘ e₀.symm) e₀.target :=
    (contDiffOn_id.prodMk hf1).comp hes₀ fun w hw ↦ (hmem w hw).1
  have hCR (w : ℂ) (hw : w ∈ e₀.target) :=
    fderiv_comp_symm_I_mul_of_fderiv_apply_eq (J := J) hw (hgd (hmem w hw).1).differentiableAt
      ((he₀.contDiffAt (e₀.open_source.mem_nhds (e₀.map_target hw))).differentiableAt (by simp))
      ((hes₀.contDiffAt (e₀.open_target.mem_nhds hw)).differentiableAt (by simp))
      (hginj (hmem w hw).1) (hgj (hmem w hw).1) (hlin _ (e₀.map_target hw))
  -- Elliptic regularity, and the normalization of the chart.
  have hun : ContDiffOn ℝ n (g ∘ e₀.symm) e₀.target :=
    contDiffOn_of_fderiv_apply_I_eq e₀.open_target hW hJ hu₁ (fun w hw ↦ (hmem w hw).2.2)
      (fun w hw ↦ hJJ _ (hmem w hw).2.2) fun w hw ↦ by simpa using (hCR w hw).2 1
  obtain ⟨e, he0, hes, het, hu, heCR⟩ := exists_openPartialHomeomorph_target_eq_ball
    (one_pos.trans_le hn1).ne' he₀c hun hCR
  exact ⟨e, he0, hes.trans fun z hz ↦ (he₀N hz).2.1, het, hu, heCR⟩

end TauCeti
