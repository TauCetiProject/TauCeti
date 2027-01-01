/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Dilatation
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.AlmostComplex.Quotient
public import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Projections of an almost complex manifold to a Riemann surface

Let `(X, J)` be an almost complex manifold, `S` a Riemann surface and `p : X → S` a `C¹` map whose
vertical spaces `ker dp_y` are `J`-invariant, such as the projection of a tube around a
pseudoholomorphic curve along a foliation by pseudoholomorphic discs. In general `p` is not
pseudoholomorphic. Where `dp_y` is surjective, `J` induces a complex structure `j_y` on the tangent
space `T_{p y} S`, with `j_y (dp_y v) = dp_y (J v)`
(`TauCeti.AlmostComplexStructure.descend`), and it need not be that of `S`. For a pseudoholomorphic
curve `u` in `X` the differential of `p ∘ u` at `s` is complex linear into `j_{u s}`
(`TauCeti.IsPseudoholomorphicAt.isComplexLinearMap_mfderiv_comp`). This file compares `j_y` with the
complex structure of `S`.

* `J` **projects positively** at `y` (`TauCeti.SmoothAlmostComplexStructure.ProjectsPositivelyAt`)
  if `(dp_y v, dp_y (J v))` is a positive pair for every nonvertical `v`. Equivalently the area form
  tames `j_y`
  (`TauCeti.SmoothAlmostComplexStructure.projectsPositivelyAt_iff_tames_descend`), and then every
  pseudoholomorphic curve which is not vertical at a point over `y` projects to `S` preserving the
  orientation there (`TauCeti.IsPseudoholomorphicAt.isOrientationPreservingAt_comp`). Since `j_y`
  never degenerates, positivity propagates along connected sets
  (`TauCeti.SmoothAlmostComplexStructure.ProjectsPositivelyAt.of_isPreconnected`).
* The **projected Beltrami norm** `μ(y)`
  (`TauCeti.SmoothAlmostComplexStructure.projectedBeltramiNorm`) is the largest quotient
  `|dp v + i dp (J v)| / |dp v - i dp (J v)|`. All nonvertical `v` give the same quotient, so the
  projections of all nonvertical pseudoholomorphic curves through `y` have the same Beltrami norm
  `μ(y)` there (`TauCeti.IsPseudoholomorphicAt.beltramiNorm_comp_eq`). Where `J` projects
  positively, `μ` is less than one and continuous, and it vanishes where `p` is pseudoholomorphic.
  So the projections are quasiregular with a uniform constant over compact sets of positive points
  (`TauCeti.SmoothAlmostComplexStructure.exists_lt_one_forall_projectedBeltramiNorm_le`), and nearly
  conformal near the points where `p` is pseudoholomorphic
  (`TauCeti.SmoothAlmostComplexStructure.eventually_projectedBeltramiNorm_lt`).

Only first derivatives of `p` enter, and only their continuity is used. In a product chart, where
`p` is the first projection, these are the pointwise estimates of
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Projection`.

Two further results supply the hypotheses: the vertical spaces are `J`-invariant if the fibres are
pseudoholomorphic (`TauCeti.IsPseudoholomorphicAt.mfderiv_apply_eq_zero_of_eventuallyEq_const`), and
`p` is pseudoholomorphic along a pseudoholomorphic section
(`TauCeti.IsPseudoholomorphicAt.of_comp_eventuallyEq_id`).

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609.
-/

public section

noncomputable section

open Bundle Complex Filter Module Set Topology
open scoped ComplexConjugate Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### Real-linear maps to the plane with invariant kernel -/

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {J : V →ₗ[ℝ] V} {L : V →ₗ[ℝ] ℂ}

/-- If the kernel of `L` is `J`-invariant and `L v ≠ 0`, the vectors `L v` and `L (J v)` are
independent. -/
private theorem area_apply_ne_zero (hJ2 : ∀ v, J (J v) = -v)
    (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0) :
    stdComplexSymplecticForm (L v) (L (J v)) ≠ 0 := by
  intro h
  rw [stdComplexSymplecticForm_apply] at h
  -- Otherwise the combination `w = |L v|² J v - ⟨L v, L (J v)⟩ v` is vertical, and the inner
  -- product of `L (J w) = 0` with `L v` is `-|L v|⁴ - ⟨L v, L (J v)⟩²`.
  set c : ℝ := (L v).re * (L (J v)).re + (L v).im * (L (J v)).im with hc
  have h0 := hJ (normSq (L v) • J v - c • v) (by
    rw [map_sub, map_smul, map_smul]
    apply Complex.ext <;> simp only [hc, normSq_apply, sub_re, sub_im, real_smul, re_ofReal_mul,
      im_ofReal_mul, zero_re, zero_im]
    · linear_combination -(L v).im * h
    · linear_combination (L v).re * h)
  have hJw : J (normSq (L v) • J v - c • v) = -(normSq (L v) • v) - c • J v := by
    rw [map_sub, map_smul, map_smul, hJ2, smul_neg]
  rw [hJw, map_sub, map_neg, map_smul, map_smul] at h0
  have h1 := congrArg re h0
  have h2 := congrArg im h0
  simp only [sub_re, sub_im, neg_re, neg_im, real_smul, re_ofReal_mul, im_ofReal_mul, zero_re,
    zero_im] at h1 h2
  have h3 : normSq (L v) ^ 2 + c ^ 2 = 0 := by
    have hn := normSq_apply (L v)
    linear_combination -(L v).re * h1 - (L v).im * h2 + normSq (L v) * hn - c * hc
  exact hv (normSq_eq_zero.1 (by nlinarith [sq_nonneg (normSq (L v)), sq_nonneg c]))

/-- If the kernel of `L` is `J`-invariant and `v` is not in it, then for every `w` the pair
`(L w, L (J w))` arises from `(L v, L (J v))` by a complex linear combination. -/
private theorem exists_eq_smul_add_smul (hJ2 : ∀ v, J (J v) = -v)
    (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0)
    (w : V) : ∃ s t : ℝ, L w = s • L v + t • L (J v) ∧ L (J w) = s • L (J v) - t • L v := by
  have hd := area_apply_ne_zero hJ2 hJ hv
  set d := stdComplexSymplecticForm (L v) (L (J v)) with hddef
  have hd' := stdComplexSymplecticForm_apply (L v) (L (J v))
  rw [← hddef] at hd'
  set s := stdComplexSymplecticForm (L w) (L (J v)) / d with hs
  set t := stdComplexSymplecticForm (L v) (L w) / d with ht
  have h1 : L w = s • L v + t • L (J v) := by
    apply Complex.ext <;> simp only [add_re, add_im, real_smul, re_ofReal_mul, im_ofReal_mul, hs,
      ht, stdComplexSymplecticForm_apply (L w), stdComplexSymplecticForm_apply (L v) (L w)] <;>
      field_simp <;> rw [hd'] <;> ring
  refine ⟨s, t, h1, ?_⟩
  have h2 := hJ (w - s • v - t • J v) (by
    rw [map_sub, map_sub, map_smul, map_smul, h1]; abel)
  rw [map_sub, map_sub, map_smul, map_smul, hJ2, map_sub, map_sub, map_smul, map_smul,
    map_neg] at h2
  rw [← sub_eq_zero, ← h2]
  module

/-- If one vector projects positively, so does every vector outside the kernel. -/
private theorem area_apply_pos (hJ2 : ∀ v, J (J v) = -v) (hJ : ∀ v, L v = 0 → L (J v) = 0) {v w : V}
    (hv : 0 < stdComplexSymplecticForm (L v) (L (J v))) (hw : L w ≠ 0) :
    0 < stdComplexSymplecticForm (L w) (L (J w)) := by
  have hv0 : L v ≠ 0 := fun h ↦ by simp [h] at hv
  obtain ⟨s, t, h1, h2⟩ := exists_eq_smul_add_smul hJ2 hJ hv0 w
  have h : stdComplexSymplecticForm (L w) (L (J w)) =
      (s ^ 2 + t ^ 2) * stdComplexSymplecticForm (L v) (L (J v)) := by
    rw [h1, h2]
    simp only [stdComplexSymplecticForm_apply, add_re, add_im, sub_re, sub_im, real_smul,
      re_ofReal_mul, im_ofReal_mul]
    ring
  exact lt_of_le_of_ne (h ▸ by positivity) (area_apply_ne_zero hJ2 hJ hw).symm

/-- The quotient of `|L w + i L (J w)|` by `|L w - i L (J w)|` does not depend on `w`. -/
private theorem norm_add_mul_norm_sub_eq (hJ2 : ∀ v, J (J v) = -v)
    (hJ : ∀ v, L v = 0 → L (J v) = 0) {v : V} (hv : L v ≠ 0)
    (w : V) : ‖L w + I * L (J w)‖ * ‖L v - I * L (J v)‖ =
      ‖L v + I * L (J v)‖ * ‖L w - I * L (J w)‖ := by
  obtain ⟨s, t, h1, h2⟩ := exists_eq_smul_add_smul hJ2 hJ hv w
  have ha : L w + I * L (J w) = conj (s + t * I : ℂ) * (L v + I * L (J v)) := by
    rw [h1, h2]
    simp only [real_smul, map_add, map_mul, conj_ofReal, conj_I]
    linear_combination (t : ℂ) * L (J v) * I_sq
  have hb : L w - I * L (J w) = (s + t * I : ℂ) * (L v - I * L (J v)) := by
    rw [h1, h2]
    simp only [real_smul]
    linear_combination (t : ℂ) * L (J v) * I_sq
  rw [ha, hb, norm_mul, norm_mul, norm_conj]
  ring

/-- For a positive pair `(g, h)`, the number `g + i h` is smaller than `g - i h`: the difference of
the squares is four times the area. -/
private theorem norm_add_lt_norm_sub {g h : ℂ} (hgh : 0 < stdComplexSymplecticForm g h) :
    ‖g + I * h‖ < ‖g - I * h‖ := by
  have h1 : ‖g - I * h‖ ^ 2 - ‖g + I * h‖ ^ 2 = 4 * stdComplexSymplecticForm g h := by
    simp only [Complex.sq_norm, normSq_apply, stdComplexSymplecticForm_apply, sub_re, sub_im,
      add_re, add_im, mul_re, mul_im, I_re, I_im]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

private theorem norm_sub_pos_of_area_pos {g h : ℂ} (hgh : 0 < stdComplexSymplecticForm g h) :
    0 < ‖g - I * h‖ :=
  (norm_nonneg _).trans_lt (norm_add_lt_norm_sub hgh)

end Linear

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I' : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I' ∞ X]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {J : SmoothAlmostComplexStructure I' X} {p : X → S} {y : X}

variable (I') in
/-- The differential of a map to a Riemann surface, with values in the model `ℂ` of the tangent
space. -/
private abbrev surfaceDeriv (p : X → S) (y : X) : TangentSpace I' y →L[ℝ] ℂ :=
  mfderiv I' 𝓘(ℝ, ℂ) p y

private theorem IsPseudoholomorphicAt.surfaceDeriv_apply_eq [IsManifold 𝓘(ℂ) ∞ S]
    (h : IsPseudoholomorphicAt J (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) p y)
    {v : TangentSpace I' y} : surfaceDeriv I' p y (J y v) = I * surfaceDeriv I' p y v :=
  (h.mfderiv_apply_commute v).trans (SmoothAlmostComplexStructure.ofComplexManifold_apply _ _)

namespace SmoothAlmostComplexStructure

/-! ### Positive projection -/

/-- An almost complex structure `J` on `X` **projects positively** at `y` along a map `p` to a
Riemann surface if for every vector `v` at `y` which is not vertical, `dp v ≠ 0`, the pair
`(dp v, dp (J v))` is positive for the complex orientation. -/
def ProjectsPositivelyAt (J : SmoothAlmostComplexStructure I' X) (p : X → S) (y : X) : Prop :=
  let L : TangentSpace I' y →L[ℝ] ℂ := mfderiv I' 𝓘(ℝ, ℂ) p y
  ∀ v, L v ≠ 0 → 0 < stdComplexSymplecticForm (L v) (L (J y v))

theorem projectsPositivelyAt_iff :
    J.ProjectsPositivelyAt p y ↔ ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p y v ≠ 0 →
      0 < stdComplexSymplecticForm (mfderiv I' 𝓘(ℝ, ℂ) p y v) (mfderiv I' 𝓘(ℝ, ℂ) p y (J y v)) :=
  Iff.rfl

/-- Where `J` projects positively, the vertical space is `J`-invariant: otherwise `J v` is a
nonvertical vector for a vertical `v`, and the pair `(dp (J v), -dp v)` is degenerate. -/
theorem ProjectsPositivelyAt.mfderiv_apply_eq_zero (h : J.ProjectsPositivelyAt p y)
    {v : TangentSpace I' y} (hv : mfderiv I' 𝓘(ℝ, ℂ) p y v = 0) :
    mfderiv I' 𝓘(ℝ, ℂ) p y (J y v) = 0 := by
  by_contra h0
  have h1 : surfaceDeriv I' p y (J y (J y v)) = 0 := by
    rw [J.apply_apply, map_neg, neg_eq_zero]
    exact hv
  exact (h _ h0).ne' ((congrArg _ h1).trans (map_zero _))

/-- **Positive projection and taming.** Where `dp` is surjective with `J`-invariant kernel, `J`
projects positively exactly when the area form tames the complex structure induced by `J` on the
tangent space of the surface. -/
theorem projectsPositivelyAt_iff_tames_descend
    (hs : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p y))
    (hJ : ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p y v = 0 →
      mfderiv I' 𝓘(ℝ, ℂ) p y (J.almostComplexStructureAt y v) = 0) :
    J.ProjectsPositivelyAt p y ↔
      stdComplexSymplecticForm.Tames ((J.almostComplexStructureAt y).descend
        (mfderiv I' 𝓘(ℝ, ℂ) p y : TangentSpace I' y →L[ℝ] ℂ).toLinearMap hs hJ) := by
  have h (v) : (J.almostComplexStructureAt y).descend (surfaceDeriv I' p y).toLinearMap hs hJ
      (surfaceDeriv I' p y v) = surfaceDeriv I' p y (J y v) :=
    ((J.almostComplexStructureAt y).descend_apply _ hs hJ v).trans
      (congrArg _ (J.almostComplexStructureAt_apply y v))
  refine ⟨fun hp w hw ↦ ?_, fun ht v hv ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := hs w
    exact (hp v hw).trans_eq (congrArg _ (h v).symm)
  · exact (ht _ hv).trans_eq (congrArg _ (h v))

/-- A map to a Riemann surface which is pseudoholomorphic at a point projects positively there. -/
theorem _root_.TauCeti.IsPseudoholomorphicAt.projectsPositivelyAt [IsManifold 𝓘(ℂ) ∞ S]
    (h : IsPseudoholomorphicAt J (ofComplexManifold ℂ S) p y) : J.ProjectsPositivelyAt p y := by
  intro v hv
  refine (stdComplexSymplecticForm_tames (surfaceDeriv I' p y v) hv).trans_eq (congrArg _ ?_)
  rw [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul]
  exact h.surfaceDeriv_apply_eq.symm

/-! ### The projected Beltrami norm -/

/-- The **projected Beltrami norm** of `J` at `y` along a map `p` to a Riemann surface: the largest
quotient `|dp v + i dp (J v)| / |dp v - i dp (J v)|` over the tangent vectors `v` at `y`, with
division by zero giving zero. Where `J` projects positively, all nonvertical `v` give the same
quotient (`TauCeti.SmoothAlmostComplexStructure.ProjectsPositivelyAt.projectedBeltramiNorm_eq`). -/
def projectedBeltramiNorm (J : SmoothAlmostComplexStructure I' X) (p : X → S) (y : X) : ℝ :=
  let L : TangentSpace I' y →L[ℝ] ℂ := mfderiv I' 𝓘(ℝ, ℂ) p y
  ⨆ v, ‖L v + I * L (J y v)‖ / ‖L v - I * L (J y v)‖

theorem projectedBeltramiNorm_nonneg (J : SmoothAlmostComplexStructure I' X) (p : X → S) (y : X) :
    0 ≤ J.projectedBeltramiNorm p y :=
  Real.iSup_nonneg fun _ ↦ by positivity

/-- **All nonvertical vectors compute the projected Beltrami norm** where `J` projects
positively. -/
theorem ProjectsPositivelyAt.projectedBeltramiNorm_eq (h : J.ProjectsPositivelyAt p y)
    {v : TangentSpace I' y} (hv : mfderiv I' 𝓘(ℝ, ℂ) p y v ≠ 0) :
    let L : TangentSpace I' y →L[ℝ] ℂ := mfderiv I' 𝓘(ℝ, ℂ) p y
    J.projectedBeltramiNorm p y =
      ‖L v + I * L (J y v)‖ / ‖L v - I * L (J y v)‖ := by
  intro L
  have hle (w) : ‖L w + I * L (J y w)‖ / ‖L w - I * L (J y w)‖ ≤
      ‖L v + I * L (J y v)‖ / ‖L v - I * L (J y v)‖ := by
    rcases eq_or_ne ‖L w - I * L (J y w)‖ 0 with h0 | h0
    · rw [h0, div_zero]
      positivity
    have hd : 0 < ‖L v - I * L (J y v)‖ := norm_sub_pos_of_area_pos (h v hv)
    rw [div_le_div_iff₀ ((norm_nonneg _).lt_of_ne h0.symm) hd]
    exact (norm_add_mul_norm_sub_eq (J := (J.toEndomorphism y).toLinearMap) (L := L.toLinearMap)
      (J.apply_apply y) (fun _ ↦ h.mfderiv_apply_eq_zero) hv w).le
  exact le_antisymm (ciSup_le hle) (le_ciSup (f := fun w ↦ ‖L w + I * L (J y w)‖ /
    ‖L w - I * L (J y w)‖) ⟨_, forall_mem_range.2 hle⟩ v)

/-- The projected Beltrami norm is less than one where `J` projects positively. -/
theorem ProjectsPositivelyAt.projectedBeltramiNorm_lt_one (h : J.ProjectsPositivelyAt p y) :
    J.projectedBeltramiNorm p y < 1 := by
  by_cases h0 : ∃ v, mfderiv I' 𝓘(ℝ, ℂ) p y v ≠ 0
  · obtain ⟨v, hv⟩ := h0
    let L := surfaceDeriv I' p y
    have h0 : J.projectedBeltramiNorm p y = ‖L v + I * L (J y v)‖ / ‖L v - I * L (J y v)‖ :=
      h.projectedBeltramiNorm_eq hv
    rw [h0]
    exact (div_lt_one (norm_sub_pos_of_area_pos (h v hv))).2 (norm_add_lt_norm_sub (h v hv))
  · push Not at h0
    have h1 (v) : surfaceDeriv I' p y v = 0 := h0 v
    simp [projectedBeltramiNorm, h1]

/-- The projected Beltrami norm vanishes where the projection is pseudoholomorphic. -/
theorem _root_.TauCeti.IsPseudoholomorphicAt.projectedBeltramiNorm_eq_zero [IsManifold 𝓘(ℂ) ∞ S]
    (h : IsPseudoholomorphicAt J (ofComplexManifold ℂ S) p y) :
    J.projectedBeltramiNorm p y = 0 := by
  have h1 (v) : surfaceDeriv I' p y (J y v) = I * surfaceDeriv I' p y v :=
    h.surfaceDeriv_apply_eq
  simp [projectedBeltramiNorm, h1, ← mul_assoc]

/-! ### Dependence on the point -/

variable [IsManifold 𝓘(ℂ) ∞ S]

/-- A tangent vector `v` at `y` extends to a vector field `W` for which `dp W` and `dp (J W)`, read
in the holomorphic chart at `p y`, are continuous at `y`. Since the chart is holomorphic, reading in
it multiplies both by the same nonzero complex number `c`. -/
private theorem exists_continuousAt_mul_mfderiv (hp : ContMDiffAt I' 𝓘(ℝ, ℂ) 1 p y)
    (v : TangentSpace I' y) :
    ∃ (W : ∀ z : X, TangentSpace I' z) (c : X → ℂ), W y = v ∧ (∀ᶠ z in 𝓝 y, c z ≠ 0) ∧
      ContinuousAt (fun z ↦ c z * surfaceDeriv I' p z (W z)) y ∧
      ContinuousAt (fun z ↦ c z *
        surfaceDeriv I' p z (J z (W z))) y := by
  have : IsManifold I' 1 X := .of_le (n := ∞) (by simp)
  let T := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : S → Type _) (p y)
  let W : ∀ z : X, TangentSpace I' z := FiberBundle.extend E v
  let c : X → ℂ := fun z ↦ T.continuousLinearMapAt ℝ (p z) (1 : ℂ)
  have hbase : ∀ᶠ z in 𝓝 y, p z ∈ (chartAt ℂ (p y)).source :=
    hp.continuousAt.eventually ((chartAt ℂ (p y)).open_source.mem_nhds (mem_chart_source ℂ (p y)))
  have hT {z : X} (hz : p z ∈ (chartAt ℂ (p y)).source) : p z ∈ T.baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  -- The trivialization is complex linear on the fibres over the chart domain.
  have hc {z : X} (hz : p z ∈ (chartAt ℂ (p y)).source) (a : ℂ) :
      T.continuousLinearMapAt ℝ (p z) a = c z * a := by
    have hI : T.continuousLinearMapAt ℝ (p z) (I : ℂ) = I * c z := by
      have h := continuousLinearMapAt_trivializationAt_ofComplexManifold hz (1 : ℂ)
      refine .trans (congrArg (T.continuousLinearMapAt ℝ (p z)) ?_) h
      exact ((ofComplexManifold_apply (p z) (1 : ℂ)).trans (mul_one I)).symm
    have ha : a = a.re • (1 : ℂ) + a.im • I := by simp
    calc T.continuousLinearMapAt ℝ (p z) a
        = a.re • T.continuousLinearMapAt ℝ (p z) (1 : ℂ) +
            a.im • T.continuousLinearMapAt ℝ (p z) (I : ℂ) := by
          conv_lhs => rw [ha]
          exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))
      _ = c z * a := by
          rw [hI]
          conv_rhs => rw [← re_add_im a]
          simp only [real_smul]
          ring
  -- The coordinate of a continuous field along `p` is continuous.
  have key (V : ∀ z : X, TangentSpace I' z)
      (hV : ContMDiffAt I' I'.tangent 0 (fun z ↦ TotalSpace.mk' E z (V z)) y) :
      ContinuousAt (fun z ↦ c z * surfaceDeriv I' p z (V z)) y := by
    have h := ((FiberBundle.continuousAt_totalSpace ℂ _).1
      (ContMDiffAt.mfderiv_apply_sectionAlong (b := id) hp hV (by simp)).continuousAt).2
    refine h.congr_of_eventuallyEq (hbase.mono fun z hz ↦ ?_)
    exact (hc hz _).symm.trans (T.continuousLinearMapAt_apply_of_mem ℝ (hT hz) _)
  have hW : ContMDiffAt I' I'.tangent 0 (fun z ↦ TotalSpace.mk' E z (W z)) y :=
    FiberBundle.contMDiffAt_extend (k := 0) I' E v
  refine ⟨W, c, FiberBundle.extend_apply_self E v, hbase.mono fun z hz h0 ↦ ?_, key W hW,
    key _ ((J.toEndomorphism.contMDiff.contMDiffAt.of_le (by simp)).clm_bundle_apply hW)⟩
  have h1 := T.symmL_continuousLinearMapAt (R := ℝ) (hT hz) (1 : ℂ)
  exact one_ne_zero (α := ℂ) (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))

/-- The area of `(dp W, dp (J W))` keeps its sign near `y`, for a suitable field `W` extending a
given vector. -/
private theorem exists_eventually_area_pos (hp : ContMDiffAt I' 𝓘(ℝ, ℂ) 1 p y) {ε : ℝ}
    {v : TangentSpace I' y}
    (hv : 0 < ε * stdComplexSymplecticForm (mfderiv I' 𝓘(ℝ, ℂ) p y v)
      (mfderiv I' 𝓘(ℝ, ℂ) p y (J y v))) :
    ∀ᶠ z in 𝓝 y, ∃ w, 0 < ε * stdComplexSymplecticForm (mfderiv I' 𝓘(ℝ, ℂ) p z w)
      (mfderiv I' 𝓘(ℝ, ℂ) p z (J z w)) := by
  obtain ⟨W, c, rfl, hc, h1, h2⟩ := exists_continuousAt_mul_mfderiv (J := J) hp v
  have hcont : ContinuousAt (fun z ↦ ε * stdComplexSymplecticForm
      (c z * surfaceDeriv I' p z (W z))
      (c z * surfaceDeriv I' p z (J z (W z)))) y := by
    simp only [stdComplexSymplecticForm_apply]
    exact continuousAt_const.mul
      (((continuous_re.continuousAt.comp h1).mul (continuous_im.continuousAt.comp h2)).sub
        ((continuous_im.continuousAt.comp h1).mul (continuous_re.continuousAt.comp h2)))
  simp only [stdComplexSymplecticForm_mul_mul, mul_left_comm ε] at hcont
  have h0 := hc.self_of_nhds
  filter_upwards [hcont.eventually (lt_mem_nhds (mul_pos (by positivity) hv))] with z hz
  exact ⟨W z, pos_of_mul_pos_right hz (by positivity)⟩

/-- **Positive projection is an open condition** among the points with `J`-invariant vertical
space. -/
theorem ProjectsPositivelyAt.eventually (h : J.ProjectsPositivelyAt p y)
    (hp : ContMDiffAt I' 𝓘(ℝ, ℂ) 1 p y) (hs : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p y))
    (hJ : ∀ᶠ z in 𝓝 y, ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p z v = 0 →
      mfderiv I' 𝓘(ℝ, ℂ) p z (J z v) = 0) :
    ∀ᶠ z in 𝓝 y, J.ProjectsPositivelyAt p z := by
  obtain ⟨v, hv⟩ := hs (1 : ℂ)
  have hv0 : mfderiv I' 𝓘(ℝ, ℂ) p y v ≠ 0 := hv ▸ one_ne_zero (α := ℂ)
  filter_upwards [hJ, exists_eventually_area_pos (J := J) (ε := 1) hp
    ((h v hv0).trans_eq (one_mul _).symm)]
    with z hz ⟨w, hw⟩ v' hv'
  exact area_apply_pos (J := (J.toEndomorphism z).toLinearMap)
    (L := (surfaceDeriv I' p z).toLinearMap) (J.apply_apply z) hz
    (hw.trans_eq (one_mul _)) hv'

/-- **Positivity propagates along connected sets.** Let `p` be `C¹` on an open set `U`, with
surjective differentials and `J`-invariant vertical spaces, and let `F ⊆ U` be preconnected. If `J`
projects positively at one point of `F`, it does so on all of `F`, because the induced complex
structures on the tangent spaces of the surface cannot change orientation. -/
theorem ProjectsPositivelyAt.of_isPreconnected {F U : Set X} (hF : IsPreconnected F)
    (hU : IsOpen U) (hFU : F ⊆ U) (hp : ContMDiffOn I' 𝓘(ℝ, ℂ) 1 p U)
    (hs : ∀ z ∈ U, Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p z))
    (hJ : ∀ z ∈ U, ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p z v = 0 → mfderiv I' 𝓘(ℝ, ℂ) p z (J z v) = 0)
    (hy : y ∈ F) (h : J.ProjectsPositivelyAt p y) : ∀ z ∈ F, J.ProjectsPositivelyAt p z := by
  have hpU {z} (hz : z ∈ U) := hp.contMDiffAt (hU.mem_nhds hz)
  have hpos : IsOpen (U ∩ {z | J.ProjectsPositivelyAt p z}) := isOpen_iff_mem_nhds.2 fun z hz ↦
    inter_mem (hU.mem_nhds hz.1) (hz.2.eventually (hpU hz.1) (hs z hz.1)
      (Filter.mem_of_superset (hU.mem_nhds hz.1) hJ))
  have hneg : IsOpen (U ∩ {z | ¬J.ProjectsPositivelyAt p z}) := by
    refine isOpen_iff_mem_nhds.2 fun z hz ↦ inter_mem (hU.mem_nhds hz.1) ?_
    obtain ⟨v, hv, hv'⟩ : ∃ v, mfderiv I' 𝓘(ℝ, ℂ) p z v ≠ 0 ∧
        ¬0 < stdComplexSymplecticForm (mfderiv I' 𝓘(ℝ, ℂ) p z v)
          (mfderiv I' 𝓘(ℝ, ℂ) p z (J z v)) := by
      simpa [projectsPositivelyAt_iff] using hz.2
    have hlt := (not_lt.1 hv').lt_of_ne (area_apply_ne_zero (J := (J.toEndomorphism z).toLinearMap)
      (L := (surfaceDeriv I' p z).toLinearMap) (J.apply_apply z) (hJ z hz.1) hv)
    filter_upwards [exists_eventually_area_pos (J := J) (ε := -1) (hpU hz.1)
      ((neg_pos.2 hlt).trans_eq (neg_one_mul _).symm)]
      with x ⟨w, hw⟩ hx
    have hw' : stdComplexSymplecticForm (mfderiv I' 𝓘(ℝ, ℂ) p x w)
        (mfderiv I' 𝓘(ℝ, ℂ) p x (J x w)) < 0 :=
      neg_pos.1 (hw.trans_eq (neg_one_mul _))
    refine hw'.asymm (hx w fun h0 ↦ hw'.ne ?_)
    exact (congrArg (fun a : ℂ ↦ stdComplexSymplecticForm a (surfaceDeriv I' p x (J x w))) h0).trans
      (by rw [stdComplexSymplecticForm_apply]; simp)
  exact fun z hz ↦ (hF.subset_left_of_subset_union hpos hneg
    (Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2)
    (fun z hz ↦ (em (J.ProjectsPositivelyAt p z)).imp (⟨hFU hz, ·⟩) (⟨hFU hz, ·⟩))
    ⟨y, hy, hFU hy, h⟩ hz).2

/-- **The projected Beltrami norm is continuous** where `J` projects positively. -/
theorem ProjectsPositivelyAt.continuousAt_projectedBeltramiNorm (h : J.ProjectsPositivelyAt p y)
    (hp : ContMDiffAt I' 𝓘(ℝ, ℂ) 1 p y) (hs : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p y))
    (hJ : ∀ᶠ z in 𝓝 y, ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p z v = 0 →
      mfderiv I' 𝓘(ℝ, ℂ) p z (J z v) = 0) :
    ContinuousAt (J.projectedBeltramiNorm p) y := by
  obtain ⟨v, hv⟩ := hs (1 : ℂ)
  have hv0 : mfderiv I' 𝓘(ℝ, ℂ) p y v ≠ 0 := hv ▸ one_ne_zero (α := ℂ)
  obtain ⟨W, c, rfl, hc, h1, h2⟩ := exists_continuousAt_mul_mfderiv (J := J) hp v
  have hc0 := hc.self_of_nhds
  have hden : ‖surfaceDeriv I' p y (W y) - I * surfaceDeriv I' p y (J y (W y))‖ ≠ 0 :=
    (norm_sub_pos_of_area_pos (h _ hv0)).ne'
  have hcont : ContinuousAt (fun z ↦
      ‖c z * surfaceDeriv I' p z (W z) + I * (c z * surfaceDeriv I' p z (J z (W z)))‖ /
        ‖c z * surfaceDeriv I' p z (W z) - I * (c z * surfaceDeriv I' p z (J z (W z)))‖) y := by
    refine (h1.add (continuousAt_const.mul h2)).norm.div
      (h1.sub (continuousAt_const.mul h2)).norm ?_
    rw [mul_left_comm, ← mul_sub, norm_mul]
    exact mul_ne_zero (norm_ne_zero_iff.2 hc0) hden
  refine hcont.congr_of_eventuallyEq ?_
  have hne : ∀ᶠ z in 𝓝 y, surfaceDeriv I' p z (W z) ≠ 0 :=
    (h1.eventually_ne (mul_ne_zero hc0 hv0)).mono fun z hz h0 ↦ hz (by rw [h0, mul_zero])
  filter_upwards [hc, hne, h.eventually hp hs hJ] with z hcz hz hpos
  rw [mul_left_comm I, ← mul_add, ← mul_sub, norm_mul, norm_mul,
    mul_div_mul_left _ _ (norm_ne_zero_iff.2 hcz)]
  exact hpos.projectedBeltramiNorm_eq hz

/-- **Projections are nearly conformal near the points where `p` is pseudoholomorphic.** -/
theorem eventually_projectedBeltramiNorm_lt
    (h : IsPseudoholomorphicAt J (ofComplexManifold ℂ S) p y) (hp : ContMDiffAt I' 𝓘(ℝ, ℂ) 1 p y)
    (hs : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p y))
    (hJ : ∀ᶠ z in 𝓝 y, ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p z v = 0 →
      mfderiv I' 𝓘(ℝ, ℂ) p z (J z v) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 y, J.projectedBeltramiNorm p z < ε :=
  (h.projectsPositivelyAt.continuousAt_projectedBeltramiNorm hp hs hJ).eventually
    (gt_mem_nhds (h.projectedBeltramiNorm_eq_zero ▸ hε))

/-- **Uniform bound on compact sets.** On a compact set of points of an open set `U` on which `p` is
a `C¹` submersion along which `J` projects positively, the projected Beltrami norm is bounded by a
constant `k < 1`. -/
theorem exists_lt_one_forall_projectedBeltramiNorm_le {K U : Set X} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hp : ContMDiffOn I' 𝓘(ℝ, ℂ) 1 p U)
    (hs : ∀ z ∈ U, Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p z))
    (hpos : ∀ z ∈ U, J.ProjectsPositivelyAt p z) :
    ∃ k, 0 ≤ k ∧ k < 1 ∧ ∀ z ∈ K, J.projectedBeltramiNorm p z ≤ k := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, one_pos, by simp⟩
  have hcont : ContinuousOn (J.projectedBeltramiNorm p) K := fun z hz ↦
    ((hpos z (hKU hz)).continuousAt_projectedBeltramiNorm (hp.contMDiffAt (hU.mem_nhds (hKU hz)))
      (hs z (hKU hz)) (Filter.mem_of_superset (hU.mem_nhds (hKU hz))
        fun x hx _ ↦ (hpos x hx).mfderiv_apply_eq_zero)).continuousWithinAt
  obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne hcont
  exact ⟨_, J.projectedBeltramiNorm_nonneg p x, (hpos x (hKU hx)).projectedBeltramiNorm_lt_one,
    hmax⟩

end SmoothAlmostComplexStructure

/-! ### Projections of pseudoholomorphic curves -/

section Curve

open SmoothAlmostComplexStructure

/-- **Pseudoholomorphic maps project to maps complex linear into the induced structure.** If `u` is
pseudoholomorphic at `s` and `dp` is surjective at `u s` with `J`-invariant kernel, then the
differential of `p ∘ u` is complex linear into the complex structure induced by `J` on the tangent
space of the surface. This structure depends on `u s` and not only on `p (u s)`. -/
theorem IsPseudoholomorphicAt.isComplexLinearMap_mfderiv_comp {E' H' M : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I₁ : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I₁ ∞ M]
    {j : SmoothAlmostComplexStructure I₁ M} {u : M → X} {s : M}
    (hu : IsPseudoholomorphicAt j J u s) (hp : MDifferentiableAt I' 𝓘(ℝ, ℂ) p (u s))
    (hs : Function.Surjective (mfderiv I' 𝓘(ℝ, ℂ) p (u s)))
    (hJ : ∀ v, mfderiv I' 𝓘(ℝ, ℂ) p (u s) v = 0 →
      mfderiv I' 𝓘(ℝ, ℂ) p (u s) (J.almostComplexStructureAt (u s) v) = 0) :
    IsComplexLinearMap (j.almostComplexStructureAt s)
      ((J.almostComplexStructureAt (u s)).descend (mfderiv I' 𝓘(ℝ, ℂ) p (u s)).toLinearMap hs hJ)
      (mfderiv I₁ 𝓘(ℝ, ℂ) (p ∘ u) s).toLinearMap := by
  rw [mfderiv_comp s hp hu.mdifferentiableAt]
  exact (AlmostComplexStructure.isComplexLinearMap_descend _ _ hs hJ).comp
    hu.mfderiv_isComplexLinear

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {u : C → X} {s : C}

/-- The differential of the projection of a pseudoholomorphic curve on the frame `(1, i)`. -/
private theorem exists_mfderiv_comp_apply (hu : IsPseudoholomorphicAt (ofComplexManifold ℂ C) J u s)
    (hp : MDifferentiableAt I' 𝓘(ℝ, ℂ) p (u s)) (hpos : J.ProjectsPositivelyAt p (u s))
    (hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s ≠ 0) :
    let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s
    let L : TangentSpace I' (u s) →L[ℝ] ℂ := mfderiv I' 𝓘(ℝ, ℂ) p (u s)
    ∃ v, L v ≠ 0 ∧ A 1 = L v ∧ A I = L (J (u s) v) := by
  intro A L
  let v : TangentSpace I' (u s) := mfderiv 𝓘(ℝ, ℂ) I' u s (1 : ℂ)
  have hA (a : ℂ) : A a = L (mfderiv 𝓘(ℝ, ℂ) I' u s a) :=
    mfderiv_comp_apply s hp hu.mdifferentiableAt a
  have hAI : A I = L (J (u s) v) := by
    rw [hA]
    have h := hu.mfderiv_apply_commute (1 : ℂ)
    rw [ofComplexManifold_apply, smul_eq_mul, mul_one] at h
    exact congrArg L h
  refine ⟨v, fun h0 ↦ hd ?_, hA 1, hAI⟩
  have h1 : A 1 = 0 := (hA 1).trans h0
  have h2 : A I = 0 := hAI.trans (hpos.mfderiv_apply_eq_zero h0)
  exact ContinuousLinearMap.ext fun (a : ℂ) ↦ by
    have ha : a = a.re • (1 : ℂ) + a.im • I := by
      simp only [real_smul, mul_one, re_add_im]
    calc A a = a.re • A 1 + a.im • A I := by rw [← map_smul, ← map_smul, ← map_add, ← ha]
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]

/-- **Nonvertical pseudoholomorphic curves project positively.** Where `J` projects positively, the
projection of a pseudoholomorphic curve to the surface preserves the complex orientations at every
point where its differential is nonzero. -/
theorem IsPseudoholomorphicAt.isOrientationPreservingAt_comp [IsManifold 𝓘(ℂ) ∞ S]
    (hu : IsPseudoholomorphicAt (ofComplexManifold ℂ C) J u s)
    (hp : MDifferentiableAt I' 𝓘(ℝ, ℂ) p (u s)) (hpos : J.ProjectsPositivelyAt p (u s))
    (hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s ≠ 0) :
    (complexManifoldOrientation ℂ C).IsOrientationPreservingAt (complexManifoldOrientation ℂ S)
      (p ∘ u) s := by
  have : IsManifold 𝓘(ℂ) 1 C := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨v, hv, h1, h2⟩ := exists_mfderiv_comp_apply hu hp hpos hd
  refine isOrientationPreservingAt_complexManifoldOrientation_iff_det_pos.2 ?_
  refine (hpos v hv).trans_eq ?_
  rw [stdComplexSymplecticForm_eq_im_conj_mul]
  refine .trans ?_ (LinearMap.det_eq_im_conj_apply_one_mul_apply_I
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s : ℂ →L[ℝ] ℂ).toLinearMap).symm
  exact congrArg im (congrArg₂ (fun a b : ℂ ↦ conj a * b) h1.symm h2.symm)

/-- **The projections of all nonvertical pseudoholomorphic curves through a point have the same
Beltrami norm there**, the projected Beltrami norm of `J`. -/
theorem IsPseudoholomorphicAt.beltramiNorm_comp_eq
    (hu : IsPseudoholomorphicAt (ofComplexManifold ℂ C) J u s)
    (hp : MDifferentiableAt I' 𝓘(ℝ, ℂ) p (u s)) (hpos : J.ProjectsPositivelyAt p (u s))
    (hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s ≠ 0) :
    (p ∘ u).beltramiNorm s = J.projectedBeltramiNorm p (u s) := by
  obtain ⟨v, hv, h1, h2⟩ := exists_mfderiv_comp_apply hu hp hpos hd
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s
  have hA : ‖A.toLinearMap.conjCoeff / A.toLinearMap.complexCoeff‖ =
      ‖A 1 + I * A I‖ / ‖A 1 - I * A I‖ := by
    rw [LinearMap.conjCoeff_def, LinearMap.complexCoeff_def,
      div_div_div_cancel_right₀ two_ne_zero, norm_div]
    rfl
  exact (Function.beltramiNorm_def _ _).trans <| hA.trans <|
    (congrArg₂ (fun a b : ℂ ↦ ‖a + I * b‖ / ‖a - I * b‖) h1 h2).trans
      (hpos.projectedBeltramiNorm_eq hv).symm

/-- **Dilatation of projected pseudoholomorphic curves.** Where the projected Beltrami norm is at
most `k < 1`, the projection of a nonvertical pseudoholomorphic curve has pointwise dilatation at
most `(1 + k) / (1 - k)`. -/
theorem IsPseudoholomorphicAt.pointwiseDilatation_comp_le
    (hu : IsPseudoholomorphicAt (ofComplexManifold ℂ C) J u s)
    (hp : MDifferentiableAt I' 𝓘(ℝ, ℂ) p (u s)) (hpos : J.ProjectsPositivelyAt p (u s))
    (hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (p ∘ u) s ≠ 0) {k : ℝ} (hk : k < 1)
    (hle : J.projectedBeltramiNorm p (u s) ≤ k) :
    (p ∘ u).pointwiseDilatation s ≤ (1 + k) / (1 - k) := by
  rw [Function.pointwiseDilatation_def, hu.beltramiNorm_comp_eq hp hpos hd]
  have h0 := J.projectedBeltramiNorm_nonneg p (u s)
  gcongr
  linarith

end Curve

/-! ### Pseudoholomorphic fibres and sections -/

section Fibre

variable {E₁ H₁ M : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M] [ChartedSpace H₁ M] [IsManifold I₁ ∞ M]
  {E₂ H₂ N : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N] [ChartedSpace H₂ N]
  {j : SmoothAlmostComplexStructure I₁ M} {q : X → N} {D : M → X} {a : M}

/-- **Pseudoholomorphic fibres have `J`-invariant tangent spaces.** Let `q : X → N` be
differentiable at `D a` with surjective differential, and let `D : M → X` be pseudoholomorphic at
`a` with injective differential, mapping a neighbourhood of `a` to a fibre of `q`. If the dimensions
of `M` and `N` add up to that of `X`, the kernel of `dq` at `D a` is the tangent space of `D`, and
so is invariant under `J`. -/
theorem IsPseudoholomorphicAt.mfderiv_apply_eq_zero_of_eventuallyEq_const [FiniteDimensional ℝ E]
    (hD : IsPseudoholomorphicAt j J D a) (hinj : Function.Injective (mfderiv I₁ I' D a))
    (hq : MDifferentiableAt I' I₂ q (D a)) (hs : Function.Surjective (mfderiv I' I₂ q (D a)))
    (hconst : q ∘ D =ᶠ[𝓝 a] fun _ ↦ q (D a)) (hdim : finrank ℝ E = finrank ℝ E₁ + finrank ℝ E₂)
    {v : TangentSpace I' (D a)} (hv : mfderiv I' I₂ q (D a) v = 0) :
    mfderiv I' I₂ q (D a) (J (D a) v) = 0 := by
  let L : E →ₗ[ℝ] E₂ := (mfderiv I' I₂ q (D a) : E →L[ℝ] E₂).toLinearMap
  let δ : E₁ →ₗ[ℝ] E := (mfderiv I₁ I' D a : E₁ →L[ℝ] E).toLinearMap
  have hLδ (w : E₁) : L (δ w) = 0 := by
    have h := mfderiv_comp_apply a hq hD.mdifferentiableAt w
    rw [hconst.mfderiv_eq, mfderiv_const] at h
    exact h.symm
  have hrange : LinearMap.range δ = LinearMap.ker L := by
    have : FiniteDimensional ℝ E₂ := Module.Finite.of_surjective L hs
    refine Submodule.eq_of_le_of_finrank_eq (LinearMap.range_le_iff_comap.2 (by
      ext w; simpa using hLδ w)) ?_
    have h1 := L.finrank_range_add_finrank_ker
    have h2 : finrank ℝ (LinearMap.range L) = finrank ℝ E₂ := by
      rw [LinearMap.range_eq_top.2 (show Function.Surjective L from hs), finrank_top]
    have h3 : finrank ℝ (LinearMap.range δ) = finrank ℝ E₁ :=
      LinearMap.finrank_range_of_inj (show Function.Injective δ from hinj)
    omega
  obtain ⟨w, rfl⟩ : v ∈ LinearMap.range δ := hrange ▸ hv
  exact (congrArg L (hD.mfderiv_apply_commute w).symm).trans (hLδ _)

/-- **A projection is pseudoholomorphic along a pseudoholomorphic section.** If `f` is
pseudoholomorphic at `b` and `q ∘ f = id` near `b`, and the kernel of `dq` at `f b` is
`J`-invariant, then `q` is pseudoholomorphic at `f b`. -/
theorem IsPseudoholomorphicAt.of_comp_eventuallyEq_id [IsManifold I₂ ∞ N]
    {j : SmoothAlmostComplexStructure I₂ N} {f : N → X} {b : N}
    (hf : IsPseudoholomorphicAt j J f b) (hq : MDifferentiableAt I' I₂ q (f b))
    (hqf : q ∘ f =ᶠ[𝓝 b] id)
    (hJ : ∀ v, mfderiv I' I₂ q (f b) v = 0 → mfderiv I' I₂ q (f b) (J (f b) v) = 0) :
    IsPseudoholomorphicAt J j q (f b) := by
  refine isPseudoholomorphicAt_iff_mfderiv.2 ⟨hq, fun v ↦ ?_⟩
  let L : TangentSpace I' (f b) →L[ℝ] E₂ := mfderiv I' I₂ q (f b)
  let δ : E₂ →L[ℝ] TangentSpace I' (f b) := mfderiv I₂ I' f b
  have hLδ (w : E₂) : L (δ w) = w := by
    have h := mfderiv_comp_apply b hq hf.mdifferentiableAt w
    rw [hqf.mfderiv_eq, mfderiv_id] at h
    exact h.symm
  -- `v` differs from the image of `L v` under the section by a vertical vector.
  have h0 : L (J.toEndomorphism (f b) (v - δ (L v))) = 0 :=
    hJ _ ((map_sub L _ _).trans (sub_eq_zero.2 (hLδ _).symm))
  have h1 : J.toEndomorphism (f b) (δ (L v)) = δ (j b (L v)) :=
    (hf.mfderiv_apply_commute (L v)).symm
  rw [map_sub, map_sub, h1] at h0
  exact ((sub_eq_zero.1 h0).trans (hLδ _)).trans (j.apply_congr hqf.eq_of_nhds.symm (L v))

end Fibre

end TauCeti
