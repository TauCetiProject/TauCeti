/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Flat
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Form
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.UnitSection
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature form and the cutoff current of a Hermitian line

Let `V` be a smooth real vector bundle of rank two with fibre inner products, `J` a smooth field
of skew-adjoint complex structures and `∇` a metric connection for which `J` is parallel
(`CovariantDerivative.IsHermitianLine`). Then `V` is a complex line bundle with a Hermitian metric,
multiplication by `i` given by `J`, and `∇` is a unitary connection on it.

**The curvature form.** The curvature `R(u, v)` is a multiple of `J`: `R(u, v) = f(u, v) J` for
the real two-form `f(u, v) = -(1 / 2) tr (J ∘ R(u, v))` (`CovariantDerivative.lineCurvatureForm`,
`CovariantDerivative.IsHermitianLine.curvatureTensor_eq_lineCurvatureForm_smul`). In complex terms
the curvature is `F_∇ = i f`, so `i F_∇ = -f`. Where a smooth section `u` has unit length, `∇` is
the twist by `θ ⊗ J` of the connection adapted to `u` (`CovariantDerivative.unitSectionConnection`),
where `θ = ⟪J u, ∇u⟫` is the phase form of `u`. The adapted connection makes `u` and `J u`
parallel, so it is flat there, and hence `f = dθ` there
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_mextDeriv`). Every point has such a
section. So `f` is locally exact
(`CovariantDerivative.IsHermitianLine.exists_eventuallyEq_mextDeriv`), smooth
(`CovariantDerivative.IsHermitianLine.isSmoothForm_lineCurvatureForm`) and closed
(`CovariantDerivative.IsHermitianLine.mextDeriv_lineCurvatureForm`).

**The cutoff current.** For a section `α` put `s = |α|²` and `τ = ⟪J α, ∇α⟫ / s`, the connection
form of `∇` in the unitary frame `α / |α|` away from the zeros of `α`. For a smooth cutoff `χ`
vanishing near `0`, `χ(s) τ` extends by zero to a smooth one-form across the zeros of `α`
(`CovariantDerivative.cutoffPhaseForm`, `CovariantDerivative.isSmoothForm_cutoffPhaseForm`). The
**cutoff current** of Taubes is

`Θ = i F_∇ + d(χ(s) τ) = d(χ(s) τ) - f`

(`CovariantDerivative.cutoffCurrent`). It is a smooth closed two-form
(`CovariantDerivative.IsHermitianLine.isSmoothForm_cutoffCurrent`,
`CovariantDerivative.IsHermitianLine.mextDeriv_cutoffCurrent`) differing from `i F_∇ = -f` by an
exact form. Where `χ = 1` near `s` and `α ≠ 0`, `χ(s) τ` is the phase form of the unit section
`α / |α|`, whose exterior derivative is `f`, so `Θ` vanishes there
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_eq_zero`). If `χ = 1` on `(c, ∞)`, `Θ` is
therefore supported in `{s ≤ c}`
(`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a symplectic four-manifold
to pseudoholomorphic curves, `V` is the twisting line `E`, `α` is the component of the rescaled
spinor along the canonical unit spinor, and `Θ` is the closed form, supported near the zeros of
`α`, through which `i F_∇ / (2 π)` is compared with the current of the limiting curve. The same
construction for a connection form on a trivial line over a vector space, with its estimates, is
`TauCeti.SeibergWitten.cutoffCurrent`.

## Main definitions

* `CovariantDerivative.IsHermitianLine`: a unitary connection on a Hermitian line.
* `CovariantDerivative.lineCurvatureForm`: the real curvature form `f`, with `R = f J`.
* `CovariantDerivative.cutoffPhaseForm`: the one-form `χ(|α|²) τ`.
* `CovariantDerivative.cutoffCurrent`: the cutoff current `Θ = d(χ(|α|²) τ) - f`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §5 (the structure equation of a connection).
-/

public section

open Bundle FiberBundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

/-! ### Hermitian lines -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- A **Hermitian line** `(V, J, ∇)`: a smooth real vector bundle `V` of rank two with fibre
inner products, a smooth field `J` of skew-adjoint complex structures, so that `V` is a complex line
bundle with Hermitian metric and multiplication by `i` given by `J`, and a metric connection `∇`
for which `J` is parallel, that is a unitary connection on the complex line. -/
structure IsHermitianLine (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x) :
    Prop where
  /-- The bundle has rank two. -/
  finrank_eq_two : Module.finrank ℝ F = 2
  /-- The connection is metric. -/
  isMetricCompatible : cov.IsMetricCompatible
  /-- The complex structure is a smooth section of the endomorphism bundle. -/
  contMDiff : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x))
  /-- The complex structure is skew-adjoint. -/
  inner_apply_left (x : M) (a b : V x) : inner ℝ (J x a) b = -inner ℝ a (J x b)
  /-- The complex structure squares to `-1`. -/
  apply_apply (x : M) (a : V x) : J x (J x a) = -a
  /-- The complex structure is parallel. -/
  hom_eq_zero (x : M) : cov.hom cov J x = 0

namespace IsHermitianLine

variable {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

/-- On a Hermitian line, `∇_v (J σ) = J ∇_v σ` for every section `σ` differentiable at the
point. -/
theorem apply_comm (hL : cov.IsHermitianLine J) {σ : Π x : M, V x} {x : M}
    (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    cov (fun y ↦ J y (σ y)) x v = J x (cov σ x v) := by
  have h := hom_apply cov cov ((hL.contMDiff x).mdifferentiableAt (by simp)) hσ v
  rw [hL.hom_eq_zero x] at h
  exact sub_eq_zero.1 h.symm

/-- The fibres of a Hermitian line have real dimension two. -/
theorem finrank_fiber (hL : cov.IsHermitianLine J) (x : M) : Module.finrank ℝ (V x) = 2 :=
  ((trivializationAt F V x).linearEquivAt ℝ x
    (mem_baseSet_trivializationAt F V x)).finrank_eq.trans hL.finrank_eq_two

/-- Multiplication by `J` is an isometry. -/
theorem norm_apply (hL : cov.IsHermitianLine J) (x : M) (a : V x) : ‖J x a‖ = ‖a‖ := by
  have h := hL.inner_apply_left x a (J x a)
  rw [hL.apply_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

end IsHermitianLine

end Structure

/-! ### Rescaling a section to unit length -/

section UnitScale

/-- A smooth function equal to `1 / √t` for `t ≥ 2 a` and to `0` for `t ≤ a`, used to rescale a
section to unit length near a point where it does not vanish. -/
private def unitScale (a t : ℝ) : ℝ :=
  Real.smoothTransition (t / a - 1) * (√t)⁻¹

private theorem contDiff_unitScale {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (unitScale a) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  rcases lt_or_ge t a with ht | ht
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [unitScale, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one ha]
    exact hs.le
  · have ht0 : t ≠ 0 := (ha.trans_le ht).ne'
    exact (Real.smoothTransition.contDiff.contDiffAt.comp t
      ((contDiffAt_id.div_const a).sub contDiffAt_const)).mul
      ((Real.contDiffAt_sqrt ht0).inv (Real.sqrt_ne_zero'.2 (ha.trans_le ht)))

private theorem unitScale_of_le {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) :
    unitScale a t = (√t)⁻¹ := by
  rw [unitScale, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ ha]
  linarith

end UnitScale

/-! ### Rescaled sections and the cutoff phase form -/

section CutoffPhaseForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]

/-- The rescaling `g α` of a section `α` by `g = unitScale a (‖α‖²)`, which has unit length where
`‖α‖² ≥ 2 a`. -/
private theorem contMDiff_unitScale_smul [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle I ∞ F V] {a : ℝ} (ha : 0 < a) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) :
    CMDiff ∞ (T% ((fun y ↦ unitScale a (‖α y‖ ^ 2)) • α)) := by
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hα.inner_bundle hα
  exact ((contDiff_unitScale ha).comp_contMDiff hs).smul_section hα

omit [TopologicalSpace M] [ChartedSpace H M] [FiberBundle F V] in
private theorem norm_unitScale_smul {a : ℝ} (ha : 0 < a) {α : Π x : M, V x} {y : M}
    (hy : 2 * a ≤ ‖α y‖ ^ 2) : ‖((fun y ↦ unitScale a (‖α y‖ ^ 2)) • α) y‖ = 1 := by
  have hpos : 0 < ‖α y‖ := by nlinarith [norm_nonneg (α y)]
  rw [Pi.smul_apply', norm_smul, unitScale_of_le ha hy, Real.sqrt_sq hpos.le, Real.norm_eq_abs,
    abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- The **cutoff phase form** `χ(|α|²) τ` of a section `α`, where `τ = ⟪J α, ∇α⟫ / |α|²` is the
connection form of `∇` in the unitary frame `α / |α|` away from the zeros of `α`. When `χ`
vanishes near `0` this is the extension by zero of `χ(|α|²) τ` across the zeros of `α`. -/
def cutoffPhaseForm (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
    (χ : ℝ → ℝ) (α : Π x : M, V x) : RoughForm I M ℝ 1 :=
  fun x ↦ (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (cov.phaseForm J α x)

/-- The cutoff phase form evaluates as `χ(|α|²) ⟪J α, ∇_v α⟫ / |α|²`. -/
@[simp]
theorem cutoffPhaseForm_apply (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
    (χ : ℝ → ℝ) (α : Π x : M, V x) (x : M) (v : Fin 1 → TangentSpace I x) :
    cov.cutoffPhaseForm J χ α x v = χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2 * cov.phaseForm J α x (v 0) := by
  simp [cutoffPhaseForm]

end CutoffPhaseForm

/-! ### The curvature of a Hermitian line -/

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- The **curvature form** of a connection `∇` on a Hermitian line `(V, J)`: the real two-form
`f(u, v) = -(1 / 2) tr (J ∘ R(u, v))`. On a Hermitian line `R(u, v) = f(u, v) J`
(`CovariantDerivative.IsHermitianLine.curvatureTensor_eq_lineCurvatureForm_smul`), so in complex
terms the curvature is `F_∇ = i f` and `i F_∇ = -f`. -/
def lineCurvatureForm (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (J : Π x : M, V x →L[ℝ] V x) : RoughForm I M ℝ 2 :=
  fun x ↦
    haveI := VectorBundle.finiteDimensional ℝ F V x
    (-(1 / 2 : ℝ)) • ContinuousLinearMap.compContinuousAlternatingMap
      (LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ (V x)).comp
        ((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (V x) (V x) (V x) (J x)).toLinearMap)))
      (cov.curvatureForm.val x)

variable {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The curvature form evaluates as `f(u, v) = -(1 / 2) tr (J ∘ R(u, v))`. -/
theorem lineCurvatureForm_apply (x : M) (v : Fin 2 → TangentSpace I x) :
    cov.lineCurvatureForm J x v = -(1 / 2) * LinearMap.trace ℝ (V x)
      ((J x).toLinearMap ∘ₗ cov.curvatureTensor x (v 0) (v 1)) := by
  simp only [lineCurvatureForm, smul_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, smul_eq_mul]
  congr 2
  ext w
  simp

namespace IsHermitianLine

/-- If the curvature at `x` on `u, v` is `c J`, then the curvature form there is `c`. -/
theorem lineCurvatureForm_apply_eq (hL : cov.IsHermitianLine J) {x : M} {a b : TangentSpace I x}
    {c : ℝ} (h : ∀ w, cov.curvatureTensor x a b w = c • J x w) :
    cov.lineCurvatureForm J x ![a, b] = c := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have : (J x).toLinearMap ∘ₗ cov.curvatureTensor x a b = (-c) • LinearMap.id := by
    ext w
    simp [h, hL.apply_apply]
  rw [lineCurvatureForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    this, map_smul, LinearMap.trace_id, hL.finrank_fiber]
  simp
  ring

/-- **The curvature near a unit section.** On an open set `U` where a smooth section `u` has unit
length, the curvature of a Hermitian line is `R(a, b) = dθ(a, b) J`, where `θ = ⟪J u, ∇u⟫` is the
phase form of `u`: the connection adapted to `u` makes `u` and `J u` parallel on `U`, so it is
flat there, and it differs from `∇` by `θ ⊗ J`. -/
theorem curvatureTensor_eq_mextDeriv_smul (hL : cov.IsHermitianLine J)
    {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) {U : Set M} (hU : IsOpen U)
    (hu₁ : ∀ y ∈ U, ‖u y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v)
    {x : M} (hx : x ∈ U) (a b : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x a b w = mextDeriv θ.val x ![a, b] • J x w := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) (-θ) hL.contMDiff
  have hadapt : cov.unitSectionConnection J u = cov.addOneForm (smulRightOneForm (-θ) J) :=
    cov.unitSectionConnection_eq_addOneForm_smulRightOneForm J u θ hθ
  have hud {y : M} : MDiffAt (T% u) y := hu.mdifferentiableAt (by simp)
  have hJu : CMDiff ∞ (T% (fun y ↦ J y (u y))) := hL.contMDiff.clm_bundle_apply hu
  -- The section `u` is parallel on `U` for the adapted connection.
  have hpar : ∀ y ∈ U, cov.addOneForm (smulRightOneForm (-θ) J) u y = 0 := by
    intro y hy
    ext v
    rw [← hadapt]
    have h₁ := inner_unitSectionConnection_apply_self_eq_zero J u hL.isMetricCompatible
      (hL.inner_apply_left y) hud
      (eventually_of_mem (hU.mem_nhds hy) hu₁) v
    have h₂ := cov.inner_unitSectionConnection_apply_self_apply_eq_zero J u
      (by rw [hL.norm_apply, hu₁ y hy]) v
    rw [(J y).eq_inner_smul_add_inner_smul (hL.finrank_fiber y)
      (hL.inner_apply_left y) (hL.apply_apply y) (hu₁ y hy) (cov.unitSectionConnection J u u y v),
      real_inner_comm, h₁, real_inner_comm, h₂]
    simp
  -- So is `J u`, since `J` is parallel.
  have hparJ : ∀ y ∈ U,
      cov.addOneForm (smulRightOneForm (-θ) J) (fun y ↦ J y (u y)) y = 0 := by
    intro y hy
    ext v
    rw [← hadapt, cov.unitSectionConnection_apply_comm J u (hL.apply_comm hud v), hadapt,
      hpar y hy]
    simp
  -- The adapted connection is flat on `U`, and its curvature differs from that of `∇` by `dθ J`.
  have hR'u := curvatureTensor_apply_eq_zero_of_cov_eq_zero
    (cov.addOneForm (smulRightOneForm (-θ) J)) hU hx hu.contMDiffOn hpar a b
  have hR'Ju := curvatureTensor_apply_eq_zero_of_cov_eq_zero
    (cov.addOneForm (smulRightOneForm (-θ) J)) hU hx hJu.contMDiffOn hparJ a b
  rw [cov.curvatureTensor_addOneForm_smulRightOneForm (-θ) hL.contMDiff hu
    (fun v ↦ hL.apply_comm hud v) a b] at hR'u
  rw [cov.curvatureTensor_addOneForm_smulRightOneForm (-θ) hL.contMDiff hJu
    (fun v ↦ hL.apply_comm (hJu.mdifferentiableAt (by simp)) v) a b] at hR'Ju
  simp only [Submodule.coe_neg, mextDeriv_neg, Pi.neg_apply, neg_apply, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at hR'u hR'Ju
  rw [(J x).eq_inner_smul_add_inner_smul (hL.finrank_fiber x)
    (hL.inner_apply_left x) (hL.apply_apply x) (hu₁ x hx) w]
  simp only [map_add, map_smul, hR'u, hR'Ju]
  module

/-- On the open set where a section `u` has unit length, the curvature form is the exterior
derivative of the phase form of `u`. -/
theorem lineCurvatureForm_eq_mextDeriv (hL : cov.IsHermitianLine J)
    {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) {U : Set M} (hU : IsOpen U)
    (hu₁ : ∀ y ∈ U, ‖u y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v)
    {x : M} (hx : x ∈ U) : cov.lineCurvatureForm J x = mextDeriv θ.val x := by
  ext v
  have hv : v = ![v 0, v 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  exact hL.lineCurvatureForm_apply_eq fun w ↦
    hL.curvatureTensor_eq_mextDeriv_smul hu hU hu₁ θ hθ hx (v 0) (v 1) w

end IsHermitianLine

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Near every point, a Hermitian line has a smooth section of unit length. -/
private theorem IsHermitianLine.exists_unit_section (hL : cov.IsHermitianLine J) (x : M) :
    ∃ u : Π x : M, V x, CMDiff ∞ (T% u) ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖u y‖ = 1 := by
  have : Nontrivial (V x) := Module.nontrivial_of_finrank_pos (by rw [hL.finrank_fiber]; norm_num)
  obtain ⟨w, hw⟩ := exists_ne (0 : V x)
  obtain ⟨e, he, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I F ∞ w
  have hpos : 0 < ‖e x‖ ^ 2 := by positivity
  have hs : Continuous fun y ↦ ‖e y‖ ^ 2 := by
    have : CMDiff ∞ (fun y ↦ ‖e y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using he.inner_bundle he
    exact this.continuous
  refine ⟨_, contMDiff_unitScale_smul (a := ‖e x‖ ^ 2 / 4) (by positivity) he,
    {y | ‖e x‖ ^ 2 / 2 < ‖e y‖ ^ 2}, isOpen_lt continuous_const hs, by simp; linarith,
    fun y hy ↦ norm_unitScale_smul (by positivity) (by simp only [mem_ofPred_eq] at hy; linarith)⟩

namespace IsHermitianLine

/-- **The curvature of a Hermitian line is a scalar two-form times `J`**:
`R(u, v) w = f(u, v) J w`, where `f` is the curvature form. -/
theorem curvatureTensor_eq_lineCurvatureForm_smul (hL : cov.IsHermitianLine J) (x : M)
    (a b : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x a b w = cov.lineCurvatureForm J x ![a, b] • J x w := by
  obtain ⟨u, hu, U, hU, hx, hu₁⟩ := hL.exists_unit_section x
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  rw [hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hx]
  exact hL.curvatureTensor_eq_mextDeriv_smul hu hU hu₁ θ hθ hx a b w

/-- **The curvature form is locally exact**: near every point it is the exterior derivative of a
smooth one-form, the phase form of a local unit section. -/
theorem exists_eventuallyEq_mextDeriv (hL : cov.IsHermitianLine J) (x : M) :
    ∃ θ : SmoothForm I M ℝ 1, ∀ᶠ y in 𝓝 x, cov.lineCurvatureForm J y = mextDeriv θ.val y := by
  obtain ⟨u, hu, U, hU, hx, hu₁⟩ := hL.exists_unit_section x
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  exact ⟨θ, eventually_of_mem (hU.mem_nhds hx) fun y hy ↦
    hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hy⟩

/-- **The curvature form of a Hermitian line is smooth.** -/
theorem isSmoothForm_lineCurvatureForm (hL : cov.IsHermitianLine J) :
    IsSmoothForm I ∞ (cov.lineCurvatureForm J) := by
  rw [isSmoothForm_def]
  intro x
  obtain ⟨θ, hθ⟩ := hL.exists_eventuallyEq_mextDeriv x
  exact ContMDiffAt.congr_of_eventuallyEq
    ((isSmoothForm_mextDeriv θ.isSmoothForm (n := ∞) (by simp)).contMDiff x)
    (hθ.mono fun y hy ↦ by simp only [hy])

/-- **The curvature form of a Hermitian line is closed.** -/
theorem mextDeriv_lineCurvatureForm (hL : cov.IsHermitianLine J) :
    mextDeriv (cov.lineCurvatureForm J) = 0 := by
  funext x
  obtain ⟨θ, hθ⟩ := hL.exists_eventuallyEq_mextDeriv x
  rw [mextDeriv_congr_of_eventuallyEq hθ, SmoothForm.mextDeriv_mextDeriv, Pi.zero_apply]

end IsHermitianLine

omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I] in
/-- **The cutoff phase form is smooth**, for a smooth section and a smooth cutoff vanishing near
`0`. -/
theorem isSmoothForm_cutoffPhaseForm
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : IsSmoothForm I ∞ (cov.cutoffPhaseForm J χ α) := by
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J α hJ hα
  have hg : ContDiff ℝ ∞ fun t ↦ χ t / t := by
    refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases eq_or_ne t 0 with rfl | ht
    · exact contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        (hχ₀.mono fun s hs ↦ by simp [hs])
    · exact hχ.contDiffAt.div contDiffAt_id ht
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hα.inner_bundle hα
  have h : cov.cutoffPhaseForm J χ α = fun x ↦ (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) • θ.val x := by
    funext x
    ext v
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    rw [cutoffPhaseForm_apply, smul_apply, hv, hθ, smul_eq_mul]
    rfl
  rw [h]
  exact θ.isSmoothForm.fun_smul (hg.comp_contMDiff hs)

/-- The **cutoff current** `Θ = i F_∇ + d(χ(|α|²) τ)` of a section `α` of a Hermitian line, where
`i F_∇ = -f` for the curvature form `f` (`CovariantDerivative.lineCurvatureForm`). It differs from
`-f` by an exact form, and for a cutoff `χ` equal to `1` above `c` it is supported where
`|α|² ≤ c` (`CovariantDerivative.IsHermitianLine.tsupport_cutoffCurrent_subset`). -/
def cutoffCurrent (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    (J : Π x : M, V x →L[ℝ] V x) (χ : ℝ → ℝ) (α : Π x : M, V x) : RoughForm I M ℝ 2 :=
  mextDeriv (cov.cutoffPhaseForm J χ α) - cov.lineCurvatureForm J

omit [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The cutoff current is `d(χ(|α|²) τ) - f`. -/
theorem cutoffCurrent_apply (χ : ℝ → ℝ) (α : Π x : M, V x) (x : M) :
    cov.cutoffCurrent J χ α x =
      mextDeriv (cov.cutoffPhaseForm J χ α) x - cov.lineCurvatureForm J x :=
  (rfl)

namespace IsHermitianLine

/-- **The cutoff current is smooth.** -/
theorem isSmoothForm_cutoffCurrent (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    IsSmoothForm I ∞ (cov.cutoffCurrent J χ α) := by
  rw [cutoffCurrent, sub_eq_add_neg]
  exact (isSmoothForm_mextDeriv (isSmoothForm_cutoffPhaseForm hL.contMDiff hα hχ hχ₀)
    (by simp)).add hL.isSmoothForm_lineCurvatureForm.neg

/-- **The cutoff current is closed.** -/
theorem mextDeriv_cutoffCurrent (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    mextDeriv (cov.cutoffCurrent J χ α) = 0 := by
  have hτ := isSmoothForm_cutoffPhaseForm (cov := cov) hL.contMDiff hα hχ hχ₀
  have hdτ : IsSmoothForm I 1 (mextDeriv (cov.cutoffPhaseForm J χ α)) :=
    isSmoothForm_mextDeriv hτ (by simp)
  have hf : IsSmoothForm I 1 (-cov.lineCurvatureForm J) :=
    hL.isSmoothForm_lineCurvatureForm.neg.of_le (by simp)
  rw [cutoffCurrent, sub_eq_add_neg, hdτ.mextDeriv_add hf, mextDeriv_neg,
    hL.mextDeriv_lineCurvatureForm, TauCeti.mextDeriv_mextDeriv _
      ((isSmoothBundleForm_def _ _).mpr (hτ.of_le (m := 2) (by simp)).contMDiff)]
  simp

/-- **The cutoff current vanishes where `χ = 1`**: at a point `x` with `α x ≠ 0` where `χ` is `1`
near `|α x|²`, the cutoff phase form is near `x` the phase form of the unit section `α / |α|`, whose
exterior derivative is the curvature form. -/
theorem cutoffCurrent_eq_zero (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {x : M} (hx : α x ≠ 0) (hχ : χ =ᶠ[𝓝 (‖α x‖ ^ 2)] 1) :
    cov.cutoffCurrent J χ α x = 0 := by
  set a := ‖α x‖ ^ 2 / 4 with ha_def
  have ha : 0 < a := by positivity
  have hs : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hα.inner_bundle hα
  set u := (fun y ↦ unitScale a (‖α y‖ ^ 2)) • α with hu_def
  have hu : CMDiff ∞ (T% u) := contMDiff_unitScale_smul ha hα
  set U := {y | 2 * a < ‖α y‖ ^ 2} with hU_def
  have hU : IsOpen U := isOpen_lt continuous_const hs.continuous
  have hxU : x ∈ U := by simp only [hU_def, mem_ofPred_eq, ha_def]; linarith
  have hu₁ : ∀ y ∈ U, ‖u y‖ = 1 := fun y hy ↦ norm_unitScale_smul ha (le_of_lt hy)
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  -- Near `x`, the cutoff phase form is the phase form `⟪J α, ∇α⟫ / |α|²` of `u`.
  have hτ : ∀ᶠ y in 𝓝 x, cov.cutoffPhaseForm J χ α y = θ.val y := by
    filter_upwards [hU.mem_nhds hxU, hs.continuous.continuousAt.eventually hχ] with y hy hχy
    ext v
    have hv : v = ![v 0] := by
      ext i
      fin_cases i
      rfl
    have hg : MDiffAt (fun y ↦ unitScale a (‖α y‖ ^ 2)) y :=
      ((contDiff_unitScale ha).comp_contMDiff hs).mdifferentiableAt (by simp)
    rw [cutoffPhaseForm_apply, hv, hθ, hu_def, phaseForm_smul cov J α (hL.inner_apply_left y) hg
      (hα.mdifferentiableAt (by simp)), unitScale_of_le ha (le_of_lt hy), smul_apply,
      Matrix.cons_val_zero, show χ (‖α y‖ ^ 2) = 1 from hχy, inv_pow,
      Real.sq_sqrt (sq_nonneg _), smul_eq_mul]
    ring
  rw [cutoffCurrent_apply, mextDeriv_congr_of_eventuallyEq hτ,
    hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hxU, sub_self]

/-- **Support of the cutoff current.** If `χ = 1` on `(c, ∞)` with `c ≥ 0`, the cutoff current is
supported in `{|α|² ≤ c}`. -/
theorem tsupport_cutoffCurrent_subset (hL : cov.IsHermitianLine J) {α : Π x : M, V x}
    (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hχ : EqOn χ 1 (Ioi c)) :
    tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ) (cov.cutoffCurrent J χ α) ⊆ {x | ‖α x‖ ^ 2 ≤ c} := by
  have hs : Continuous fun y ↦ ‖α y‖ ^ 2 := by
    have : CMDiff ∞ (fun y ↦ ‖α y‖ ^ 2) := by
      simpa only [real_inner_self_eq_norm_sq] using hα.inner_bundle hα
    exact this.continuous
  refine closure_minimal (fun x hx ↦ ?_) (isClosed_le hs continuous_const)
  by_contra hlt
  have hlt : c < ‖α x‖ ^ 2 := not_le.1 hlt
  have h₀ : α x ≠ 0 := by
    rintro h
    rw [h, norm_zero] at hlt
    simp at hlt
    exact hlt.not_ge hc
  exact hx (hL.cutoffCurrent_eq_zero hα h₀ (eventuallyEq_of_mem (Ioi_mem_nhds hlt) hχ))

end IsHermitianLine

end Curvature

end CovariantDerivative
