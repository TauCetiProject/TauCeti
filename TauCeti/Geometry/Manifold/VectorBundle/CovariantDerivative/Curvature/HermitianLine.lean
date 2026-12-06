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
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection

/-!
# The curvature form of a Hermitian line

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

**Change of unit section.** If `e` and `u` are sections of unit length and `u = z₀ e + z₁ J e`,
their phase forms differ by the angle form of `(z₀, z₁)`: `θ_u = θ_e + z₀ dz₁ - z₁ dz₀`
(`CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a symplectic four-manifold
to pseudoholomorphic curves, `V` is the twisting line `E` and `i F_∇ = -f` is compared with the
current of the limiting curve through the cutoff current built from `f`, which lives in
`TauCeti/Analysis/PDE/SeibergWitten/Bundle/CutoffCurrent.lean`.

## Main definitions

* `CovariantDerivative.IsHermitianLine`: a unitary connection on a Hermitian line.
* `CovariantDerivative.lineCurvatureForm`: the real curvature form `f`, with `R = f J`.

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
theorem norm_apply (hL : cov.IsHermitianLine J) (x : M) (a : V x) : ‖J x a‖ = ‖a‖ :=
  norm_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x) a

/-- In a fibre of a Hermitian line, the coordinates of `w` in the orthonormal frame `(a, J a)` of
a unit vector `a` satisfy `⟪a, w⟫² + ⟪J a, w⟫² = ‖w‖²`. -/
theorem inner_sq_add_inner_apply_sq_eq_norm_sq (hL : cov.IsHermitianLine J) {x : M} {a : V x}
    (ha : ‖a‖ = 1) (w : V x) : inner ℝ a w ^ 2 + inner ℝ (J x a) w ^ 2 = ‖w‖ ^ 2 := by
  have h := (orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x)
    (hL.apply_apply x) ha).eq_inner_smul_add_inner_smul (hL.finrank_fiber x) w
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => arg 3; rw [h]
  simp only [inner_add_right, inner_smul_right]
  rw [real_inner_comm a w, real_inner_comm (J x a) w]
  ring

/-- **The phase form under a change of unit section.** Let `e` and `u` be sections of a
Hermitian line, differentiable at `x`, with `e` of length one near `x` and `u` of length one at
`x`. Write `u = z₀ e + z₁ J e` with `z₀ = ⟪e, u⟫` and `z₁ = ⟪J e, u⟫`. Then the phase forms differ
by the angle form of `(z₀, z₁)`: `θ_u = θ_e + z₀ dz₁ - z₁ dz₀` at `x`. -/
theorem phaseForm_apply_eq_add (hL : cov.IsHermitianLine J) {e u : Π x : M, V x} {x : M}
    (he : MDiffAt (T% e) x) (hu : MDiffAt (T% u) x) (he₁ : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1)
    (hu₁ : ‖u x‖ = 1) (v : TangentSpace I x) :
    cov.phaseForm J u x v = cov.phaseForm J e x v +
      (inner ℝ (e x) (u x) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (J y (e y)) (u y)) x ![v] -
        inner ℝ (J x (e x)) (u x) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (e y) (u y)) x ![v]) := by
  set z₀ : M → ℝ := fun y ↦ inner ℝ (e y) (u y)
  set z₁ : M → ℝ := fun y ↦ inner ℝ (J y (e y)) (u y)
  have hJe : MDiffAt (T% (fun y ↦ J y (e y))) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply he
  have hz₀ : MDiffAt z₀ x := he.inner_bundle hu
  have hz₁ : MDiffAt z₁ x := hJe.inner_bundle hu
  -- Near `x`, `(e, J e)` is an orthonormal frame, so `u = z₀ e + z₁ J e`.
  have hframe : ∀ᶠ y in 𝓝 x, u y = (z₀ • e + z₁ • fun y ↦ J y (e y)) y := by
    filter_upwards [he₁] with y hy
    exact (orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left y)
      (hL.apply_apply y) hy).eq_inner_smul_add_inner_smul (hL.finrank_fiber y) (u y)
  have hcov := cov.isCovariantDerivativeOnUniv
  have hcu : cov u x v = (z₀ x • cov e x v + d% z₀ x v • e x) +
      (z₁ x • J x (cov e x v) + d% z₁ x v • J x (e x)) := by
    rw [hcov.congr_of_eventuallyEq_of_mem hu hframe, hcov.add (hz₀.smul_section he)
      (hz₁.smul_section hJe), add_apply, hcov.leibniz_apply he hz₀,
      hcov.leibniz_apply hJe hz₁, hL.apply_comm he]
  have he1 : ‖e x‖ = 1 := he₁.self_of_nhds
  have hee : inner ℝ (e x) (e x) = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have hJeJe : inner ℝ (J x (e x)) (J x (e x)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hL.norm_apply, he1]; norm_num
  have hJee : inner ℝ (J x (e x)) (e x) = (0 : ℝ) :=
    TauCeti.inner_apply_self_eq_zero_of_skew (hL.inner_apply_left x) (e x)
  have heJe : inner ℝ (e x) (J x (e x)) = (0 : ℝ) := by rw [real_inner_comm, hJee]
  have hde : inner ℝ (e x) (cov e x v) = (0 : ℝ) := by
    have h := hL.isMetricCompatible.inner_apply_self_eq_zero_of_eventuallyEq_const he (c := 1)
      (he₁.mono fun y hy ↦ by simp [hy]) v
    rwa [real_inner_comm]
  have hJeJde : inner ℝ (J x (e x)) (J x (cov e x v)) = (0 : ℝ) := by
    rw [hL.inner_apply_left, hL.apply_apply, inner_neg_right, hde]
    norm_num
  have heJde : inner ℝ (e x) (J x (cov e x v)) = -cov.phaseForm J e x v := by
    rw [phaseForm_apply, hL.inner_apply_left, neg_neg]
  have hJu : J x (u x) = z₀ x • J x (e x) - z₁ x • e x := by
    rw [hframe.self_of_nhds]
    simp [map_add, map_smul, hL.apply_apply, sub_eq_add_neg]
  have hz : z₀ x ^ 2 + z₁ x ^ 2 = 1 := by
    rw [hL.inner_sq_add_inner_apply_sq_eq_norm_sq he1, hu₁, one_pow]
  have hd (z : M → ℝ) : d% z x v = mextDeriv (RoughForm.ofFunction I z) x ![v] :=
    (mextDeriv_ofFunction_apply z x v).symm
  rw [phaseForm_apply, hJu, hcu, hd z₀, hd z₁]
  simp only [inner_add_right, inner_sub_left, inner_smul_left, inner_smul_right, hee, hJeJe,
    hJee, heJe, hde, hJeJde, heJde, RCLike.conj_to_real, phaseForm_apply]
  linear_combination (inner ℝ (J x (e x)) (cov e x v)) * hz

end IsHermitianLine

end Structure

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

/-- If the curvature at `x` on `a, b` is `c J`, then the curvature form evaluated on `a, b` is
`c`. -/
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
phase form of `u`. -/
theorem curvatureTensor_eq_mextDeriv_smul (hL : cov.IsHermitianLine J)
    {u : Π x : M, V x} (hu : CMDiff ∞ (T% u)) {U : Set M} (hU : IsOpen U)
    (hu₁ : ∀ y ∈ U, ‖u y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v)
    {x : M} (hx : x ∈ U) (a b : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x a b w = mextDeriv θ.val x ![a, b] • J x w := by
  -- The connection adapted to `u` makes `u` and `J u` parallel on `U`, so it is flat there, and it
  -- differs from `∇` by `θ ⊗ J`.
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
    rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left y) (hL.apply_apply y)
      (hu₁ y hy)).eq_inner_smul_add_inner_smul (hL.finrank_fiber y)
      (cov.unitSectionConnection J u u y v),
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
  rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x)
    (hu₁ x hx)).eq_inner_smul_add_inner_smul (hL.finrank_fiber x) w]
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
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [← hv]
  exact hL.lineCurvatureForm_apply_eq fun w ↦
    hL.curvatureTensor_eq_mextDeriv_smul hu hU hu₁ θ hθ hx (v 0) (v 1) w

/-- Near every point a Hermitian line has a smooth section of unit length, together with a smooth
one-form representing its phase form. -/
private theorem exists_unitSection_phaseForm (hL : cov.IsHermitianLine J) (x : M) :
    ∃ u : Π x : M, V x, CMDiff ∞ (T% u) ∧ ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ‖u y‖ = 1) ∧ ∃ θ : SmoothForm I M ℝ 1,
        ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J u x v := by
  obtain ⟨u, hu, U, hU, hx, hu₁⟩ := VectorBundle.exists_contMDiff_section_norm_eq_one I F V
    (by rw [hL.finrank_eq_two]; norm_num) x
  exact ⟨u, hu, U, hU, hx, hu₁, cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu⟩

/-- **The curvature of a Hermitian line is a scalar two-form times `J`**:
`R(u, v) w = f(u, v) J w`, where `f` is the curvature form. -/
theorem curvatureTensor_eq_lineCurvatureForm_smul (hL : cov.IsHermitianLine J) (x : M)
    (a b : TangentSpace I x) (w : V x) :
    cov.curvatureTensor x a b w = cov.lineCurvatureForm J x ![a, b] • J x w := by
  obtain ⟨u, hu, U, hU, hx, hu₁, θ, hθ⟩ := hL.exists_unitSection_phaseForm x
  rw [hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hx]
  exact hL.curvatureTensor_eq_mextDeriv_smul hu hU hu₁ θ hθ hx a b w

/-- **The curvature form is locally exact**: near every point it is the exterior derivative of a
smooth one-form, the phase form of a local unit section. -/
theorem exists_eventuallyEq_mextDeriv (hL : cov.IsHermitianLine J) (x : M) :
    ∃ θ : SmoothForm I M ℝ 1, ∀ᶠ y in 𝓝 x, cov.lineCurvatureForm J y = mextDeriv θ.val y := by
  obtain ⟨u, hu, U, hU, hx, hu₁, θ, hθ⟩ := hL.exists_unitSection_phaseForm x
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

end Curvature

end CovariantDerivative
