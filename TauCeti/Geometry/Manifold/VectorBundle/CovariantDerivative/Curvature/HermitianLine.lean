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
In rank two, every metric connection preserves a smooth skew-adjoint complex structure
(`CovariantDerivative.IsMetricCompatible.isHermitianLine`). In particular, every twist
`∇ + θ ⊗ J` of a unitary connection by a smooth real one-form `θ` is again unitary
(`CovariantDerivative.IsHermitianLine.addOneForm_smulRightOneForm`).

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

**Changing the connection.** Two unitary connections `∇'` and `∇` on `(V, J)` differ by a tensor
`(∇' - ∇)_v` commuting with `J` and skew-adjoint, hence a multiple of `J`: `∇' = ∇ + θ ⊗ J` on
differentiable sections (`CovariantDerivative.IsHermitianLine.apply_eq_add_lineDifferenceForm_smul`)
for the smooth one-form `θ(v) = -(1 / 2) tr (J ∘ (∇' - ∇)_v)`
(`CovariantDerivative.lineDifferenceForm`,
`CovariantDerivative.IsHermitianLine.isSmoothForm_lineDifferenceForm`). Near a point with a unit
section `u`, `θ` is the difference of the phase forms of `u` for the two connections, so the
curvature forms differ by an exact form, `f_∇' = f_∇ + dθ`
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). For a given smooth
one-form `θ` this is
`CovariantDerivative.IsHermitianLine.lineCurvatureForm_addOneForm_smulRightOneForm`.

**Change of unit section.** If `e` and `u` are sections of unit length and `u = z₀ e + z₁ J e`,
their phase forms differ by the angle form of `(z₀, z₁)`: `θ_u = θ_e + z₀ dz₁ - z₁ dz₀`
(`CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add`).

**The connection adapted to a section.** Where a section `α` has no zero, the connection `∇'`
adapted to `α / |α|` (`CovariantDerivative.unitSectionConnection`) is the unitary connection for
which `α / |α|` is parallel
(`CovariantDerivative.IsHermitianLine.unitSectionConnection_apply_self_eq_zero`), and it differs
from `∇` by at most `|∇α| / |α|`
(`CovariantDerivative.IsHermitianLine.norm_sub_unitSectionConnection_inv_norm_smul_apply_le`).

In Taubes's passage from solutions of the Seiberg–Witten equations on a symplectic four-manifold
to pseudoholomorphic curves, `V` is the twisting line `E` and `i F_∇ = -f` is compared with the
current of the limiting curve through the cutoff current built from `f`, which lives in
`TauCeti/Analysis/PDE/SeibergWitten/Bundle/CutoffCurrent.lean`.

## Main definitions

* `CovariantDerivative.IsHermitianLine`: a unitary connection on a Hermitian line.
* `CovariantDerivative.lineCurvatureForm`: the real curvature form `f`, with `R = f J`.
* `CovariantDerivative.lineDifferenceForm`: the one-form `θ` with `∇' = ∇ + θ ⊗ J`.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience,
  1963, Chapter II, §5 (the structure equation of a connection).
-/

public section

open Bundle FiberBundle Filter Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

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
  (VectorBundle.finrank_eq ℝ F V x).trans hL.finrank_eq_two

/-- Multiplication by `J` is an isometry. -/
theorem norm_apply (hL : cov.IsHermitianLine J) (x : M) (a : V x) : ‖J x a‖ = ‖a‖ :=
  norm_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x) a

/-- In a fibre of a Hermitian line, the coordinates of `w` in the orthonormal frame `(a, J a)` of
a unit vector `a` satisfy `⟪a, w⟫² + ⟪J a, w⟫² = ‖w‖²`. -/
theorem inner_sq_add_inner_apply_sq_eq_norm_sq (hL : cov.IsHermitianLine J) {x : M} {a : V x}
    (ha : ‖a‖ = 1) (w : V x) : inner ℝ a w ^ 2 + inner ℝ (J x a) w ^ 2 = ‖w‖ ^ 2 :=
  (orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x)
    ha).inner_sq_add_inner_sq_eq_norm_sq (hL.finrank_fiber x) w

/-- In a fibre of a Hermitian line, `⟪a, w⟫² + ⟪J a, w⟫² = ‖a‖² ‖w‖²` for every `a`: the version
of `CovariantDerivative.IsHermitianLine.inner_sq_add_inner_apply_sq_eq_norm_sq` without the
unit-length hypothesis. -/
theorem inner_sq_add_inner_apply_sq_eq_norm_sq_mul_norm_sq (hL : cov.IsHermitianLine J) {x : M}
    (a w : V x) : inner ℝ a w ^ 2 + inner ℝ (J x a) w ^ 2 = ‖a‖ ^ 2 * ‖w‖ ^ 2 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h := hL.inner_sq_add_inner_apply_sq_eq_norm_sq (a := ‖a‖⁻¹ • a)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) w
  rw [map_smul, real_inner_smul_left, real_inner_smul_left] at h
  rw [← h]
  field_simp

/-- **The adapted connection makes its section parallel.** On a Hermitian line, if `u` has unit
length near `x`, then `∇' u = 0` at `x` for the connection `∇'` adapted to `u`: on a line, `∇'u` is
orthogonal to everything. -/
theorem unitSectionConnection_apply_self_eq_zero (hL : cov.IsHermitianLine J) {u : Π x : M, V x}
    {x : M} (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) :
    cov.unitSectionConnection J u u x = 0 := by
  have : ContMDiffVectorBundle 1 F V I := .of_le (n := ∞) (by simp)
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  ext v
  have h₁ := inner_unitSectionConnection_apply_self_eq_zero J u hL.isMetricCompatible
    (hL.inner_apply_left x) hu hu₁ v
  have h₂ := cov.inner_unitSectionConnection_apply_self_apply_eq_zero J u
    (by rw [hL.norm_apply, hu₁.self_of_nhds]) v
  rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x)
    hu₁.self_of_nhds).eq_inner_smul_add_inner_smul (hL.finrank_fiber x)
    (cov.unitSectionConnection J u u x v), real_inner_comm, h₁, real_inner_comm, h₂]
  simp

/-- **The distance to the connection adapted to a normalized section.** On a Hermitian line, let
`α` be a section differentiable at `x` with `α x ≠ 0`, and let `∇'` be the connection adapted to
`α / |α|`. Then `|∇_v σ - ∇'_v σ| ≤ (|∇_v α| / |α|) |σ|` at `x` for every section `σ`. -/
theorem norm_sub_unitSectionConnection_inv_norm_smul_apply_le (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} {x : M} (hα : MDiffAt (T% α) x) (hx : α x ≠ 0) (σ : Π x : M, V x)
    (v : TangentSpace I x) :
    ‖cov σ x v - cov.unitSectionConnection J (fun y ↦ ‖α y‖⁻¹ • α y) σ x v‖ ≤
      ‖cov α x v‖ / ‖α x‖ * ‖σ x‖ := by
  have : IsContMDiffRiemannianBundle I 1 F V := .of_le (n := ∞) (by simp)
  have hph := DFunLike.congr_fun
    (cov.phaseForm_inv_norm_smul J α (hL.inner_apply_left x) hα hx) v
  rw [smul_apply, phaseForm_apply, phaseForm_apply] at hph
  rw [unitSectionConnection_apply, sub_sub_cancel, norm_smul, hL.norm_apply, hph, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  gcongr
  calc ‖α x‖⁻¹ ^ 2 * ‖inner ℝ (J x (α x)) (cov α x v)‖
      ≤ ‖α x‖⁻¹ ^ 2 * (‖α x‖ * ‖cov α x v‖) := by
        gcongr
        exact (norm_inner_le_norm _ _).trans_eq (by rw [hL.norm_apply])
    _ = ‖cov α x v‖ / ‖α x‖ := by field_simp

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

section Unitarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- For a metric connection on a bundle of rank two with a field `J` of skew-adjoint complex
structures, `∇_v (J u) = J ∇_v u` at a point near which the section `u` has unit length. -/
private theorem IsMetricCompatible.apply_comm_of_norm_eq_one (hcov : cov.IsMetricCompatible)
    (hF : finrank ℝ F = 2)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hskew : ∀ x (a b : V x), ⟪J x a, b⟫_ℝ = -⟪a, J x b⟫_ℝ)
    (hsq : ∀ x (a : V x), J x (J x a) = -a) {u : Π x : M, V x} {x : M}
    (hu : MDiffAt (T% u) x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (v : TangentSpace I x) :
    cov (fun y ↦ J y (u y)) x v = J x (cov u x v) := by
  have hJu : MDiffAt (T% fun y ↦ J y (u y)) x :=
    ((hJ x).mdifferentiableAt (by simp)).clm_bundle_apply hu
  have hfib : finrank ℝ (V x) = 2 := (VectorBundle.finrank_eq ℝ F V x).trans hF
  have hon := orthonormal_self_apply_of_skew_of_sq_neg_id (hskew x) (hsq x) hu₁.self_of_nhds
  have h₁ : ⟪cov u x v, u x⟫_ℝ = 0 :=
    hcov.inner_apply_self_eq_zero_of_eventuallyEq_const hu (c := 1)
      (hu₁.mono fun y hy ↦ by simp [hy]) v
  have h₂ : ⟪cov (fun y ↦ J y (u y)) x v, J x (u x)⟫_ℝ = 0 :=
    hcov.inner_apply_self_eq_zero_of_eventuallyEq_const hJu (c := 1)
      (hu₁.mono fun y hy ↦ by
        simp [norm_apply_of_skew_of_sq_neg_id (hskew y) (hsq y), hy]) v
  have h₃ : ⟪cov u x v, J x (u x)⟫_ℝ + ⟪u x, cov (fun y ↦ J y (u y)) x v⟫_ℝ = 0 :=
    hcov.inner_apply_add_inner_apply_eq_zero_of_eventuallyEq_const hu hJu (c := 0)
      (.of_forall fun y ↦ inner_self_apply_eq_zero_of_skew (hskew y) (u y)) v
  have k₁ : ⟪u x, J x (cov u x v)⟫_ℝ = -⟪J x (u x), cov u x v⟫_ℝ := by rw [hskew, neg_neg]
  have k₂ : ⟪J x (u x), J x (cov u x v)⟫_ℝ = ⟪u x, cov u x v⟫_ℝ := by
    rw [hskew, hsq, inner_neg_right, neg_neg]
  have e₁ : ⟪u x, cov (fun y ↦ J y (u y)) x v - J x (cov u x v)⟫_ℝ = 0 := by
    rw [inner_sub_right, k₁]
    linarith [real_inner_comm (J x (u x)) (cov u x v)]
  have e₂ : ⟪J x (u x), cov (fun y ↦ J y (u y)) x v - J x (cov u x v)⟫_ℝ = 0 := by
    rw [inner_sub_right, k₂]
    linarith [real_inner_comm (J x (u x)) (cov (fun y ↦ J y (u y)) x v),
      real_inner_comm (u x) (cov u x v)]
  rw [← sub_eq_zero, hon.eq_inner_smul_add_inner_smul hfib
    (cov (fun y ↦ J y (u y)) x v - J x (cov u x v)), e₁, e₂, zero_smul, zero_smul, add_zero]

/-- **A metric connection on an oriented plane bundle is unitary.** A smooth real vector bundle of
rank two with fibre inner products, a smooth field `J` of skew-adjoint complex structures and a
metric connection `∇` form a Hermitian line: `J` is parallel for `∇`. -/
theorem IsMetricCompatible.isHermitianLine (hcov : cov.IsMetricCompatible)
    (hF : finrank ℝ F = 2)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hskew : ∀ x (a b : V x), ⟪J x a, b⟫_ℝ = -⟪a, J x b⟫_ℝ)
    (hsq : ∀ x (a : V x), J x (J x a) = -a) : cov.IsHermitianLine J where
  finrank_eq_two := hF
  isMetricCompatible := hcov
  contMDiff := hJ
  inner_apply_left := hskew
  apply_apply := hsq
  hom_eq_zero x := by
    obtain ⟨e, he, U, hU, hxU, he₁⟩ :=
      VectorBundle.exists_contMDiff_section_norm_eq_one I F V (by rw [hF]; norm_num) x
    have hJd := (hJ x).mdifferentiableAt (by simp)
    have hed : MDiffAt (T% e) x := he.mdifferentiableAt (by simp)
    have hJe : MDiffAt (T% fun y ↦ J y (e y)) x := hJd.clm_bundle_apply hed
    have he₁' : ∀ᶠ y in 𝓝 x, ‖e y‖ = 1 := eventually_of_mem (hU.mem_nhds hxU) he₁
    have hJe₁ : ∀ᶠ y in 𝓝 x, ‖J y (e y)‖ = 1 := he₁'.mono fun y hy ↦
      (norm_apply_of_skew_of_sq_neg_id (hskew y) (hsq y) _).trans hy
    have hfib : finrank ℝ (V x) = 2 := (VectorBundle.finrank_eq ℝ F V x).trans hF
    have h₁ := hom_apply cov cov hJd hed
    have h₂ := hom_apply cov cov hJd hJe
    ext v w
    rw [(orthonormal_self_apply_of_skew_of_sq_neg_id (hskew x) (hsq x)
      (he₁ x hxU)).eq_inner_smul_add_inner_smul hfib w]
    simp only [map_add, map_smul, h₁, h₂,
      hcov.apply_comm_of_norm_eq_one hF hJ hskew hsq hed he₁',
      hcov.apply_comm_of_norm_eq_one hF hJ hskew hsq hJe hJe₁, sub_self, smul_zero, add_zero,
      zero_apply]

/-- **A twisted unitary connection is unitary.** If `∇` is a unitary connection on the Hermitian
line `(V, J)`, then so is `∇ + θ ⊗ J` for every smooth real one-form `θ`. -/
theorem IsHermitianLine.addOneForm_smulRightOneForm (hL : cov.IsHermitianLine J)
    (θ : SmoothForm I M ℝ 1) : (cov.addOneForm (smulRightOneForm θ J)).IsHermitianLine J :=
  (hL.isMetricCompatible.addOneForm_smulRightOneForm θ hL.inner_apply_left).isHermitianLine
    hL.finrank_eq_two hL.contMDiff hL.inner_apply_left hL.apply_apply

end Unitarity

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
  have hpar : ∀ y ∈ U, cov.addOneForm (smulRightOneForm (-θ) J) u y = 0 := fun y hy ↦ by
    rw [← hadapt]
    exact hL.unitSectionConnection_apply_self_eq_zero hud (eventually_of_mem (hU.mem_nhds hy) hu₁)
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

/-- **The curvature form of a twisted unitary connection**: `f_(∇ + θ ⊗ J) = f_∇ + dθ`. -/
theorem lineCurvatureForm_addOneForm_smulRightOneForm (hL : cov.IsHermitianLine J)
    (θ : SmoothForm I M ℝ 1) :
    haveI := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
      (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hL.contMDiff
    (cov.addOneForm (smulRightOneForm θ J)).lineCurvatureForm J =
      cov.lineCurvatureForm J + mextDeriv θ.val := by
  have := contMDiffCovariantDerivative_addOneForm_smulRightOneForm
    (inferInstance : ContMDiffCovariantDerivative cov ∞) θ hL.contMDiff
  ext x v
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [← hv]
  refine (hL.addOneForm_smulRightOneForm θ).lineCurvatureForm_apply_eq fun w ↦ ?_
  rw [curvatureTensor_addOneForm_smulRightOneForm_of_hom_eq_zero cov θ hL.contMDiff x
    (hL.hom_eq_zero x), hL.curvatureTensor_eq_lineCurvatureForm_smul, Pi.add_apply, add_apply,
    add_smul]

end IsHermitianLine

end Curvature

/-! ### The difference of two unitary connections -/

section Difference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

/-- Mathlib's derived `IsNormableSpace` instance on `TangentSpace I x` is stated with the model
space's `Module` instance instead of the tangent space's own one, so instance search never finds
it; restate it against the tangent space's structure, for flipping the difference tensor. -/
local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  instIsNormableSpaceTangentSpace I x

/-- The **difference form** of two connections `∇'` and `∇` on a line `(V, J)`: the real one-form
`θ(v) = -(1 / 2) tr (J ∘ (∇' - ∇)_v)`, where `(∇' - ∇)_v` is the endomorphism `w ↦ (∇' - ∇)(w, v)`
of the fibre given by the difference tensor `CovariantDerivative.difference`. For two unitary
connections on a Hermitian line, `∇' = ∇ + θ ⊗ J` on differentiable sections
(`CovariantDerivative.IsHermitianLine.apply_eq_add_lineDifferenceForm_smul`), and the curvature
forms differ by the exact form `dθ`
(`CovariantDerivative.IsHermitianLine.lineCurvatureForm_eq_add_mextDeriv`). -/
def lineDifferenceForm (cov' cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x) :
    RoughForm I M ℝ 1 :=
  fun x ↦
    haveI := VectorBundle.finiteDimensional ℝ F V x
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      ((-(1 / 2 : ℝ)) • (LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ (V x)).comp
        ((ContinuousLinearMap.coeLM ℝ).comp
          (ContinuousLinearMap.compL ℝ (V x) (V x) (V x) (J x)).toLinearMap))).comp
        (cov'.difference cov x).flip)

variable {cov' cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ F V] in
/-- The difference form evaluates as `θ(v) = -(1 / 2) tr (J ∘ D)`, where `D` is the endomorphism
`w ↦ (∇' - ∇)(w, v)` of the fibre. -/
theorem lineDifferenceForm_apply_eq_trace (x : M) (v : Fin 1 → TangentSpace I x)
    {D : V x →ₗ[ℝ] V x} (hD : ∀ w, D w = cov'.difference cov x w (v 0)) :
    cov'.lineDifferenceForm cov J x v =
      -(1 / 2) * LinearMap.trace ℝ (V x) ((J x).toLinearMap ∘ₗ D) := by
  have : D = ((cov'.difference cov x).flip (v 0)).toLinearMap := by
    ext w
    simp [hD]
  subst this
  simp only [lineDifferenceForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    ContinuousLinearMap.comp_apply, smul_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_comp, Function.comp_apply, smul_eq_mul, ContinuousLinearMap.coeLM_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.toLinearMap_comp]

namespace IsHermitianLine

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **The difference form through a unit section.** At a point where a section `u`, differentiable
there, has unit length, the difference form of two unitary connections is the difference of the
phase forms of `u`: `θ(v) = ⟪J u, ∇'_v u⟫ - ⟪J u, ∇_v u⟫`. -/
theorem lineDifferenceForm_apply_eq_phaseForm_sub (hL' : cov'.IsHermitianLine J)
    (hL : cov.IsHermitianLine J) {u : Π x : M, V x} {x : M} (hu : MDiffAt (T% u) x)
    (hu₁ : ‖u x‖ = 1) (v : TangentSpace I x) :
    cov'.lineDifferenceForm cov J x ![v] = cov'.phaseForm J u x v - cov.phaseForm J u x v := by
  have := VectorBundle.finiteDimensional ℝ F V x
  have hJu : MDiffAt (T% (fun y ↦ J y (u y))) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply hu
  -- The endomorphism `D = (∇' - ∇)_v` commutes with `J` along `u`, since `J` is parallel for both
  -- connections.
  set D : V x →ₗ[ℝ] V x := ((cov'.difference cov x).flip v).toLinearMap with hDdef
  have hDw (w : V x) : D w = cov'.difference cov x w v := by simp [hDdef]
  have hD : D (u x) = cov' u x v - cov u x v := by
    rw [hDw, difference_apply cov' cov hu, sub_apply]
  have hDJ : D (J x (u x)) = J x (D (u x)) := by
    rw [hDw, difference_apply cov' cov hJu, sub_apply, hL'.apply_comm hu,
      hL.apply_comm hu, hD, map_sub]
  -- In the orthonormal frame `(u, J u)`,
  -- `tr (J ∘ D) = ⟪u, J D u⟫ + ⟪J u, J J D u⟫ = -2 ⟪J u, D u⟫`.
  rw [lineDifferenceForm_apply_eq_trace x ![v] (fun w ↦ hDw w),
    (orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x) (hL.apply_apply x)
      hu₁).trace_eq_inner_add_inner (hL.finrank_fiber x)]
  have h₁ : inner ℝ (u x) (J x (D (u x))) = -inner ℝ (J x (u x)) (D (u x)) := by
    rw [hL.inner_apply_left, neg_neg]
  simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    Function.comp_apply, hDJ, hL.apply_apply, inner_neg_right, h₁, phaseForm_apply, ← hD,
    ← inner_sub_right]
  ring

/-- **Unitary connections differ by a scalar one-form times `J`.** For two unitary connections
`∇'` and `∇` on a Hermitian line, `∇'_v σ = ∇_v σ + θ(v) J σ` for every section `σ` differentiable
at the base point, where `θ` is their difference form. -/
theorem apply_eq_add_lineDifferenceForm_smul (hL' : cov'.IsHermitianLine J)
    (hL : cov.IsHermitianLine J) {σ : Π x : M, V x} {x : M} (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    cov' σ x v = cov σ x v + cov'.lineDifferenceForm cov J x ![v] • J x (σ x) := by
  obtain ⟨u, hu, U, hU, hx, hu₁⟩ := VectorBundle.exists_contMDiff_section_norm_eq_one I F V
    (by rw [hL.finrank_eq_two]; norm_num) x
  have hud : MDiffAt (T% u) x := hu.mdifferentiableAt (by simp)
  have hJu : MDiffAt (T% (fun y ↦ J y (u y))) x :=
    ((hL.contMDiff x).mdifferentiableAt (by simp)).clm_bundle_apply hud
  have hon := orthonormal_self_apply_of_skew_of_sq_neg_id (hL.inner_apply_left x)
    (hL.apply_apply x) (hu₁ x hx)
  -- Both connections are metric, so `(∇' - ∇)_v u` is orthogonal to `u`; it is therefore
  -- `θ(v) J u`, and `(∇' - ∇)_v (J u) = J (∇' - ∇)_v u = -θ(v) u`.
  have hc : (fun y ↦ inner ℝ (u y) (u y)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      dsimp only
      rw [real_inner_self_eq_norm_sq, hu₁ y hy, one_pow]
  have h₀' := hL'.isMetricCompatible.inner_apply_self_eq_zero_of_eventuallyEq_const hud hc v
  have h₀ := hL.isMetricCompatible.inner_apply_self_eq_zero_of_eventuallyEq_const hud hc v
  have hθ := hL'.lineDifferenceForm_apply_eq_phaseForm_sub hL hud (hu₁ x hx) v
  rw [phaseForm_apply, phaseForm_apply] at hθ
  have hdu : cov' u x v - cov u x v = cov'.lineDifferenceForm cov J x ![v] • J x (u x) := by
    rw [hon.eq_inner_smul_add_inner_smul (hL.finrank_fiber x) (cov' u x v - cov u x v),
      inner_sub_right, real_inner_comm, h₀', real_inner_comm, h₀, hθ, inner_sub_right]
    simp
  have hdJu : cov' (fun y ↦ J y (u y)) x v - cov (fun y ↦ J y (u y)) x v =
      cov'.lineDifferenceForm cov J x ![v] • J x (J x (u x)) := by
    rw [hL'.apply_comm hud, hL.apply_comm hud, ← map_sub, hdu, map_smul]
  -- Expand `σ` in the frame `(u, J u)`, extended by the constant coefficients at `x`, and compare
  -- the two connections through the difference tensor.
  have hσx := hon.eq_inner_smul_add_inner_smul (hL.finrank_fiber x) (σ x)
  have key : cov'.difference cov x (σ x) v = cov'.lineDifferenceForm cov J x ![v] • J x (σ x) := by
    rw [hσx, map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      difference_apply cov' cov hud, difference_apply cov' cov hJu,
      sub_apply, sub_apply, hdu, hdJu]
    simp only [map_add, map_smul]
    module
  have h := difference_apply cov' cov hσ
  rw [← sub_eq_iff_eq_add', ← sub_apply, ← h, key]

/-- Near every point, the difference form of two smooth unitary connections is the difference
`θ' - θ` of the smooth phase forms of a local unit section for the two connections, whose exterior
derivatives are the two curvature forms. -/
private theorem exists_eventuallyEq_lineDifferenceForm [ContMDiffCovariantDerivative cov' ∞]
    [ContMDiffCovariantDerivative cov ∞] (hL' : cov'.IsHermitianLine J)
    (hL : cov.IsHermitianLine J) (x : M) :
    ∃ θ' θ : SmoothForm I M ℝ 1, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, cov'.lineDifferenceForm cov J y = (θ' - θ).val y) ∧
      (∀ y ∈ U, cov'.lineCurvatureForm J y = mextDeriv θ'.val y) ∧
      (∀ y ∈ U, cov.lineCurvatureForm J y = mextDeriv θ.val y) := by
  obtain ⟨u, hu, U, hU, hx, hu₁, θ, hθ⟩ := hL.exists_unitSection_phaseForm x
  obtain ⟨θ', hθ'⟩ := cov'.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  refine ⟨θ', θ, U, hU, hx, fun y hy ↦ ?_,
    fun y hy ↦ hL'.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ' hθ' hy,
    fun y hy ↦ hL.lineCurvatureForm_eq_mextDeriv hu hU hu₁ θ hθ hy⟩
  ext v
  have hv : ![v 0] = v := FinVec.etaExpand_eq v
  rw [← hv, hL'.lineDifferenceForm_apply_eq_phaseForm_sub hL (hu.mdifferentiableAt (by simp))
    (hu₁ y hy), Submodule.coe_sub, Pi.sub_apply, sub_apply, hθ', hθ]

/-- **The difference form of two unitary connections is smooth.** -/
theorem isSmoothForm_lineDifferenceForm [ContMDiffCovariantDerivative cov' ∞]
    [ContMDiffCovariantDerivative cov ∞] (hL' : cov'.IsHermitianLine J)
    (hL : cov.IsHermitianLine J) : IsSmoothForm I ∞ (cov'.lineDifferenceForm cov J) := by
  rw [isSmoothForm_def]
  intro x
  obtain ⟨θ', θ, U, hU, hx, hθ, -, -⟩ := hL'.exists_eventuallyEq_lineDifferenceForm hL x
  exact ContMDiffAt.congr_of_eventuallyEq
    ((θ' - θ).isSmoothForm.contMDiff x) (eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by
      simp only [hθ y hy])

/-- **The curvature forms of two unitary connections differ by an exact form**: `f_∇' = f_∇ + dθ`
for their difference form `θ`. So the de Rham class of the curvature form of a Hermitian line, and
every pairing of the curvature form with a compactly supported closed form on a manifold without
boundary, does not depend on the unitary connection. -/
theorem lineCurvatureForm_eq_add_mextDeriv [ContMDiffCovariantDerivative cov' ∞]
    [ContMDiffCovariantDerivative cov ∞] (hL' : cov'.IsHermitianLine J)
    (hL : cov.IsHermitianLine J) :
    cov'.lineCurvatureForm J =
      cov.lineCurvatureForm J + mextDeriv (cov'.lineDifferenceForm cov J) := by
  funext x
  obtain ⟨θ', θ, U, hU, hx, hθ, hf', hf⟩ := hL'.exists_eventuallyEq_lineDifferenceForm hL x
  have hd : mextDeriv (θ' - θ).val = mextDeriv θ'.val - mextDeriv θ.val := by
    rw [← mextDerivₗ_apply, map_sub, Submodule.coe_sub, mextDerivₗ_apply, mextDerivₗ_apply]
  rw [Pi.add_apply, mextDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hx) hθ), hd,
    hf' x hx, hf x hx, Pi.sub_apply, add_sub_cancel]

end IsHermitianLine

end Difference

end CovariantDerivative
