/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cutoff
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Winding
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.VectorBundle.UnitSection
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic

/-!
# The curvature integral of a Hermitian line over a surface and local degrees

Let `(V, J, ∇)` be a Hermitian line over an oriented boundaryless surface `M`
(`CovariantDerivative.IsHermitianLine`), with real curvature form `f`, so that `i F_∇ = -f`. This
file carries out Chern's computation of `∫ f`, the rank-one Chern–Weil integral, through the zeros
of a section.

* **Change of unit section.** If `e` and `u` are sections of unit length and
  `u = z₀ e + z₁ J e`, the phase forms `θ = ⟪J e, ∇e⟫` and `η = ⟪J u, ∇u⟫` differ by the angle form
  of `(z₀, z₁)`: `η = θ + z₀ dz₁ - z₁ dz₀`
  (`CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add`).
* **Stokes' theorem in a unit frame.** Where `e` has unit length, `f = dθ`, so
  `∫ dφ ∧ θ = -∫ φ f` for a cutoff `φ` supported there
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm`).
* **The contribution of a zero.** Around an isolated point `p` where `u` is undefined, take a unit
  frame `e` on a disc about `p` and a cutoff `ψ` equal to `1` near `p`. The two facts above and
  the cutoff integral of an angle form
  (`TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree`) give
  `∫ dψ ∧ η = -∫ ψ f - 2π deg d`, where `d` is the loop of coordinates of `u` in the frame
  `(e, J e)` along a small circle about `p`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree`).
* **The curvature integral.** On a closed surface, let `σ` be a smooth section with finitely many
  zeros, and `u = σ / ‖σ‖` off them. Away from the zeros `f = dη`, and Stokes' theorem against
  `1 - ∑ ψ_p` for cutoffs `ψ_p` at the zeros reduces `∫ f` to the contributions of the zeros, in
  which the terms `∫ ψ_p f` cancel. So
  `∫ f = -2π ∑_p deg d_p`, that is, `∫_M i F_∇ / 2π` is the sum of the local degrees of `σ`
  (`CovariantDerivative.IsHermitianLine.`
  `integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree`).
  No error term appears: the frames, cutoffs and discs at the zeros are arbitrary.

The local degree `deg d_p` is the degree of the boundary loop of `σ` in a unit frame. Its
identification with the local index of `σ` at `p`, which would identify `∑_p deg d_p` with the
Euler number `⟨e(V), [M]⟩ = c₁(V)[M]`, is not made here.

## References

* S.-S. Chern, *A simple intrinsic proof of the Gauss–Bonnet formula for closed Riemannian
  manifolds*, Ann. of Math. 45 (1944), 747–752.
* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in
  Mathematics 82, Springer, 1982, §11 (the global angular form and the Euler class).
-/

public section

open Bundle FiberBundle Filter Set TauCeti
open Metric Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}

omit [FiniteDimensional ℝ E] in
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

omit [FiniteDimensional ℝ E] in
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

variable [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ContMDiffCovariantDerivative cov ∞]

/-- **The curvature against a cutoff in a unit frame.** Let `e` be a smooth section of a
Hermitian line over an oriented boundaryless surface, of length one on an open set `U`, and let
`θ` be a smooth one-form representing its phase form. Then every compactly supported `C¹` function
`φ` with `tsupport φ ⊆ U` satisfies `∫ dφ ∧ θ = -∫ φ f`, where `f` is the curvature form. -/
theorem integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {U : Set M} (hU : IsOpen U)
    (he₁ : ∀ y ∈ U, ‖e y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J e x v) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    integralTopForm o ((mextDeriv (RoughForm.ofFunction I φ)).wedge θ.val) =
      -integralTopForm o (fun x ↦ φ x • cov.lineCurvatureForm J x) := by
  let b : Module.Basis (Fin 2) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  -- On the support of `φ` the curvature form is `dθ`.
  have heq : (fun x ↦ φ x • mextDeriv θ.val x) = fun x ↦ φ x • cov.lineCurvatureForm J x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hL.lineCurvatureForm_eq_mextDeriv he hU he₁ θ hθ (hφU hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hf : IsSmoothForm I 0 (fun x ↦ φ x • cov.lineCurvatureForm J x) := by
    rw [isSmoothForm_def]
    exact fun x ↦ (hφ.contMDiffAt.smul_section
      ((hL.isSmoothForm_lineCurvatureForm.contMDiff x).of_le (by simp))).of_le zero_le_one
  have hi := hf.integrableTopForm (hφc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_smul_subset_left _
      (show M → E [⋀^Fin 2]→L[ℝ] ℝ from cov.lineCurvatureForm J))) b
  rw [← heq]
  exact TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg o
    (fun x _ ↦ (θ.isSmoothForm.contMDiff x).of_le (by simp)) hφ hφc (heq ▸ hi)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [T2Space M] in
/-- A cutoff `ψ` equal to `1` on `g (closedBall 0 r)` and supported in `g (ball 0 b)` is locally
constant at every point of `g (ball 0 r)`. -/
private theorem eventually_eq_of_mem_ball_of_cutoff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2)))) {r b : ℝ} (hr : 0 < r)
    (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U) {ψ : M → ℝ}
    (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1) (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ball 0 r) : ∀ᶠ y in 𝓝 (g x), ψ y = ψ (g x) := by
  have hginj : InjOn g U := fun x hx y hy h ↦
    congrArg Subtype.val (hg.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) h)
  have hrU : ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ U := ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (lt_of_forall_mem_closedBall_eq_one hginj hr hbU hψr
      hψb).le).trans hbU)
  exact eventually_eq_of_mem_image_ball hg hrU (fun x hx ↦ hψr x (ball_subset_closedBall hx))
    ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [T2Space M] in
/-- Such a cutoff is `1` near `g 0`. -/
private theorem eventually_eq_one_of_cutoff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2)))) {r b : ℝ} (hr : 0 < r)
    (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U) {ψ : M → ℝ}
    (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1) (hψb : tsupport ψ ⊆ g '' ball 0 b) :
    ∀ᶠ y in 𝓝 (g 0), ψ y = 1 :=
  (eventually_eq_of_mem_ball_of_cutoff hg hr hbU hψr hψb (mem_ball_self hr)).mono fun _ hy ↦
    hy.trans (hψr 0 (mem_closedBall_self hr.le))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [T2Space M] in
/-- For such a cutoff, every point is one where `ψ` is locally constant, or a point
`g x` with `x ∈ closedBall 0 b \ {0}`. -/
private theorem eventually_eq_or_exists_of_cutoff {U : Opens (EuclideanSpace ℝ (Fin 2))}
    {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2)))) {r b : ℝ} (hr : 0 < r)
    (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U) {ψ : M → ℝ}
    (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1) (hψb : tsupport ψ ⊆ g '' ball 0 b) (y : M) :
    (∀ᶠ y' in 𝓝 y, ψ y' = ψ y) ∨
      ∃ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, x ≠ 0 ∧ g x = y := by
  by_cases hy : y ∈ tsupport ψ
  · obtain ⟨x, hx, rfl⟩ := hψb hy
    by_cases hxr : x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r
    · exact .inl (eventually_eq_of_mem_ball_of_cutoff hg hr hbU hψr hψb hxr)
    · exact .inr ⟨x, ball_subset_closedBall hx, fun hx0 ↦ hxr (hx0 ▸ mem_ball_self hr), rfl⟩
  · refine .inl ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with y' hy'
    simp [hy', image_eq_zero_of_notMem_tsupport hy]

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ContMDiffCovariantDerivative cov ∞] in
/-- Pointwise form of `CovariantDerivative.IsHermitianLine.phaseForm_apply_eq_add` against `dψ`:
where `η` and `θ` are the phase forms of `u` and of a unit frame `e`,
`dψ ∧ η = dψ ∧ θ + dψ ∧ (z₀ dz₁ - z₁ dz₀)` with `z₀ = ⟪e, u⟫` and `z₁ = ⟪J e, u⟫`. -/
private theorem wedge_apply_eq_add_wedge_angleForm (hL : cov.IsHermitianLine J) (ψ : M → ℝ)
    {e u : Π x : M, V x} {θ η : RoughForm I M ℝ 1} {y : M} (he : MDiffAt (T% e) y)
    (hu : MDiffAt (T% u) y) (he₁ : ∀ᶠ y' in 𝓝 y, ‖e y'‖ = 1) (hu₁ : ‖u y‖ = 1)
    (hθ : ∀ v : TangentSpace I y, θ y ![v] = cov.phaseForm J e y v)
    (hη : ∀ v : TangentSpace I y, η y ![v] = cov.phaseForm J u y v) :
    (mextDeriv (RoughForm.ofFunction I ψ)).wedge η y =
      (mextDeriv (RoughForm.ofFunction I ψ)).wedge θ y +
        (mextDeriv (RoughForm.ofFunction I ψ)).wedge (fun x ↦
          (fun y ↦ inner ℝ (e y) (u y)) x •
              mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (J y (e y)) (u y)) x -
            (fun y ↦ inner ℝ (J y (e y)) (u y)) x •
              mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (e y) (u y)) x) y := by
  have hη' (w : TangentSpace I y) : η y ![w] = θ y ![w] +
      (inner ℝ (e y) (u y) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (J y (e y)) (u y)) y ![w] -
        inner ℝ (J y (e y)) (u y) *
          mextDeriv (RoughForm.ofFunction I fun y ↦ inner ℝ (e y) (u y)) y ![w]) := by
    rw [hη, hθ, hL.phaseForm_apply_eq_add he hu he₁ hu₁]
  ext v
  have hv : ![v 0, v 1] = v := FinVec.etaExpand_eq v
  rw [← hv]
  simp only [add_apply, RoughForm.wedge_apply_one_one, hη', sub_apply, smul_apply, smul_eq_mul]
  ring

/-- **The contribution of a zero to the curvature integral of a Hermitian line.** Let `g` be an
oriented parametrization of a neighbourhood of a point `g 0` of an oriented boundaryless surface,
`e` a smooth section of the Hermitian line of length one near `g (closedBall 0 b)`, with smooth
phase form `θ`, and `u` a section of length one and class `C²` on `g (closedBall 0 b \ {0})`, with
phase form `η` there. Let `ψ` be a `C¹` cutoff supported in `g (ball 0 b)` and equal to `1` on
`g (closedBall 0 r)`. Then

`∫ dψ ∧ η = -∫ ψ f - 2π deg d`,

where `f` is the curvature form and `d` is the loop of coordinates `⟪e, u⟫ + i ⟪J e, u⟫` of `u`
in the frame `(e, J e)` along the circle of radius `r`. The value of `η` at `g 0` plays no
role. -/
theorem integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {U : Opens (EuclideanSpace ℝ (Fin 2))} {g : EuclideanSpace ℝ (Fin 2) → M}
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ x ∈ U, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o g x)
    {r b : ℝ} (hr : 0 < r) (hbU : closedBall (0 : EuclideanSpace ℝ (Fin 2)) b ⊆ U)
    (hg₂ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 g x)
    {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ) 1 ψ) (hψr : ∀ x ∈ closedBall 0 r, ψ (g x) = 1)
    (hψb : tsupport ψ ⊆ g '' ball 0 b)
    {e : Π x : M, V x} (he : CMDiff ∞ (T% e)) {W : Set M} (hW : IsOpen W)
    (hbW : g '' closedBall 0 b ⊆ W) (he₁ : ∀ y ∈ W, ‖e y‖ = 1) (θ : SmoothForm I M ℝ 1)
    (hθ : ∀ x (v : TangentSpace I x), θ.val x ![v] = cov.phaseForm J e x v)
    {u : Π x : M, V x}
    (hu : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, x ≠ 0 →
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% u) (g x))
    (hu₁ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, x ≠ 0 → ‖u (g x)‖ = 1)
    {η : RoughForm I M ℝ 1}
    (hη : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b, x ≠ 0 →
      ∀ v : TangentSpace I (g x), η (g x) ![v] = cov.phaseForm J u (g x) v)
    (d : C(Circle, Circle))
    (hd : ∀ (ζ : Circle) (y : M), y = g (Complex.orthonormalBasisOneI.repr (r * ζ)) →
      (d ζ : ℂ) = inner ℝ (e y) (u y) + inner ℝ (J y (e y)) (u y) * Complex.I) :
    integralTopForm o ((mextDeriv (RoughForm.ofFunction I ψ)).wedge η) =
      -integralTopForm o (fun x ↦ ψ x • cov.lineCurvatureForm J x) -
        2 * π * Circle.degree d.toBasedLoop := by
  set z₀ : M → ℝ := fun y ↦ inner ℝ (e y) (u y)
  set z₁ : M → ℝ := fun y ↦ inner ℝ (J y (e y)) (u y)
  set α : RoughForm I M ℝ 1 := fun y ↦
    z₀ y • mextDeriv (RoughForm.ofFunction I z₁) y - z₁ y • mextDeriv (RoughForm.ofFunction I z₀) y
  have hgW {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 b) : g x ∈ W :=
    hbW ⟨x, hx, rfl⟩
  have hcases := eventually_eq_or_exists_of_cutoff hg hr hbU hψr hψb
  have hz₀ (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hx0 : x ≠ 0) :
      ContMDiffAt I 𝓘(ℝ) 2 z₀ (g x) :=
    ((he (g x)).of_le (by simp)).inner_bundle (hu x hx hx0)
  have hz₁ (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hx0 : x ≠ 0) :
      ContMDiffAt I 𝓘(ℝ) 2 z₁ (g x) :=
    (((hL.contMDiff (g x)).clm_bundle_apply (he (g x))).of_le (by simp)).inner_bundle
      (hu x hx hx0)
  -- Off the points where `ψ` is locally constant, `η = θ + z₀ dz₁ - z₁ dz₀`.
  have hsplit : (mextDeriv (RoughForm.ofFunction I ψ)).wedge η =
      (mextDeriv (RoughForm.ofFunction I ψ)).wedge θ.val +
        (mextDeriv (RoughForm.ofFunction I ψ)).wedge α := by
    funext y
    rcases hcases y with hy | ⟨x, hx, hx0, rfl⟩
    · simp only [Pi.add_apply, mextDeriv_ofFunction_wedge_apply_eq_zero hy, add_zero]
    · exact wedge_apply_eq_add_wedge_angleForm hL ψ ((he (g x)).mdifferentiableAt (by simp))
        ((hu x hx hx0).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hW.mem_nhds (hgW hx)) he₁) (hu₁ x hx hx0) (hθ (g x))
        (hη x hx hx0)
  have hψc : HasCompactSupport ψ :=
    ((isCompact_closedBall 0 b).image_of_continuousOn fun x hx ↦
      (hg₂ x hx).continuousAt.continuousWithinAt).of_isClosed_subset (isClosed_tsupport ψ)
        (hψb.trans (image_mono ball_subset_closedBall))
  have hc (β : RoughForm I M ℝ 1) : IsCompact (_root_.tsupport (α := E [⋀^Fin 2]→L[ℝ] ℝ)
      ((mextDeriv (RoughForm.ofFunction I ψ)).wedge β)) :=
    hψc.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mextDeriv_ofFunction_wedge_subset ψ β)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hsθ : IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I ψ)).wedge θ.val) :=
    (IsSmoothForm.continuous_mextDeriv (isSmoothForm_ofFunction_iff.2 hψ)).wedge
      (θ.isSmoothForm.of_le (by simp))
  have hsα : IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I ψ)).wedge α) :=
    isSmoothForm_mextDeriv_ofFunction_wedge hψ fun y ↦ (hcases y).imp id
      fun ⟨x, hx, hx0, hxy⟩ ↦ hxy ▸ contMDiffAt_angleForm (hz₀ x hx hx0) (hz₁ x hx hx0)
  have hz (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) b) (hx0 : x ≠ 0) :
      z₀ (g x) ^ 2 + z₁ (g x) ^ 2 = 1 := by
    rw [hL.inner_sq_add_inner_apply_sq_eq_norm_sq (he₁ _ (hgW hx)), hu₁ x hx hx0, one_pow]
  rw [hsplit, integralTopForm_add o hsθ hsα (hc θ.val) (hc α),
    integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_smul_lineCurvatureForm o hL he hW he₁ θ hθ
      hψ hψc (hψb.trans ((image_mono ball_subset_closedBall).trans hbW)),
    integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_two_pi_mul_degree o hg ho hr hbU hg₂ hψ hψr
      hψb hz₀ hz₁ hz d fun ζ ↦ hd ζ _ rfl]
  ring

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- Near a point where a smooth section `σ` does not vanish, a one-form `η` equal there to the
phase form of `σ / ‖σ‖` is `C¹`, and its exterior derivative is the curvature form. -/
private theorem contMDiffAt_and_mextDeriv_eq_of_ne_zero (hL : cov.IsHermitianLine J)
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) {η : RoughForm I M ℝ 1}
    (hη : ∀ y, σ y ≠ 0 → ∀ v : TangentSpace I y,
      η y ![v] = cov.phaseForm J (fun y ↦ ‖σ y‖⁻¹ • σ y) y v) {x : M} (hx : σ x ≠ 0) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η y)) x ∧
      mextDeriv η x = cov.lineCurvatureForm J x := by
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ := TauCeti.VectorBundle.exists_contMDiff_eqOn_inv_norm_smul hσ hx
  obtain ⟨θ, hθ⟩ := cov.exists_smoothForm_eq_phaseForm J u hL.contMDiff hu
  have hN1 (y) (hy : y ∈ N) : ‖u y‖ = 1 := by
    rw [(hNu y hy).2]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hNu y hy).1
  have hηθ : ∀ᶠ y in 𝓝 x, η y = θ.val y := Filter.eventually_of_mem (hN.mem_nhds hxN) fun y hy ↦ by
    -- The covariant derivative at `y` only sees the section near `y`, where it is `u`.
    have hcov : cov (fun y ↦ ‖σ y‖⁻¹ • σ y) y = cov u y :=
      (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq_of_mem
        ((hu y).mdifferentiableAt (by simp))
        (Filter.eventually_of_mem (hN.mem_nhds hy) fun y' hy' ↦ (hNu y' hy').2)).symm
    ext v
    have hv : ![v 0] = v := by
      ext i
      fin_cases i
      rfl
    rw [← hv, hη y (hNu y hy).1, hθ, phaseForm_apply, phaseForm_apply, hcov, (hNu y hy).2]
  refine ⟨((θ.isSmoothForm.contMDiff x).of_le (by simp)).congr_of_eventuallyEq
    (hηθ.mono fun y hy ↦ by simp only [hy]), ?_⟩
  rw [hL.lineCurvatureForm_eq_mextDeriv hu hN hN1 θ hθ hxN, mextDeriv_congr_of_eventuallyEq hηθ]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ F] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [T2Space M] in
/-- On a compact surface, `c f` is integrable for a `C¹` function `c` and a `C¹` two-form `f`. -/
private theorem integrableTopForm_smul [IsManifold I 1 M] [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 2)) {f : RoughForm I M ℝ 2} (hf : IsSmoothForm I 1 f)
    {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ) 1 c) : IntegrableTopForm (fun x ↦ c x • f x) := by
  refine IsSmoothForm.integrableTopForm (n := 0) ?_ (isClosed_tsupport _).isCompact
    (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm))
  rw [isSmoothForm_def]
  exact fun x ↦ (hc.contMDiffAt.smul_section (hf.contMDiff x)).of_le zero_le_one

omit [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V] in
/-- **Stokes' theorem away from the zeros.** On a closed oriented surface, let `η` be a one-form
which is `C¹` off a finite set `Z`, with `dη = f` there, and let `ψ p`, `p ∈ Z`, be `C¹`
functions with `∑ ψ p = 1` near `Z` and `dψ p ∧ η` continuous. Then
`∫ (1 - ∑ ψ p) f = ∑ ∫ dψ p ∧ η`. -/
private theorem integralTopForm_one_sub_sum_smul_eq_sum [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 2)) {f : RoughForm I M ℝ 2} (hf : IsSmoothForm I 1 f)
    {Z : Finset M} {η : RoughForm I M ℝ 1}
    (hηs : ∀ x ∉ Z, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (η y)) x)
    (hdη : ∀ x ∉ Z, mextDeriv η x = f x) {ψ : M → M → ℝ} (hψ : ∀ p ∈ Z, ContMDiff I 𝓘(ℝ) 1 (ψ p))
    (hψZ : ∀ p ∈ Z, ∀ᶠ y in 𝓝 p, ∑ q ∈ Z, ψ q y = 1)
    (hsψ : ∀ p ∈ Z, IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η)) :
    integralTopForm o (fun x ↦ (1 - ∑ p ∈ Z, ψ p : M → ℝ) x • f x) =
      ∑ p ∈ Z, integralTopForm o ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η) := by
  set φ : M → ℝ := 1 - ∑ p ∈ Z, ψ p
  let b₂ : Module.Basis (Fin 2) ℝ E :=
    Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)
  have hφ : ContMDiff I 𝓘(ℝ) 1 φ := by
    refine contMDiff_const.sub ?_
    simpa only [Finset.sum_fn] using ContMDiff.sum fun p hp ↦ hψ p hp
  -- `φ` vanishes near `Z`, so its support avoids `Z`.
  have hφZ (x) (hx : x ∈ tsupport φ) : x ∉ Z := fun hxZ ↦ by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
    filter_upwards [hψZ x hxZ] with y hy
    simp [φ, Finset.sum_apply, hy]
  have hφf : (fun x ↦ φ x • mextDeriv η x) = fun x ↦ φ x • f x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [hdη x (hφZ x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hi : IntegrableTopForm (fun x ↦ φ x • mextDeriv η x) :=
    hφf ▸ integrableTopForm_smul o hf hφ
  have hstokes : integralTopForm o ((mextDeriv (RoughForm.ofFunction I φ)).wedge η) =
      -integralTopForm o (fun x ↦ φ x • mextDeriv η x) :=
    TauCeti.integralTopForm_mextDeriv_ofFunction_wedge_eq_neg o
      (fun x hx ↦ hηs x (hφZ x hx)) hφ (isClosed_tsupport φ).isCompact hi
  rw [← hφf, ← neg_neg (integralTopForm o fun x ↦ φ x • mextDeriv η x), ← hstokes,
    mextDeriv_ofFunction_one_sub_sum_wedge Z (fun p hp ↦ (hψ p hp).mdifferentiable one_ne_zero),
    ← neg_one_smul ℝ (∑ p ∈ Z, (mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η),
    integralTopForm_smul, integralTopForm_sum o _ Z fun p hp ↦
      (hsψ p hp).integrableTopForm (isClosed_tsupport _).isCompact b₂]
  ring

/-- **Chern's computation of the curvature integral of a Hermitian line over a closed surface.**
Let `σ` be a smooth section of a Hermitian line over a closed oriented surface, vanishing exactly
on a finite set `Z`, and let `η` be a one-form equal to the phase form of `σ / ‖σ‖` off `Z`. For
each zero `p`, choose the data of `CovariantDerivative.IsHermitianLine.`
`integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree`: an oriented
parametrization `g p` of a neighbourhood of `p = g p 0` meeting `Z` only in `p`, a smooth
section `e p` of unit length there with phase form `θ p`, a cutoff `ψ p` equal to `1` near `p`
and vanishing near the other zeros, and the loop `d p` of coordinates of `σ / ‖σ‖` in the frame
`(e p, J e p)` along a small circle. Then the integral of the curvature form `f` is
`-2π ∑_{p ∈ Z} deg (d p)`: the integral of `i F / 2π = -f / 2π` is the sum of the local degrees
of `σ` at its zeros. -/
theorem integralTopForm_lineCurvatureForm_eq_neg_two_pi_mul_sum_degree [CompactSpace M]
    (o : Manifold.Orientation I M (Fin 2)) (hL : cov.IsHermitianLine J)
    {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ)) {Z : Finset M} (hZ : ∀ y, σ y = 0 ↔ y ∈ Z)
    {η : RoughForm I M ℝ 1}
    (hη : ∀ y ∉ Z, ∀ v : TangentSpace I y,
      η y ![v] = cov.phaseForm J (fun y ↦ ‖σ y‖⁻¹ • σ y) y v)
    (U : M → Opens (EuclideanSpace ℝ (Fin 2))) (g : M → EuclideanSpace ℝ (Fin 2) → M)
    (hg : ∀ p ∈ Z, IsOpenEmbedding (g p ∘ ((↑) : U p → EuclideanSpace ℝ (Fin 2))))
    (ho : ∀ p ∈ Z, ∀ x ∈ U p, Manifold.Orientation.IsOrientationPreservingAt
      (Manifold.Orientation.euclideanSpace 2) o (g p) x)
    (hg0 : ∀ p ∈ Z, g p 0 = p) (r b : M → ℝ) (hr : ∀ p ∈ Z, 0 < r p)
    (hbU : ∀ p ∈ Z, closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p) ⊆ U p)
    (hg₂ : ∀ p ∈ Z, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p),
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I 2 (g p) x)
    (hgZ : ∀ p ∈ Z, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p), g p x ∈ Z → x = 0)
    (ψ : M → M → ℝ) (hψ : ∀ p ∈ Z, ContMDiff I 𝓘(ℝ) 1 (ψ p))
    (hψr : ∀ p ∈ Z, ∀ x ∈ closedBall 0 (r p), ψ p (g p x) = 1)
    (hψb : ∀ p ∈ Z, tsupport (ψ p) ⊆ g p '' ball 0 (b p))
    (hψZ : ∀ p ∈ Z, ∀ q ∈ Z, q ≠ p → q ∉ tsupport (ψ p))
    (e : M → Π x : M, V x) (he : ∀ p ∈ Z, CMDiff ∞ (T% (e p))) (W : M → Set M)
    (hW : ∀ p ∈ Z, IsOpen (W p)) (hbW : ∀ p ∈ Z, g p '' closedBall 0 (b p) ⊆ W p)
    (he₁ : ∀ p ∈ Z, ∀ y ∈ W p, ‖e p y‖ = 1) (θ : M → SmoothForm I M ℝ 1)
    (hθ : ∀ p ∈ Z, ∀ x (v : TangentSpace I x), (θ p).val x ![v] = cov.phaseForm J (e p) x v)
    (d : M → C(Circle, Circle))
    (hd : ∀ p ∈ Z, ∀ (ζ : Circle) (y : M),
      y = g p (Complex.orthonormalBasisOneI.repr (r p * ζ)) →
        (d p ζ : ℂ) = inner ℝ (e p y) (‖σ y‖⁻¹ • σ y) +
          inner ℝ (J y (e p y)) (‖σ y‖⁻¹ • σ y) * Complex.I) :
    integralTopForm o (cov.lineCurvatureForm J) =
      -(2 * π * ∑ p ∈ Z, (Circle.degree (d p).toBasedLoop : ℝ)) := by
  classical
  set f := cov.lineCurvatureForm J
  have hf : IsSmoothForm I 1 f := hL.isSmoothForm_lineCurvatureForm.of_le (by simp)
  have hσZ (y) (hy : y ∉ Z) : σ y ≠ 0 := mt (hZ y).1 hy
  have hloc (x) (hx : x ∉ Z) := contMDiffAt_and_mextDeriv_eq_of_ne_zero hL hσ
    (fun y hy ↦ hη y (mt (hZ y).2 hy)) (hσZ x hx)
  -- Each cutoff is locally constant at every zero: `1` at its own, `0` at the others.
  have hψloc (p) (hp : p ∈ Z) (q) (hq : q ∈ Z) : ∀ᶠ y in 𝓝 q, ψ p y = if q = p then 1 else 0 := by
    split_ifs with hqp
    · simpa [hqp, hg0 p hp] using
        eventually_eq_one_of_cutoff (hg p hp) (hr p hp) (hbU p hp) (hψr p hp) (hψb p hp)
    · exact notMem_tsupport_iff_eventuallyEq.mp (hψZ p hp q hq hqp)
  have hsψ (p) (hp : p ∈ Z) :
      IsSmoothForm I 0 ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η) :=
    isSmoothForm_mextDeriv_ofFunction_wedge (hψ p hp) fun y ↦ by
      by_cases hy : y ∈ Z
      · exact .inl ((hψloc p hp y hy).mono fun y' hy' ↦
          hy'.trans (hψloc p hp y hy).self_of_nhds.symm)
      · exact .inr ((hloc y hy).1.of_le zero_le_one)
  have hψs (p) (hp : p ∈ Z) : ∀ᶠ y in 𝓝 p, ∑ q ∈ Z, ψ q y = 1 := by
    filter_upwards [(Z.eventually_all).2 fun q hq ↦ hψloc q hq p hp] with y hy
    rw [Finset.sum_congr rfl hy, Finset.sum_ite_eq Z p]
    simp [hp]
  -- The contribution of each zero.
  have hzero (p) (hp : p ∈ Z) :
      integralTopForm o ((mextDeriv (RoughForm.ofFunction I (ψ p))).wedge η) =
        -integralTopForm o (fun x ↦ ψ p x • f x) - 2 * π * Circle.degree (d p).toBasedLoop := by
    have hgZ' (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (b p)) (hx0 : x ≠ 0) :
        σ (g p x) ≠ 0 := hσZ _ fun h ↦ hx0 (hgZ p hp x hx h)
    exact integralTopForm_mextDeriv_ofFunction_wedge_eq_neg_sub_two_pi_mul_degree o hL (hg p hp)
      (ho p hp) (hr p hp) (hbU p hp) (hg₂ p hp) (hψ p hp) (hψr p hp) (hψb p hp) (he p hp)
      (hW p hp) (hbW p hp) (he₁ p hp) (θ p) (hθ p hp)
      (fun x hx hx0 ↦
        (TauCeti.VectorBundle.contMDiffAt_inv_norm_smul hσ (hgZ' x hx hx0)).of_le (by simp))
      (fun x hx hx0 ↦ norm_smul_inv_norm (𝕜 := ℝ) (hgZ' x hx hx0))
      (fun x hx hx0 v ↦ hη _ (mt (hZ _).2 (hgZ' x hx hx0)) v) (d p) (hd p hp)
  -- Split `f = (1 - ∑ ψ p) f + ∑ ψ p f` and apply Stokes' theorem to the first part.
  have hfsplit : f = (fun x ↦ (1 - ∑ p ∈ Z, ψ p : M → ℝ) x • f x) +
      ∑ p ∈ Z, fun x ↦ ψ p x • f x := funext fun x ↦ by simp [← Finset.sum_smul, ← add_smul]
  have hφ : ContMDiff I 𝓘(ℝ) 1 (1 - ∑ p ∈ Z, ψ p : M → ℝ) :=
    contMDiff_const.sub (by simpa only [Finset.sum_fn] using ContMDiff.sum hψ)
  rw [hfsplit, integralTopForm_add_of_integrable o (integrableTopForm_smul o hf hφ)
      (IntegrableTopForm.sum (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm)) _ Z
        fun p hp ↦ integrableTopForm_smul o hf (hψ p hp)),
    integralTopForm_sum o _ Z fun p hp ↦ integrableTopForm_smul o hf (hψ p hp),
    integralTopForm_one_sub_sum_smul_eq_sum o hf (fun x hx ↦ (hloc x hx).1)
      (fun x hx ↦ (hloc x hx).2) hψ hψs hsψ,
    Finset.sum_congr rfl hzero, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  ring

end CovariantDerivative.IsHermitianLine
