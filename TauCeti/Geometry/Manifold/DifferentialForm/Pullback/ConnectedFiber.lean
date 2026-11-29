/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.DifferentialForm.NullDirection
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Manifold.IsManifold.Basic
public import TauCeti.LinearAlgebra.Multilinear.Quotient

/-!
# Closed forms with vertical null directions descend along submersions with connected fibres

Let `f : M → M'` be a smooth submersion out of a boundaryless manifold, and let `σ` be a closed
smooth form of positive degree on `M` that vanishes as soon as one of its arguments is vertical,
that is, lies in the kernel of the derivative of `f`. If the fibres of `f` are preconnected, then
`σ` is basic for `f` (`TauCeti.SmoothForm.IsClosed.isBasic`): `σ_x(v) = σ_y(w)` whenever
`f x = f y` and `df_x vᵢ = df_y wᵢ` for every `i`. So along a surjective submersion `σ` is the
pullback of a unique smooth form on `M'` (`TauCeti.SmoothForm.descendedForm`). No group action
along the fibres is needed, unlike for `TauCeti.RoughForm.isBasic_of_mpullback_eq`: closedness
replaces invariance. For `(x, y, z) ↦ (x, y)` from `ℝ³` to `ℝ²`, the form `z dx ∧ dy` has the
vertical vector `∂_z` as a null direction but is not basic; it is not closed either, since its
exterior derivative is `dz ∧ dx ∧ dy`.

The proof has a local and a global step.

* **Locally constant along the fibres.** Near `x`, read `σ` in the normal-form chart `φ` of the
  submersion, in which `f` becomes the projection `u ↦ (L u).1` for a linear equivalence
  `L : E ≃ E' × F`. The coordinate expression `ω` of `σ` is a closed form on the open target of
  `φ`, and every vector of the kernel `K` of the projection is a null direction of it, because the
  derivative of `φ⁻¹` carries `K` to the vertical vectors. On a ball, a closed form is constant
  along a subspace of null directions (`Convex.eq_of_extDeriv_eq_zero_of_sub_mem`), and two points
  of a fibre near `x` have chart images differing by an element of `K`. Since `ω` only sees the
  projections of its arguments, which are the images under `df`, `σ_x(v) = σ_y(w)` for every `y`
  of the fibre near `x`.
* **Connected fibres.** The relation `P y z`, which says that `σ_y(v) = σ_z(w)` whenever
  `df_y vᵢ = df_z wᵢ`, is symmetric and transitive on a fibre, because the derivatives of `f` are
  surjective, and by the local step it holds for `z` near `y`. On a preconnected fibre it
  therefore holds for all pairs (`IsPreconnected.induction₂`).

Connectedness of the fibres cannot be dropped: for the map `M ⊕ M → M` that is the identity on
both copies, whose fibres are pairs of points and which has no nonzero vertical vectors, the form
equal to a nonzero closed form `β` on the first copy and to `0` on the second is closed but not
basic. Neither finite dimension, nor second countability, nor surjectivity of `f` is used.

This is the descent of a presymplectic form to the leaf space of its characteristic foliation when
that foliation is given by the fibres of a submersion, as in coisotropic reduction.

## Main results

* `TauCeti.SmoothForm.IsClosed.isBasic`: a closed form with vertical null directions is basic for
  a submersion with preconnected fibres.

## References

* M. J. Gotay, *On coisotropic imbeddings of presymplectic manifolds*, Proceedings of the
  American Mathematical Society 84 (1982), 111–114 (presymplectic forms and the reduction by their
  characteristic foliation).
* Ana Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (descent of a closed form along the projection of a reduction).
-/

public section

noncomputable section

open Set Filter Function Manifold
open scoped Manifold Topology ContDiff
open TauCeti

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [IsManifold I ∞ M] [I.Boundaryless]
  {k : ℕ} {f : M → M'} {σ : SmoothForm I M F (k + 1)}

namespace TauCeti.SmoothForm.IsClosed

/-! ### The coordinate expression of a closed form in a chart -/

section Chart

variable (σ) (e : OpenPartialHomeomorph M H) in
/-- The coordinate expression `(e.extend I)⁻¹^* σ` of a form in a chart, as a flat form on the
model space. -/
private def coordForm : E → E [⋀^Fin (k + 1)]→L[ℝ] F :=
  fun p ↦ TauCeti.mpullback 𝓘(ℝ, E) I (e.extend I).symm σ.val p

variable {e : OpenPartialHomeomorph M H}

omit [I.Boundaryless] in
private theorem coordForm_apply (p : E) (v : Fin (k + 1) → E) :
    coordForm σ e p v = σ.val ((e.extend I).symm p)
      (fun i ↦ mfderiv 𝓘(ℝ, E) I (e.extend I).symm p (v i)) :=
  TauCeti.mpullback_apply (F := F) _ _ p v

/-- The coordinate expression of a smooth form in a chart of the maximal atlas is differentiable
on the target of the chart. -/
private theorem differentiableOn_coordForm (he : e ∈ IsManifold.maximalAtlas I ∞ M) :
    DifferentiableOn ℝ (coordForm σ e) (e.extend I).target := fun p hp ↦ by
  have hg : ContMDiffAt 𝓘(ℝ, E) I ∞ (e.extend I).symm p :=
    (contMDiffOn_extend_symm he p (by rwa [← e.extend_target'])).contMDiffAt
      (by rw [← e.extend_target']; exact e.isOpen_extend_target.mem_nhds hp)
  have hsec := (((σ.contMDiff ((e.extend I).symm p)).of_le (by simp)).contMDiffWithinAt
    (s := univ)).mpullbackWithin_form hg.contMDiffWithinAt (m := 1) (by simp) (mapsTo_univ _ _)
    (mem_univ p) uniqueMDiffOn_univ
  rw [TauCeti.mpullbackWithin_univ] at hsec
  exact ((RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace hsec).differentiableWithinAt
    one_ne_zero).differentiableAt univ_mem |>.differentiableWithinAt

/-- The coordinate expression of a closed smooth form in a chart of the maximal atlas is closed on
the target of the chart. -/
private theorem extDeriv_coordForm_eq_zero (hσ : σ.IsClosed)
    (he : e ∈ IsManifold.maximalAtlas I ∞ M) {p : E} (hp : p ∈ (e.extend I).target) :
    extDeriv (coordForm σ e) p = 0 := by
  have hg : ContMDiffAt 𝓘(ℝ, E) I ∞ (e.extend I).symm p :=
    (contMDiffOn_extend_symm he p (by rwa [← e.extend_target'])).contMDiffAt
      (by rw [← e.extend_target']; exact e.isOpen_extend_target.mem_nhds hp)
  have h := extDerivWithin_mpullbackWithin (φ := σ.val) (hg.of_le (by simp)).contMDiffWithinAt
    uniqueDiffOn_univ (by simp) (mem_univ p)
    ((σ.contMDiff ((e.extend I).symm p)).mdifferentiableAt (by simp))
  rw [TauCeti.mpullbackWithin_univ, TauCeti.mpullbackWithin_univ,
    (SmoothForm.isClosed_def σ).1 hσ, TauCeti.mpullback_zero] at h
  rw [← extDerivWithin_univ]
  -- `coordForm σ e` is by definition the pulled back rough form, read as a flat form.
  exact h

/-- A smooth form is its coordinate expression in a chart of the maximal atlas, read through the
derivative of the chart. -/
private theorem apply_eq_coordForm (he : e ∈ IsManifold.maximalAtlas I ∞ M) {z : M}
    (hz : z ∈ e.source) (u : Fin (k + 1) → TangentSpace I z) :
    σ.val z u = coordForm σ e (e.extend I z) (fun i ↦ mfderiv I 𝓘(ℝ, E) (e.extend I) z (u i)) := by
  have hinv := mfderivWithin_extend_symm_comp_mfderiv_extend'
    (IsManifold.maximalAtlas_subset_of_le (by simp) he) hz
  rw [I.range_eq_univ, mfderivWithin_univ] at hinv
  have hu (i : Fin (k + 1)) : mfderiv 𝓘(ℝ, E) I (e.extend I).symm (e.extend I z)
      (mfderiv I 𝓘(ℝ, E) (e.extend I) z (u i)) = u i := congrArg (fun L ↦ L (u i)) hinv
  refine Eq.trans ?_ (coordForm_apply _ _).symm
  simp only [hu]
  exact (RoughForm.apply_tangentSpaceCast (F := F) (e.extend_left_inv (I := I) hz).symm u).symm

end Chart

/-! ### Closed forms with vertical null directions -/

/-- In the normal-form chart of a submersion, the vectors killed by the projection `u ↦ (L u).1`
are null directions of the coordinate expression of a form with vertical null directions, since
the derivative of the inverse chart carries them to vertical vectors. -/
private theorem coordForm_apply_eq_zero_of_projection_eq_zero
    (hvert : ∀ x (v : Fin (k + 1) → TangentSpace I x) j, mfderiv I I' f x (v j) = 0 →
      σ.val x v = 0) {x : M} {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (h : IsSubmersionAtOfComplement F' I I' ∞ f x) {p : E} (hp : p ∈ (h.domChart.extend I).target)
    (v : Fin (k + 1) → E) {j : Fin (k + 1)} (hj : h.projection (v j) = 0) :
    coordForm σ h.domChart p v = 0 := by
  have hsymm : (h.domChart.extend I).symm p ∈ h.domChart.source :=
    h.domChart.extend_source (I := I) ▸ (h.domChart.extend I).map_target hp
  have hinv := mfderiv_extend_comp_mfderivWithin_extend_symm
    (IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas) hp
  rw [I.range_eq_univ, mfderivWithin_univ] at hinv
  have hv : mfderiv I 𝓘(ℝ, E) (h.domChart.extend I) ((h.domChart.extend I).symm p)
      (mfderiv 𝓘(ℝ, E) I (h.domChart.extend I).symm p (v j)) = v j :=
    congrArg (fun L ↦ L (v j)) hinv
  rw [coordForm_apply]
  refine hvert _ _ j ((h.mfderiv_eq_zero_iff (by simp) hsymm _).2 ?_)
  rw [hv]
  simpa using hj

/-- The local step: a closed form with vertical null directions satisfies the basic condition
between `x` and every point of the fibre of `x` near `x`. -/
private theorem eventually_apply_eq (hσ : σ.IsClosed) (hf : IsSubmersion I I' ∞ f)
    (hvert : ∀ x (v : Fin (k + 1) → TangentSpace I x) j, mfderiv I I' f x (v j) = 0 →
      σ.val x v = 0) (x : M) :
    ∀ᶠ y in 𝓝 x, f y = f x → ∀ (v : Fin (k + 1) → TangentSpace I x)
      (w : Fin (k + 1) → TangentSpace I y),
      (∀ i, mfderiv I I' f x (v i) = tangentSpaceCast I' (f y) (f x) (mfderiv I I' f y (w i))) →
        σ.val x v = σ.val y w := by
  -- Read `σ` in the normal-form chart `φ` of the submersion, as the flat form `α`.
  set h := (hf.isSubmersionAt x).isSubmersionAtOfComplement_complement
  set φ := h.domChart.extend I
  have he := h.domChart_mem_maximalAtlas
  set α := coordForm σ h.domChart
  have hxs := h.mem_domChart_source
  have hxT : φ x ∈ φ.target := φ.map_source (by rwa [h.domChart.extend_source])
  set K : Submodule ℝ E := LinearMap.ker (h.projection : E →ₗ[ℝ] E')
  have hK (p : E) (hp : p ∈ φ.target) (v : Fin (k + 1) → E) (j : Fin (k + 1)) (hj : v j ∈ K) :
      α p v = 0 :=
    coordForm_apply_eq_zero_of_projection_eq_zero hvert h hp v (by simpa [K] using hj)
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 h.domChart.isOpen_extend_target _ hxT
  filter_upwards [(h.domChart.continuousAt_extend (I := I) hxs).preimage_mem_nhds
    (Metric.ball_mem_nhds _ hr), h.domChart.open_source.mem_nhds hxs] with y hyB hys hfy v w hvw
  -- On the ball, `α` is constant along `K`, and the chart images of `x` and `y` differ by `K`.
  have hαxy : α (φ y) = α (φ x) := by
    refine (convex_ball (φ x) r).eq_of_extDeriv_eq_zero_of_sub_mem Metric.isOpen_ball
      ((differentiableOn_coordForm he).mono hrT)
      (fun p hp ↦ extDeriv_coordForm_eq_zero hσ he (hrT hp))
      (fun p hp w hw v ↦ hK p (hrT hp) _ 0 hw) (Metric.mem_ball_self hr) hyB ?_
    simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    rw [← h.codChart_extend_apply hys, ← h.codChart_extend_apply hxs, hfy, sub_self]
  rw [apply_eq_coordForm he hxs, apply_eq_coordForm he hys]
  refine Eq.trans ?_ (congrFun (congrArg DFunLike.coe hαxy) _).symm
  -- `α` only sees the projections of its arguments, which are the images under `df`.
  refine (α (φ x)).toMultilinearMap.apply_eq_of_mkQ_eq (fun _ ↦ K)
    (fun u j t ht ↦ hK _ hxT _ j (by simpa using ht)) fun j ↦ ?_
  refine (Submodule.Quotient.eq _).2 ?_
  simp only [K, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine (h.projection.map_sub _ _).trans (sub_eq_zero.2 ?_)
  have hx' : mfderiv I' 𝓘(ℝ, E') (h.codChart.extend I') (f x) (mfderiv I I' f x (v j)) =
      h.projection (mfderiv I 𝓘(ℝ, E) φ x (v j)) :=
    congrArg (· (v j)) (h.mfderiv_extend_comp_mfderiv (by simp) hxs)
  have hy' : mfderiv I' 𝓘(ℝ, E') (h.codChart.extend I') (f y) (mfderiv I I' f y (w j)) =
      h.projection (mfderiv I 𝓘(ℝ, E) φ y (w j)) :=
    congrArg (· (w j)) (h.mfderiv_extend_comp_mfderiv (by simp) hys)
  rw [← hx', ← hy', hvw j]
  exact (apply_eq_of_tangentSpaceCast
    (fun b (u : TangentSpace I' b) ↦ mfderiv I' 𝓘(ℝ, E') (h.codChart.extend I') b u) hfy rfl).symm

/-- **Closed forms with vertical null directions are basic.** Let `f` be a smooth submersion out of
a boundaryless manifold whose fibres are preconnected, and let `σ` be a closed smooth form of
positive degree that vanishes as soon as one of its arguments is vertical, that is, killed by the
derivative of `f`. Then `σ` is basic for `f`: `σ_x(v) = σ_y(w)` whenever `f x = f y` and
`df_x vᵢ = df_y wᵢ` for every `i`. -/
theorem isBasic (hσ : σ.IsClosed) (hf : IsSubmersion I I' ∞ f)
    (hconn : ∀ b, IsPreconnected (f ⁻¹' {b}))
    (hvert : ∀ x (v : Fin (k + 1) → TangentSpace I x) j, mfderiv I I' f x (v j) = 0 →
      σ.val x v = 0) :
    RoughForm.IsBasic (V := F) I' f σ.val := by
  -- The basic condition between two points of a fibre.
  let P : M → M → Prop := fun y z ↦ f z = f y → ∀ (v : Fin (k + 1) → TangentSpace I y)
    (w : Fin (k + 1) → TangentSpace I z),
    (∀ i, mfderiv I I' f y (v i) = tangentSpaceCast I' (f z) (f y) (mfderiv I I' f z (w i))) →
      σ.val y v = σ.val z w
  refine RoughForm.isBasic_iff.mpr fun x y hxy v w hvw ↦ ?_
  refine (hconn (f x)).induction₂ P (fun z _ ↦ eventually_nhdsWithin_of_eventually_nhds
      (eventually_apply_eq hσ hf hvert z)) (fun a b c ha hb hc hab hbc _ u u' hu ↦ ?_)
    (fun a b _ _ hab hba u u' hu ↦ ?_) rfl hxy.symm hxy.symm v w hvw
  · -- Transitivity: lift the common images under `df` to the middle point.
    choose m hm using fun i ↦ hf.surjective_mfderiv (by simp) b
      (tangentSpaceCast I' (f a) (f b) (mfderiv I I' f a (u i)))
    refine (hab (hb.trans ha.symm) u m fun i ↦ ?_).trans
      (hbc (hc.trans hb.symm) m u' fun i ↦ ?_)
    · rw [hm i]
      rfl
    · rw [hm i, hu i]
      rfl
  · exact (hab hba.symm u' u fun i ↦ by rw [hu i]; rfl).symm

end TauCeti.SmoothForm.IsClosed
