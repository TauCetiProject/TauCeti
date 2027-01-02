/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Closure
public import TauCeti.Analysis.Holder.OpenSet.Const
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.Basic
import TauCeti.Analysis.Complex.UnitDisc.TotallyRealBoundary.Nonlinear
import TauCeti.Analysis.Complex.Wirtinger.ConstantForcing
import TauCeti.Geometry.Manifold.SmoothEmbedding.Straightening

/-!
# Forced holomorphic discs near a constant disc

Let `E` be a finite-dimensional complex vector space and `ι : N → E` a totally real embedding, for
instance a Lagrangian submanifold of `ℂⁿ`. For a forcing `G (p, z, w)` depending on a parameter `p`,
consider the discs `u : (D, ∂D) → (E, ι(N))` with

`u_s + i u_t = G (p, z, u)`, `z = s + i t`.

If the forcing vanishes at `p = p₀`, then the constant discs `u ≡ ι x` are solutions for `p = p₀`.
This file describes all solutions `(p, u)` close to a constant one `(p₀, ι x₀)` in the Hölder space
`C^{1,α}(D, E)`: they form a chart with coordinates `p` and the value `u(1) = ι x` at the boundary
point `1` (`TauCeti.IsTotallyRealEmbedding.exists_contMDiffAt_isForcedDisc`). In particular the
solutions with `u(1) = ι x₀` are the graph of a map `u = U(p)`, a curve if `p` is a real number
(`TauCeti.IsTotallyRealEmbedding.exists_contDiffAt_isForcedDisc_and_eq_iff`).

This is the local statement at the constant discs in Gromov's proof that a compact Lagrangian
submanifold of `ℂⁿ` bounds a nonconstant holomorphic disc. There `p = λ ∈ [0, 1]`, and `G` is the
gradient in `w` of a Hamiltonian `H(λ, z, w)` with `H(0, ·, ·) = 0`. The curve `U(λ)`, `λ ≥ 0`, is
the boundary chart at `λ = 0` of the one-dimensional space of solutions through a boundary point.

**Proof.** A local diffeomorphism `Φ` of `E` with `Φ 0 = ι x₀` and derivative the identity at `0`
carries the tangent space `Λ = T_{x₀} N ⊆ E` onto `ι(N)`
(`TauCeti.exists_openPartialHomeomorph_mem_range_iff`). With `u = Φ ∘ v` the boundary condition
becomes the linear condition `v(∂D) ⊆ Λ`, and the equation becomes a nonlinear equation for `v`
whose linearization at `v = 0` is `v_s + i v_t`. As `Λ` is maximal totally real, that equation is
solved by the implicit function theorem
(`TauCeti.IsMaximalTotallyReal.exists_contDiffAt_forall_eq_zero`). Postcomposition with `Φ` and
with `Φ⁻¹` is smooth on `C^{1,α}` (`TauCeti.CkHolderSpaceOn.exists_contDiffAt_comp`), which
transports the result back to `u`.

## Main declarations

* `TauCeti.IsForcedDisc`: the equation and the boundary condition for `u ∈ C^{1,α}(D, E)`.
* `TauCeti.IsForcedDisc.equation_closureExtend`: the equation for the extension to the closed disc.
* `TauCeti.IsForcedDisc.norm_le`: the image bound, for a forcing which is constant far out.
* `TauCeti.IsTotallyRealEmbedding.exists_contMDiffAt_isForcedDisc`: the chart `(p, u(1))`.
* `TauCeti.IsTotallyRealEmbedding.exists_contDiffAt_isForcedDisc_and_eq_iff`: the solutions with a
  fixed value at `1`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium
  Publications **52**, 2012, Section 9.2 (Lagrangian submanifolds of `ℂⁿ` bound holomorphic discs)
  and Appendices A.3 and C.
-/

public section

noncomputable section

open Complex Filter Function Metric Module Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

open CkHolderSpaceOn

variable {E F H N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {α : ℝ≥0}

/-! ### Forced discs -/

/-- A **forced holomorphic disc** with boundary on the image of `ι : N → E`, for the forcing
`G (z, w)`: a disc `u ∈ C^{1,α}(D, E)` with `u_s + i u_t = G (z, u)` on the open unit disc, in the
coordinate `z = s + i t`, whose continuous extension to the closed disc sends the unit circle into
`ι(N)`. -/
structure IsForcedDisc (ι : N → E) (G : ℂ × E → E) (u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) :
    Prop where
  /-- The perturbed Cauchy–Riemann equation. -/
  equation : ∀ z : unitBallOpens ℂ,
    fderiv ℝ u.extend z 1 + I • fderiv ℝ u.extend z I = G (z, u z)
  /-- The boundary condition. -/
  boundary : ∀ w ∈ sphere (0 : ℂ) 1, u.closureExtend w ∈ range ι

/-- The constant disc at `ι x` is a forced disc exactly when the forcing vanishes along it. -/
@[simp]
theorem isForcedDisc_const_iff {ι : N → E} {G : ℂ × E → E} {x : N} :
    IsForcedDisc ι G (const 1 α (unitBallOpens ℂ) (ι x)) ↔
      ∀ z ∈ ball (0 : ℂ) 1, G (z, ι x) = 0 := by
  refine ⟨fun h z hz ↦ ?_, fun h ↦ ⟨fun z ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have h₁ := h.equation ⟨z, mem_unitBallOpens_iff_mem_ball.2 hz⟩
    rw [fderiv_extend_const _ (mem_unitBallOpens_iff_mem_ball.2 hz),
      CkHolderSpaceOn.const_apply] at h₁
    simpa using h₁.symm
  · simp [z.property, h z (mem_unitBallOpens_iff_mem_ball.1 z.property)]
  · rw [closureExtend_const _ (by rw [closure_unitBallOpens]; exact sphere_subset_closedBall hw)]
    exact mem_range_self x

/-- On the open disc, a forced disc solves the equation as a map on the closed disc. -/
theorem IsForcedDisc.equation_closureExtend {ι : N → E} {G : ℂ × E → E}
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} (hu : IsForcedDisc ι G u) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    fderiv ℝ u.closureExtend z 1 + I • fderiv ℝ u.closureExtend z I =
      G (z, u.closureExtend z) := by
  have hz' : z ∈ unitBallOpens ℂ := mem_unitBallOpens_iff_mem_ball.2 hz
  rw [(u.closureExtend_eventuallyEq_extend hz').fderiv_eq, hu.equation ⟨z, hz'⟩,
    ← u.closureExtend_apply ⟨z, hz'⟩]

/-- **The image bound for forced discs.** If the boundary submanifold `ι(N)` lies in the closed ball
of radius `C`, and the forcing `G (z, w)` is a constant where `‖w‖ > C`, then every forced disc has
values in that ball. -/
theorem IsForcedDisc.norm_le [CompleteSpace E] {ι : N → E} {G : ℂ × E → E}
    {u : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E} (hu : IsForcedDisc ι G u) {C : ℝ}
    (hC : ∀ x, ‖ι x‖ ≤ C) {a : E} (ha : ∀ z ∈ ball (0 : ℂ) 1, ∀ w, C < ‖w‖ → G (z, w) = a)
    (z : unitBallOpens ℂ) : ‖u z‖ ≤ C := by
  rw [← u.closureExtend_apply z]
  refine norm_le_of_fderiv_one_add_I_smul_fderiv_I_eq_of_norm_le_sphere
    (G := fun z w ↦ G (z, w)) one_pos ?_ (fun y hy _ ↦ ?_)
    (fun y hy _ ↦ hu.equation_closureExtend hy) ha (fun y hy ↦ ?_) z
    (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property))
  · simpa only [closure_unitBallOpens] using
      continuousOn_closureExtend (k := 0) (convex_unitBallOpens ℂ) u
  · exact (differentiableOn_closureExtend (k := 0) u).differentiableAt
      ((unitBallOpens ℂ).isOpen.mem_nhds (mem_unitBallOpens_iff_mem_ball.2 hy))
  · obtain ⟨x, hx⟩ := hu.boundary y hy
    exact hx ▸ hC x

/-! ### The equation in straightened coordinates -/

section NormalForm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The equation `u_s + i u_t = G (p, z, u)` for `u = Φ ∘ v`, as an expression in the first jet
`(y, A)` of `v`. -/
private def pullbackEquation (Φ : E → E) (G : P × ℂ × E → E) (x : P × ℂ × E × (ℂ →L[ℝ] E)) : E :=
  fderiv ℝ Φ x.2.2.1 (x.2.2.2 1) + I • fderiv ℝ Φ x.2.2.1 (x.2.2.2 I) - G (x.1, x.2.1, Φ x.2.2.1)

private theorem contDiffAt_pullbackEquation {Φ : E → E} {G : P × ℂ × E → E} {k : ℕ} {p : P} {z : ℂ}
    (hΦ : ContDiffAt ℝ (k + 1 : ℕ) Φ 0) (hG : ContDiffAt ℝ k G (p, z, Φ 0)) :
    ContDiffAt ℝ k (pullbackEquation Φ G) (p, z, 0, 0) := by
  have h₁ : ContDiffAt ℝ k (fun x : P × ℂ × E × (ℂ →L[ℝ] E) ↦ fderiv ℝ Φ x.2.2.1) (p, z, 0, 0) :=
    ContDiffAt.comp (g := fderiv ℝ Φ) (p, z, 0, 0) (hΦ.fderiv_right (by norm_cast)) (by fun_prop)
  have h₂ : ContDiffAt ℝ k (fun x : P × ℂ × E × (ℂ →L[ℝ] E) ↦ Φ x.2.2.1) (p, z, 0, 0) :=
    ContDiffAt.comp (g := Φ) (p, z, 0, 0) (hΦ.of_le (by norm_cast; omega)) (by fun_prop)
  refine ((h₁.clm_apply (by fun_prop)).add ((h₁.clm_apply (by fun_prop)).const_smul I)).sub ?_
  exact ContDiffAt.comp (g := G) (p, z, 0, 0) hG
    (contDiffAt_fst.prodMk ((by fun_prop : ContDiffAt ℝ k _ _).prodMk h₂))

/-- Where the forcing has derivative zero in `w`, the linearization at `v = 0` of the equation for
`Φ ∘ v` is `v_s + i v_t`, if `Φ` has derivative the identity at `0`. -/
private theorem fderiv_pullbackEquation {Φ : E → E} {G : P × ℂ × E → E} {p : P} {z : ℂ}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hΦD : HasFDerivAt Φ (.id ℝ E) 0)
    (hN : DifferentiableAt ℝ (pullbackEquation Φ G) (p, z, 0, 0))
    (hG : HasFDerivAt (fun w ↦ G (p, z, w)) (0 : E →L[ℝ] E) (Φ 0)) (y : E) (A : ℂ →L[ℝ] E) :
    fderiv ℝ (pullbackEquation Φ G) (p, z, 0, 0) (0, 0, y, A) = A 1 + I • A I := by
  let j : E × (ℂ →L[ℝ] E) →L[ℝ] P × ℂ × E × (ℂ →L[ℝ] E) := .inr ℝ P _ ∘L .inr ℝ ℂ _
  have hj : HasFDerivAt (fun q : E × (ℂ →L[ℝ] E) ↦ (p, z, q)) j 0 :=
    (hasFDerivAt_prodMk_right p (z, (0 : E × (ℂ →L[ℝ] E)))).comp 0 (hasFDerivAt_prodMk_right z 0)
  have h₁ := HasFDerivAt.comp (g := pullbackEquation Φ G) (0 : E × (ℂ →L[ℝ] E)) hN.hasFDerivAt hj
  have hB : HasFDerivAt (fun q : E × (ℂ →L[ℝ] E) ↦ fderiv ℝ Φ q.1)
      (fderiv ℝ (fderiv ℝ Φ) 0 ∘L .fst ℝ _ _) 0 :=
    HasFDerivAt.comp (g := fderiv ℝ Φ) (0 : E × (ℂ →L[ℝ] E))
      ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
      hasFDerivAt_fst
  have hev (c : ℂ) : HasFDerivAt (fun q : E × (ℂ →L[ℝ] E) ↦ q.2 c)
      (ContinuousLinearMap.apply ℝ E c ∘L .snd ℝ _ _) 0 :=
    (ContinuousLinearMap.apply ℝ E c ∘L .snd ℝ E (ℂ →L[ℝ] E)).hasFDerivAt
  have hGΦ : HasFDerivAt (fun q : E × (ℂ →L[ℝ] E) ↦ G (p, z, Φ q.1))
      ((0 : E →L[ℝ] E) ∘L (ContinuousLinearMap.id ℝ E ∘L .fst ℝ _ _)) 0 :=
    HasFDerivAt.comp (g := fun w ↦ G (p, z, w)) (0 : E × (ℂ →L[ℝ] E)) hG
      (HasFDerivAt.comp (g := Φ) (0 : E × (ℂ →L[ℝ] E)) hΦD hasFDerivAt_fst)
  have h₂ := ((hB.clm_apply (hev 1)).add ((hB.clm_apply (hev I)).const_smul I)).sub hGΦ
  have h₃ := h₁.unique h₂
  simpa [j, hΦD.fderiv] using DFunLike.congr_fun h₃ (y, A)

end NormalForm

/-! ### Composition with the straightening map -/

section Straightened

variable [CompleteSpace E]

/-- Let `Φ` be `C¹` near `0`, and suppose that near `0` it carries exactly the points of `Λ` into
`ι(N)`. For `v` near the zero disc, `u = Φ ∘ v` is a forced disc if and only if `v` has boundary
values in `Λ` and solves the equation in the straightened coordinates. -/
private theorem eventually_isForcedDisc_comp_iff {ι : N → E} {Λ : Submodule ℝ E} {Φ : E → E}
    (hΦ : ContDiffAt ℝ 1 Φ 0) (hΛ : ∀ᶠ y in 𝓝 0, Φ y ∈ range ι ↔ y ∈ Λ)
    {T : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E}
    (hT : ∀ᶠ v in 𝓝 0, ∀ z, T v z = Φ (v z)) :
    ∀ᶠ v in 𝓝 0, (T v).closureExtend 1 = Φ (v.closureExtend 1) ∧ ∀ G : ℂ × E → E,
      IsForcedDisc ι G (T v) ↔ v ∈ totallyRealBoundarySubspace Λ α ∧ ∀ z : unitBallOpens ℂ,
        fderiv ℝ Φ (v z) (fderiv ℝ v.extend z 1) + I • fderiv ℝ Φ (v z) (fderiv ℝ v.extend z I) =
          G (z, Φ (v z)) := by
  have hdiff : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hV := eventually_forall_closureExtend_mem (k := 0) (α := α) (convex_unitBallOpens ℂ) (0 : E)
    (hdiff.and hΛ)
  rw [CkHolderSpaceOn.const_zero, closure_unitBallOpens] at hV
  filter_upwards [hV, hT] with v hv hTv
  have hcl {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
      (T v).closureExtend w = Φ (v.closureExtend w) := by
    have hw' : w ∈ closure (unitBallOpens ℂ : Set ℂ) := by rwa [closure_unitBallOpens]
    refine closureExtend_eq_of_continuousWithinAt _ (g := fun w ↦ Φ (v.closureExtend w))
      (fun z ↦ by rw [hTv, closureExtend_apply]) hw' ?_
    exact (hv w hw).1.continuousAt.comp_continuousWithinAt
      ((v.continuousOn_closureExtend (convex_unitBallOpens ℂ) w hw').mono subset_closure)
  have hd (z : unitBallOpens ℂ) :
      fderiv ℝ (T v).extend z = fderiv ℝ Φ (v z) ∘L fderiv ℝ v.extend z := by
    have hz := (hv z (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property))).1
    rw [closureExtend_apply, ← extend_apply] at hz
    rw [← extend_apply v z, ← fderiv_comp _ hz (v.differentiableAt_extend z.property)]
    refine (eventuallyEq_of_mem ((unitBallOpens ℂ).isOpen.mem_nhds z.property) fun y hy ↦ ?_
      ).fderiv_eq
    rw [extend_apply_of_mem _ hy, hTv, comp_apply, extend_apply_of_mem _ hy]
  refine ⟨hcl (by simp), fun G ↦ ⟨fun h ↦ ⟨?_, fun z ↦ ?_⟩, fun h ↦ ⟨fun z ↦ ?_, fun w hw ↦ ?_⟩⟩⟩
  · refine mem_totallyRealBoundarySubspace_iff.2 fun w hw ↦ ?_
    rw [← (hv w (sphere_subset_closedBall hw)).2, ← hcl (sphere_subset_closedBall hw)]
    exact h.boundary w hw
  · simpa [hd, hTv] using h.equation z
  · simpa [hd, hTv] using h.2 z
  · rw [hcl (sphere_subset_closedBall hw), (hv w (sphere_subset_closedBall hw)).2]
    exact mem_totallyRealBoundarySubspace_iff.1 h.1 w hw

/-- If `Φ` is a local homeomorphism with `Φ 0 = c`, and `T`, `T'` are given by postcomposition with
`Φ` near the zero disc and with `Φ⁻¹` near the constant disc `c`, then `T (T' u) = u` for `u` near
the constant disc. -/
private theorem eventually_comp_symm_eq {Φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ Φ.source)
    {T T' : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E}
    (hT : ∀ᶠ v in 𝓝 0, ∀ z, T v z = Φ (v z))
    (hT' : ∀ᶠ u in 𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0)), ∀ z, T' u z = Φ.symm (u z))
    (hc : Tendsto T' (𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0))) (𝓝 0)) :
    ∀ᶠ u in 𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0)), T (T' u) = u := by
  have hV := eventually_forall_closureExtend_mem (k := 0) (α := α) (convex_unitBallOpens ℂ) (Φ 0)
    (Φ.open_target.mem_nhds (Φ.map_source h0))
  rw [closure_unitBallOpens] at hV
  filter_upwards [hT', hc.eventually hT, hV] with u hu hu' hut
  ext z
  have hz := hut z (ball_subset_closedBall (mem_unitBallOpens_iff_mem_ball.1 z.property))
  rw [closureExtend_apply] at hz
  rw [hu', hu, Φ.right_inv hz]

/-! ### The chart of forced discs -/

variable [FiniteDimensional ℂ E] {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Postcomposition with a local diffeomorphism `Φ` at `0` and with its inverse, as operators
between neighbourhoods of the zero disc and of the constant disc `Φ 0`. -/
private theorem exists_postcomposition (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    {Φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ Φ.source) (hΦ : ContDiffAt ℝ (n + 3 : ℕ) Φ 0)
    (hΦs : ContDiffAt ℝ (n + 3 : ℕ) Φ.symm (Φ 0)) :
    ∃ T T' : CkHolderSpaceOn 1 α (unitBallOpens ℂ) E → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      T 0 = const 1 α (unitBallOpens ℂ) (Φ 0) ∧ ContDiffAt ℝ n T 0 ∧
      (∀ᶠ v in 𝓝 0, ∀ z, T v z = Φ (v z)) ∧
      Tendsto T' (𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0))) (𝓝 0) ∧
      ∀ᶠ u in 𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0)), T (T' u) = u := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hrange (c : E) : closure (range (const 1 α (unitBallOpens ℂ) c)) ⊆ {c} :=
    closure_minimal (by rintro _ ⟨z, rfl⟩; simp) isClosed_singleton
  obtain ⟨T, hT, hTΦ⟩ := exists_contDiffAt_comp (n := n) (Φ := Φ)
    (u₀ := const 1 α (unitBallOpens ℂ) (0 : E)) (convex_unitBallOpens ℂ)
    (isBounded_unitBallOpens ℂ) hα0 hα1.le fun y hy ↦ by rwa [hrange 0 hy]
  obtain ⟨T', hT', hTΦ'⟩ := exists_contDiffAt_comp (n := n) (Φ := Φ.symm)
    (u₀ := const 1 α (unitBallOpens ℂ) (Φ 0)) (convex_unitBallOpens ℂ)
    (isBounded_unitBallOpens ℂ) hα0 hα1.le fun y hy ↦ by rwa [hrange _ hy]
  rw [CkHolderSpaceOn.const_zero] at hT hTΦ
  have hT'0 : T' (const 1 α (unitBallOpens ℂ) (Φ 0)) = 0 := by
    ext z
    rw [hTΦ'.self_of_nhds z, CkHolderSpaceOn.const_apply, Φ.left_inv h0,
      CkHolderSpaceOn.coe_zero, Pi.zero_apply]
  have hc : Tendsto T' (𝓝 (const 1 α (unitBallOpens ℂ) (Φ 0))) (𝓝 0) := by
    simpa only [ContinuousAt, hT'0] using hT'.continuousAt
  refine ⟨T, T', ?_, hT, hTΦ, hc, eventually_comp_symm_eq h0 hTΦ hTΦ' hc⟩
  ext z
  rw [hTΦ.self_of_nhds z, CkHolderSpaceOn.const_apply, CkHolderSpaceOn.coe_zero, Pi.zero_apply]

/-- The chart of forced discs near the constant disc `Φ 0`, in terms of a straightening `Φ` of the
boundary condition onto the maximal totally real subspace `Λ`. -/
private theorem exists_contDiffAt_isForcedDisc_of_straightening {ι : N → E} {Λ : Submodule ℝ E}
    (hΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) Λ) (hα0 : 0 < α)
    (hα1 : α < 1) {n : ℕ} (hn : n ≠ 0) {G : P × ℂ × E → E} {p₀ : P}
    {Φ : OpenPartialHomeomorph E E} (h0 : 0 ∈ Φ.source) (hΦ : ContDiffAt ℝ (n + 3 : ℕ) Φ 0)
    (hΦs : ContDiffAt ℝ (n + 3 : ℕ) Φ.symm (Φ 0)) (hΦD : HasFDerivAt Φ (.id ℝ E) 0)
    (hΦΛ : ∀ᶠ y in 𝓝 0, Φ y ∈ range ι ↔ y ∈ Λ)
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ (n + 2 : ℕ) G (p₀, z, Φ 0))
    (hG0 : ∀ z ∈ ball (0 : ℂ) 1,
      G (p₀, z, Φ 0) = 0 ∧ fderiv ℝ (fun w ↦ G (p₀, z, w)) (Φ 0) = 0) :
    ∃ V : P × Λ → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      V (p₀, 0) = const 1 α (unitBallOpens ℂ) (Φ 0) ∧ ContDiffAt ℝ n V (p₀, 0) ∧
      (∀ᶠ q in 𝓝 (p₀, (0 : Λ)), IsForcedDisc ι (fun y ↦ G (q.1, y)) (V q) ∧
        (V q).closureExtend 1 = Φ q.2) ∧
      ∀ᶠ r in 𝓝 (p₀, const 1 α (unitBallOpens ℂ) (Φ 0)),
        IsForcedDisc ι (fun y ↦ G (r.1, y)) r.2 →
          ∀ y : Λ, (y : E) ∈ Φ.source → Φ y = r.2.closureExtend 1 → r.2 = V (r.1, y) := by
  obtain ⟨T, T', hT0, hT, hTΦ, hT', hTT'⟩ := exists_postcomposition hα0 hα1 h0 hΦ hΦs
  have hN (z) (hz : z ∈ closedBall (0 : ℂ) 1) :
      ContDiffAt ℝ (n + 2 : ℕ) (pullbackEquation Φ G) (p₀, z, 0, 0) :=
    contDiffAt_pullbackEquation hΦ (hG z hz)
  -- The forcing at `p₀` has derivative zero in `w` at `Φ 0`.
  have hGw (z) (hz : z ∈ ball (0 : ℂ) 1) :
      HasFDerivAt (fun w ↦ G (p₀, z, w)) (0 : E →L[ℝ] E) (Φ 0) := by
    rw [← (hG0 z hz).2]
    refine DifferentiableAt.hasFDerivAt (DifferentiableAt.comp (g := G) (Φ 0) ?_ (by fun_prop))
    exact (hG z (ball_subset_closedBall hz)).differentiableAt (by simp)
  obtain ⟨S, hS0, hS, hSsol, hSuniq⟩ := hΛ.exists_contDiffAt_forall_eq_zero hα0 hα1 hn hN
    (fun z hz ↦ by simp [pullbackEquation, (hG0 z hz).1])
    fun z hz ↦ fderiv_pullbackEquation (hΦ.of_le (by norm_cast; omega)) hΦD
      ((hN z (ball_subset_closedBall hz)).differentiableAt (by simp)) (hGw z hz)
  -- A disc `T v` is forced exactly when `v` solves the equation in the straightened coordinates.
  have hiff := eventually_isForcedDisc_comp_iff (hΦ.of_le (by norm_cast; omega)) hΦΛ hTΦ
  have hSc : Tendsto (fun q ↦ (S q).val) (𝓝 (p₀, 0)) (𝓝 0) := by
    have h := continuous_subtypeVal.continuousAt.comp hS.continuousAt
    simpa only [ContinuousAt, comp_def, hS0, Submodule.coe_zero] using h
  refine ⟨fun q ↦ T (S q).val, by simp [hS0, hT0], ?_, ?_, ?_⟩
  · refine ContDiffAt.comp (g := T) (p₀, (0 : Λ)) (by simpa [hS0] using hT) ?_
    exact (totallyRealBoundarySubspace Λ α).subtypeL.contDiff.contDiffAt.comp _ hS
  · filter_upwards [hSsol, hSc.eventually hiff] with q hq hq'
    refine ⟨(hq'.2 _).2 ⟨(S q).property, fun z ↦ sub_eq_zero.1 (hq.1 z)⟩, ?_⟩
    rw [hq'.1, hq.2]
  · -- Transport the uniqueness statement for `X_Λ` to the ambient space `C^{1,α}`.
    have hind : Topology.IsInducing (Prod.map (id : P → P)
        (Subtype.val : totallyRealBoundarySubspace Λ α → _)) := .prodMap .id .subtypeVal
    rw [hind.nhds_eq_comap, eventually_comap] at hSuniq
    have hc : Tendsto (fun r : P × CkHolderSpaceOn 1 α (unitBallOpens ℂ) E ↦ (r.1, T' r.2))
        (𝓝 (p₀, const 1 α (unitBallOpens ℂ) (Φ 0))) (𝓝 (p₀, 0)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact tendsto_id.prodMap hT'
    have hsnd : Tendsto (fun r : P × CkHolderSpaceOn 1 α (unitBallOpens ℂ) E ↦ T' r.2)
        (𝓝 (p₀, const 1 α (unitBallOpens ℂ) (Φ 0))) (𝓝 0) := (continuous_snd.tendsto _).comp hc
    have hsource := eventually_forall_closureExtend_mem (k := 0) (α := α)
      (convex_unitBallOpens ℂ) (0 : E) (Φ.open_source.mem_nhds h0)
    rw [CkHolderSpaceOn.const_zero, closure_unitBallOpens] at hsource
    filter_upwards [hc.eventually hSuniq, hsnd.eventually (hiff.and hsource),
      continuousAt_snd.eventually hTT'] with r hr hr' hrT hforced y hys hy
    rw [← hrT] at hforced hy
    obtain ⟨hmem, heq⟩ := (hr'.1.2 _).1 hforced
    rw [hr'.1.1] at hy
    have h := hr (r.1, ⟨T' r.2, hmem⟩) rfl (fun z ↦ sub_eq_zero.2 (heq z)) y
      (Φ.injOn (hr'.2 1 (by simp)) hys hy.symm)
    rw [h, hrT]

end Straightened

section Chart

variable [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The chart of forced discs at a constant disc.** Let `ι : N → E` be a totally real embedding
of class `C^(n+3)`, `n ≠ 0`, in a finite-dimensional complex vector space, and let `0 < α < 1`. Let
`G (p, z, w)` be a forcing which depends on a parameter `p`, is `C^(n+2)` at `(p₀, z, ι x₀)` for
`|z| ≤ 1`, and for `p = p₀` and `|z| < 1` vanishes at `w = ι x₀` together with its derivative in
`w`. Then there is a map
`U : P × N → C^{1,α}(D, E)`, of class `C^n` at `(p₀, x₀)`, where its value is the constant disc
`ι x₀`, such that

* for `(p, x)` near `(p₀, x₀)`, the disc `u = U (p, x)` solves `u_s + i u_t = G (p, z, u)`, has
  boundary on `ι(N)`, and passes through `ι x` at the boundary point `1`;
* for `(p, u)` near `(p₀, ι x₀)`, if `u` is such a disc with `u(1) = ι x`, then `u = U (p, x)`.

So near the constant disc the forced discs are parametrized by `(p, u(1))`. -/
theorem IsTotallyRealEmbedding.exists_contMDiffAt_isForcedDisc {n : ℕ} (hn : n ≠ 0)
    {ι : N → E}
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) (n + 3 : ℕ)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) {G : P × ℂ × E → E} {p₀ : P} {x₀ : N}
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ (n + 2 : ℕ) G (p₀, z, ι x₀))
    (hG0 : ∀ z ∈ ball (0 : ℂ) 1,
      G (p₀, z, ι x₀) = 0 ∧ fderiv ℝ (fun w ↦ G (p₀, z, w)) (ι x₀) = 0) :
    ∃ U : P × N → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      U (p₀, x₀) = const 1 α (unitBallOpens ℂ) (ι x₀) ∧
      ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, CkHolderSpaceOn 1 α (unitBallOpens ℂ) E) n U (p₀, x₀) ∧
      (∀ᶠ q in 𝓝 (p₀, x₀), IsForcedDisc ι (fun y ↦ G (q.1, y)) (U q) ∧
        (U q).closureExtend 1 = ι q.2) ∧
      ∀ᶠ r in 𝓝 (p₀, const 1 α (unitBallOpens ℂ) (ι x₀)),
        IsForcedDisc ι (fun y ↦ G (r.1, y)) r.2 →
          ∀ x : N, r.2.closureExtend 1 = ι x → r.2 = U (r.1, x) := by
  have : FiniteDimensional ℂ E := FiniteDimensional.right ℝ ℂ E
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hιs := h.isSmoothEmbedding.contMDiff.contMDiffAt (x := x₀)
  let D : F →L[ℝ] E := mfderiv I' 𝓘(ℝ, E) ι x₀
  have hDΛ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E I).restrictScalars ℝ) D.range :=
    h.isMaximalTotallyReal_range_mfderiv x₀
  have hι := h.isSmoothEmbedding.isEmbedding.isInducing
  obtain ⟨Φ, a, h0, hΦ0, hΦ, hΦs, hΦD, ha0, ha, haΦ, hΦΛ, hgood⟩ :=
    exists_openPartialHomeomorph_mem_range_iff (by simp) hι hιs
      (D := D) (hιs.mdifferentiableAt (by simp)).hasMFDerivAt
      (h.isMaximalTotallyRealMap.mfderiv_injective h.two_mul_finrank x₀)
  rw [← hΦ0] at hG hG0 hΦs hgood ⊢
  obtain ⟨V, hV0, hV, hVsol, hVuniq⟩ := exists_contDiffAt_isForcedDisc_of_straightening hDΛ hα0
    hα1 hn h0 hΦ hΦs hΦD hΦΛ hG hG0
  have hb : ContMDiffAt (𝓘(ℝ, P).prod I') 𝓘(ℝ, P × D.range) n
      (fun q : P × N ↦ (q.1, a q.2)) (p₀, x₀) :=
    contMDiffAt_fst.prodMk_space
      ((ha.of_le (by norm_cast; omega)).comp (p₀, x₀) contMDiffAt_snd)
  have hbc : Tendsto (fun q : P × N ↦ (q.1, a q.2)) (𝓝 (p₀, x₀)) (𝓝 (p₀, 0)) := by
    simpa only [ContinuousAt, ha0] using hb.continuousAt
  refine ⟨fun q ↦ V (q.1, a q.2), by simp [ha0, hV0], ?_, ?_, ?_⟩
  · exact ContMDiffAt.comp (p₀, x₀) (by simpa only [ha0] using hV.contMDiffAt) hb
  · filter_upwards [hbc.eventually hVsol, continuousAt_snd.eventually haΦ] with q hq hq'
    exact ⟨hq.1, hq.2.trans hq'⟩
  · -- A point `x` with `ι x = u(1)` has `ι x` close to `ι x₀`, so `ι x = Φ (a x)`.
    have hV := eventually_forall_closureExtend_mem (k := 0) (α := α) (convex_unitBallOpens ℂ)
      (Φ 0) hgood
    rw [closure_unitBallOpens] at hV
    filter_upwards [hVuniq, continuousAt_snd.eventually hV] with r hr hr' hforced x hx
    obtain ⟨hx₁, hx₂⟩ := hr' 1 (by simp) x hx.symm
    exact hr hforced (a x) hx₂ hx₁

/-- **Forced discs with a fixed boundary value at `1`.** Under the hypotheses of
`TauCeti.IsTotallyRealEmbedding.exists_contMDiffAt_isForcedDisc`, there is a map
`U : P → C^{1,α}(D, E)`, of class `C^n` at `p₀`, where its value is the constant disc `ι x₀`, such
that for `(p, u)` near `(p₀, ι x₀)` the forced discs `u` with boundary on `ι(N)` and
`u(1) = ι x₀` are exactly the discs `u = U p`. For `P = ℝ` and `p₀ = 0`, the solutions `(λ, u)`
near the constant disc with `u(1) = ι x₀` and `λ ≥ 0` are therefore the graph of `λ ↦ U λ`. -/
theorem IsTotallyRealEmbedding.exists_contDiffAt_isForcedDisc_and_eq_iff {n : ℕ} (hn : n ≠ 0)
    {ι : N → E}
    (h : IsTotallyRealEmbedding I' 𝓘(ℝ, E) (n + 3 : ℕ)
      (fun _ ↦ AlmostComplexStructure.ofComplexModule E) ι)
    (hα0 : 0 < α) (hα1 : α < 1) {G : P × ℂ × E → E} {p₀ : P} {x₀ : N}
    (hG : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ (n + 2 : ℕ) G (p₀, z, ι x₀))
    (hG0 : ∀ z ∈ ball (0 : ℂ) 1,
      G (p₀, z, ι x₀) = 0 ∧ fderiv ℝ (fun w ↦ G (p₀, z, w)) (ι x₀) = 0) :
    ∃ U : P → CkHolderSpaceOn 1 α (unitBallOpens ℂ) E,
      U p₀ = const 1 α (unitBallOpens ℂ) (ι x₀) ∧ ContDiffAt ℝ n U p₀ ∧
      ∀ᶠ r in 𝓝 (p₀, const 1 α (unitBallOpens ℂ) (ι x₀)),
        IsForcedDisc ι (fun y ↦ G (r.1, y)) r.2 ∧ r.2.closureExtend 1 = ι x₀ ↔ r.2 = U r.1 := by
  obtain ⟨U, hU0, hU, hUsol, hUuniq⟩ := h.exists_contMDiffAt_isForcedDisc hn hα0 hα1 hG hG0
  refine ⟨fun p ↦ U (p, x₀), hU0, ?_, ?_⟩
  · exact (ContMDiffAt.comp p₀ hU (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  · have hc : Tendsto (fun p : P ↦ (p, x₀)) (𝓝 p₀) (𝓝 (p₀, x₀)) :=
      (continuous_id.prodMk continuous_const).tendsto p₀
    filter_upwards [hUuniq, continuousAt_fst.eventually (hc.eventually hUsol)] with r hr hr'
    exact ⟨fun hu ↦ hr hu.1 x₀ hu.2, fun hu ↦ hu ▸ hr'⟩

end Chart

end TauCeti
