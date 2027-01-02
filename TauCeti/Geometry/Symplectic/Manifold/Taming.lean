/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.Riemannian
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.Riemannian.Comparison

/-!
# Uniform estimates for a taming two-form

Let `M` be a manifold with a continuous Riemannian metric and let the two-form `σ` tame the smooth
almost complex structure `J`: `σ(v, J v) > 0` for every nonzero tangent vector `v`. The metric is
not assumed compatible with `J`. Over a compact set of base points the taming is uniform,
`c |v|² ≤ σ(v, J v)` with `c > 0`, and `|θ(v, J v)| ≤ C |v|²` for every two-form `θ`, because the
bilinear forms `θ(·, J ·)` vary continuously. Both estimates hold uniformly for a family `q ↦ J q`
of almost complex structures, evaluated at points `b q` of `M`, over a compact set of parameters
`q` along which the endomorphisms `J q (b q)` vary continuously. Independently of any two-form,
`J` itself is bounded over a compact set, `|J v| ≤ K |v|`.

## Main results

* `TauCeti.SmoothTwoForm.exists_pos_forall_mul_norm_sq_le_eval₂`: `c |v|² ≤ σ(v, J v)`, uniformly
  over a compact family of structures tamed by `σ`.
* `TauCeti.SmoothTwoForm.exists_forall_abs_eval₂_le_mul_norm_sq`: `|θ(v, J v)| ≤ C |v|²`, uniformly
  over a compact family of almost complex structures.
* `TauCeti.SmoothAlmostComplexStructure.exists_norm_apply_le`: `|J v| ≤ K |v|` over a compact set,
  for any smooth almost complex structure `J`.
* `TauCeti.SmoothTwoForm.Tames.exists_mul_norm_sq_le_and_norm_le`: for a single `J` tamed by `σ`,
  `c₀ |v|² ≤ σ(v, J v)` and `|J v| ≤ K |v|` over a compact set.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace SmoothTwoForm

section Family

variable {X : Type*} [TopologicalSpace X] {b : X → M} {J : X → SmoothAlmostComplexStructure I M}

/-- The bilinear form `-σ(J ·, ·)` is `σ(·, J ·)` on the diagonal. -/
private theorem neg_flat_comp_apply_self (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) (x : M) (v : TangentSpace I x) :
    ((-σ).flat x).comp (J.toEndomorphism x) v v = σ.eval₂ x v (J x v) := by
  rw [ContinuousLinearMap.comp_apply, flat_apply, SmoothBundleForm.eval₂_neg,
    SmoothBundleForm.eval₂_swap, neg_neg]

/-- The bilinear forms `-σ(J q ·, ·)` at `b q` vary continuously with `q ∈ A`. -/
private theorem continuousOn_neg_flat_comp (σ : SmoothTwoForm I M) {A : Set X}
    (hJ : ContinuousOn (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b q)
      ((J q).toEndomorphism (b q))) A) :
    ContinuousOn (fun q ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (b q)
      (((-σ).flat (b q)).comp ((J q).toEndomorphism (b q)))) A :=
  ContinuousOn.clm_bundle_comp (F₃ := E →L[ℝ] ℝ) (E₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
    (ψ := fun q ↦ (-σ).flat (b q)) ((-σ).contMDiff_flat.continuous.comp_continuousOn
      ((FiberBundle.continuous_proj _ _).comp_continuousOn hJ)) hJ

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Uniform taming over a compact family.** Let `q ↦ J q` be almost complex structures whose
endomorphisms at the points `b q` vary continuously with `q` in a compact set `A`, and let `σ` tame
`J q` at `b q` for every `q ∈ A`. For a continuous Riemannian metric there is `c > 0` with
`c |v|² ≤ σ(v, J q v)` for every `q ∈ A` and every `v` tangent at `b q`. -/
theorem exists_pos_forall_mul_norm_sq_le_eval₂ [FiniteDimensional ℝ E] {σ : SmoothTwoForm I M}
    {A : Set X} (hJ : ContinuousOn (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b q)
      ((J q).toEndomorphism (b q))) A)
    (hA : IsCompact A)
    (hσ : ∀ q ∈ A, ∀ v : TangentSpace I (b q), v ≠ 0 → 0 < σ.eval₂ (b q) v (J q (b q) v)) :
    ∃ c > 0, ∀ q ∈ A, ∀ v : TangentSpace I (b q),
      c * ‖v‖ ^ 2 ≤ σ.eval₂ (b q) v (J q (b q) v) := by
  simp only [← neg_flat_comp_apply_self] at hσ ⊢
  exact hA.exists_pos_forall_mul_norm_sq_le_bundle (continuousOn_neg_flat_comp σ hJ) hσ

/-- **Uniform bounds on complex lines over a compact family.** Let `q ↦ J q` be almost complex
structures whose endomorphisms at the points `b q` vary continuously with `q` in a compact set `A`.
For a continuous Riemannian metric and a two-form `θ` there is `C ≥ 0` with
`|θ(v, J q v)| ≤ C |v|²` for every `q ∈ A` and every `v` tangent at `b q`. -/
theorem exists_forall_abs_eval₂_le_mul_norm_sq (θ : SmoothTwoForm I M)
    {A : Set X} (hJ : ContinuousOn (fun q ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) (b q)
      ((J q).toEndomorphism (b q))) A)
    (hA : IsCompact A) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ A, ∀ v : TangentSpace I (b q),
      |θ.eval₂ (b q) v (J q (b q) v)| ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨C, hC⟩ :=
    hA.exists_bound_of_continuousOn_bilinear_bundle (continuousOn_neg_flat_comp θ hJ)
  refine ⟨max C 0, le_max_right _ _, fun q hq v ↦ ?_⟩
  rw [← neg_flat_comp_apply_self, ← Real.norm_eq_abs, sq, ← mul_assoc]
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  gcongr
  exact (hC q hq).trans (le_max_left C 0)

end Family

end SmoothTwoForm

/-- **An almost complex structure is bounded on compact sets.** For a continuous Riemannian metric
on `M`, not assumed compatible with `J`, over each compact set `A` there is a constant `K ≥ 0` with
`|J v| ≤ K |v|`. -/
theorem SmoothAlmostComplexStructure.exists_norm_apply_le
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (J : SmoothAlmostComplexStructure I M) {A : Set M} (hA : IsCompact A) :
    ∃ K, 0 ≤ K ∧ ∀ x ∈ A, ∀ v : TangentSpace I x, ‖J x v‖ ≤ K * ‖v‖ := by
  -- The bilinear forms `⟪J ·, ·⟫` are bounded.
  obtain ⟨g, hg⟩ := IsContinuousRiemannianBundle.exists_continuous (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  have hψ : Continuous fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
      ((g x).comp (J.toEndomorphism x)) :=
    Continuous.clm_bundle_comp (F₃ := E →L[ℝ] ℝ) (E₃ := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
      (ψ := g) hg.1 J.toEndomorphism.contMDiff.continuous
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn_bilinear_bundle (b := id)
    (φ := fun x ↦ (g x).comp (J.toEndomorphism x)) hψ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx v ↦ ?_⟩
  -- `|J v|² = ⟪J v, J v⟫ ≤ C |v| |J v|`.
  have h : ‖J x v‖ * ‖J x v‖ ≤ max C 0 * ‖v‖ * ‖J x v‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, hg.2]
    refine (Real.le_norm_self _).trans
      ((ContinuousLinearMap.le_opNorm₂ ((g x).comp (J.toEndomorphism x)) v (J x v)).trans ?_)
    gcongr
    exact (hC x hx).trans (le_max_left C 0)
  rcases (norm_nonneg (J x v)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    positivity
  · exact le_of_mul_le_mul_right h h₀

namespace SmoothTwoForm

/-- **A taming form tames uniformly on compact sets.** For a continuous Riemannian metric on `M`,
not assumed compatible with `J`, and a two-form `σ` taming `J`, over each compact set `A` there are
constants `c₀ > 0` and `K ≥ 0` with `c₀ |v|² ≤ σ(v, J v)` and `|J v| ≤ K |v|`. The second bound
does not involve `σ`; it is `TauCeti.SmoothAlmostComplexStructure.exists_norm_apply_le`. -/
theorem Tames.exists_mul_norm_sq_le_and_norm_le [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {σ : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hσ : σ.Tames J) {A : Set M} (hA : IsCompact A) :
    ∃ c₀ > 0, ∃ K, 0 ≤ K ∧ ∀ x ∈ A, ∀ v : TangentSpace I x,
      c₀ * ‖v‖ ^ 2 ≤ σ.eval₂ x v (J x v) ∧ ‖J x v‖ ≤ K * ‖v‖ := by
  obtain ⟨c₀, hc₀, hc⟩ := exists_pos_forall_mul_norm_sq_le_eval₂ (b := id) (J := fun _ ↦ J)
    J.toEndomorphism.contMDiff.continuous.continuousOn hA fun x _ ↦ tames_iff.1 hσ x
  obtain ⟨K, hK, hJK⟩ := J.exists_norm_apply_le hA
  exact ⟨c₀, hc₀, K, hK, fun x hx v ↦ ⟨hc x hx v, hJK x hx v⟩⟩

end SmoothTwoForm

end TauCeti
