/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.OneForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame

/-!
# Operators of order zero on one-forms are bounded

Let `M` be a compact Riemannian manifold and `L` a real-linear operator from smooth real one-forms
to sections of a family of normed spaces. If `L` commutes with multiplication by smooth functions,
then `L a` at `x` depends only on `a` at `x`, and `|L a (x)| ≤ C |a(x)|` with a constant `C`
independent of `a` and `x`, as soon as every single `L a` is bounded
(`TauCeti.SmoothForm.exists_forall_norm_apply_le_of_map_funSMulₗ`).

The proof expands `a = ∑ᵢ a(Xᵢ) Xᵢ♭` in a finite Parseval frame of vector fields `Xᵢ`
(`IsCompact.exists_sum_inner_smul_apply_eq`), so that `L a = ∑ᵢ a(Xᵢ) L(Xᵢ♭)`. No continuity of
`L a` is needed, and the target need not be a bundle.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The smooth one-form `X♭ = ⟪X, ·⟫` of a smooth vector field `X`. -/
private def ofVectorField (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : SmoothForm I M ℝ 1 :=
  degreeOneEquiv.symm ⟨fun x ↦ innerSL ℝ (X x),
    IsContMDiffRiemannianBundle.contMDiff_innerSL.clm_bundle_apply X.contMDiff⟩

omit [FiniteDimensional ℝ E] in
private theorem ofVectorField_apply (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M)
    (v : Fin 1 → TangentSpace I x) : (ofVectorField X).val x v = ⟪X x, v 0⟫ :=
  degreeOneEquiv_symm_apply_apply _ x v

/-- **An operator of order zero on one-forms of a compact manifold is bounded.** Let `L` be a
real-linear operator from the smooth real one-forms on a compact Riemannian manifold to sections of
a family of normed spaces that commutes with multiplication by smooth functions. If every `L a` is
a bounded section, then `‖L a (x)‖ ≤ C ‖a♯ (x)‖` for a constant `C` independent of `a` and `x`,
where `a♯` is the metric dual of `a`. -/
theorem exists_forall_norm_apply_le_of_map_funSMulₗ [T2Space M] [CompactSpace M] {G : M → Type*}
    [∀ x, SeminormedAddCommGroup (G x)] [∀ x, NormedSpace ℝ (G x)]
    (L : SmoothForm I M ℝ 1 →ₗ[ℝ] ∀ x, G x)
    (hL : ∀ (f : C^∞⟮I, M; ℝ⟯) (a : SmoothForm I M ℝ 1) x, L (funSMulₗ f a) x = f x • L a x)
    (hbdd : ∀ a, ∃ C, ∀ x, ‖L a x‖ ≤ C) :
    ∃ C, ∀ (a : SmoothForm I M ℝ 1) x, ‖L a x‖ ≤ C * ‖RoughForm.metricDual a.val x‖ := by
  obtain ⟨N, X, -, hX⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  have hK (i : Fin N) : ∃ K, ∀ x, ‖X i x‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
        (X i).contMDiff.continuous).continuousOn
    exact ⟨K, fun x ↦ (le_abs_self _).trans (hK x (mem_univ x))⟩
  choose K hK using hK
  choose C hC using fun i ↦ hbdd (ofVectorField (X i))
  refine ⟨∑ i, K i * C i, fun a x ↦ ?_⟩
  -- The coefficients `a(Xᵢ)` of `a` in the frame.
  let c (i : Fin N) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ a.val y ![X i y], a.contMDiff_apply_vectorField (X i).contMDiff⟩
  have hc (i : Fin N) (y : M) : c i y = ⟪RoughForm.metricDual a.val y, X i y⟫ :=
    (RoughForm.inner_metricDual _).symm
  have ha : a = ∑ i, funSMulₗ (c i) (ofVectorField (X i)) := by
    refine Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hv : v = ![v 0] := (Matrix.vec_single_eq_const (v 0) ▸ funext fun i ↦ by
      rw [Subsingleton.elim i 0])
    simp only [Submodule.coe_sum, Finset.sum_apply, coe_funSMulₗ, _root_.sum_apply,
      _root_.smul_apply, ofVectorField_apply, hc]
    conv_lhs => rw [hv, ← RoughForm.inner_metricDual, ← hX y (mem_univ y)
      (RoughForm.metricDual a.val y), sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [real_inner_smul_left, real_inner_comm (X i y), smul_eq_mul]
  have hLa : L a x = ∑ i, c i x • L (ofVectorField (X i)) x := by
    conv_lhs => rw [ha, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ hL _ _ _
  rw [hLa, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, hc, mul_right_comm]
  refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_) (hC i x) (norm_nonneg _) ?_
  · rw [mul_comm]
    gcongr
    exact hK i x
  · exact mul_nonneg ((norm_nonneg _).trans (hK i x)) (norm_nonneg _)

end TauCeti.SmoothForm
