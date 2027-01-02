/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Positive `(1,1)`-forms are controlled by spanning complex lines

Let `j` be an endomorphism of a real normed space `F`. A two-form `p` is a positive `(1,1)`-form
for `j` (`ContinuousAlternatingMap.IsPositiveOneOne`) if `p(j v, w) = -p(v, j w)` and
`p(v, j v) ≥ 0`. The definition makes sense for any endomorphism; the positive `(1,1)`-forms form a
convex cone, stable under pullback by maps intertwining the endomorphisms. No inner product is
needed. For an orthogonal almost complex structure of an inner product space, this is the cone
`TauCeti.AlmostComplexStructure.positiveCone`
(`TauCeti.AlmostComplexStructure.mem_positiveCone_iff_isPositiveOneOne`).

When `j` is an almost complex structure, `j² = -1`, the Cauchy–Schwarz inequality for the form
`(v, w) ↦ p(v, j w)` shows that a positive `(1,1)`-form is controlled by its values `p(ξ, j ξ)` on
complex lines: if the lines through finitely many vectors `ξ i` span `F`, then
`‖p‖ ≤ C ∑ i, p(ξ i, j (ξ i))`. The constant can be chosen uniformly for almost complex
structures `j` close to a given `j₀`
(`TauCeti.exists_eventually_forall_norm_le_mul_sum_of_surjective_complexLineSum`).

## Main definitions

* `ContinuousAlternatingMap.IsPositiveOneOne p j`: the two-form `p` is a positive `(1,1)`-form
  for `j`.
* `TauCeti.complexLineSum ξ j`: the linear map `(a, b) ↦ ∑ i, (a i • ξ i + b i • j (ξ i))`, whose
  range is the span of the complex lines through the `ξ i` (`TauCeti.range_complexLineSum`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter III, §1 (positive
  forms).
-/

public section

noncomputable section

open Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} [Fintype ι]

/-- A two-form `p` is a **positive `(1,1)`-form** for the endomorphism `j` if
`p(j v, w) = -p(v, j w)` and `p(v, j v) ≥ 0`. -/
structure ContinuousAlternatingMap.IsPositiveOneOne (p : F [⋀^Fin 2]→L[ℝ] ℝ) (j : F →L[ℝ] F) :
    Prop where
  /-- The endomorphism `j` is skew for `p`. -/
  apply_map_left : ∀ v w, p ![j v, w] = -p ![v, j w]
  /-- The form `p` is nonnegative on the complex lines of `j`. -/
  nonneg : ∀ v, 0 ≤ p ![v, j v]

namespace TauCeti

/-! ### Sums of vectors in complex lines -/

/-- The real linear map sending coefficients `(a, b)` to `∑ i, (a i • ξ i + b i • j (ξ i))`. It is
onto if and only if the complex lines of `j` through the vectors `ξ i` span the space. -/
def complexLineSum (ξ : ι → F) (j : F →L[ℝ] F) : (ι → ℝ × ℝ) →L[ℝ] F :=
  ∑ i, ((ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.proj i).smulRight (ξ i) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.proj i).smulRight (j (ξ i)))

@[simp]
theorem complexLineSum_apply (ξ : ι → F) (j : F →L[ℝ] F) (w : ι → ℝ × ℝ) :
    complexLineSum ξ j w = ∑ i, ((w i).1 • ξ i + (w i).2 • j (ξ i)) := by
  simp [complexLineSum]

/-- The map `TauCeti.complexLineSum ξ j` depends continuously on the vectors `ξ` and on `j`. -/
theorem continuous_complexLineSum :
    Continuous fun q : (ι → F) × (F →L[ℝ] F) ↦ complexLineSum q.1 q.2 := by
  refine continuous_clm_apply.2 fun w ↦ ?_
  simp only [complexLineSum_apply]
  fun_prop

/-- The range of `TauCeti.complexLineSum ξ j` is the span of the vectors `ξ i` and `j (ξ i)`. -/
theorem range_complexLineSum (ξ : ι → F) (j : F →L[ℝ] F) :
    LinearMap.range (complexLineSum ξ j : (ι → ℝ × ℝ) →ₗ[ℝ] F) =
      Submodule.span ℝ (Set.range ξ ∪ Set.range fun i ↦ j (ξ i)) := by
  classical
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, rfl⟩
    rw [ContinuousLinearMap.coe_coe, complexLineSum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨i, rfl⟩)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩)))
  · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Pi.single i (1, 0), by simp [Pi.single_apply, apply_ite, ite_smul]⟩
    · exact ⟨Pi.single i (0, 1), by simp [Pi.single_apply, apply_ite, ite_smul]⟩

/-- The map `TauCeti.complexLineSum ξ j` is onto if and only if the vectors `ξ i` and `j (ξ i)`
span the space. -/
theorem surjective_complexLineSum_iff {ξ : ι → F} {j : F →L[ℝ] F} :
    Function.Surjective (complexLineSum ξ j) ↔
      Submodule.span ℝ (Set.range ξ ∪ Set.range fun i ↦ j (ξ i)) = ⊤ := by
  rw [← range_complexLineSum, LinearMap.range_eq_top, ContinuousLinearMap.coe_coe]

end TauCeti

/-! ### Positive forms on complex lines -/

namespace ContinuousAlternatingMap.IsPositiveOneOne

open TauCeti

variable {j : F →L[ℝ] F} {p q : F [⋀^Fin 2]→L[ℝ] ℝ}

/-- The zero form is a positive `(1,1)`-form. -/
theorem zero : (0 : F [⋀^Fin 2]→L[ℝ] ℝ).IsPositiveOneOne j :=
  ⟨fun _ _ ↦ by simp, fun _ ↦ le_rfl⟩

/-- The sum of two positive `(1,1)`-forms is a positive `(1,1)`-form. -/
theorem add (hp : p.IsPositiveOneOne j) (hq : q.IsPositiveOneOne j) :
    (p + q).IsPositiveOneOne j :=
  ⟨fun v w ↦ by simp only [add_apply, hp.apply_map_left, hq.apply_map_left, neg_add],
    fun v ↦ add_nonneg (hp.nonneg v) (hq.nonneg v)⟩

/-- A nonnegative multiple of a positive `(1,1)`-form is a positive `(1,1)`-form. -/
theorem smul (hp : p.IsPositiveOneOne j) {c : ℝ} (hc : 0 ≤ c) : (c • p).IsPositiveOneOne j :=
  ⟨fun v w ↦ by simp only [smul_apply, hp.apply_map_left, smul_eq_mul, mul_neg],
    fun v ↦ mul_nonneg hc (hp.nonneg v)⟩

/-- A positive `(1,1)`-form is invariant under an almost complex structure `j`, `j² = -1`. -/
theorem apply_map_map (hp : p.IsPositiveOneOne j) (hj : ∀ v, j (j v) = -v) (v w : F) :
    p ![j v, j w] = p ![v, w] := by
  rw [hp.apply_map_left, hj, p.apply_vecCons_neg_right, neg_neg]

/-- The pullback of a positive `(1,1)`-form by a map intertwining the endomorphisms is a positive
`(1,1)`-form. -/
theorem compContinuousLinearMap {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {j' : F' →L[ℝ] F'} {L : F' →L[ℝ] F} (hp : p.IsPositiveOneOne j)
    (hL : ∀ v, L (j' v) = j (L v)) : (p.compContinuousLinearMap L).IsPositiveOneOne j' := by
  refine ⟨fun v w ↦ ?_, fun v ↦ ?_⟩
  · rw [compContinuousLinearMap_apply_vecCons_two, compContinuousLinearMap_apply_vecCons_two, hL,
      hL, hp.apply_map_left]
  · rw [compContinuousLinearMap_apply_vecCons_two, hL]
    exact hp.nonneg _

/-- The Cauchy–Schwarz inequality for the form `(v, w) ↦ p(v, j w)` of a positive `(1,1)`-form,
with the arithmetic mean of the two values. -/
theorem abs_apply_map_le (hp : p.IsPositiveOneOne j) (v w : F) :
    |p ![v, j w]| ≤ (p ![v, j v] + p ![w, j w]) / 2 := by
  have h1 := hp.nonneg (v + w)
  have h2 := hp.nonneg (v + (-1 : ℝ) • w)
  have h3 : p ![w, j v] = p ![v, j w] := by
    rw [p.apply_vecCons_swap (j v) w, hp.apply_map_left, neg_neg]
  simp only [map_add, map_smul, p.vecCons_add, p.vecCons_smul, p.apply_vecCons_add_right,
    p.apply_vecCons_smul_right, smul_eq_mul] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- On combinations of the vectors `ξ i` and `j (ξ i)`, for an almost complex structure `j`,
`j² = -1`, a positive `(1,1)`-form is bounded by `4 n² ‖w‖ ‖w'‖ ∑ i, p(ξ i, j (ξ i))`, where `n`
is the number of vectors and `w`, `w'` are the coefficients of the two arguments. -/
theorem abs_apply_complexLineSum_le (hp : p.IsPositiveOneOne j) (hj : ∀ v, j (j v) = -v)
    (ξ : ι → F) (w w' : ι → ℝ × ℝ) :
    |p ![complexLineSum ξ j w, complexLineSum ξ j w']| ≤
      4 * Fintype.card ι ^ 2 * ‖w‖ * ‖w'‖ * ∑ i, p ![ξ i, j (ξ i)] := by
  set Q := ∑ i, p ![ξ i, j (ξ i)]
  have hq (i) : p ![ξ i, j (ξ i)] ≤ Q :=
    Finset.single_le_sum (f := fun i ↦ p ![ξ i, j (ξ i)]) (fun i _ ↦ hp.nonneg _)
      (Finset.mem_univ i)
  have hjq (v) : p ![j v, j (j v)] = p ![v, j v] := hp.apply_map_map hj v (j v)
  have b1 (i k) : |p ![ξ i, j (ξ k)]| ≤ Q :=
    (hp.abs_apply_map_le _ _).trans (by linarith [hq i, hq k])
  have b2 (i k) : |p ![ξ i, ξ k]| ≤ Q := by
    have h := hp.abs_apply_map_le (ξ i) (j (ξ k))
    rw [hjq, hj, p.apply_vecCons_neg_right, abs_neg] at h
    exact h.trans (by linarith [hq i, hq k])
  have b3 (i k) : |p ![j (ξ i), ξ k]| ≤ Q := by rw [hp.apply_map_left, abs_neg]; exact b1 i k
  have b4 (i k) : |p ![j (ξ i), j (ξ k)]| ≤ Q := by
    have h := hp.abs_apply_map_le (j (ξ i)) (ξ k)
    rw [hjq] at h
    exact h.trans (by linarith [hq i, hq k])
  let L (y : F) : F →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ p ![x, y], map_add' := p.vecCons_add ![y],
      map_smul' := p.vecCons_smul ![y] }
  have hL (x y : F) : p ![x, y] = L y x := rfl
  have hw (u : ι → ℝ × ℝ) (i) : |(u i).1| ≤ ‖u‖ ∧ |(u i).2| ≤ ‖u‖ :=
    ⟨(norm_fst_le (u i)).trans (norm_le_pi_norm u i),
      (norm_snd_le (u i)).trans (norm_le_pi_norm u i)⟩
  have gen {y : F} {M : ℝ} (h1 : ∀ i, |p ![ξ i, y]| ≤ M) (h2 : ∀ i, |p ![j (ξ i), y]| ≤ M)
      (u : ι → ℝ × ℝ) : |p ![complexLineSum ξ j u, y]| ≤ 2 * Fintype.card ι * ‖u‖ * M := by
    simp only [hL] at h1 h2 ⊢
    rw [complexLineSum_apply, _root_.map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : ι, 2 * (‖u‖ * M) := Finset.sum_le_sum fun i _ ↦ by
          rw [(L y).map_add, (L y).map_smul, (L y).map_smul, smul_eq_mul, smul_eq_mul]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, two_mul]
          exact add_le_add (mul_le_mul (hw u i).1 (h1 i) (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (hw u i).2 (h2 i) (abs_nonneg _) (norm_nonneg _))
      _ = _ := by simp; ring
  refine (gen (M := 2 * Fintype.card ι * ‖w'‖ * Q) (fun i ↦ ?_) (fun i ↦ ?_) w).trans_eq (by ring)
  · rw [p.apply_vecCons_swap, abs_neg]
    exact gen (fun k ↦ by rw [p.apply_vecCons_swap, abs_neg]; exact b2 i k)
      (fun k ↦ by rw [p.apply_vecCons_swap, abs_neg]; exact b1 i k) w'
  · rw [p.apply_vecCons_swap, abs_neg]
    exact gen (fun k ↦ by rw [p.apply_vecCons_swap, abs_neg]; exact b3 i k)
      (fun k ↦ by rw [p.apply_vecCons_swap, abs_neg]; exact b4 i k) w'

end ContinuousAlternatingMap.IsPositiveOneOne

namespace TauCeti

/-- **Positive forms are controlled by spanning complex lines.** If the complex lines of `j₀`
through the vectors `ξ i` span `F`, then there is a constant `C` such that, for every almost complex
structure `j` close to `j₀`, a positive `(1,1)`-form for `j` has norm at most `C` times the sum of
its values on the complex lines of `j` through the `ξ i`. -/
theorem exists_eventually_forall_norm_le_mul_sum_of_surjective_complexLineSum
    [FiniteDimensional ℝ F] {ξ : ι → F} {j₀ : F →L[ℝ] F}
    (hξ : Function.Surjective (complexLineSum ξ j₀)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ j in 𝓝 j₀, (∀ v, j (j v) = -v) →
      ∀ p : F [⋀^Fin 2]→L[ℝ] ℝ, p.IsPositiveOneOne j → ‖p‖ ≤ C * ∑ i, p ![ξ i, j (ξ i)] := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨R, hR⟩ := (complexLineSum ξ j₀).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hξ)
  have hc : Continuous fun j : F →L[ℝ] F ↦ complexLineSum ξ j :=
    continuous_complexLineSum.comp (by fun_prop : Continuous fun j : F →L[ℝ] F ↦ (ξ, j))
  set A := 2 * ‖R‖
  refine ⟨4 * Fintype.card ι ^ 2 * A ^ 2, by positivity, ?_⟩
  filter_upwards [ContinuousLinearMap.eventually_exists_rightInverse_norm_le hc.continuousAt hR]
    with j ⟨T, hT, hTA⟩ hj p hp
  have hQ0 : 0 ≤ ∑ i, p ![ξ i, j (ξ i)] := Finset.sum_nonneg fun i _ ↦ hp.nonneg _
  have hT (x : F) : complexLineSum ξ j (T x) = x := DFunLike.congr_fun hT x
  refine p.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [Fin.prod_univ_two]
  conv_lhs => rw [hv, ← hT (v 0), ← hT (v 1)]
  refine (hp.abs_apply_complexLineSum_le hj ξ _ _).trans ?_
  calc _ ≤ 4 * Fintype.card ι ^ 2 * (A * ‖v 0‖) * (A * ‖v 1‖) * ∑ i, p ![ξ i, j (ξ i)] := by
        gcongr <;> exact T.le_of_opNorm_le hTA _
    _ = _ := by ring

end TauCeti
