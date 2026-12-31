/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Normed.Operator.Basic

/-!
# The method of continuity

Let `E` be a Banach space, `F` a normed space, and `t ↦ L t` a family of continuous linear maps
`E →L[𝕜] F`, continuous in operator norm on a preconnected parameter set `S`. Suppose the family
satisfies an a priori estimate that is uniform in the parameter:

`‖x‖ ≤ C * ‖L t x‖` for every `t ∈ S` and every `x ∈ E`.

Then either every `L t`, `t ∈ S`, is surjective, or none is. So solvability of a single, simpler
problem (for instance one with constant coefficients) gives solvability along the whole family,
and the uniform estimate then makes every `L t` invertible with `‖(L t)⁻¹ y‖ ≤ C * ‖y‖`, the
inverse depending continuously on `t` in operator norm.

The proof is the classical one. If `L s` is surjective, the estimate makes it invertible with
inverse of norm at most `C`, and a Neumann series shows that every `M` with `C * ‖M - L s‖ < 1` is
invertible too (`ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt`). The radius `1 / C` does
not depend on `s`, so the set of parameters where `L t` is surjective is both
open and closed in `S`; preconnectedness concludes.

This is the abstract step behind existence theorems for linear elliptic and parabolic equations
with variable coefficients: the a priori Schauder estimate along the path from the Laplacian or
the heat operator to the given operator, together with solvability at the starting point, gives
solvability at the end point.

## Main declarations

* `IsCompact.exists_forall_norm_le_mul_norm_apply`: on a compact parameter set, a priori estimates
  for each member of the family give one that is uniform in the parameter.
* `IsPreconnected.surjective_iff_of_forall_norm_le`: the method of continuity for a family on a
  preconnected parameter set.
* `IsPreconnected.isInvertible_of_forall_norm_le` and
  `IsPreconnected.continuousOn_inverse_of_forall_norm_le`: once one member is surjective, every
  member is invertible and the inverses depend continuously on the parameter.
* `ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap`: the classical statement for the
  segment `t ↦ (1 - t) L₀ + t L₁`, `t ∈ [0, 1]`.
* `ContinuousLinearMap.existsUnique_mem_apply_eq_of_forall_norm_le_lineMap`: its form on a complete
  subspace, with estimates depending on `t`: if `L₀` maps the subspace onto `F`, then `L₁` maps it
  bijectively onto `F`.
* `ContinuousLinearMap.surjective_id_add_of_forall_norm_le`: `x ↦ x + P x` is surjective if
  `‖P x‖ ≤ C * ‖x + t • P x‖` for every `t ∈ [0, 1]`.
* `ContinuousLinearMap.lineMap_apply_sub_lineMap_apply`: two points of the segment differ by a
  multiple of `L₁ - L₀`.
* `TauCeti.exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc`: estimates with a zero-order shift
  `μ`, valid along `[0, 1]` above thresholds depending on the parameter, hold above one threshold
  for the whole segment.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity) and its use in Theorem 6.8.
-/

public section

open Function Set Filter Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]
  {S : Set X} {L : X → E →L[𝕜] F} {C : ℝ} {s t : X}

namespace IsCompact

omit [CompleteSpace E] in
/-- **A priori estimates are uniform on a compact parameter set.** Let `L` be a family of continuous
linear maps `E →L[𝕜] F`, continuous in operator norm on a compact set `S`, each of which satisfies
an a priori estimate `‖x‖ ≤ C t * ‖L t x‖`. Then one constant `C` serves for every `t ∈ S`. Near
each `t` the perturbation `L s - L t` is small compared with `1 / C t`, so `L s` satisfies the
estimate with constant `2 C t`, and finitely many such neighbourhoods cover `S`. -/
theorem exists_forall_norm_le_mul_norm_apply (hS : IsCompact S) (hL : ContinuousOn L S)
    (hC : ∀ t ∈ S, ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖L t x‖) :
    ∃ C : ℝ, ∀ t ∈ S, ∀ x, ‖x‖ ≤ C * ‖L t x‖ := by
  refine hS.induction_on (p := fun s ↦ ∃ C : ℝ, ∀ t ∈ s, ∀ x, ‖x‖ ≤ C * ‖L t x‖)
    ⟨0, fun _ h ↦ h.elim⟩ (fun s t hst ⟨C, hC⟩ ↦ ⟨C, fun r hr ↦ hC r (hst hr)⟩)
    (fun s t ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ ↦ ⟨max C₁ C₂, fun r hr x ↦ hr.elim
      (fun hr ↦ (h₁ r hr x).trans (by gcongr; exact le_max_left _ _))
      (fun hr ↦ (h₂ r hr x).trans (by gcongr; exact le_max_right _ _))⟩) fun t ht ↦ ?_
  obtain ⟨C, hCt⟩ := hC t ht
  set D := max C 0
  have hD0 : 0 ≤ D := le_max_right _ _
  have hlim : Tendsto (fun s ↦ ‖L s - L t‖) (𝓝[S] t) (𝓝 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.1 (hL t ht).tendsto
  refine ⟨_, hlim.eventually (gt_mem_nhds (inv_pos.2 (by positivity : (0 : ℝ) < 2 * (D + 1)))),
    2 * D, fun s hs x ↦ ?_⟩
  -- `‖x‖ ≤ D ‖L t x‖ ≤ D ‖L s x‖ + D ‖L s - L t‖ ‖x‖ ≤ D ‖L s x‖ + ‖x‖ / 2`.
  have h₁ : ‖x‖ ≤ D * ‖L t x‖ :=
    (hCt x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₂ : ‖L t x‖ ≤ ‖L s x‖ + ‖L s - L t‖ * ‖x‖ :=
    calc ‖L t x‖ = ‖L s x - (L s - L t) x‖ := by simp
      _ ≤ ‖L s x‖ + ‖(L s - L t) x‖ := norm_sub_le _ _
      _ ≤ ‖L s x‖ + ‖L s - L t‖ * ‖x‖ := by gcongr; exact (L s - L t).le_opNorm x
  have h₃ : D * (‖L s - L t‖ * ‖x‖) ≤ ‖x‖ / 2 := by
    have hs' : ‖L s - L t‖ * (2 * (D + 1)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hs.le (by positivity : (0 : ℝ) ≤ 2 * (D + 1))
      rwa [inv_mul_cancel₀ (by positivity)] at h
    nlinarith [norm_nonneg x, norm_nonneg (L s - L t)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ hD0]

end IsCompact

namespace IsPreconnected

/-- **The method of continuity.** Let `E` be a Banach space and `L` a family of continuous linear
maps `E →L[𝕜] F`, continuous in operator norm on a preconnected set `S`, satisfying the uniform
a priori estimate `‖x‖ ≤ C * ‖L t x‖` for `t ∈ S`. Then for `s, t ∈ S`, `L s` is surjective if
and only if `L t` is. -/
theorem surjective_iff_of_forall_norm_le (hS : IsPreconnected S) (hL : ContinuousOn L S)
    (hC : ∀ t ∈ S, ∀ x, ‖x‖ ≤ C * ‖L t x‖) (hs : s ∈ S) (ht : t ∈ S) :
    Surjective (L s) ↔ Surjective (L t) := by
  refine hS.induction₂ (fun s t ↦ Surjective (L s) ↔ Surjective (L t)) (fun s hs ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₁.trans h₂) (fun _ _ _ _ h ↦ h.symm) hs ht
  -- Near `s`, each of `L s` and `L t` is a perturbation of the other of size less than `1 / C`.
  have hlim : Tendsto (fun t ↦ C * ‖L t - L s‖) (𝓝[S] s) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hL s hs).tendsto).const_mul C
  filter_upwards [hlim.eventually (gt_mem_nhds one_pos), self_mem_nhdsWithin] with t h ht
  exact ⟨fun h' ↦ (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt h' (hC s hs) h).surjective,
    fun h' ↦ (ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt h' (hC t ht)
      (by rwa [norm_sub_rev])).surjective⟩

/-- **The method of continuity, invertible form.** Under the hypotheses of
`IsPreconnected.surjective_iff_of_forall_norm_le`, if one `L s`, `s ∈ S`, is surjective, then
every `L t`, `t ∈ S`, is invertible. Its inverse satisfies `‖(L t)⁻¹ y‖ ≤ C * ‖y‖` by
`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`. -/
theorem isInvertible_of_forall_norm_le (hS : IsPreconnected S) (hL : ContinuousOn L S)
    (hC : ∀ t ∈ S, ∀ x, ‖x‖ ≤ C * ‖L t x‖) (hs : s ∈ S) (ht : t ∈ S) (h : Surjective (L s)) :
    (L t).IsInvertible :=
  ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    ((hS.surjective_iff_of_forall_norm_le hL hC hs ht).1 h) (hC t ht)

/-- Under the hypotheses of `IsPreconnected.surjective_iff_of_forall_norm_le`, if one `L s`,
`s ∈ S`, is surjective, then the inverses `(L t)⁻¹` depend continuously on `t ∈ S` in operator
norm. -/
theorem continuousOn_inverse_of_forall_norm_le (hS : IsPreconnected S) (hL : ContinuousOn L S)
    (hC : ∀ t ∈ S, ∀ x, ‖x‖ ≤ C * ‖L t x‖) (hs : s ∈ S) (h : Surjective (L s)) :
    ContinuousOn (fun t ↦ (L t).inverse) S := fun t ht ↦
  ((hS.isInvertible_of_forall_norm_le hL hC hs ht h).contDiffAt_map_inverse
    (n := 0)).continuousAt.comp_continuousWithinAt (hL t ht)

end IsPreconnected

namespace ContinuousLinearMap

/-- **The method of continuity** (Gilbarg–Trudinger, Theorem 5.2). Let `E` be a Banach space and
`L₀, L₁ : E →L[𝕜] F`. If the operators `L t = (1 - t) L₀ + t L₁` satisfy the a priori estimate
`‖x‖ ≤ C * ‖L t x‖` for every `t ∈ [0, 1]`, then `L₀` is surjective if and only if `L₁` is. -/
theorem surjective_iff_of_forall_norm_le_lineMap [NormedSpace ℝ F] [SMulCommClass 𝕜 ℝ F]
    {L₀ L₁ : E →L[𝕜] F}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t x‖) :
    Surjective L₀ ↔ Surjective L₁ := by
  simpa using isPreconnected_Icc.surjective_iff_of_forall_norm_le
    AffineMap.lineMap_continuous.continuousOn hC (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)

/-- **The method of continuity for a perturbation of the identity.** Let `P` be a bounded operator
on a Banach space `E`, with `‖P x‖ ≤ C * ‖x + t • P x‖` for every `t ∈ [0, 1]` and every `x`. Then
`x ↦ x + P x` maps `E` onto itself. The norm of `P` may be large. -/
theorem surjective_id_add_of_forall_norm_le [NormedSpace ℝ E] [SMulCommClass 𝕜 ℝ E]
    {P : E →L[𝕜] E} (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖P x‖ ≤ C * ‖x + t • P x‖) :
    Surjective (ContinuousLinearMap.id 𝕜 E + P) := by
  refine (surjective_iff_of_forall_norm_le_lineMap (L₀ := ContinuousLinearMap.id 𝕜 E) (C := 1 + C)
    fun t ht x => ?_).1 surjective_id
  have hline : AffineMap.lineMap (ContinuousLinearMap.id 𝕜 E) (ContinuousLinearMap.id 𝕜 E + P) t x =
      x + t • P x := by
    simp [AffineMap.lineMap_apply, add_comm]
  rw [hline]
  calc ‖x‖ = ‖x + t • P x - t • P x‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + t • P x‖ + ‖t • P x‖ := norm_sub_le _ _
    _ ≤ ‖x + t • P x‖ + C * ‖x + t • P x‖ := by
      gcongr
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hC t ht x)
    _ = (1 + C) * ‖x + t • P x‖ := by ring

omit [CompleteSpace E] in
/-- **The method of continuity on a complete subspace.** Let `M` be a complete subspace of `E` and
`L₀, L₁ : E →L[𝕜] F`. If for each `t ∈ [0, 1]` the operator `L t = (1 - t) L₀ + t L₁` satisfies an
a priori estimate `‖x‖ ≤ C * ‖L t x‖` on `M`, with `C` depending on `t`, and `L₀` maps `M` onto
`F`, then for every `f ∈ F` there is exactly one `x ∈ M` with `L₁ x = f`. This is how boundary
value problems are solved: `M` is the space of functions satisfying the boundary condition. -/
theorem existsUnique_mem_apply_eq_of_forall_norm_le_lineMap [NormedSpace ℝ F]
    [SMulCommClass 𝕜 ℝ F] {L₀ L₁ : E →L[𝕜] F} (M : Submodule 𝕜 E) [CompleteSpace M]
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ x ∈ M, ‖x‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t x‖)
    (h₀ : ∀ f, ∃ x ∈ M, L₀ x = f) (f : F) : ∃! x, x ∈ M ∧ L₁ x = f := by
  -- The family `t ↦ L t` restricted to `M`, with an estimate uniform in `t`.
  set T : ℝ → M →L[𝕜] F := fun t => (AffineMap.lineMap L₀ L₁ t).comp M.subtypeL
  have hT : Continuous T := AffineMap.lineMap_continuous.clm_comp continuous_const
  obtain ⟨C, hC'⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hT.continuousOn
    fun t ht => by
      obtain ⟨C, hC⟩ := hC t ht
      exact ⟨C, fun x => hC x x.property⟩
  have hsurj₀ : Surjective (T 0) := fun f => by
    obtain ⟨x, hx, rfl⟩ := h₀ f
    exact ⟨⟨x, hx⟩, by simp [T]⟩
  obtain ⟨x, hx⟩ := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hT.continuousOn hC'
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).1 hsurj₀ f
  replace hx : L₁ x = f := by simpa [T] using hx
  refine ⟨x, ⟨x.property, hx⟩, fun y ⟨hy, hyf⟩ => ?_⟩
  -- `y - x ∈ M` and `L₁ (y - x) = 0`.
  have h := hC' 1 (right_mem_Icc.2 zero_le_one) ⟨y - x, M.sub_mem hy x.property⟩
  simp only [T, AffineMap.lineMap_apply_one, comp_apply, Submodule.subtypeL_apply, map_sub, hyf,
    hx, sub_self, norm_zero, mul_zero] at h
  exact sub_eq_zero.1 (Subtype.ext_iff.1 (norm_le_zero_iff.1 h))

/-- Two points of the segment `t ↦ (1 - t) L₀ + t L₁` of operators differ by a multiple of
`L₁ - L₀`: `L t x - L s x = (t - s) • (L₁ x - L₀ x)`. -/
theorem lineMap_apply_sub_lineMap_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L₀ L₁ : X →L[ℝ] Y) (t s : ℝ) (x : X) :
    AffineMap.lineMap L₀ L₁ t x - AffineMap.lineMap L₀ L₁ s x = (t - s) • (L₁ x - L₀ x) := by
  simp only [AffineMap.lineMap_apply_module, add_apply, smul_apply]
  module

end ContinuousLinearMap

namespace TauCeti

/-- **One threshold for a segment of shifted estimates.** Let `X μ i`, `D i` and `F t μ i` be real
numbers depending on a shift `μ`, a parameter `t` and an index `i` from an arbitrary type, with
`0 ≤ D i ≤ X μ i` and `F t μ i ≤ F s μ i + K |t - s| D i` for `μ ≥ 0` and `s, t ∈ [0, 1]`. If for
each `t ∈ [0, 1]` the estimate `X μ i ≤ C F t μ i` holds for every `i` once `μ` is above a
threshold depending on `t`, then one threshold serves every `t ∈ [0, 1]`, with the constant `2 C`.

This makes a priori estimates with a large zero-order shift, such as
`μ ‖u‖ + ‖D²u‖ ≤ C ‖L u - μ u‖`, uniform along the segment of operators of the method of
continuity: the threshold depends on the operator, but near each `t` the change of operator is
absorbed by the highest-order term `D i`, uniformly in `μ`. -/
theorem exists_forall_mem_Icc_le_two_mul_of_forall_mem_Icc {ι : Sort*} {X : ℝ → ι → ℝ}
    {D : ι → ℝ} {F : ℝ → ℝ → ι → ℝ} {C K : ℝ} (hD : ∀ i, 0 ≤ D i)
    (hDX : ∀ μ, 0 ≤ μ → ∀ i, D i ≤ X μ i)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ, 0 ≤ μ → ∀ i,
      F t μ i ≤ F s μ i + K * |t - s| * D i)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ lam₀ : ℝ, ∀ μ, lam₀ ≤ μ → ∀ i, X μ i ≤ C * F t μ i) :
    ∃ lam₀ : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ∀ μ, lam₀ ≤ μ → ∀ i, X μ i ≤ 2 * C * F t μ i := by
  refine isCompact_Icc.induction_on
    (p := fun S => ∃ lam₀ : ℝ, ∀ t ∈ S, ∀ μ, lam₀ ≤ μ → ∀ i, X μ i ≤ 2 * C * F t μ i)
    ⟨0, fun _ h => h.elim⟩ (fun _ _ hST ⟨lam₀, h⟩ => ⟨lam₀, fun t ht => h t (hST ht)⟩)
    (fun _ _ ⟨lam₁, h₁⟩ ⟨lam₂, h₂⟩ => ⟨max lam₁ lam₂, fun t ht μ hμ => ht.elim
      (fun ht => h₁ t ht μ ((le_max_left _ _).trans hμ))
      (fun ht => h₂ t ht μ ((le_max_right _ _).trans hμ))⟩) fun t ht => ?_
  obtain ⟨lam₀, hlam₀⟩ := h t ht
  have hFts (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (μ : ℝ) (hμ : 0 ≤ μ) (i : ι) :
      |F t μ i - F s μ i| ≤ |K| * |t - s| * D i := by
    have hK : K * |t - s| * D i ≤ |K| * |t - s| * D i := by
      have := hD i
      gcongr
      exact le_abs_self K
    have h₁ := hF s hs t ht μ hμ i
    have h₂ := hF t ht s hs μ hμ i
    rw [abs_sub_comm s t] at h₂
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- Within `ε` of `t`, the change of `F` is absorbed by the term `D i ≤ X μ i`.
  obtain ⟨ε, hε0, hCKε⟩ := exists_pos_mul_lt one_half_pos (|C| * |K|)
  refine ⟨Icc 0 1 ∩ Metric.ball t ε, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t hε0),
    max lam₀ 0, fun s ⟨hs01, hs⟩ μ hμ i => ?_⟩
  have hμ0 : 0 ≤ μ := (le_max_right _ _).trans hμ
  have hDX' := hDX μ hμ0 i
  have hst : |t - s| ≤ ε := by
    rw [abs_sub_comm]
    exact (Metric.mem_ball.1 hs).le
  have hX := hlam₀ μ ((le_max_left _ _).trans hμ) i
  have hsmall : C * (F t μ i - F s μ i) ≤ X μ i / 2 := by
    calc C * (F t μ i - F s μ i)
        ≤ |C| * |F t μ i - F s μ i| := (le_abs_self _).trans_eq (abs_mul _ _)
      _ ≤ |C| * (|K| * ε * X μ i) := mul_le_mul_of_nonneg_left ((hFts s hs01 μ hμ0 i).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hst (abs_nonneg K)) hDX' (hD i) (by positivity)))
          (abs_nonneg C)
      _ = |C| * |K| * ε * X μ i := by ring
      _ ≤ 1 / 2 * X μ i := mul_le_mul_of_nonneg_right hCKε.le ((hD i).trans hDX')
      _ = X μ i / 2 := by ring
  -- From `X ≤ C F t` and `C F t - C F s ≤ X / 2` follows `X / 2 ≤ C F s`.
  rw [mul_sub] at hsmall
  linarith

end TauCeti

end
