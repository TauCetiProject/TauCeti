/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.FixedPoint
import TauCeti.LinearAlgebra.AffineSpace.AffineMap

/-!
# The space `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`

The functions of `W^{k+1,p}(Ω)` whose first-order part lies in `W^{1,p}_0(Ω)` form a closed
subspace, the space on which the Dirichlet problem for a second-order operator is posed (for
`k = 1`). This file names it and proves the functional-analytic steps of the `W^{2,p}` theory
that take place on it. No boundedness or boundary regularity of `Ω` is assumed.

## Main declarations

* `TauCeti.Wkp.firstOrderW1p0Submodule`: the closed subspace `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` of
  `W^{k+1,p}(Ω)`, a Banach space.
* `TauCeti.Wkp.firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace`: the boundary condition
  `firstOrder k u ∈ W^{1,p}_0(Ω)` passes to weak limits in `W^{k+1,p}(Ω)`.
* `TauCeti.Wkp.exists_firstOrder_eq_and_norm_le`: on a closed subspace of `W^{1,p}_0(Ω)` whose
  functions lie in `W^{k+1,p}(Ω)`, the norm of `W^{k+1,p}(Ω)` is bounded by that of `W^{1,p}(Ω)`.
* `TauCeti.Wkp.exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator`:
  **Peetre's argument**: if the value map `W^{2,p}(Ω) → Lᵖ(Ω)` is compact, an operator
  `T : W^{2,p}(Ω) → Y` with `‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on
  `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)` is bounded below there.
* `TauCeti.Wkp.existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap`:
  **the method of continuity** on `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`: if every operator on the segment
  from `T₀` to `T₁` is bounded below there and `T₀` maps it onto `Y`, then `T₁ u = f` has exactly
  one solution there.
* `TauCeti.Wkp.value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap`: **agreement across
  exponents** along such a segment: if the operators on `W^{k+1,p}(Ω)` and on `W^{k+1,r}(Ω)` are
  bounded below along the segment, onto at its start, perturbed by operators that agree on
  functions with equal values, and have agreeing solutions at the start, then their solutions agree
  at the end. This is how integrability is improved by the method of continuity.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 5.2 (the method of continuity), the proof of Lemma 9.17, and Lemma 9.16 (agreement of
  solutions across exponents by the same iterates).
-/

public section

noncomputable section

namespace TauCeti.Wkp

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {mu : Measure F} [mu.IsAddHaarMeasure] {U : Opens F}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (mu U p) in
/-- **The space `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`**: the functions of `W^{k+1,p}(Ω)` whose first-order
part lies in `W^{1,p}_0(Ω)`, the Sobolev form of zero boundary values for the Dirichlet problem of
order two. -/
def firstOrderW1p0Submodule (k : ℕ) : Submodule ℝ (Wkp mu U p (k + 1)) :=
  (w1p0Submodule mu U p).toSubmodule.comap (firstOrderL k).toLinearMap

/-- A function lies in `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` exactly when its first-order part lies in
`W^{1,p}_0(Ω)`. -/
theorem mem_firstOrderW1p0Submodule {k : ℕ} {u : Wkp mu U p (k + 1)} :
    u ∈ firstOrderW1p0Submodule mu U p k ↔ firstOrder k u ∈ w1p0Submodule mu U p := by
  rw [firstOrderW1p0Submodule, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    firstOrderL_apply, ClosedSubmodule.mem_toSubmodule_iff]

variable (mu U p) in
/-- `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` is closed in `W^{k+1,p}(Ω)`. -/
theorem isClosed_firstOrderW1p0Submodule (k : ℕ) :
    IsClosed (firstOrderW1p0Submodule mu U p k : Set (Wkp mu U p (k + 1))) :=
  (w1p0Submodule mu U p).isClosed.preimage (firstOrderL k).continuous

instance (k : ℕ) : CompleteSpace (firstOrderW1p0Submodule mu U p k) :=
  (isClosed_firstOrderW1p0Submodule mu U p k).completeSpace_coe

/-- **The boundary condition passes to weak limits.** If `uₙ → u` weakly in `W^{k+1,p}(Ω)` and
eventually the first-order part of `uₙ` lies in `W^{1,p}_0(Ω)`, then so does that of `u`:
`W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)` is closed and convex, hence weakly closed. -/
theorem firstOrder_mem_w1p0Submodule_of_tendsto_toWeakSpace {ι : Type*} {l : Filter ι} [l.NeBot]
    {k : ℕ} {u : ι → Wkp mu U p (k + 1)} {u₀ : Wkp mu U p (k + 1)}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ _ (u n)) l (𝓝 (toWeakSpace ℝ _ u₀)))
    (hu0 : ∀ᶠ n in l, firstOrder k (u n) ∈ w1p0Submodule mu U p) :
    firstOrder k u₀ ∈ w1p0Submodule mu U p := by
  have hclosed := (firstOrderW1p0Submodule mu U p k).convex.isClosed_toWeakSpace_image ℝ
    (isClosed_firstOrderW1p0Submodule mu U p k)
  obtain ⟨w, hw, hweq⟩ := hclosed.mem_of_tendsto hu
    (hu0.mono fun n hn ↦ ⟨u n, mem_firstOrderW1p0Submodule.2 hn, rfl⟩)
  rw [(toWeakSpace ℝ _).injective hweq] at hw
  exact mem_firstOrderW1p0Submodule.1 hw

/-- On a closed subspace `V` of `W^{1,p}_0(Ω)`, for instance a finite-dimensional one, whose
functions lie in `W^{k+1,p}(Ω)`, the norm of `W^{k+1,p}(Ω)`, and with it each seminorm
(`TauCeti.Wkp.seminorm_le_norm`), is bounded by a constant times the norm of `W^{1,p}(Ω)`. This is
the closed graph theorem (`ContinuousLinearMap.exists_norm_le_of_range_le_range`). -/
theorem exists_firstOrder_eq_and_norm_le {k : ℕ} {V : Submodule ℝ (W1p0 mu U p)} [CompleteSpace V]
    (hreg : ∀ u ∈ V, ∃ w : Wkp mu U p (k + 1), firstOrder k w = (u : W1p mu U p)) :
    ∃ C, 0 ≤ C ∧ ∀ u ∈ V, ∃ w : Wkp mu U p (k + 1),
      firstOrder k w = (u : W1p mu U p) ∧ ‖w‖ ≤ C * ‖u‖ := by
  have hval {u : W1p0 mu U p} {w : Wkp mu U p (k + 1)} (h : firstOrder k w = (u : W1p mu U p)) :
      valueL (k + 1) w = W1p0.valueL u := by
    rw [valueL_apply, ← value_firstOrder, h, W1p0.valueL_apply]
  obtain ⟨C, hC, hbound⟩ := ContinuousLinearMap.exists_norm_le_of_range_le_range (E := V)
    (W1p0.valueL.comp V.subtypeL) (valueL (k + 1)) (valueL_injective (k + 1)) (by
      rintro _ ⟨u, rfl⟩
      obtain ⟨w, hw⟩ := hreg u u.property
      exact ⟨w, hval hw⟩)
  refine ⟨C, hC, fun u hu ↦ ?_⟩
  obtain ⟨w, hw⟩ := hreg u hu
  exact ⟨w, hw, hbound ⟨u, hu⟩ w (hval hw)⟩

/-- **Peetre's argument on `W^{2,p}(Ω) ∩ W^{1,p}_0(Ω)`, from compactness.** If the value map
`W^{2,p}(Ω) → Lᵖ(Ω)` is compact, an operator `T : W^{2,p}(Ω) → Y` into a normed space with
`‖u‖ ≤ D (‖T u‖ + ‖u‖_{Lᵖ})` that is injective on functions with zero boundary values is bounded
below there. Compactness of `W^{2,p}(Ω) → W^{1,p}(Ω)` implies it
(`TauCeti.Wkp.isCompactOperator_valueL_of_isCompactOperator_lowerOrderL`). -/
theorem exists_pos_mul_norm_le_of_mem_w1p0Submodule_of_isCompactOperator
    (hK : IsCompactOperator (valueL (mu := mu) (Omega := U) (p := p) 2))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : Wkp mu U p 2 →L[ℝ] Y) {D : ℝ}
    (hest : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → ‖u‖ ≤ D * (‖T u‖ + ‖value 2 u‖))
    (hinj : ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → T u = 0 → u = 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u, firstOrder 1 u ∈ w1p0Submodule mu U p → κ * ‖u‖ ≤ ‖T u‖ := by
  set M := firstOrderW1p0Submodule mu U p 1
  -- On `M`, `‖u‖ ≤ D' ‖T u‖ + ‖K u‖` with `K = D' • valueL 2` compact, `D' = max D 0`.
  have hK : IsCompactOperator ((max D 0 • valueL 2).comp M.subtypeL) :=
    (hK.smul (max D 0)).comp_clm _
  have hbound : ∀ w : M,
      ‖w‖ ≤ max D 0 * ‖T.comp M.subtypeL w‖ + ‖(max D 0 • valueL 2).comp M.subtypeL w‖ :=
    fun w => by
      have hn := mul_le_mul_of_nonneg_right (le_max_left D 0) (add_nonneg (norm_nonneg (T w))
        (norm_nonneg (value 2 (w : Wkp mu U p 2))))
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, smul_apply,
        valueL_apply 2 (w : Wkp mu U p 2), norm_smul, Real.norm_of_nonneg (le_max_right D 0),
        ← Submodule.norm_coe]
      linarith [hest w (mem_firstOrderW1p0Submodule.1 w.property)]
  have hker : Disjoint (T.comp M.subtypeL).ker ⊤ := by
    rw [disjoint_top, LinearMap.ker_eq_bot']
    intro w hw
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply] at hw
    exact Subtype.ext (hinj w (mem_firstOrderW1p0Submodule.1 w.property) hw)
  obtain ⟨κ, hκ, hκb⟩ := (T.comp M.subtypeL).exists_pos_mul_norm_le_of_compact_estimate hK hbound
    isClosed_univ hker
  refine ⟨κ, hκ, fun u hu0 => ?_⟩
  simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ← Submodule.norm_coe]
    using hκb ⟨u, mem_firstOrderW1p0Submodule.2 hu0⟩ trivial

/-- **The method of continuity on `W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`** (Gilbarg–Trudinger,
Theorem 5.2). Let `T₀, T₁ : W^{k+1,p}(Ω) → Y` be bounded operators such that each
`T_t = (1 - t) T₀ + t T₁`, `t ∈ [0, 1]`, is bounded below on the functions whose first-order part
lies in `W^{1,p}_0(Ω)`. If `T₀` maps these functions onto `Y`, then for every `f ∈ Y` exactly one
of them solves `T₁ u = f`. -/
theorem existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap {k : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T₀ T₁ : Wkp mu U p (k + 1) →L[ℝ] Y}
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ u, firstOrder k u ∈ w1p0Submodule mu U p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hT₀ : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U p ∧ T₀ u = g) (f : Y) :
    ∃! u, firstOrder k u ∈ w1p0Submodule mu U p ∧ T₁ u = f := by
  obtain ⟨u, ⟨hu0, hu⟩, huniq⟩ :=
    ContinuousLinearMap.existsUnique_mem_apply_eq_of_forall_norm_le_lineMap
      (firstOrderW1p0Submodule mu U p k)
      (fun t ht => by
        obtain ⟨C, hC⟩ := hT t ht
        exact ⟨C, fun u hu => hC u (mem_firstOrderW1p0Submodule.1 hu)⟩)
      (fun g => by
        obtain ⟨u, hu0, hu⟩ := hT₀ g
        exact ⟨u, mem_firstOrderW1p0Submodule.2 hu0, hu⟩) f
  exact ⟨u, ⟨mem_firstOrderW1p0Submodule.1 hu0, hu⟩, fun v ⟨hv0, hv⟩ =>
    huniq v ⟨mem_firstOrderW1p0Submodule.2 hv0, hv⟩⟩

/-- **The iteration along a segment is a contraction.** If `T_s = (1 - s) T₀ + s T₁` is bounded
below by `C⁻¹` on the functions vanishing on the boundary, `T₁ - T₀` is bounded by `K` and
`C K |s - t| ≤ 1 / 2`, then a map `Ψ` into those functions with
`T_s (Ψ z) = y + (s - t) (T₁ - T₀) z` is a contraction with constant `1 / 2`. -/
private theorem contractingWith_of_lineMap_eq {k : ℕ} {L₀ L₁ : Wkp mu U p (k + 1) →L[ℝ] Lp ℝ p
    (mu.restrict U)} {Ψ : Wkp mu U p (k + 1) → Wkp mu U p (k + 1)} {y : Lp ℝ p (mu.restrict U)}
    {C K s t : ℝ} (hC : 0 ≤ C)
    (hn : ∀ u, firstOrder k u ∈ w1p0Submodule mu U p → ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ s u‖)
    (hk : ∀ u, ‖(L₁ - L₀) u‖ ≤ K * ‖u‖) (hΨ₀ : ∀ z, firstOrder k (Ψ z) ∈ w1p0Submodule mu U p)
    (hΨ : ∀ z, AffineMap.lineMap L₀ L₁ s (Ψ z) = y + (s - t) • (L₁ - L₀) z)
    (hst : C * (K * |s - t|) ≤ 1 / 2) :
    ContractingWith (1 / 2) Ψ := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hm : firstOrder k (Ψ z - Ψ z') ∈ w1p0Submodule mu U p := by
    rw [firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.sub_mem _ (hΨ₀ z) (hΨ₀ z')
  refine (hn _ hm).trans ?_
  rw [map_sub, hΨ, hΨ, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_eq_abs]
  calc C * (|s - t| * ‖(L₁ - L₀) (z - z')‖) ≤ C * (|s - t| * (K * ‖z - z'‖)) := by
        gcongr
        exact hk _
    _ = C * (K * |s - t|) * ‖z - z'‖ := by ring
    _ ≤ 1 / 2 * ‖z - z'‖ := mul_le_mul_of_nonneg_right hst (norm_nonneg _)
    _ = ((1 / 2 : NNReal) : ℝ) * ‖z - z'‖ := by norm_num

/-- **The solution is the fixed point of the iteration along a segment.** If `T_s` is injective
on the functions vanishing on the boundary, a map `Ψ` into those functions with
`T_s (Ψ z) = T_t z + (s - t) (T₁ - T₀) z` fixes every such `z`. -/
private theorem isFixedPt_of_lineMap_eq {k : ℕ} {L₀ L₁ : Wkp mu U p (k + 1) →L[ℝ] Lp ℝ p
    (mu.restrict U)} {Ψ : Wkp mu U p (k + 1) → Wkp mu U p (k + 1)} {z : Wkp mu U p (k + 1)}
    {C s t : ℝ}
    (hn : ∀ u, firstOrder k u ∈ w1p0Submodule mu U p → ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ s u‖)
    (hz : firstOrder k z ∈ w1p0Submodule mu U p) (hΨz : firstOrder k (Ψ z) ∈ w1p0Submodule mu U p)
    (hΨ : AffineMap.lineMap L₀ L₁ s (Ψ z) = AffineMap.lineMap L₀ L₁ t z + (s - t) • (L₁ - L₀) z) :
    Function.IsFixedPt Ψ z := by
  have hd : AffineMap.lineMap L₀ L₁ s z - AffineMap.lineMap L₀ L₁ t z = (s - t) • (L₁ - L₀) z := by
    rw [← _root_.sub_apply, ← vsub_eq_sub,
      AffineMap.lineMap_vsub_lineMap_eq_vsub_add_smul_sub_smul, vsub_self, zero_add, vsub_eq_sub,
      ← sub_smul, _root_.smul_apply]
  have hL : AffineMap.lineMap L₀ L₁ s (Ψ z - z) = 0 := by
    rw [map_sub, hΨ, ← hd]
    abel
  have hm : firstOrder k (Ψ z - z) ∈ w1p0Submodule mu U p := by
    rw [firstOrder_sub, ← ClosedSubmodule.mem_toSubmodule_iff]
    exact Submodule.sub_mem _ hΨz hz
  have h0 := hn _ hm
  rw [hL, norm_zero, mul_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **One step of agreement along a segment.** Let `T_t = (1 - t) T₀ + t T₁` and
`T'_t = (1 - t) T₀' + t T₁'` act on `W^{k+1,p}(Ω)` and on `W^{k+1,r}(Ω)`, let both be bounded
below by `C⁻¹` on the functions whose first-order part lies in `W^{1,p}_0(Ω)`, resp.
`W^{1,r}_0(Ω)`, and onto from them at `s`, and let `T₁ - T₀` and `T₁' - T₀'` be bounded by `K` and
agree on functions with equal values. If solutions of `T_s v = T'_s w` agree, then so do solutions
of `T_t v = T'_t w` whenever `C K |s - t| ≤ 1 / 2`: they are the limits of the same iterates. -/
private theorem value_ae_eq_of_coeFn_lineMap_ae_eq_of_le {r : ℝ≥0∞} [Fact (1 ≤ r)] {k : ℕ}
    {T₀ T₁ : Wkp mu U p (k + 1) →L[ℝ] Lp ℝ p (mu.restrict U)}
    {T₀' T₁' : Wkp mu U r (k + 1) →L[ℝ] Lp ℝ r (mu.restrict U)} {C K s t : ℝ} (hC : 0 ≤ C)
    (hnorm : ∀ u, firstOrder k u ∈ w1p0Submodule mu U p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ s u‖)
    (hnorm' : ∀ u, firstOrder k u ∈ w1p0Submodule mu U r →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀' T₁' s u‖)
    (hsurj : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U p ∧ AffineMap.lineMap T₀ T₁ s u = g)
    (hsurj' : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U r ∧ AffineMap.lineMap T₀' T₁' s u = g)
    (hKT : ∀ u, ‖(T₁ - T₀) u‖ ≤ K * ‖u‖) (hKT' : ∀ u, ‖(T₁' - T₀') u‖ ≤ K * ‖u‖)
    (hcompat : ∀ z z', (value (k + 1) z : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) z' →
      ((T₁ - T₀) z : F → ℝ) =ᵐ[mu.restrict U] (T₁' - T₀') z')
    (hst : C * (K * |s - t|) ≤ 1 / 2)
    (hU : ∀ v w, firstOrder k v ∈ w1p0Submodule mu U p → firstOrder k w ∈ w1p0Submodule mu U r →
      (AffineMap.lineMap T₀ T₁ s v : F → ℝ) =ᵐ[mu.restrict U] AffineMap.lineMap T₀' T₁' s w →
        (value (k + 1) v : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) w)
    {v : Wkp mu U p (k + 1)} {w : Wkp mu U r (k + 1)} (hv : firstOrder k v ∈ w1p0Submodule mu U p)
    (hw : firstOrder k w ∈ w1p0Submodule mu U r)
    (h : (AffineMap.lineMap T₀ T₁ t v : F → ℝ) =ᵐ[mu.restrict U] AffineMap.lineMap T₀' T₁' t w) :
    (value (k + 1) v : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) w := by
  choose S hS₀ hS using hsurj
  choose S' hS₀' hS' using hsurj'
  -- `Φ z` solves `T_s (Φ z) = T_t v + (T_s - T_t) z`; its fixed point is `v`.
  set Φ : Wkp mu U p (k + 1) → Wkp mu U p (k + 1) := fun z =>
    S (AffineMap.lineMap T₀ T₁ t v + (s - t) • (T₁ - T₀) z)
  set Φ' : Wkp mu U r (k + 1) → Wkp mu U r (k + 1) := fun z =>
    S' (AffineMap.lineMap T₀' T₁' t w + (s - t) • (T₁' - T₀') z)
  have hΦ : ∀ z, AffineMap.lineMap T₀ T₁ s (Φ z) =
      AffineMap.lineMap T₀ T₁ t v + (s - t) • (T₁ - T₀) z := fun z => hS _
  have hΦ' : ∀ z, AffineMap.lineMap T₀' T₁' s (Φ' z) =
      AffineMap.lineMap T₀' T₁' t w + (s - t) • (T₁' - T₀') z := fun z => hS' _
  refine value_ae_eq_of_contractingWith
    (contractingWith_of_lineMap_eq hC hnorm hKT (fun z => hS₀ _) hΦ hst)
    (contractingWith_of_lineMap_eq hC hnorm' hKT' (fun z => hS₀' _) hΦ' hst) (fun z z' hz => ?_)
    (isFixedPt_of_lineMap_eq hnorm hv (hS₀ _) (hΦ v))
    (isFixedPt_of_lineMap_eq hnorm' hw (hS₀' _) (hΦ' w))
  -- The iterations preserve agreement, since solutions at `s` agree.
  refine hU _ _ (hS₀ _) (hS₀' _) ?_
  rw [hΦ, hΦ']
  filter_upwards [Lp.coeFn_add (AffineMap.lineMap T₀ T₁ t v) ((s - t) • (T₁ - T₀) z),
    Lp.coeFn_add (AffineMap.lineMap T₀' T₁' t w) ((s - t) • (T₁' - T₀') z'),
    Lp.coeFn_smul (s - t) ((T₁ - T₀) z), Lp.coeFn_smul (s - t) ((T₁' - T₀') z'), h,
    hcompat z z' hz] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, h₅, h₆]

/-- **Agreement across exponents along a segment of operators** on
`W^{k+1,p}(Ω) ∩ W^{1,p}_0(Ω)`. Let `T₀, T₁ : W^{k+1,p}(Ω) → Lᵖ(Ω)` and
`T₀', T₁' : W^{k+1,r}(Ω) → L^r(Ω)` be bounded operators, and suppose that

* every `T_t = (1 - t) T₀ + t T₁`, `t ∈ [0, 1]`, is bounded below by `C⁻¹` on the functions whose
  first-order part lies in `W^{1,p}_0(Ω)`, and `T₀` maps these onto `Lᵖ(Ω)`; the same for `T'`;
* `T₁ - T₀` and `T₁' - T₀'` are bounded by `K` and agree almost everywhere on functions whose
  values agree almost everywhere;
* solutions agree at `t = 0`: if `T₀ v = T₀' w` almost everywhere, then `v = w` almost everywhere.

Then solutions agree at `t = 1`: if `T₁ v = T₁' w` almost everywhere, with `v` and `w` vanishing on
the boundary in this sense, then `v = w` almost everywhere. Each step along the segment solves the
equation at the next parameter by a contraction whose iterates agree in both spaces. -/
theorem value_ae_eq_of_coeFn_ae_eq_of_forall_norm_le_lineMap {r : ℝ≥0∞} [Fact (1 ≤ r)] {k : ℕ}
    {T₀ T₁ : Wkp mu U p (k + 1) →L[ℝ] Lp ℝ p (mu.restrict U)}
    {T₀' T₁' : Wkp mu U r (k + 1) →L[ℝ] Lp ℝ r (mu.restrict U)} {C K : ℝ} (hC : 0 ≤ C)
    (hK : 0 ≤ K)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, firstOrder k u ∈ w1p0Submodule mu U p →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀ T₁ t u‖)
    (hnorm' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, firstOrder k u ∈ w1p0Submodule mu U r →
      ‖u‖ ≤ C * ‖AffineMap.lineMap T₀' T₁' t u‖)
    (hT₀ : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U p ∧ T₀ u = g)
    (hT₀' : ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U r ∧ T₀' u = g)
    (hKT : ∀ u, ‖(T₁ - T₀) u‖ ≤ K * ‖u‖) (hKT' : ∀ u, ‖(T₁' - T₀') u‖ ≤ K * ‖u‖)
    (hcompat : ∀ z z', (value (k + 1) z : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) z' →
      ((T₁ - T₀) z : F → ℝ) =ᵐ[mu.restrict U] (T₁' - T₀') z')
    (h₀ : ∀ v w, firstOrder k v ∈ w1p0Submodule mu U p → firstOrder k w ∈ w1p0Submodule mu U r →
      (T₀ v : F → ℝ) =ᵐ[mu.restrict U] T₀' w →
        (value (k + 1) v : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) w)
    {v : Wkp mu U p (k + 1)} {w : Wkp mu U r (k + 1)} (hv : firstOrder k v ∈ w1p0Submodule mu U p)
    (hw : firstOrder k w ∈ w1p0Submodule mu U r) (h : (T₁ v : F → ℝ) =ᵐ[mu.restrict U] T₁' w) :
    (value (k + 1) v : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) w := by
  -- `T_s` is onto for every `s ∈ [0, 1]`, by the method of continuity on `[0, s]`.
  have hsurj : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)]
      {L₀ L₁ : Wkp mu U q (k + 1) →L[ℝ] Lp ℝ q (mu.restrict U)},
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u, firstOrder k u ∈ w1p0Submodule mu U q →
        ‖u‖ ≤ C * ‖AffineMap.lineMap L₀ L₁ t u‖) →
      (∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U q ∧ L₀ u = g) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ g, ∃ u, firstOrder k u ∈ w1p0Submodule mu U q ∧
        AffineMap.lineMap L₀ L₁ s u = g := by
    intro q _ L₀ L₁ hn h₀ s hs g
    obtain ⟨u, hu, -⟩ := existsUnique_firstOrder_mem_w1p0Submodule_and_eq_of_forall_norm_le_lineMap
      (T₁ := AffineMap.lineMap L₀ L₁ s) (fun τ hτ => ⟨C, fun u hu => by
        rw [AffineMap.lineMap_lineMap_right]
        exact hn _ ⟨mul_nonneg hτ.1 hs.1, (mul_le_of_le_one_left hs.1 hτ.2).trans hs.2⟩ u hu⟩) h₀ g
    exact ⟨u, hu⟩
  obtain ⟨ε, hε0, hCKε⟩ := exists_pos_mul_lt one_half_pos (C * K)
  rw [mul_assoc] at hCKε
  have hU : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ N * ε → ∀ v w,
      firstOrder k v ∈ w1p0Submodule mu U p → firstOrder k w ∈ w1p0Submodule mu U r →
      (AffineMap.lineMap T₀ T₁ t v : F → ℝ) =ᵐ[mu.restrict U] AffineMap.lineMap T₀' T₁' t w →
        (value (k + 1) v : F → ℝ) =ᵐ[mu.restrict U] value (k + 1) w := by
    intro N
    induction N with
    | zero =>
      intro t ht htN
      obtain rfl : t = 0 := le_antisymm (by simpa using htN) ht.1
      simpa only [AffineMap.lineMap_apply_zero] using h₀
    | succ N ih =>
      intro t ht htN
      have hs : max (t - ε) 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith [ht.2]) zero_le_one⟩
      have hsN : max (t - ε) 0 ≤ N * ε := by
        push_cast at htN
        exact max_le (by linarith) (by positivity)
      have hts : |max (t - ε) 0 - t| ≤ ε := by
        rw [abs_le]
        exact ⟨by linarith [le_max_left (t - ε) 0],
          by linarith [max_le (by linarith : t - ε ≤ t) ht.1]⟩
      exact fun v w hv hw h => value_ae_eq_of_coeFn_lineMap_ae_eq_of_le hC
        (hnorm _ hs) (hnorm' _ hs) (hsurj hnorm hT₀ _ hs) (hsurj hnorm' hT₀' _ hs) hKT hKT'
        hcompat (hCKε.le.trans' (by gcongr)) (ih _ hs hsN) hv hw h
  obtain ⟨N, hN⟩ := exists_nat_ge ε⁻¹
  refine hU N 1 (right_mem_Icc.2 zero_le_one)
    (by rw [← div_le_iff₀ hε0, one_div]; exact hN) v w hv hw ?_
  simpa only [AffineMap.lineMap_apply_one] using h

end TauCeti.Wkp
