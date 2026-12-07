/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
public import TauCeti.Analysis.Normed.Ring.Units

/-!
# Collectively compact families of operators

A family `A : ι → X →L[𝕜] Y` of continuous linear maps between normed spaces is *collectively
compact* (`TauCeti.IsCollectivelyCompact`) when the union over `i` of the images of the closed
unit ball under `A i` has compact closure, that is, when all vectors `A i x` with `‖x‖ ≤ 1` lie
in a common compact set (`TauCeti.IsCollectivelyCompact.of_isCompact_subset` and
`TauCeti.IsCollectivelyCompact.exists_isCompact`). Every member of such a family is compact
(`TauCeti.IsCollectivelyCompact.isCompactOperator`), the family is bounded in operator norm
(`TauCeti.IsCollectivelyCompact.isBounded_range`), and a pointwise limit along a nontrivial filter
is compact (`TauCeti.IsCollectivelyCompact.isCompactOperator_of_tendsto`). A finite family is
collectively compact exactly when each member is compact
(`TauCeti.isCollectivelyCompact_iff_forall_isCompactOperator`).

Collective compactness turns pointwise convergence into norm convergence after composition. If
`Lₙ → L` pointwise and the `Lₙ` are bounded, then `‖(Lₙ - L) Aᵢ‖ → 0` uniformly in `i`
(`TauCeti.IsCollectivelyCompact.eventually_norm_sub_comp_le_of_norm_le`); on a Banach space the
bound is automatic by Banach–Steinhaus
(`TauCeti.IsCollectivelyCompact.eventually_norm_sub_comp_le`).
For a collectively compact sequence `Aₙ → A` pointwise on a Banach space this gives Anselone's
lemma, `‖(Aₙ - A) A‖ → 0` and `‖(Aₙ - A) Aₙ‖ → 0`
(`TauCeti.IsCollectivelyCompact.tendsto_norm_sub_comp`). The case of a single compact operator `K`
is `IsCompactOperator.tendsto_norm_sub_comp`: in particular `‖K - Pₙ K‖ → 0` when `Pₙ → 1`
pointwise on a Banach space.

These are the tools for approximation methods for second-kind equations `φ - A φ = f` whose
approximating operators converge only pointwise, such as the Nyström method, whose operators
form a collectively compact family but do not converge in norm. The perturbation theorem
`TauCeti.isUnit_one_sub_of_norm_comp_lt` shows that smallness of `(1 - A)⁻¹ (S - A) S`, rather
than of `S - A`, suffices: for compact `S` it makes `1 - S` invertible, with an explicit bound
on the inverse and on the distance between the solutions of `φ - A φ = f` and `φ - S φ = g`.
Anselone's lemma makes this quantity small for `S = Aₙ`, which gives the convergence theorem
`TauCeti.eventually_secondKind_boundedInverse`: if `1 - A` is injective, then eventually the
`1 - Aₙ` are invertible with uniformly bounded inverses, and the approximate solutions converge
at the rate of `‖(Aₙ - A) φ‖`.

## References

* P. M. Anselone, *Collectively Compact Operator Approximation Theory and Applications to
  Integral Equations*, Prentice-Hall, 1971.
* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, Section 10.3.
* K. E. Atkinson, *The Numerical Solution of Integral Equations of the Second Kind*, Cambridge
  University Press, 1997, Lemma 3.1.2 and Theorem 4.1.1.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {𝕜 X Y Z ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A family of operators is *collectively compact* when the union over the family of the images
of the closed unit ball has compact closure. -/
def IsCollectivelyCompact (A : ι → X →L[𝕜] Y) : Prop :=
  IsCompact (closure (⋃ i, A i '' closedBall (0 : X) 1))

/-- Unfolding `TauCeti.IsCollectivelyCompact`. -/
theorem isCollectivelyCompact_iff {A : ι → X →L[𝕜] Y} :
    IsCollectivelyCompact A ↔ IsCompact (closure (⋃ i, A i '' closedBall (0 : X) 1)) :=
  Iff.rfl

namespace IsCollectivelyCompact

variable {A : ι → X →L[𝕜] Y}

/-- Every vector `A i x` with `‖x‖ ≤ 1` lies in the compact set defining collective
compactness. -/
private theorem apply_mem_closure (i : ι) {x : X} (hx : ‖x‖ ≤ 1) :
    A i x ∈ closure (⋃ j, A j '' closedBall (0 : X) 1) :=
  subset_closure (mem_iUnion_of_mem i (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hx)))

/-- A family is collectively compact as soon as all vectors `A i x` with `‖x‖ ≤ 1` lie in a
common compact set. -/
theorem of_isCompact_subset {s : Set Y} (hs : IsCompact s)
    (hA : ∀ i x, ‖x‖ ≤ 1 → A i x ∈ s) : IsCollectivelyCompact A :=
  hs.closure_of_subset <| iUnion_subset fun i ↦ image_subset_iff.2 fun x hx ↦
    hA i x (mem_closedBall_zero_iff.1 hx)

/-- The vectors `A i x` with `‖x‖ ≤ 1` of a collectively compact family lie in a common compact
set. -/
theorem exists_isCompact (h : IsCollectivelyCompact A) :
    ∃ s : Set Y, IsCompact s ∧ ∀ i x, ‖x‖ ≤ 1 → A i x ∈ s :=
  ⟨_, h, fun i _ hx ↦ apply_mem_closure i hx⟩

/-- A subfamily of a collectively compact family is collectively compact. -/
theorem comp {κ : Type*} (h : IsCollectivelyCompact A) (f : κ → ι) :
    IsCollectivelyCompact (A ∘ f) :=
  h.of_isClosed_subset isClosed_closure <| closure_mono <|
    iUnion_subset fun k ↦ subset_iUnion (fun i ↦ A i '' closedBall (0 : X) 1) (f k)

/-- Every member of a collectively compact family is a compact operator. -/
theorem isCompactOperator (h : IsCollectivelyCompact A) (i : ι) : IsCompactOperator (A i) :=
  (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, _, h,
      image_subset_iff.2 fun _ hx ↦ apply_mem_closure i (mem_closedBall_zero_iff.1 hx)⟩

/-- A collectively compact family is bounded in operator norm. -/
theorem isBounded_range (h : IsCollectivelyCompact A) : Bornology.IsBounded (range A) := by
  obtain ⟨R, hR⟩ := h.isBounded.exists_norm_le
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  refine isBounded_iff_forall_norm_le.2 ⟨R * ‖c‖, forall_mem_range.2 fun i ↦ ?_⟩
  have hR0 : 0 ≤ R :=
    (norm_nonneg _).trans (hR _ (apply_mem_closure i (norm_zero.trans_le zero_le_one)))
  refine (A i).opNorm_le_of_shell one_pos (by positivity) hc fun x hx₁ hx₂ ↦ ?_
  calc ‖A i x‖ ≤ R := hR _ (apply_mem_closure i hx₂.le)
    _ = R * ‖c‖ * (1 / ‖c‖) := by field_simp
    _ ≤ R * ‖c‖ * ‖x‖ := by gcongr

/-- A pointwise limit, along a nontrivial filter, of a collectively compact family is a compact
operator. The limit need not be assumed linear or continuous. -/
theorem isCompactOperator_of_tendsto (h : IsCollectivelyCompact A) {l : Filter ι} [l.NeBot]
    {L : X → Y} (hL : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (L x))) : IsCompactOperator L :=
  (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨closedBall 0 1, closedBall_mem_nhds _ one_pos, _, h, image_subset_iff.2 fun x hx ↦
      isClosed_closure.mem_of_tendsto (hL x) (Eventually.of_forall fun i ↦
        apply_mem_closure i (mem_closedBall_zero_iff.1 hx))⟩

/-- **Uniformity on collectively compact families.** If uniformly bounded operators `L j`
converge pointwise to `L₀`, then `(L j - L₀) ∘L A i` tends to `0` in operator norm uniformly in
`i`. No completeness is needed. -/
theorem eventually_norm_sub_comp_le_of_norm_le {κ : Type*} (h : IsCollectivelyCompact A)
    {l : Filter κ} {L : κ → Y →L[𝕜] Z} {L₀ : Y →L[𝕜] Z} {C : ℝ} (hC : ∀ j, ‖L j‖ ≤ C)
    (hL : ∀ y, Tendsto (fun j ↦ L j y) l (𝓝 (L₀ y))) :
    ∀ ε > 0, ∀ᶠ j in l, ∀ i, ‖(L j - L₀) ∘L A i‖ ≤ ε := by
  intro ε hε
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  filter_upwards [Metric.tendstoUniformlyOn_iff.1
    (ContinuousLinearMap.tendstoUniformlyOn_of_isCompact hC hL h) (ε / ‖c‖) (by positivity)]
    with j hj i
  refine ((L j - L₀) ∘L A i).opNorm_le_of_shell one_pos hε.le hc fun x hx₁ hx₂ ↦ ?_
  calc ‖((L j - L₀) ∘L A i) x‖ = dist (L₀ (A i x)) (L j (A i x)) := by
        rw [dist_eq_norm', ContinuousLinearMap.comp_apply, sub_apply]
    _ ≤ ε / ‖c‖ := (hj _ (apply_mem_closure i hx₂.le)).le
    _ = ε * (1 / ‖c‖) := by ring
    _ ≤ ε * ‖x‖ := by gcongr

/-- **Uniformity on collectively compact families** (Kress, Theorem 10.10). If `L n → L₀`
pointwise on a Banach space, then `(L n - L₀) ∘L A i` tends to `0` in operator norm uniformly
in `i`. -/
theorem eventually_norm_sub_comp_le [CompleteSpace Y] (h : IsCollectivelyCompact A)
    {L : ℕ → Y →L[𝕜] Z} {L₀ : Y →L[𝕜] Z} (hL : ∀ y, Tendsto (fun n ↦ L n y) atTop (𝓝 (L₀ y))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, ‖(L n - L₀) ∘L A i‖ ≤ ε :=
  let ⟨_, hC⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hL
  h.eventually_norm_sub_comp_le_of_norm_le hC hL

end IsCollectivelyCompact

/-- A finite family of operators is collectively compact if and only if each of its members is
compact. -/
theorem isCollectivelyCompact_iff_forall_isCompactOperator [Finite ι] {A : ι → X →L[𝕜] Y} :
    IsCollectivelyCompact A ↔ ∀ i, IsCompactOperator (A i) := by
  refine ⟨fun h ↦ h.isCompactOperator, fun h ↦ ?_⟩
  rw [isCollectivelyCompact_iff, closure_iUnion_of_finite]
  exact isCompact_iUnion fun i ↦ (h i).isCompact_closure_image_closedBall 1

end TauCeti

namespace IsCompactOperator

variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- If `L n → L₀` pointwise on a Banach space and `K` is compact, then `(L n - L₀) ∘L K → 0` in
operator norm (Atkinson, Lemma 3.1.2). With `L n = P n` and `L₀ = 1` this is `‖K - P n K‖ → 0`
for operators `P n` converging pointwise to the identity. -/
theorem tendsto_norm_sub_comp [CompleteSpace Y] {K : X →L[𝕜] Y} (hK : IsCompactOperator K)
    {L : ℕ → Y →L[𝕜] Z} {L₀ : Y →L[𝕜] Z} (hL : ∀ y, Tendsto (fun n ↦ L n y) atTop (𝓝 (L₀ y))) :
    Tendsto (fun n ↦ ‖(L n - L₀) ∘L K‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise hL
  refine tendsto_zero_iff_norm_tendsto_zero.1 <|
    ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator
      (C := C + ‖L₀‖) (fun n ↦ (norm_sub_le _ _).trans (add_le_add_left (hC n) _))
      (fun y ↦ ?_) K hK
  simpa using (hL y).sub_const (L₀ y)

end IsCompactOperator

namespace TauCeti.IsCollectivelyCompact

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- **Anselone's lemma** (Kress, Corollary 10.11). For a collectively compact sequence `A n`
converging pointwise to `A₀` on a Banach space, `(A n - A₀) ∘L A₀ → 0` and
`(A n - A₀) ∘L A n → 0` in operator norm. -/
theorem tendsto_norm_sub_comp {A : ℕ → X →L[𝕜] X} (hA : IsCollectivelyCompact A)
    {A₀ : X →L[𝕜] X} (h : ∀ x, Tendsto (fun n ↦ A n x) atTop (𝓝 (A₀ x))) :
    Tendsto (fun n ↦ ‖(A n - A₀) ∘L A₀‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(A n - A₀) ∘L A n‖) atTop (𝓝 0) := by
  refine ⟨(hA.isCompactOperator_of_tendsto h).tendsto_norm_sub_comp h,
    Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  filter_upwards [hA.eventually_norm_sub_comp_le h (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_norm]
  exact (hn n).trans_lt (half_lt_self hε)

end TauCeti.IsCollectivelyCompact

namespace TauCeti

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

omit [CompleteSpace X] in
/-- With `R` the inverse of `1 - A`, `(1 + R S) (1 - S) = 1 - R (S - A) S`. -/
private theorem one_add_mul_mul_one_sub {A S : X →L[𝕜] X} (hA : IsUnit (1 - A)) :
    (1 + Ring.inverse (1 - A) * S) * (1 - S) = 1 - Ring.inverse (1 - A) * ((S - A) * S) := by
  have h : Ring.inverse (1 - A) * S - Ring.inverse (1 - A) * (A * S) = S := by
    rw [← mul_sub, ← one_sub_mul, ← mul_assoc, Ring.inverse_mul_cancel _ hA, one_mul]
  rw [← sub_eq_zero, ← sub_eq_zero.2 h]
  noncomm_ring

/-- **Perturbation through `(S - A) S`** (Atkinson, Theorem 4.1.1; Kress, Theorem 10.12). On a
Banach space, let `1 - A` be invertible, `S` compact and `q = ‖(1 - A)⁻¹ (S - A) S‖ < 1`. Then
`1 - S` is invertible with `‖(1 - S)⁻¹‖ ≤ (1 + ‖(1 - A)⁻¹ S‖) / (1 - q)`, and the same factor
bounds the distance between solutions of `φ - A φ = f` and `φS - S φS = fS` by
`‖(S - A) φ‖ + ‖fS - f‖`. -/
theorem isUnit_one_sub_of_norm_comp_lt {A S : X →L[𝕜] X} (hA : IsUnit (1 - A))
    (hS : IsCompactOperator S) (h : ‖Ring.inverse (1 - A) * ((S - A) * S)‖ < 1) :
    IsUnit (1 - S) ∧
      ‖Ring.inverse (1 - S)‖ ≤
        (1 + ‖Ring.inverse (1 - A) * S‖) / (1 - ‖Ring.inverse (1 - A) * ((S - A) * S)‖) ∧
      ∀ φ f φS fS : X, φ - A φ = f → φS - S φS = fS →
        ‖φS - φ‖ ≤ (1 + ‖Ring.inverse (1 - A) * S‖) /
          (1 - ‖Ring.inverse (1 - A) * ((S - A) * S)‖) * (‖(S - A) φ‖ + ‖fS - f‖) := by
  set T := Ring.inverse (1 - A) * ((S - A) * S)
  set B := 1 + Ring.inverse (1 - A) * S
  have hBS : B * (1 - S) = 1 - T := one_add_mul_mul_one_sub hA
  have hT : IsUnit (1 - T) := (Units.oneSub T h).isUnit
  -- `B (1 - S)` is invertible, so `1 - S` is injective, hence invertible as `S` is compact.
  have hunit : IsUnit (1 - S) := hS.isUnit_one_sub_iff_injective.2 fun x y hxy ↦ by
    have := congrArg (⇑(Ring.inverse (1 - T) * B)) hxy
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, mul_assoc, hBS,
      Ring.inverse_mul_cancel _ hT, one_apply_eq_self, one_apply_eq_self] at this
  have hinv : Ring.inverse (1 - S) = Ring.inverse (1 - T) * B :=
    calc Ring.inverse (1 - S) = Ring.inverse (1 - T) * (B * (1 - S)) * Ring.inverse (1 - S) := by
          rw [hBS, Ring.inverse_mul_cancel _ hT, one_mul]
      _ = Ring.inverse (1 - T) * B := by
          rw [← mul_assoc, mul_assoc _ (1 - S), Ring.mul_inverse_cancel _ hunit, mul_one]
  have hq : 0 < 1 - ‖T‖ := sub_pos.2 h
  have hnorm : ‖Ring.inverse (1 - S)‖ ≤ (1 + ‖Ring.inverse (1 - A) * S‖) / (1 - ‖T‖) := by
    have h1 : ‖(1 : X →L[𝕜] X)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
    have hT' : ‖Ring.inverse (1 - T)‖ ≤ (1 - ‖T‖)⁻¹ :=
      (NormedRing.norm_inverse_one_sub_le h).trans (by linarith)
    have hB : ‖B‖ ≤ 1 + ‖Ring.inverse (1 - A) * S‖ := (norm_add_le _ _).trans (by gcongr)
    rw [hinv, div_eq_inv_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hT' hB (norm_nonneg _) (inv_nonneg.2 hq.le))
  refine ⟨hunit, hnorm, fun φ f φS fS hφ hφS ↦ ?_⟩
  -- The error equation `(1 - S) (φS - φ) = (fS - f) + (S - A) φ`.
  have herr : (1 - S) (φS - φ) = (fS - f) + (S - A) φ := by
    rw [← hφ, ← hφS]
    simp only [map_sub, sub_apply, one_apply_eq_self]
    abel
  calc ‖φS - φ‖ = ‖Ring.inverse (1 - S) ((1 - S) (φS - φ))‖ := by
        rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hunit, one_apply_eq_self]
    _ ≤ ‖Ring.inverse (1 - S)‖ * ‖(fS - f) + (S - A) φ‖ := by
        rw [herr]; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
        rw [add_comm (‖(S - A) φ‖)]
        exact mul_le_mul hnorm (norm_add_le _ _) (norm_nonneg _)
          (div_nonneg (by positivity) hq.le)

/-- **Collectively compact approximation** (Kress, Theorem 10.12 and Corollary 10.14). Let `A n`
be a collectively compact sequence converging pointwise to `A` on a Banach space, with `1 - A`
injective. Then for large `n` the operators `1 - A n` are invertible with uniformly bounded
inverses, and the solutions of `φ - A φ = f` and `φn - A n φn = fn` satisfy
`‖φn - φ‖ ≤ C (‖(A n - A) φ‖ + ‖fn - f‖)`. -/
theorem eventually_secondKind_boundedInverse {A : X →L[𝕜] X} {An : ℕ → X →L[𝕜] X}
    (hinj : Function.Injective (1 - A : X →L[𝕜] X)) (hcc : IsCollectivelyCompact An)
    (hpt : ∀ x, Tendsto (fun n ↦ An n x) atTop (𝓝 (A x))) :
    ∃ C : ℝ, ∀ᶠ n in atTop, IsUnit (1 - An n) ∧ ‖Ring.inverse (1 - An n)‖ ≤ C ∧
      ∀ φ f φn fn : X, φ - A φ = f → φn - An n φn = fn →
        ‖φn - φ‖ ≤ C * (‖(An n - A) φ‖ + ‖fn - f‖) := by
  have hA : IsUnit (1 - A) :=
    (IsCompactOperator.isUnit_one_sub_iff_injective (hcc.isCompactOperator_of_tendsto hpt)).2 hinj
  set R := Ring.inverse (1 - A)
  obtain ⟨M, hM⟩ := hcc.isBounded_range.exists_norm_le
  have hM' : ∀ n, ‖An n‖ ≤ M := fun n ↦ hM _ (mem_range_self n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  -- By Anselone's lemma, eventually `‖R (A n - A) A n‖ ≤ 1 / 2`.
  have hδ : 0 < 1 / (2 * (‖R‖ + 1)) := by positivity
  refine ⟨2 * (1 + ‖R‖ * M), ?_⟩
  filter_upwards [(hcc.tendsto_norm_sub_comp hpt).2.eventually (ge_mem_nhds hδ)] with n hn
  have hq : ‖R * ((An n - A) * An n)‖ ≤ 1 / 2 := by
    calc ‖R * ((An n - A) * An n)‖ ≤ ‖R‖ * (1 / (2 * (‖R‖ + 1))) :=
          (norm_mul_le _ _).trans (by gcongr; rwa [ContinuousLinearMap.mul_def])
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
          linarith [norm_nonneg R]
  obtain ⟨hunit, hnorm, herr⟩ :=
    isUnit_one_sub_of_norm_comp_lt hA (hcc.isCompactOperator n) (hq.trans_lt one_half_lt_one)
  -- The bound of the perturbation theorem is at most `2 (1 + ‖R‖ M)`.
  have hC : (1 + ‖R * An n‖) / (1 - ‖R * ((An n - A) * An n)‖) ≤ 2 * (1 + ‖R‖ * M) := by
    rw [div_le_iff₀ (by linarith)]
    have : ‖R * An n‖ ≤ ‖R‖ * M := (norm_mul_le _ _).trans (by gcongr; exact hM' n)
    nlinarith [mul_nonneg (add_nonneg zero_le_one (mul_nonneg (norm_nonneg R) hM0))
      (sub_nonneg.2 hq)]
  refine ⟨hunit, hnorm.trans hC, fun φ f φn fn hφ hφn ↦ (herr φ f φn fn hφ hφn).trans ?_⟩
  gcongr

end TauCeti
