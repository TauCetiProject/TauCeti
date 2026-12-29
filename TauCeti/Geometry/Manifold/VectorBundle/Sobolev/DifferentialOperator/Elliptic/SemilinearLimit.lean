/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.BesselPotential

/-!
# Regularity and limits for first-order elliptic systems with a quadratic nonlinearity

Let `L₁ : Γ(V₁) → Γ(W₁)` and `L₂ : Γ(V₂) → Γ(W₂)` be first-order elliptic operators between smooth
vector bundles on a compact manifold of dimension `n`, and let `Q₁ : V₂ × V₂ → W₁` and
`Q₂ : V₁ × V₂ → W₂` be smooth fibrewise bilinear maps. This file studies the system

`L₁ u = Q₁ (v, v) + f`, `L₂ v = Q₂ (u, v)`

on the Sobolev spaces `H^r` with `n < 2 r`, on which the bilinear maps act.

**Regularity.** A solution `(u, v)` in `H^r` with `f` smooth is smooth: the right-hand sides are in
`H^r`, so elliptic regularity puts `(u, v)` in `H^(r + 1)`, and the argument repeats.

**Limits.** Let `(u j, v j)` be smooth solutions for right-hand sides `f j`, bounded in `H^s` with
`r < s`, and let `f j → f` in `H^(r - 1)` with `f` smooth. By Rellich's theorem a subsequence
converges in `H^r`. All terms of the system are continuous from `H^r` to `H^(r - 1)`, so the limit
solves the system for `f`, and by regularity it is smooth.

The Seiberg–Witten equations in Coulomb gauge have this form, and with the uniform bounds of
`TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear` the second
statement is the last step of their compactness theorem.

## Main results

* `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_semilinear`: solutions in `H^r` are
  smooth.
* `TauCeti.IsSectionElliptic.exists_subseq_tendsto_of_semilinear`: bounded sequences of solutions
  subconverge to smooth solutions.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 14 (regularity for nonlinear elliptic
  equations).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3.
-/

public section

noncomputable section

open Bundle Module Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
  [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
  [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  (A₁ : SquareChartPartition ι₁ 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
    (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (A₂ : SquareChartPartition ι₂ 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
    (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [CompactSpace M] in
/-- An element of a Sobolev space that lifts to arbitrarily high orders is a smooth section. -/
theorem SquareChartPartition.exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq
    [SigmaCompactSpace M] {r : ℝ} {u : A₁.sobolevSpace r}
    (hu : ∀ q, ∃ (t : ℝ) (_ : q ≤ t) (h : r ≤ t) (w : A₁.sobolevSpace t), A₁.inclusion h w = u) :
    ∃ v, A₁.ofContMDiffSection r v = u := by
  have h : BundleTest.singularSupport I₀ (A₁.toDistribution r u) = ∅ :=
    A₁.forall_memSobolev_iff_singularSupport_eq_empty.1 fun q ↦ by
      obtain ⟨t, hqt, h, w, rfl⟩ := hu q
      rw [SquareChartPartition.toDistribution_inclusion]
      exact (A₁.memSobolev_toDistribution t w).mono hqt
  obtain ⟨v, hv⟩ := BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection.1 h
  exact ⟨v, A₁.toDistribution_injective r (by simp [hv])⟩

namespace IsSectionElliptic

variable
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁] [FiniteDimensional ℝ G₁]
  {W₁ : M → Type*} [TopologicalSpace (TotalSpace G₁ W₁)]
  [∀ x, AddCommGroup (W₁ x)] [∀ x, Module ℝ (W₁ x)] [∀ x, TopologicalSpace (W₁ x)]
  [FiberBundle G₁ W₁] [VectorBundle ℝ G₁ W₁]
  [ContMDiffVectorBundle ∞ G₁ W₁ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W₁ x)] [∀ x, ContinuousSMul ℝ (W₁ x)]
  {G₂ : Type*} [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] [FiniteDimensional ℝ G₂]
  {W₂ : M → Type*} [TopologicalSpace (TotalSpace G₂ W₂)]
  [∀ x, AddCommGroup (W₂ x)] [∀ x, Module ℝ (W₂ x)] [∀ x, TopologicalSpace (W₂ x)]
  [FiberBundle G₂ W₂] [VectorBundle ℝ G₂ W₂]
  [ContMDiffVectorBundle ∞ G₂ W₂ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W₂ x)] [∀ x, ContinuousSMul ℝ (W₂ x)]
  {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
  (B₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n) (G₁ →L[ℝ] ℝ)
    (fun x ↦ W₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B₂ : SquareChartPartition κ₂ 𝓘(ℝ, CoordinateSpace n) (G₂ →L[ℝ] ℝ)
    (fun x ↦ W₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {L₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₁, W₁⟯}
  {hL₁ : L₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₁, W₁⟯ 1}
  {L₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₂, W₂⟯}
  {hL₂ : L₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₂, W₂⟯ 1}
  (Q₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] F₂ →L[ℝ] G₁,
    fun x ↦ V₂ x →L[ℝ] V₂ x →L[ℝ] W₁ x⟯)
  (Q₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] F₂ →L[ℝ] G₂,
    fun x ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] W₂ x⟯)
  {r s : ℝ}

/-- One step of the regularity argument: a solution in `H^q`, `n < 2 q`, `f` smooth, lifts to
`H^(q + 1)`, where it solves the system again. -/
private theorem exists_inclusion_eq_add_one (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩)
    (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩) {q : ℝ}
    (hq : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * q)
    (hq' : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * (q + 1))
    {u : A₁.sobolevSpace q} {v : A₂.sobolevSpace q} (f : Cₛ^∞⟮I₀; G₁, W₁⟯)
    (h₁ : A₁.sobolevDifferentialOperatorCLM B₁ hL₁ (t := q - 1) (by simp) u =
      B₁.inclusion (sub_one_lt q).le
        (A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hq v v + B₁.ofContMDiffSection q f))
    (h₂ : A₂.sobolevDifferentialOperatorCLM B₂ hL₂ (t := q - 1) (by simp) v =
      B₂.inclusion (sub_one_lt q).le (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hq u v)) :
    ∃ (u' : A₁.sobolevSpace (q + 1)) (v' : A₂.sobolevSpace (q + 1)),
      A₁.inclusion (lt_add_one q).le u' = u ∧ A₂.inclusion (lt_add_one q).le v' = v ∧
      A₁.sobolevDifferentialOperatorCLM B₁ hL₁ (t := q + 1 - 1) (by simp) u' =
        B₁.inclusion (sub_one_lt (q + 1)).le
          (A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hq' v' v' +
            B₁.ofContMDiffSection (q + 1) f) ∧
      A₂.sobolevDifferentialOperatorCLM B₂ hL₂ (t := q + 1 - 1) (by simp) v' =
        B₂.inclusion (sub_one_lt (q + 1)).le
          (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hq' u' v') := by
  obtain ⟨u', rfl, -⟩ := hL₁e.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq A₁ B₁
    (q := q - 1) (t := q) (k := q + 1) (by simp) (sub_one_lt q).le (by simp) (lt_add_one q).le h₁
  obtain ⟨v', rfl, -⟩ := hL₂e.exists_inclusion_eq_and_sobolevDifferentialOperatorCLM_eq A₂ B₂
    (q := q - 1) (t := q) (k := q + 1) (by simp) (sub_one_lt q).le (by simp) (lt_add_one q).le h₂
  have hle : q - 1 ≤ q + 1 - 1 := by linarith
  refine ⟨u', v', rfl, rfl, B₁.inclusion_injective hle ?_, B₂.inclusion_injective hle ?_⟩
  · rw [SquareChartPartition.sobolevDifferentialOperatorCLM_inclusion,
      ← A₂.inclusion_sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hq hq',
      ← B₁.inclusion_ofContMDiffSection (lt_add_one q).le, ← map_add,
      SquareChartPartition.inclusion_inclusion] at h₁
    rw [SquareChartPartition.inclusion_sobolevDifferentialOperatorCLM,
      SquareChartPartition.inclusion_inclusion, h₁]
  · rw [SquareChartPartition.sobolevDifferentialOperatorCLM_inclusion,
      ← A₁.inclusion_sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hq hq',
      SquareChartPartition.inclusion_inclusion] at h₂
    rw [SquareChartPartition.inclusion_sobolevDifferentialOperatorCLM,
      SquareChartPartition.inclusion_inclusion, h₂]

/-- **Regularity for first-order elliptic systems with a quadratic nonlinearity.** On a compact
manifold of dimension `n`, let `n < 2 r` and let `u, v ∈ H^r` solve `L₁ u = Q₁ (v, v) + f` and
`L₂ v = Q₂ (u, v)` in `H^(r - 1)`, where `L₁` and `L₂` are first-order elliptic operators, `Q₁` and
`Q₂` smooth fibrewise bilinear maps and `f` a smooth section. Then `u` and `v` are smooth sections
solving the system pointwise. -/
theorem exists_ofContMDiffSection_eq_of_semilinear (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩)
    (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩) (hr : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * r)
    {u : A₁.sobolevSpace r} {v : A₂.sobolevSpace r} {f : Cₛ^∞⟮I₀; G₁, W₁⟯}
    (h₁ : A₁.sobolevDifferentialOperatorCLM B₁ hL₁ (t := r - 1) (by simp) u =
      B₁.inclusion (sub_one_lt r).le
        (A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hr v v + B₁.ofContMDiffSection r f))
    (h₂ : A₂.sobolevDifferentialOperatorCLM B₂ hL₂ (t := r - 1) (by simp) v =
      B₂.inclusion (sub_one_lt r).le (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hr u v)) :
    ∃ (u₀ : Cₛ^∞⟮I₀; F₁, V₁⟯) (v₀ : Cₛ^∞⟮I₀; F₂, V₂⟯),
      A₁.ofContMDiffSection r u₀ = u ∧ A₂.ofContMDiffSection r v₀ = v ∧
      (∀ x, L₁ u₀ x = Q₁ x (v₀ x) (v₀ x) + f x) ∧ ∀ x, L₂ v₀ x = Q₂ x (u₀ x) (v₀ x) := by
  -- The solution lifts to `H^(r + N)` for every `N`.
  have key (N : ℕ) : ∃ (q : ℝ) (_ : r + N ≤ q) (h : r ≤ q)
      (hq : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * q)
      (u' : A₁.sobolevSpace q) (v' : A₂.sobolevSpace q),
      A₁.inclusion h u' = u ∧ A₂.inclusion h v' = v ∧
      A₁.sobolevDifferentialOperatorCLM B₁ hL₁ (t := q - 1) (by simp) u' =
        B₁.inclusion (sub_one_lt q).le
          (A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hq v' v' + B₁.ofContMDiffSection q f) ∧
      A₂.sobolevDifferentialOperatorCLM B₂ hL₂ (t := q - 1) (by simp) v' =
        B₂.inclusion (sub_one_lt q).le
          (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hq u' v') := by
    induction N with
    | zero =>
      exact ⟨r, by simp, le_rfl, hr, u, v, A₁.toDistribution_injective r (by simp),
        A₂.toDistribution_injective r (by simp), h₁, h₂⟩
    | succ N ih =>
      obtain ⟨q, hNq, h, hq, u', v', rfl, rfl, h₁', h₂'⟩ := ih
      obtain ⟨u'', v'', rfl, rfl, h₁'', h₂''⟩ := exists_inclusion_eq_add_one A₁ A₂ B₁ B₂ Q₁ Q₂
        hL₁e hL₂e hq (by linarith) f h₁' h₂'
      exact ⟨q + 1, by push_cast; linarith, by linarith, by linarith, u'', v'',
        (A₁.inclusion_inclusion _ _ _).symm, (A₂.inclusion_inclusion _ _ _).symm, h₁'', h₂''⟩
  obtain ⟨u₀, rfl⟩ := A₁.exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq (u := u)
    fun q ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (q - r)
      obtain ⟨t, hNt, h, -, w, -, hw, -⟩ := key N
      exact ⟨t, by linarith, h, w, hw⟩
  obtain ⟨v₀, rfl⟩ := A₂.exists_ofContMDiffSection_eq_of_forall_exists_inclusion_eq (u := v)
    fun q ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (q - r)
      obtain ⟨t, hNt, h, -, -, w, -, hw, -⟩ := key N
      exact ⟨t, by linarith, h, w, hw⟩
  rw [SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection, ← map_add,
    SquareChartPartition.inclusion_ofContMDiffSection] at h₁
  rw [SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
    SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    SquareChartPartition.inclusion_ofContMDiffSection] at h₂
  exact ⟨u₀, v₀, rfl, rfl,
    fun x ↦ by simpa using DFunLike.congr_fun (B₁.ofContMDiffSection_injective _ h₁) x,
    fun x ↦ by simpa using DFunLike.congr_fun (B₂.ofContMDiffSection_injective _ h₂) x⟩

include B₂ in
/-- **Limits of solutions of first-order elliptic systems with a quadratic nonlinearity.** On a
compact manifold of dimension `n`, let `(u j, v j)` be smooth solutions of
`L₁ u = Q₁ (v, v) + f j`, `L₂ v = Q₂ (u, v)` that are bounded in `H^s`, where `L₁` and `L₂` are
first-order elliptic operators and `Q₁` and `Q₂` smooth fibrewise bilinear maps. Let `r < s` with
`n < 2 r`, and let `f j → f` in `H^(r - 1)`, with `f` smooth. Then a subsequence of `(u j, v j)`
converges in `H^r` to a smooth solution `(u₀, v₀)` for `f`. -/
theorem exists_subseq_tendsto_of_semilinear (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩)
    (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩) (hr : (n : ℝ) < 2 * r) (hrs : r < s)
    {u : ℕ → Cₛ^∞⟮I₀; F₁, V₁⟯} {v : ℕ → Cₛ^∞⟮I₀; F₂, V₂⟯} {f : ℕ → Cₛ^∞⟮I₀; G₁, W₁⟯}
    (h₁ : ∀ j x, L₁ (u j) x = Q₁ x (v j x) (v j x) + f j x)
    (h₂ : ∀ j x, L₂ (v j) x = Q₂ x (u j x) (v j x))
    (hu : ∃ C, ∀ j, ‖A₁.ofContMDiffSection s (u j)‖ ≤ C)
    (hv : ∃ C, ∀ j, ‖A₂.ofContMDiffSection s (v j)‖ ≤ C) {f₀ : Cₛ^∞⟮I₀; G₁, W₁⟯}
    (hf : Tendsto (fun j ↦ B₁.ofContMDiffSection (r - 1) (f j)) atTop
      (𝓝 (B₁.ofContMDiffSection (r - 1) f₀))) :
    ∃ (u₀ : Cₛ^∞⟮I₀; F₁, V₁⟯) (v₀ : Cₛ^∞⟮I₀; F₂, V₂⟯) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ x, L₁ u₀ x = Q₁ x (v₀ x) (v₀ x) + f₀ x) ∧ (∀ x, L₂ v₀ x = Q₂ x (u₀ x) (v₀ x)) ∧
      Tendsto (fun j ↦ A₁.ofContMDiffSection r (u (φ j))) atTop
        (𝓝 (A₁.ofContMDiffSection r u₀)) ∧
      Tendsto (fun j ↦ A₂.ofContMDiffSection r (v (φ j))) atTop
        (𝓝 (A₂.ofContMDiffSection r v₀)) := by
  have hr' : (finrank ℝ (CoordinateSpace n) : ℝ) < 2 * r := by simpa using hr
  obtain ⟨Cu, hu⟩ := hu
  obtain ⟨Cv, hv⟩ := hv
  -- Rellich's theorem gives a subsequence converging in `H^r`.
  obtain ⟨u', φ, hφ, hu'⟩ := (A₁.isCompactOperator_inclusion hrs).exists_subseq_tendsto
    (K := (A₁.inclusion hrs.le).toLinearMap) hu
  obtain ⟨v', ψ, hψ, hv'⟩ := (A₂.isCompactOperator_inclusion hrs).exists_subseq_tendsto
    (K := (A₂.inclusion hrs.le).toLinearMap) fun j ↦ hv (φ j)
  replace hu' := hu'.comp hψ.tendsto_atTop
  simp only [Function.comp_def, ContinuousLinearMap.coe_coe,
    SquareChartPartition.inclusion_ofContMDiffSection] at hu' hv'
  have hf' := hf.comp (hφ.comp hψ).tendsto_atTop
  -- The equations pass to the limit in `H^(r - 1)`.
  have h₁' : A₁.sobolevDifferentialOperatorCLM B₁ hL₁ (t := r - 1) (by simp) u' =
      B₁.inclusion (sub_one_lt r).le
        (A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hr' v' v' + B₁.ofContMDiffSection r f₀) := by
    refine tendsto_nhds_unique (((A₁.sobolevDifferentialOperatorCLM B₁ hL₁ _).continuous.tendsto
      u').comp hu') ?_
    rw [map_add, SquareChartPartition.inclusion_ofContMDiffSection]
    refine ((((B₁.inclusion (sub_one_lt r).le).continuous.tendsto _).comp
      (((A₂.sobolevBilinOfFinrankLtTwoMulL A₂ B₁ Q₁ hr').isBoundedBilinearMap.continuous.tendsto
        (v', v')).comp (hv'.prodMk_nhds hv'))).add hf').congr fun j ↦ ?_
    simp only [Function.comp_apply,
      SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
      SquareChartPartition.inclusion_ofContMDiffSection,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection, ← map_add]
    exact congrArg _ (ContMDiffSection.ext fun x ↦ by simp [h₁])
  have h₂' : A₂.sobolevDifferentialOperatorCLM B₂ hL₂ (t := r - 1) (by simp) v' =
      B₂.inclusion (sub_one_lt r).le
        (A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hr' u' v') := by
    refine tendsto_nhds_unique (((A₂.sobolevDifferentialOperatorCLM B₂ hL₂ _).continuous.tendsto
      v').comp hv') ?_
    refine (((B₂.inclusion (sub_one_lt r).le).continuous.tendsto _).comp
      (((A₁.sobolevBilinOfFinrankLtTwoMulL A₂ B₂ Q₂ hr').isBoundedBilinearMap.continuous.tendsto
        (u', v')).comp (hu'.prodMk_nhds hv'))).congr fun j ↦ ?_
    simp only [Function.comp_apply,
      SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
      SquareChartPartition.inclusion_ofContMDiffSection,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection]
    exact congrArg _ (ContMDiffSection.ext fun x ↦ by simp [h₂])
  obtain ⟨u₀, v₀, rfl, rfl, hu₀, hv₀⟩ :=
    exists_ofContMDiffSection_eq_of_semilinear A₁ A₂ B₁ B₂ Q₁ Q₂ hL₁e hL₂e hr' h₁' h₂'
  exact ⟨u₀, v₀, φ ∘ ψ, hφ.comp hψ, hu₀, hv₀, hu', hv'⟩

end IsSectionElliptic

end TauCeti
