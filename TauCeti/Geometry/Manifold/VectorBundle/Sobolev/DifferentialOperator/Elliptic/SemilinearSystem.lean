/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.BesselPotential
import TauCeti.Topology.VectorBundle.Bilinear.IsCompact

/-!
# Uniform estimates for first-order elliptic systems with a quadratic nonlinearity

Let `L₁ : Γ(V₁) → Γ(W₁)` and `L₂ : Γ(V₂) → Γ(W₂)` be first-order elliptic operators between smooth
vector bundles on a compact manifold of dimension `n`, and let `Q₁ : V₂ × V₂ → W₁` and
`Q₂ : V₁ × V₂ → W₂` be smooth fibrewise bilinear maps. This file proves uniform Sobolev bounds for
families of smooth solutions of the system

`L₁ u = Q₁ (v, v) + f`, `L₂ v = Q₂ (u, v)`

from a pointwise bound on `v` alone. The Seiberg–Witten equations in Coulomb gauge have this form:
`u` is the connection form, `v` is the spinor, and the maximum principle bounds `v`.

The argument is an elliptic bootstrap. The pointwise bound on `v` bounds `Q₁ (v, v)`, so the
elliptic estimate in `Lᵖ` bounds `u` in `H^{1,p}`, for every finite `p`. For `p > n` the Sobolev
embedding then bounds `u` pointwise, hence also `Q₂ (u, v)`, and `v` is bounded in `H^{1,p}` as
well. Since `H^{σ,p}` is an algebra for `σ p > n`, each further application of the elliptic
estimates gains one derivative, as long as `f` permits it. If `f` is bounded in `H^s`, then it is
bounded in `H^{s - δ,p}` with `1 / p = 1 / 2 - δ / n`. So the steps in the spaces `H^{σ,p}` stop at
the order `s - δ + 1`. This order exceeds `n / 2`, and the remaining steps are made in the spaces
`H^σ`, up to `σ = s + 1`.

## Main results

* `TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear`: the uniform
  bounds in `H^(s + 1)`.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 14 (regularity for nonlinear elliptic
  equations).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §5.3 (the bootstrap for
  the Seiberg–Witten equations).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold ENNReal NNReal

namespace TauCeti.IsSectionElliptic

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

/-! ### One equation -/

section Step

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}
  {hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ 1}
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] F₂ →L[ℝ] G,
    fun x ↦ V₁ x →L[ℝ] V₂ x →L[ℝ] W x⟯)
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < (p : ℝ≥0∞))
  {J : Type*} {a : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯}
  {b : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯}
  {w : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
  {f : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {r s t : ℝ}

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Lowering the order preserves boundedness. -/
private theorem exists_forall_norm_mono (h : s ≤ t)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfSection t hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfSection s hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  refine ⟨‖A.besselPotentialInclusion (p := p) h‖ * C, fun j ↦ ?_⟩
  rw [← A.besselPotentialInclusion_besselPotentialOfSection hp ENNReal.coe_ne_top h]
  exact ContinuousLinearMap.le_opNorm_of_le _ (hC j)

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- A family bounded in `H^{s,p}`, `p ≥ 2`, is bounded in `H^s`. -/
private theorem exists_forall_norm_ofContMDiffSection (hp₂ : 2 ≤ (p : ℝ≥0∞))
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfSection s hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.ofContMDiffSection s (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨C', hC', hle⟩ := A.exists_norm_ofContMDiffSection_le (s := s) hp ENNReal.coe_ne_top hp₂
  exact ⟨C' * C, fun j ↦ (hle _).trans (by gcongr; exact hC j)⟩

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- A family bounded in `H^s` is bounded in `H^{t,p}` if `t + δ = s` and `1 / p = 1 / 2 - δ / n`. -/
private theorem exists_forall_norm_of_ofContMDiffSection {δ : ℝ} (hδ : 0 ≤ δ)
    (hpδ : (p : ℝ)⁻¹ = 2⁻¹ - δ / finrank ℝ (CoordinateSpace n)) (h : t + δ = s)
    (hw : ∃ C, ∀ j, ‖A.ofContMDiffSection s (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfSection t hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨C', hC', hle⟩ := A.exists_norm_besselPotentialOfSection_le hp hδ hpδ h
  exact ⟨C' * C, fun j ↦ (hle _).trans (by gcongr; exact hC j)⟩

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- The elliptic estimate for a family of solutions of `L w = q + f`. -/
private theorem exists_forall_norm_le_of_eq_add (hLe : IsSectionElliptic ⟨L, hL⟩)
    {q : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} (h : ∀ j, L (w j) = q j + f j)
    (hq : ∃ C, ∀ j, ‖B.besselPotentialOfSection t hp ENNReal.coe_ne_top (q j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfSection t hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfSection (t + 1) hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC, hest⟩ := hLe.exists_norm_besselPotentialOfSection_le A B hp ENNReal.coe_ne_top
    (s := t + 1) (t := t) (by simp) r
  obtain ⟨Cq, hq⟩ := hq
  obtain ⟨Cf, hf⟩ := hf
  obtain ⟨Cw, hw⟩ := hw
  refine ⟨C * (Cq + Cf + Cw), fun j ↦ (hest (w j)).trans ?_⟩
  rw [h, map_add]
  gcongr
  exacts [(norm_add_le _ _).trans (add_le_add (hq j) (hf j)), hw j]

omit [FiniteDimensional ℝ F₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  [FiniteDimensional ℝ F₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)] in
/-- The start of the bootstrap: if `a` and `b` take values in compact sets, then the solutions `w`
of `L w = Q (a, b) + f` are bounded in `H^{1,p}`. -/
private theorem exists_forall_norm_one_le (hLe : IsSectionElliptic ⟨L, hL⟩)
    (h : ∀ j, L (w j) = (Q.clmApply (a j)).clmApply (b j) + f j)
    {K₁ : Set (TotalSpace F₁ V₁)} (hK₁ : IsCompact K₁)
    (ha : ∀ j x, TotalSpace.mk' F₁ x (a j x) ∈ K₁)
    {K₂ : Set (TotalSpace F₂ V₂)} (hK₂ : IsCompact K₂)
    (hb : ∀ j x, TotalSpace.mk' F₂ x (b j x) ∈ K₂)
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfSection 0 hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfSection 1 hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨K, hK, hQ⟩ := exists_isCompact_forall_bilin_mem Q.contMDiff.continuous hK₁ hK₂
  obtain ⟨C, -, hC⟩ := B.exists_norm_besselPotentialOfSection_zero_le hp ENNReal.coe_ne_top hK
  exact exists_forall_norm_mono A hp (zero_add 1).ge <|
    hLe.exists_forall_norm_le_of_eq_add A B hp h
      ⟨C, fun j ↦ hC _ fun x ↦ by simpa using hQ x _ _ (ha j x) (hb j x)⟩ hf hw

include A₁ A₂ in
/-- One step of the bootstrap: if `a` and `b` are bounded in `H^{s,p}`, `s p > n`, and `f` is
bounded in `H^{t,p}`, `t ≤ s`, then the solutions `w` of `L w = Q (a, b) + f` are bounded in
`H^{t + 1,p}`. -/
private theorem exists_forall_norm_add_one_le (hLe : IsSectionElliptic ⟨L, hL⟩)
    (hs : (n : ℝ) < s * p) (hts : t ≤ s)
    (h : ∀ j, L (w j) = (Q.clmApply (a j)).clmApply (b j) + f j)
    (ha : ∃ C, ∀ j, ‖A₁.besselPotentialOfSection s hp ENNReal.coe_ne_top (a j)‖ ≤ C)
    (hb : ∃ C, ∀ j, ‖A₂.besselPotentialOfSection s hp ENNReal.coe_ne_top (b j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfSection t hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfSection (t + 1) hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  refine hLe.exists_forall_norm_le_of_eq_add A B hp h (exists_forall_norm_mono B hp hts ?_) hf hw
  have hp' : 1 < p := by exact_mod_cast hp
  have hs' : (finrank ℝ (CoordinateSpace n) : ℝ) < s * p := by simpa using hs
  obtain ⟨Ca, ha⟩ := ha
  obtain ⟨Cb, hb⟩ := hb
  obtain ⟨C, hC, hle⟩ :=
    (A₁.besselPotentialBilinOfFinrankLtL A₂ B Q hp' hs').isBoundedBilinearMap.bound
  refine ⟨C * Ca * Cb, fun j ↦ ?_⟩
  rw [← A₁.besselPotentialBilinOfFinrankLtL_besselPotentialOfSection A₂ B Q hp' hs']
  refine (hle _ _).trans ?_
  have := (norm_nonneg _).trans (ha j)
  gcongr
  exacts [ha j, hb j]

end Step

/-! ### The system -/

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
  {κ₁ : Type*} [Fintype κ₁]
  (B₁ : SquareChartPartition κ₁ 𝓘(ℝ, CoordinateSpace n) (G₁ →L[ℝ] ℝ)
    (fun x ↦ W₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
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
  {J : Type*} {u : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯}
  {v : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯}
  {f : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G₁, W₁⟯} {r s σ : ℝ}

include B₁ in
/-- The bootstrap above the critical exponent: if `(u, v)` is bounded in `H^{σ,p}` with `σ p > n`
and `f` is bounded in `H^{s,p}`, `σ ≤ s + 1`, then `(u, v)` is bounded in `H^{s + 1,p}`. -/
private theorem exists_forall_norm_le_of_finrank_lt_mul
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < (p : ℝ≥0∞)) (hσ : (n : ℝ) < σ * p)
    (hσs : σ ≤ s + 1)
    (h₁ : ∀ j, L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j)
    (h₂ : ∀ j, L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j))
    (hu : ∃ C, ∀ j, ‖A₁.besselPotentialOfSection σ hp ENNReal.coe_ne_top (u j)‖ ≤ C)
    (hv : ∃ C, ∀ j, ‖A₂.besselPotentialOfSection σ hp ENNReal.coe_ne_top (v j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.besselPotentialOfSection s hp ENNReal.coe_ne_top (f j)‖ ≤ C) :
    (∃ C, ∀ j, ‖A₁.besselPotentialOfSection (s + 1) hp ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfSection (s + 1) hp ENNReal.coe_ne_top (v j)‖ ≤ C := by
  obtain ⟨_, ⟨B₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := G₂ →L[ℝ] ℝ)
    (V := fun x ↦ W₂ x →L[ℝ] DensityBundle I₀ M x)
  have h₂' (j) : L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j) + 0 := by rw [h₂, add_zero]
  have key (N : ℕ) :
      (∃ C, ∀ j, ‖A₁.besselPotentialOfSection (min (σ + N) (s + 1)) hp
        ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfSection (min (σ + N) (s + 1)) hp
        ENNReal.coe_ne_top (v j)‖ ≤ C := by
    induction N with
    | zero =>
      have h0 : min (σ + (0 : ℕ)) (s + 1) ≤ σ := by simp
      exact ⟨exists_forall_norm_mono A₁ hp h0 hu, exists_forall_norm_mono A₂ hp h0 hv⟩
    | succ N ih =>
      obtain ⟨hu, hv⟩ := ih
      have hle : (n : ℝ) < min (σ + N) (s + 1) * p := hσ.trans_le <| by
        gcongr
        exact le_min (by simp) hσs
      have heq : min (σ + (N + 1 : ℕ)) (s + 1) = min (σ + N) s + 1 := by
        rw [← min_add_add_right]
        push_cast
        rw [add_assoc]
      have hts : min (σ + N) s ≤ min (σ + N) (s + 1) := min_le_min_left _ (by simp)
      rw [heq]
      exact ⟨hL₁e.exists_forall_norm_add_one_le A₂ A₂ A₁ B₁ Q₁ hp hle hts h₁ hv hv
        (exists_forall_norm_mono B₁ hp (min_le_right _ _) hf) hu,
        hL₂e.exists_forall_norm_add_one_le A₁ A₂ A₂ B₂ Q₂ hp hle hts h₂' hu hv
          ⟨0, by simp⟩ hv⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (s + 1 - σ)
  have := key N
  rwa [min_eq_right (by linarith)] at this

include B₁ in
/-- The bootstrap in `H^{s,p}`, `p > n`, `s ≥ 0`, from values of `v` in a compact set. -/
private theorem exists_forall_norm_besselPotentialOfSection_le
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < (p : ℝ≥0∞)) (hnp : (n : ℝ) < p) (hs : 0 ≤ s)
    (h₁ : ∀ j, L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j)
    (h₂ : ∀ j, L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j))
    {K : Set (TotalSpace F₂ V₂)} (hK : IsCompact K) (hv : ∀ j x, TotalSpace.mk' F₂ x (v j x) ∈ K)
    (hu : ∃ C, ∀ j, ‖A₁.besselPotentialOfSection r hp ENNReal.coe_ne_top (u j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.besselPotentialOfSection s hp ENNReal.coe_ne_top (f j)‖ ≤ C) :
    (∃ C, ∀ j, ‖A₁.besselPotentialOfSection (s + 1) hp ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfSection (s + 1) hp ENNReal.coe_ne_top (v j)‖ ≤ C := by
  obtain ⟨_, ⟨B₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := G₂ →L[ℝ] ℝ)
    (V := fun x ↦ W₂ x →L[ℝ] DensityBundle I₀ M x)
  -- `Q₁ (v, v)` is bounded, so `u` is bounded in `H^{1,p}` and takes values in a compact set.
  have hu₁ := hL₁e.exists_forall_norm_one_le A₁ B₁ Q₁ hp h₁ hK hv hK hv
    (exists_forall_norm_mono B₁ hp hs hf) hu
  obtain ⟨R, hR⟩ := exists_forall_norm_mono A₁ hp (s := (1 : ℕ)) Nat.cast_one.le hu₁
  obtain ⟨K₁, hK₁, hK₁u⟩ := A₁.exists_isCompact_forall_mem_of_norm_besselPotentialOfSection_le hp
    ENNReal.coe_ne_top (k := 1) (by simpa using (by exact_mod_cast hnp : (n : ℝ≥0∞) < p)) R
  have hu₁K (j x) : TotalSpace.mk' F₁ x (u j x) ∈ K₁ :=
    hK₁u (u j) (hR j) x
  -- Hence `Q₂ (u, v)` is bounded and `v` is bounded in `H^{1,p}` as well.
  obtain ⟨C, -, hC⟩ := A₂.exists_norm_besselPotentialOfSection_zero_le hp ENNReal.coe_ne_top hK
  have hv₁ := hL₂e.exists_forall_norm_one_le A₂ B₂ Q₂ hp (f := 0) (fun j ↦ by simp [h₂]) hK₁ hu₁K hK
    hv ⟨0, by simp⟩ ⟨C, fun j ↦ hC _ (hv j)⟩
  exact exists_forall_norm_le_of_finrank_lt_mul A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e hp (by simpa using hnp)
    (by linarith) h₁ h₂ hu₁ hv₁ hf

/-- The exponent `p = 2 n + 2` exceeds `n`, and `1 / p = 1 / 2 - δ / n` with `δ < n / 2`. -/
private theorem exists_exponent (n : ℕ) (hs : (n : ℝ) ≤ s + 1) (hs₂ : (n : ℝ) ≤ 2 * s) :
    ∃ (p : ℝ≥0) (δ : ℝ), 2 ≤ (p : ℝ≥0∞) ∧ (n : ℝ) < p ∧ 0 ≤ δ ∧
      (p : ℝ)⁻¹ = 2⁻¹ - δ / finrank ℝ (CoordinateSpace n) ∧ δ ≤ s ∧
      (n : ℝ) < (s - δ + 1) * 2 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp : ((2 * n + 2 : ℝ≥0) : ℝ) = 2 * n + 2 := by push_cast; rfl
  have hle : (2 * n + 2 : ℝ)⁻¹ ≤ 2⁻¹ := by gcongr; linarith
  have hpos : 0 < (2 * n + 2 : ℝ)⁻¹ := by positivity
  refine ⟨2 * n + 2, n * (2⁻¹ - (2 * n + 2 : ℝ)⁻¹), ?_, by rw [hp]; linarith,
    mul_nonneg hn (sub_nonneg.2 hle), ?_, by nlinarith, ?_⟩
  · exact_mod_cast (le_add_self : (2 : ℝ≥0) ≤ 2 * n + 2)
  · obtain rfl | h := n.eq_zero_or_pos
    · simp
    · have : (n : ℝ) ≠ 0 := by positivity
      rw [hp, finrank_euclideanSpace_fin, mul_div_cancel_left₀ _ this, sub_sub_cancel]
  · obtain rfl | h := n.eq_zero_or_pos
    · norm_num at hs₂ ⊢
      linarith
    · have := mul_pos (Nat.cast_pos (α := ℝ).2 h) hpos
      linarith

/-- **Uniform estimates for first-order elliptic systems with a quadratic nonlinearity.** On a
compact manifold of dimension `n`, let `L₁ : Γ(V₁) → Γ(W₁)` and `L₂ : Γ(V₂) → Γ(W₂)` be first-order
elliptic operators and let `Q₁ : V₂ × V₂ → W₁` and `Q₂ : V₁ × V₂ → W₂` be smooth fibrewise bilinear
maps. Let `(u j, v j)` be a family of smooth solutions of

`L₁ u = Q₁ (v, v) + f`, `L₂ v = Q₂ (u, v)`,

where the values of all `v j` lie in one compact subset of the total space of `V₂`, the `u j` are
bounded in `H^r` for some real `r`, and the right-hand sides `f j` are bounded in `H^s`, with
`n ≤ s + 1` and `n ≤ 2 s`. Then the `u j` and the `v j` are bounded in `H^(s + 1)`. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_semilinear
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    (hs : (n : ℝ) ≤ s + 1) (hs₂ : (n : ℝ) ≤ 2 * s)
    (h₁ : ∀ j x, L₁ (u j) x = Q₁ x (v j x) (v j x) + f j x)
    (h₂ : ∀ j x, L₂ (v j) x = Q₂ x (u j x) (v j x))
    {K : Set (TotalSpace F₂ V₂)} (hK : IsCompact K) (hv : ∀ j x, TotalSpace.mk' F₂ x (v j x) ∈ K)
    (hu : ∃ C, ∀ j, ‖A₁.ofContMDiffSection r (u j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.ofContMDiffSection s (f j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A₁.ofContMDiffSection (s + 1) (u j)‖ ≤ C ∧
      ‖A₂.ofContMDiffSection (s + 1) (v j)‖ ≤ C := by
  have h₁ (j) : L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j :=
    ContMDiffSection.ext fun x ↦ by simpa using h₁ j x
  have h₂ (j) : L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j) :=
    ContMDiffSection.ext fun x ↦ by simpa using h₂ j x
  obtain ⟨p, δ, hp₂, hnp, hδ, hpδ, hδs, hδn⟩ := exists_exponent n hs hs₂
  have hp : 1 < (p : ℝ≥0∞) := ENNReal.one_lt_two.trans_le hp₂
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨hp.le⟩
  -- The bootstrap in the spaces `H^{t,p}` with `t ≤ s - δ + 1`.
  obtain ⟨hu₁, hv₁⟩ := exists_forall_norm_besselPotentialOfSection_le A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e hp
    hnp (sub_nonneg.2 hδs) h₁ h₂ hK hv
    (exists_forall_norm_of_ofContMDiffSection A₁ hp hδ hpδ (sub_add_cancel r δ) hu)
    (exists_forall_norm_of_ofContMDiffSection B₁ hp hδ hpδ (sub_add_cancel s δ) hf)
  -- As `s - δ + 1 > n / 2`, it can be continued in the spaces `H^t` with `t ≤ s + 1`.
  have h2 : 1 < ((2 : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast one_lt_two (α := ℝ≥0)
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨h2.le⟩
  have h2δ : ((2 : ℝ≥0) : ℝ)⁻¹ = 2⁻¹ - 0 / finrank ℝ (CoordinateSpace n) := by simp
  obtain ⟨⟨Cu, hCu⟩, Cv, hCv⟩ := exists_forall_norm_le_of_finrank_lt_mul A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e h2
    (by simpa using hδn) (by linarith) h₁ h₂
    (exists_forall_norm_of_ofContMDiffSection A₁ h2 le_rfl h2δ (add_zero _)
      (exists_forall_norm_ofContMDiffSection A₁ hp hp₂ hu₁))
    (exists_forall_norm_of_ofContMDiffSection A₂ h2 le_rfl h2δ (add_zero _)
      (exists_forall_norm_ofContMDiffSection A₂ hp hp₂ hv₁))
    (exists_forall_norm_of_ofContMDiffSection B₁ h2 le_rfl h2δ (add_zero _) hf)
  obtain ⟨Cu, hCu⟩ := exists_forall_norm_ofContMDiffSection A₁ h2 (by simp) ⟨Cu, hCu⟩
  obtain ⟨Cv, hCv⟩ := exists_forall_norm_ofContMDiffSection A₂ h2 (by simp) ⟨Cv, hCv⟩
  exact ⟨max Cu Cv, fun j ↦ ⟨(hCu j).trans (le_max_left _ _), (hCv j).trans (le_max_right _ _)⟩⟩

end TauCeti.IsSectionElliptic
