/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Topology.VectorBundle.Bilinear.IsCompact

/-!
# Uniform estimates for first-order elliptic systems with a quadratic nonlinearity

Let `L₁ : Γ(V₁) → Γ(W₁)` and `L₂ : Γ(V₂) → Γ(W₂)` be first-order elliptic operators between smooth
vector bundles on a compact manifold of dimension `n`, and let `Q₁ : V₂ × V₂ → W₁` and
`Q₂ : V₁ × V₂ → W₂` be smooth fibrewise bilinear maps. This file proves uniform Sobolev bounds for
families of smooth solutions of the system

`L₁ u = Q₁ (v, v) + f`, `L₂ v = Q₂ (u, v)`

from three inputs: a pointwise bound on `v`, a bound on `u` in `H^r` for some real order `r`, which
may be negative, and a bound on `f` in `H^s` with `0 ≤ s` and `n < 2 (s + 1)`. The Seiberg–Witten
equations in Coulomb gauge have this form: `u` is the connection form, `v` is the spinor, and the
maximum principle bounds `v`.

The argument is an elliptic bootstrap. The pointwise bound on `v` bounds `Q₁ (v, v)`, so the
elliptic estimate in `Lᵖ`, which also uses the `H^r` bound on `u` and the bound on `f`, bounds `u`
in `H^{1,p}` for every finite `p ≥ 2` with `1 / p ≥ 1 / 2 - s / n`, the exponents for which the
`H^s` bound on `f` gives an `Lᵖ` bound. Since `n < 2 (s + 1)`, some such `p` is larger than `n`, and
for such a `p` the Sobolev embedding then bounds `u` pointwise, hence also `Q₂ (u, v)`, and `v` is
bounded in `H^{1,p}` as well. Since `H^{σ,p}` is an algebra for `σ p > n`, each further application
of the elliptic estimates gains one derivative, as long as `f` permits it. If `f` is bounded in
`H^s`, then it is bounded in `H^{s - δ,p}` with `1 / p = 1 / 2 - δ / n`. So the steps in the spaces
`H^{σ,p}` stop at the order `s - δ + 1`. Since `n < 2 (s + 1)`, the exponent `p` can then be lowered
to `2` in finitely many steps, each of which keeps `σ p > n`, and at `p = 2` the order is
`σ = s + 1`.

## Main results

* `TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear`: the uniform
  bounds in `H^(s + 1)`.
* `TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear_of_ker`: the
  same bounds when only the part of `u` in the kernel of `L₁` is controlled.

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
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection t hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  refine ⟨‖A.besselPotentialInclusion (p := p) h‖ * C, fun j ↦ ?_⟩
  rw [← A.besselPotentialInclusion_besselPotentialOfContMDiffSection hp ENNReal.coe_ne_top h]
  exact ContinuousLinearMap.le_opNorm_of_le _ (hC j)

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- Lowering the exponent preserves boundedness. -/
private theorem exists_forall_norm_exponent_mono {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : 1 < (q : ℝ≥0∞)) (hqp : q ≤ p)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection s hq ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  have hqp' : (q : ℝ≥0∞) ≤ p := by exact_mod_cast hqp
  refine ⟨‖A.besselPotentialExponentInclusion s hq ENNReal.coe_ne_top hqp'‖ * C, fun j ↦ ?_⟩
  rw [← A.besselPotentialExponentInclusion_besselPotentialOfContMDiffSection hp
    ENNReal.coe_ne_top hq hqp']
  exact ContinuousLinearMap.le_opNorm_of_le _ (hC j)

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- A family bounded in `H^{s,p}`, `p ≥ 2`, is bounded in `H^s`. -/
private theorem exists_forall_norm_ofContMDiffSection (hp₂ : 2 ≤ (p : ℝ≥0∞))
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.ofContMDiffSection s (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨C', hC', hle⟩ := A.exists_norm_ofContMDiffSection_le (s := s) hp ENNReal.coe_ne_top hp₂
  exact ⟨C' * C, fun j ↦ (hle _).trans (by gcongr; exact hC j)⟩

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- A family bounded in `H^s` is bounded in `H^{t,p}` if `t + δ = s` and `1 / p = 1 / 2 - δ / n`. -/
private theorem exists_forall_norm_of_ofContMDiffSection {δ : ℝ} (hδ : 0 ≤ δ)
    (hpδ : (p : ℝ)⁻¹ = 2⁻¹ - δ / finrank ℝ (CoordinateSpace n)) (h : t + δ = s)
    (hw : ∃ C, ∀ j, ‖A.ofContMDiffSection s (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection t hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hw
  obtain ⟨C', hC', hle⟩ := A.exists_norm_besselPotentialOfContMDiffSection_le hp hδ hpδ h
  exact ⟨C' * C, fun j ↦ (hle _).trans (by gcongr; exact hC j)⟩

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- The elliptic estimate for a family of solutions of `L w = q + f`. -/
private theorem exists_forall_norm_le_of_eq_add (hLe : IsSectionElliptic ⟨L, hL⟩)
    {q : J → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} (h : ∀ j, L (w j) = q j + f j)
    (hq : ∃ C, ∀ j, ‖B.besselPotentialOfContMDiffSection t hp ENNReal.coe_ne_top (q j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfContMDiffSection t hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection (t + 1) hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨C, hC, hest⟩ := hLe.exists_norm_besselPotentialOfContMDiffSection_le A B hp
    ENNReal.coe_ne_top (s := t + 1) (t := t) (by simp) r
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
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfContMDiffSection 0 hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection 1 hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  obtain ⟨K, hK, hQ⟩ := exists_isCompact_forall_bilin_mem Q.contMDiff.continuous hK₁ hK₂
  obtain ⟨C, -, hC⟩ :=
    B.exists_norm_besselPotentialOfContMDiffSection_zero_le hp ENNReal.coe_ne_top hK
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
    (ha : ∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (a j)‖ ≤ C)
    (hb : ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (b j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B.besselPotentialOfContMDiffSection t hp ENNReal.coe_ne_top (f j)‖ ≤ C)
    (hw : ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection r hp ENNReal.coe_ne_top (w j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A.besselPotentialOfContMDiffSection (t + 1) hp ENNReal.coe_ne_top (w j)‖ ≤ C := by
  refine hLe.exists_forall_norm_le_of_eq_add A B hp h (exists_forall_norm_mono B hp hts ?_) hf hw
  have hp' : 1 < p := by exact_mod_cast hp
  have hs' : (finrank ℝ (CoordinateSpace n) : ℝ) < s * p := by simpa using hs
  obtain ⟨Ca, ha⟩ := ha
  obtain ⟨Cb, hb⟩ := hb
  obtain ⟨C, hC, hle⟩ :=
    (A₁.besselPotentialBilinOfFinrankLtL A₂ B Q hp' hs').isBoundedBilinearMap.bound
  refine ⟨C * Ca * Cb, fun j ↦ ?_⟩
  rw [← A₁.besselPotentialBilinOfFinrankLtL_besselPotentialOfContMDiffSection A₂ B Q hp' hs']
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
    (hu : ∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection σ hp ENNReal.coe_ne_top (u j)‖ ≤ C)
    (hv : ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection σ hp ENNReal.coe_ne_top (v j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (f j)‖ ≤ C) :
    (∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection (s + 1) hp ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection (s + 1) hp ENNReal.coe_ne_top (v j)‖ ≤ C := by
  obtain ⟨_, ⟨B₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := G₂ →L[ℝ] ℝ)
    (V := fun x ↦ W₂ x →L[ℝ] DensityBundle I₀ M x)
  have h₂' (j) : L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j) + 0 := by rw [h₂, add_zero]
  have key (N : ℕ) :
      (∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection (min (σ + N) (s + 1)) hp
        ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection (min (σ + N) (s + 1)) hp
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
private theorem exists_forall_norm_besselPotentialOfContMDiffSection_le
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < (p : ℝ≥0∞)) (hnp : (n : ℝ) < p) (hs : 0 ≤ s)
    (h₁ : ∀ j, L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j)
    (h₂ : ∀ j, L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j))
    {K : Set (TotalSpace F₂ V₂)} (hK : IsCompact K) (hv : ∀ j x, TotalSpace.mk' F₂ x (v j x) ∈ K)
    (hu : ∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection r hp ENNReal.coe_ne_top (u j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.besselPotentialOfContMDiffSection s hp ENNReal.coe_ne_top (f j)‖ ≤ C) :
    (∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection (s + 1) hp ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection (s + 1) hp ENNReal.coe_ne_top (v j)‖ ≤ C := by
  obtain ⟨_, ⟨B₂⟩⟩ := exists_squareChartPartition (I := I₀) (F := G₂ →L[ℝ] ℝ)
    (V := fun x ↦ W₂ x →L[ℝ] DensityBundle I₀ M x)
  -- `Q₁ (v, v)` is bounded, so `u` is bounded in `H^{1,p}` and takes values in a compact set.
  have hu₁ := hL₁e.exists_forall_norm_one_le A₁ B₁ Q₁ hp h₁ hK hv hK hv
    (exists_forall_norm_mono B₁ hp hs hf) hu
  obtain ⟨R, hR⟩ := exists_forall_norm_mono A₁ hp (s := (1 : ℕ)) Nat.cast_one.le hu₁
  obtain ⟨K₁, hK₁, hK₁u⟩ :=
    A₁.exists_isCompact_forall_mem_of_norm_besselPotentialOfContMDiffSection_le hp
      ENNReal.coe_ne_top (k := 1) (by simpa using (by exact_mod_cast hnp : (n : ℝ≥0∞) < p)) R
  have hu₁K (j x) : TotalSpace.mk' F₁ x (u j x) ∈ K₁ :=
    hK₁u (u j) (hR j) x
  -- Hence `Q₂ (u, v)` is bounded and `v` is bounded in `H^{1,p}` as well.
  obtain ⟨C, -, hC⟩ :=
    A₂.exists_norm_besselPotentialOfContMDiffSection_zero_le hp ENNReal.coe_ne_top hK
  have hv₁ := hL₂e.exists_forall_norm_one_le A₂ B₂ Q₂ hp (f := 0) (fun j ↦ by simp [h₂]) hK₁ hu₁K hK
    hv ⟨0, by simp⟩ ⟨C, fun j ↦ hC _ (hv j)⟩
  exact exists_forall_norm_le_of_finrank_lt_mul A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e hp (by simpa using hnp)
    (by linarith) h₁ h₂ hu₁ hv₁ hf

/-- The exponents of the bootstrap: if `0 ≤ s` and `n < 2 (s + 1)`, there are exponents `q k ≥ 2`,
decreasing from `q 0 > n` to `q N = 2`, with `1 / q k = 1 / 2 - δ k / n` and `0 ≤ δ k ≤ s`, such
that `(s - δ k + 1) q (k + 1) > n`. -/
private theorem exists_exponents (hs : 0 ≤ s) (hn : (n : ℝ) < 2 * (s + 1)) :
    ∃ (q : ℕ → ℝ≥0) (δ : ℕ → ℝ) (N : ℕ), (∀ k, 2 ≤ q k) ∧ (∀ k, 0 ≤ δ k) ∧
      (∀ k, (q k : ℝ)⁻¹ = 2⁻¹ - δ k / n) ∧ (n : ℝ) < q 0 ∧ δ 0 ≤ s ∧
      (∀ k, q (k + 1) ≤ q k) ∧ (∀ k, δ (k + 1) ≤ δ k) ∧
      (∀ k, (n : ℝ) < (s - δ k + 1) * q (k + 1)) ∧ δ N = 0 := by
  obtain rfl | hn0 := n.eq_zero_or_pos
  · exact ⟨fun _ ↦ 2, fun _ ↦ 0, 0, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ by simp,
      by simp, hs, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ by push_cast; linarith, rfl⟩
  -- The exponents are `q k = 1 / a k`, where `a k` increases to `1 / 2` in steps of at most `η`.
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  set ε : ℝ := s + 1 - (n : ℝ) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set η : ℝ := ε / (2 * n)
  have hη0 : 0 < η := by positivity
  set a₀ : ℝ := min 2⁻¹ (max ((n : ℝ) / 2 - s) 2⁻¹ / n) with ha₀
  set a : ℕ → ℝ := fun k ↦ min (a₀ + k * η) 2⁻¹ with ha
  have ha₀pos : 0 < a₀ := lt_min (by norm_num) (div_pos (lt_max_of_lt_right (by norm_num)) hn')
  have hna₀ : (n : ℝ) * a₀ = min ((n : ℝ) / 2) (max ((n : ℝ) / 2 - s) 2⁻¹) := by
    rw [ha₀, mul_min_of_nonneg _ _ hn'.le, mul_div_cancel₀ _ hn'.ne', ← div_eq_mul_inv]
  have hapos (k : ℕ) : 0 < a k := lt_min (by positivity) (by norm_num)
  have hale (k : ℕ) : a k ≤ 2⁻¹ := min_le_right _ _
  have hamono (k : ℕ) : a k ≤ a (k + 1) := min_le_min_right _ (by push_cast; linarith)
  have hastep (k : ℕ) : a (k + 1) ≤ a k + η := by
    change min (a₀ + ((k + 1 : ℕ) : ℝ) * η) 2⁻¹ ≤ min (a₀ + k * η) 2⁻¹ + η
    rw [← min_add_add_right (a₀ + k * η) 2⁻¹ η]
    exact min_le_min (by push_cast; linarith) (by linarith)
  have ha0 : a 0 = a₀ := by simp [ha, ha₀]
  let q (k : ℕ) : ℝ≥0 := ⟨(a k)⁻¹, (inv_pos.2 (hapos k)).le⟩
  have hq (k : ℕ) : (q k : ℝ) = (a k)⁻¹ := rfl
  obtain ⟨N, hN⟩ := exists_nat_ge ((2⁻¹ - a₀) / η)
  refine ⟨q, fun k ↦ n * (2⁻¹ - a k), N, fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, fun k ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, hq, NNReal.coe_ofNat, ← inv_inv (2 : ℝ)]
    exact inv_anti₀ (hapos k) (hale k)
  · exact mul_nonneg hn'.le (sub_nonneg.2 (hale k))
  · rw [hq, inv_inv, mul_div_cancel_left₀ _ hn'.ne', sub_sub_cancel]
  · rw [hq, ha0, ← one_div, lt_div_iff₀ ha₀pos, hna₀]
    exact min_lt_of_right_lt (max_lt (by linarith) (by norm_num))
  · have : (n : ℝ) / 2 - s ≤ n * a 0 := by
      rw [ha0, hna₀]
      exact le_min (by linarith) (le_max_left _ _)
    linarith
  · rw [← NNReal.coe_le_coe, hq, hq]
    exact inv_anti₀ (hapos k) (hamono k)
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (hamono k) _) hn'.le
  · rw [hq, ← div_eq_mul_inv, lt_div_iff₀ (hapos _)]
    have := hastep k
    have h2n : n * η = ε / 2 := by simp only [η]; field_simp
    nlinarith
  · rw [div_le_iff₀ hη0] at hN
    exact mul_eq_zero_of_right _ (sub_eq_zero.2
      (min_eq_right (a := a₀ + N * η) (b := (2⁻¹ : ℝ)) (by linarith)).symm)

include B₁ in
/-- Lowering the exponent of the bootstrap: if `(u, v)` is bounded in `H^{s - δ + 1,p}`, `f` is
bounded in `H^s`, `q ≤ p` and `1 / q = 1 / 2 - δ' / n` with `0 ≤ δ' ≤ δ`, then `(u, v)` is bounded
in `H^{s - δ' + 1,q}`, provided that `(s - δ + 1) q > n`. -/
private theorem exists_forall_norm_exponent_step
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    {p q : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 1 < (p : ℝ≥0∞))
    (hq : 1 < (q : ℝ≥0∞)) (hqp : q ≤ p) {δ δ' : ℝ} (hδ' : 0 ≤ δ')
    (hqδ : (q : ℝ)⁻¹ = 2⁻¹ - δ' / finrank ℝ (CoordinateSpace n)) (hδδ : δ' ≤ δ)
    (hσ : (n : ℝ) < (s - δ + 1) * q)
    (h₁ : ∀ j, L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j)
    (h₂ : ∀ j, L₂ (v j) = (Q₂.clmApply (u j)).clmApply (v j))
    (hu : ∃ C, ∀ j,
      ‖A₁.besselPotentialOfContMDiffSection (s - δ + 1) hp ENNReal.coe_ne_top (u j)‖ ≤ C)
    (hv : ∃ C, ∀ j,
      ‖A₂.besselPotentialOfContMDiffSection (s - δ + 1) hp ENNReal.coe_ne_top (v j)‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.ofContMDiffSection s (f j)‖ ≤ C) :
    (∃ C, ∀ j,
      ‖A₁.besselPotentialOfContMDiffSection (s - δ' + 1) hq ENNReal.coe_ne_top (u j)‖ ≤ C) ∧
      ∃ C, ∀ j,
        ‖A₂.besselPotentialOfContMDiffSection (s - δ' + 1) hq ENNReal.coe_ne_top (v j)‖ ≤ C :=
  exists_forall_norm_le_of_finrank_lt_mul A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e hq hσ (by linarith) h₁ h₂
    (exists_forall_norm_exponent_mono A₁ hp hq hqp hu)
    (exists_forall_norm_exponent_mono A₂ hp hq hqp hv)
    (exists_forall_norm_of_ofContMDiffSection B₁ hq hδ' hqδ (sub_add_cancel s δ') hf)

/-- **Uniform estimates for first-order elliptic systems with a quadratic nonlinearity.** On a
compact manifold of dimension `n`, let `L₁ : Γ(V₁) → Γ(W₁)` and `L₂ : Γ(V₂) → Γ(W₂)` be first-order
elliptic operators and let `Q₁ : V₂ × V₂ → W₁` and `Q₂ : V₁ × V₂ → W₂` be smooth fibrewise bilinear
maps. Let `(u j, v j)` be a family of smooth solutions of

`L₁ u = Q₁ (v, v) + f`, `L₂ v = Q₂ (u, v)`,

where the values of all `v j` lie in one compact subset of the total space of `V₂`, the `u j` are
bounded in `H^r` for some real `r`, and the right-hand sides `f j` are bounded in `H^s`, with
`0 ≤ s` and `n < 2 (s + 1)`. Then the `u j` and the `v j` are bounded in `H^(s + 1)`. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_semilinear
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    (hs : 0 ≤ s) (hn : (n : ℝ) < 2 * (s + 1))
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
  -- The exponents decrease from `q 0 > n` to `q N = 2`.
  obtain ⟨q, δ, N, hq₂, hδ0, hqδ, hnq, hδs, hqmono, hδmono, hσ, hδN⟩ := exists_exponents hs hn
  have hq₂' (k : ℕ) : 2 ≤ ((q k : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hq₂ k
  have hq₁ (k : ℕ) : 1 < ((q k : ℝ≥0) : ℝ≥0∞) := ENNReal.one_lt_two.trans_le (hq₂' k)
  have : ∀ k, Fact (1 ≤ ((q k : ℝ≥0) : ℝ≥0∞)) := fun k ↦ ⟨(hq₁ k).le⟩
  have hqδ' (k : ℕ) : (q k : ℝ)⁻¹ = 2⁻¹ - δ k / finrank ℝ (CoordinateSpace n) := by
    rw [finrank_euclideanSpace_fin]
    exact hqδ k
  have key (k : ℕ) :
      (∃ C, ∀ j, ‖A₁.besselPotentialOfContMDiffSection (s - δ k + 1) (hq₁ k) ENNReal.coe_ne_top
        (u j)‖ ≤ C) ∧
      ∃ C, ∀ j, ‖A₂.besselPotentialOfContMDiffSection (s - δ k + 1) (hq₁ k) ENNReal.coe_ne_top
        (v j)‖ ≤ C := by
    induction k with
    | zero =>
      exact exists_forall_norm_besselPotentialOfContMDiffSection_le A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e
        (hq₁ 0) hnq (sub_nonneg.2 hδs) h₁ h₂ hK hv
        (exists_forall_norm_of_ofContMDiffSection A₁ (hq₁ 0) (hδ0 0) (hqδ' 0) (sub_add_cancel r _)
          hu)
        (exists_forall_norm_of_ofContMDiffSection B₁ (hq₁ 0) (hδ0 0) (hqδ' 0) (sub_add_cancel s _)
          hf)
    | succ k ih =>
      exact exists_forall_norm_exponent_step A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e (hq₁ k) (hq₁ (k + 1))
        (hqmono k) (hδ0 (k + 1)) (hqδ' (k + 1)) (hδmono k) (hσ k) h₁ h₂ ih.1 ih.2 hf
  obtain ⟨hu₁, hv₁⟩ := key N
  rw [hδN, sub_zero] at hu₁ hv₁
  obtain ⟨Cu, hCu⟩ := exists_forall_norm_ofContMDiffSection A₁ (hq₁ N) (hq₂' N) hu₁
  obtain ⟨Cv, hCv⟩ := exists_forall_norm_ofContMDiffSection A₂ (hq₁ N) (hq₂' N) hv₁
  exact ⟨max Cu Cv, fun j ↦ ⟨(hCu j).trans (le_max_left _ _), (hCv j).trans (le_max_right _ _)⟩⟩

/-- **Uniform estimates from a bound transverse to the kernel.** In
`TauCeti.IsSectionElliptic.exists_forall_norm_ofContMDiffSection_le_of_semilinear`, the bound on the
`u j` in some `H^r` may be replaced by a bound on `T (u j)`, for any continuous linear map `T` on
`H^1` that is injective on the smooth solutions of `L₁ w = 0`, for instance the pairings with a
basis of them: `L₁ (u j)` is bounded in `L²`, so the elliptic estimate transverse to the kernel
bounds the `u j` in `H^1`. -/
theorem exists_forall_norm_ofContMDiffSection_le_of_semilinear_of_ker
    (hL₁e : IsSectionElliptic ⟨L₁, hL₁⟩) (hL₂e : IsSectionElliptic ⟨L₂, hL₂⟩)
    (hs : 0 ≤ s) (hn : (n : ℝ) < 2 * (s + 1))
    (h₁ : ∀ j x, L₁ (u j) x = Q₁ x (v j x) (v j x) + f j x)
    (h₂ : ∀ j x, L₂ (v j) x = Q₂ x (u j x) (v j x))
    {K : Set (TotalSpace F₂ V₂)} (hK : IsCompact K) (hv : ∀ j x, TotalSpace.mk' F₂ x (v j x) ∈ K)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : A₁.sobolevSpace 1 →L[ℝ] Z)
    (hT : ∀ w, L₁ w = 0 → T (A₁.ofContMDiffSection 1 w) = 0 → w = 0)
    (hu : ∃ C, ∀ j, ‖T (A₁.ofContMDiffSection 1 (u j))‖ ≤ C)
    (hf : ∃ C, ∀ j, ‖B₁.ofContMDiffSection s (f j)‖ ≤ C) :
    ∃ C, ∀ j, ‖A₁.ofContMDiffSection (s + 1) (u j)‖ ≤ C ∧
      ‖A₂.ofContMDiffSection (s + 1) (v j)‖ ≤ C := by
  refine exists_forall_norm_ofContMDiffSection_le_of_semilinear A₁ A₂ B₁ Q₁ Q₂ hL₁e hL₂e hs hn
    h₁ h₂ hK hv (r := 1) ?_ hf
  -- `Q₁ (v, v)` takes values in a compact set, so it is bounded in `L²`, and so is `f`.
  obtain ⟨K', hK', hQ⟩ := exists_isCompact_forall_bilin_mem Q₁.contMDiff.continuous hK hK
  have hp : 1 < ((2 : ℝ≥0) : ℝ≥0∞) := ENNReal.one_lt_two
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨hp.le⟩
  obtain ⟨C₁, -, hC₁⟩ :=
    B₁.exists_norm_besselPotentialOfContMDiffSection_zero_le hp ENNReal.coe_ne_top hK'
  obtain ⟨CQ, hCQ⟩ := exists_forall_norm_ofContMDiffSection B₁ hp le_rfl
    (w := fun j ↦ (Q₁.clmApply (v j)).clmApply (v j))
    ⟨C₁, fun j ↦ hC₁ _ fun x ↦ by simpa using hQ x _ _ (hv j x) (hv j x)⟩
  obtain ⟨C₀, hC₀, hest⟩ :=
    hL₁e.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add_norm A₁ B₁ (t := 0) (by simp)
      T hT
  obtain ⟨Cu, hu⟩ := hu
  obtain ⟨Cf, hf⟩ := hf
  refine ⟨C₀ * (CQ + Cf + Cu), fun j ↦ (hest _).trans ?_⟩
  have h : L₁ (u j) = (Q₁.clmApply (v j)).clmApply (v j) + f j :=
    ContMDiffSection.ext fun x ↦ by simpa using h₁ j x
  rw [SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection, h, map_add]
  gcongr
  · refine (norm_add_le _ _).trans (add_le_add (hCQ j) ?_)
    rw [← B₁.inclusion_ofContMDiffSection hs]
    exact (B₁.norm_inclusion_apply_le hs _).trans (hf j)
  · exact hu j

end TauCeti.IsSectionElliptic
