/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Quadratic
import Mathlib.Analysis.Normed.Module.Complemented
import TauCeti.Analysis.Calculus.NormalForm.LyapunovSchmidt
import TauCeti.Analysis.Normed.Operator.GeneralizedInverse.Operators

/-!
# Kuranishi's method for elliptic equations with a quadratic term

On a compact manifold `M`, let `L` be an elliptic operator of order `l` on the smooth sections of a
vector bundle `V`, `R : Γ(W) → Γ(V)` a differential operator of order `k < l`, and `Q` a smooth
fibrewise bilinear map `V × V → W`. Suppose that

`Γ(V) = L Γ(V) ⊕ ker L`  and  `R Γ(W) ⊆ L Γ(V)`.

Then the solutions near `0` of the semilinear equation `L v + R (Q (v, v)) = 0` form a manifold
modelled on the finite-dimensional space `ker L`. For `dim M < 2 s` there is an analytic
diffeomorphism `φ` between neighbourhoods of `0` in the Sobolev space `H^s(V)`, tangent to the
identity, that carries the solutions to elements of `ker L`.

For the map `F u = L u + R (Q (u, u)) : H^s → H^(s - l)` this `φ` is the Lyapunov–Schmidt chart
`HasStrictFDerivAt.lyapunovSchmidtChart`, for the complements `L H^(s + l)` of `ker L` in `H^s` and
`ker L` of the range `L H^s`. It satisfies `L (φ u) = pr F u` for the projection `pr` onto `L H^s`.
As `F` takes values in `L H^s`, no obstruction is left: `φ u ∈ ker L` if and only if `F u = 0`
(`HasStrictFDerivAt.lyapunovSchmidtChart_mem_ker_iff`). By elliptic regularity the solutions of
class `H^s` are smooth.

## Main results

* `TauCeti.IsSectionElliptic.exists_openPartialHomeomorph_add_bilin`: Kuranishi's chart `φ`.

## References

* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §4.2 (Kuranishi models from Fredholm maps).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. I. The
  local model*, Math. Z. 220 (1995), 595–609, §2.
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti

/-- The map `u ↦ T u + S (b (u, u))`, for bounded linear `T`, `S` and bounded bilinear `b`, is
analytic with strict derivative `T` at `0`, where it vanishes. -/
private theorem contDiff_and_hasStrictFDerivAt_add_apply_self {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (T : X →L[ℝ] Y) (S : Z →L[ℝ] Y)
    (b : X →L[ℝ] X →L[ℝ] Z) :
    ContDiff ℝ ω (fun u ↦ T u + S (b u u)) ∧ HasStrictFDerivAt (fun u ↦ T u + S (b u u)) T 0 ∧
      T 0 + S (b 0 0) = 0 := by
  refine ⟨T.contDiff.add (S.contDiff.comp b.contDiff_apply_self), ?_, by simp⟩
  refine (T.hasStrictFDerivAt.add (S.hasStrictFDerivAt.comp 0
    (b.hasStrictFDerivAt_apply_self 0))).congr_fderiv ?_
  simp

namespace IsSectionElliptic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {l : ℕ}
  {hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ l}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {k : ℕ}
  (hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ k)
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
  {s t : ℝ}

/-- The solutions `u ∈ H^s` of `L u + R (Q (u, u)) = 0` are the smooth ones. -/
private theorem add_bilin_eq_zero_iff (hLe : IsSectionElliptic ⟨L, hL⟩) (hkl : k < l)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) (h : t + l = s) (hk : t + k ≤ s)
    (u : A.sobolevSpace s) :
    A.sobolevDifferentialOperatorCLM A hL h.le u +
        B.sobolevDifferentialOperatorCLM A hR hk
          (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs u u) = 0 ↔
      ∃ v, A.ofContMDiffSection s v = u ∧ L v + R ((Q.clmApply v).clmApply v) = 0 := by
  have hsmooth (v : Cₛ^∞⟮I₀; F, V⟯) :
      A.sobolevDifferentialOperatorCLM A hL h.le (A.ofContMDiffSection s v) +
        B.sobolevDifferentialOperatorCLM A hR hk (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs
          (A.ofContMDiffSection s v) (A.ofContMDiffSection s v)) =
      A.ofContMDiffSection t (L v + R ((Q.clmApply v).clmApply v)) := by
    simp
  refine ⟨fun hu ↦ ?_, ?_⟩
  · have hd := congrArg (A.toDistribution t) hu
    rw [map_add, SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM,
      SquareChartPartition.toDistribution_sobolevDifferentialOperatorCLM,
      ← map_zero (A.ofContMDiffSection t),
      SquareChartPartition.toDistribution_ofContMDiffSection] at hd
    obtain ⟨v, rfl⟩ := hLe.exists_ofContMDiffSection_eq_of_add_bilin A B Q hkl hs hd
    rw [hsmooth] at hu
    exact ⟨v, rfl, A.ofContMDiffSection_injective t (by rw [hu, map_zero])⟩
  · rintro ⟨v, rfl, hv⟩
    rw [hsmooth, hv, map_zero]

include hR in
/-- **Kuranishi's local model.** Let `L` be an elliptic operator of order `l` on the smooth
sections of `V → M`, where `M` is compact of dimension `n`, with `Γ(V) = im L ⊕ ker L`. Let `R` be
an operator of order `k < l` with `im R ⊆ im L`, let `Q` be a smooth fibrewise bilinear map
`V × V → W`, and let `n < 2 s`. Then there is a local homeomorphism `φ` of `H^s` at `0`, analytic
with analytic inverse and tangent to the identity, that moves every point along the complement
`L (H^(s + l))` of `ker L`. It sends `u` into the finite-dimensional space `ker L` if and only if
`u` is the class of a smooth `v` with `L v + R (Q (v, v)) = 0`. For the regularity of solutions of
class `H^s` see `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin`. -/
theorem exists_openPartialHomeomorph_add_bilin (hLe : IsSectionElliptic ⟨L, hL⟩) (hkl : k < l)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hsplit : IsCompl (LinearMap.range L) (LinearMap.ker L))
    (hRL : LinearMap.range R ≤ LinearMap.range L) :
    ∃ φ : OpenPartialHomeomorph (A.sobolevSpace s) (A.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (A.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ u, φ u - u ∈ (A.sobolevDifferentialOperatorCLM A hL (le_refl (s + l))).range) ∧
      ∀ u, φ u ∈ (LinearMap.ker L).map (A.ofContMDiffSection s) ↔
        ∃ v, A.ofContMDiffSection s v = u ∧ L v + R ((Q.clmApply v).clmApply v) = 0 := by
  have h : s - l + l = s := sub_add_cancel _ _
  have hk : s - l + k ≤ s := by
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl.le
    linarith
  have hfin : FiniteDimensional ℝ (LinearMap.ker L) := finiteDimensional_ker hL hLe
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  have hker := hLe.ker_sobolevDifferentialOperatorCLM A A h.le
  -- `L H^(s + l)` is a complement of the kernel in `H^s`, and `ker L` one of the range in
  -- `H^(s - l)`.
  have hC := Submodule.isTopCompl_iff_isCompl_isClosed.2
    ⟨(hLe.isCompl_range_sobolevDifferentialOperatorCLM_map A A (rfl : s + l = s + l) hsplit).symm,
      Submodule.isClosed_of_finiteDimensional _,
      hLe.isClosed_range_sobolevDifferentialOperatorCLM A A rfl⟩
  rw [← hker] at hC
  have hK := Submodule.isTopCompl_iff_isCompl_isClosed.2
    ⟨(hLe.isCompl_range_sobolevDifferentialOperatorCLM_map A A h hsplit).symm,
      Submodule.isClosed_of_finiteDimensional _,
      hLe.isClosed_range_sobolevDifferentialOperatorCLM A A h⟩
  have hT := (hLe.isFredholm_sobolevDifferentialOperatorCLM A A h).hasGeneralizedInverse
  -- The Lyapunov–Schmidt chart of `F u = L u + R (Q (u, u))` at `0`.
  set T := A.sobolevDifferentialOperatorCLM A hL h.le
  set S := B.sobolevDifferentialOperatorCLM A hR hk
  set b := A.sobolevBilinOfFinrankLtTwoMulL A B Q hs
  obtain ⟨hfC, hf, hf0⟩ := contDiff_and_hasStrictFDerivAt_add_apply_self T S b
  refine ⟨hf.lyapunovSchmidtChart hT hC hK, hf.mem_lyapunovSchmidtChart_source hT hC hK,
    hf.lyapunovSchmidtChart_self hT hC hK, hf.hasStrictFDerivAt_lyapunovSchmidtChart hT hC hK, ?_,
    hf.contDiffOn_lyapunovSchmidtChart_symm hT hC hK hfC.contDiffOn, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hf.coe_lyapunovSchmidtChart]
    exact contDiff_iff_contDiffAt.2 fun u ↦
      ContinuousLinearMap.HasGeneralizedInverse.contDiffAt_lyapunovSchmidtMap hT hC hK
        hfC.contDiffAt
  · simpa only [sub_zero] using hf.lyapunovSchmidtChart_sub_sub_mem hT hC hK u
  · -- `F` takes values in the range of `T`, so the chart straightens its zero set.
    have hrange : T u + S (b u u) - (T 0 + S (b 0 0)) ∈ T.range := by
      rw [hf0, sub_zero]
      exact T.range.add_mem ⟨u, rfl⟩
        (hLe.sobolevDifferentialOperatorCLM_mem_range_of_range_le A A h B hR hRL hk _)
    rw [← hker, hf.lyapunovSchmidtChart_mem_ker_iff hT hC hK hrange, hf0]
    exact add_bilin_eq_zero_iff A B hR Q hLe hkl hs h hk u

end IsSectionElliptic

end TauCeti
