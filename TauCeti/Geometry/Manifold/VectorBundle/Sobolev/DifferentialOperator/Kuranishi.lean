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
As `F` takes values in `L H^s`, no obstruction is left: `φ u ∈ ker L` if and only if `F u = 0`. By
elliptic regularity the solutions of class `H^s` are smooth.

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

/-- Let `T : X → Y` be a bounded operator with a generalized inverse, `C` and `K` topological
complements of its kernel and range, and `N u = S (b (u, u))` a bounded quadratic map with values
in the range of `T`. The Lyapunov–Schmidt chart of `T + N` at `0` straightens its zero set onto the
kernel of `T`. -/
private theorem exists_openPartialHomeomorph_mem_ker_iff {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : X →L[ℝ] Y}
    (hT : T.HasGeneralizedInverse) {C : Submodule ℝ X} {K : Submodule ℝ Y}
    (hC : T.ker.IsTopCompl C) (hK : K.IsTopCompl T.range) (S : Z →L[ℝ] Y) (b : X →L[ℝ] X →L[ℝ] Z)
    (hbT : ∀ u, S (b u u) ∈ T.range) :
    ∃ φ : OpenPartialHomeomorph X X, 0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ X) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧ (∀ u, φ u - u ∈ C) ∧
      ∀ u, φ u ∈ T.ker ↔ T u + S (b u u) = 0 := by
  have hfC : ContDiff ℝ ω fun u ↦ T u + S (b u u) :=
    T.contDiff.add (S.contDiff.comp (b.contDiff.clm_apply contDiff_id))
  have hf : HasStrictFDerivAt (fun u ↦ T u + S (b u u)) T 0 := by
    have hb := S.hasStrictFDerivAt.comp 0
      ((b.hasStrictFDerivAt (x := 0)).clm_apply (hasStrictFDerivAt_id 0))
    refine (T.hasStrictFDerivAt.add hb).congr_fderiv ?_
    ext u
    simp
  refine ⟨hf.lyapunovSchmidtChart hT hC hK, hf.mem_lyapunovSchmidtChart_source hT hC hK,
    hf.lyapunovSchmidtChart_self hT hC hK, hf.hasStrictFDerivAt_lyapunovSchmidtChart hT hC hK, ?_,
    hf.contDiffOn_lyapunovSchmidtChart_symm hT hC hK hfC.contDiffOn, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [hf.coe_lyapunovSchmidtChart]
    exact contDiff_iff_contDiffAt.2 fun u ↦
      ContinuousLinearMap.HasGeneralizedInverse.contDiffAt_lyapunovSchmidtMap hT hC hK
        hfC.contDiffAt
  · rw [hf.coe_lyapunovSchmidtChart,
      ContinuousLinearMap.HasGeneralizedInverse.lyapunovSchmidtMap_apply]
    have hu := Submodule.projectionL_add_projectionL_eq_self hC u
    have hS := hT.generalizedInverse_apply_mem hC hK (T u + S (b u u) - (T 0 + S (b 0 0)))
    have hCu := Submodule.projectionL_apply_mem hC.symm u
    rw [sub_zero]
    rw [show ∀ a b c d : X, c + d = a → c + b - a = b - d by rintro _ b c d rfl; abel]
    exacts [C.sub_mem hS hCu, hu]
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hf.coe_lyapunovSchmidtChart,
      ContinuousLinearMap.HasGeneralizedInverse.apply_lyapunovSchmidtMap,
      (Submodule.projectionL_eq_self_iff hK.symm _).2]
    · simp
    · simpa using T.range.add_mem ⟨u, rfl⟩ (hbT u)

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

omit [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)] in
/-- If the range of `R` on smooth sections is contained in that of the elliptic operator `L`, then
the same holds on Sobolev spaces: the range of `L` is closed and smooth sections are dense. -/
private theorem sobolevDifferentialOperatorCLM_mem_range (hLe : IsSectionElliptic ⟨L, hL⟩)
    (hRL : LinearMap.range R ≤ LinearMap.range L) (h : t + l = s) (hk : t + k ≤ s)
    (w : B.sobolevSpace s) :
    B.sobolevDifferentialOperatorCLM A hR hk w ∈
      (A.sobolevDifferentialOperatorCLM A hL h.le).range := by
  refine (B.denseRange_ofContMDiffSection s).induction_on
    (p := fun w ↦ B.sobolevDifferentialOperatorCLM A hR hk w ∈
      (A.sobolevDifferentialOperatorCLM A hL h.le).range) w
    ((hLe.isClosed_range_sobolevDifferentialOperatorCLM A A h).preimage
      (B.sobolevDifferentialOperatorCLM A hR hk).continuous) fun f ↦ ?_
  obtain ⟨v, hv⟩ := hRL ⟨f, rfl⟩
  exact ⟨A.ofContMDiffSection s v, by simp [hv]⟩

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
an operator of order `k < l` with `im R ⊆ im L`, let `Q` be a smooth quadratic bundle map, and let
`n < 2 s`. Then there is a local homeomorphism `φ` of `H^s` at `0`, analytic with analytic
inverse and tangent to the identity, that maps the solutions of `L v + R (Q (v, v)) = 0` into the
finite-dimensional space `ker L` and moves every point along the complement `L (H^(s + l))` of
that space. The solutions of class `H^s` are automatically smooth, and `φ u ∈ ker L` holds only
for them. -/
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
  obtain ⟨φ, h0, hφ0, hφ', hφ, hφs, hφC, hφk⟩ := exists_openPartialHomeomorph_mem_ker_iff
    (hLe.isFredholm_sobolevDifferentialOperatorCLM A A h).hasGeneralizedInverse hC hK
    (B.sobolevDifferentialOperatorCLM A hR hk) (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs)
    fun u ↦ sobolevDifferentialOperatorCLM_mem_range A B hR hLe hRL h hk _
  refine ⟨φ, h0, hφ0, hφ', hφ, hφs, hφC, fun u ↦ ?_⟩
  rw [← hker, hφk]
  exact add_bilin_eq_zero_iff A B hR Q hLe hkl hs h hk u

end IsSectionElliptic

end TauCeti
