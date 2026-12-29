/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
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

The two properties `L (φ u) = F u` and `φ u - u ∈ L H^(s + l)` determine `φ u`. So `φ` has the
symmetries of the equation: it commutes with every smooth bundle endomorphism of `V` with which
`v ↦ L v + R (Q (v, v))` commutes.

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
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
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

omit [T2Space M] [CompactSpace M] [IsManifold I₀ ∞ M] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F V I₀] [FiniteDimensional ℝ G] [ContMDiffVectorBundle ∞ G W I₀] in
/-- If the quadratic map `v ↦ L v + R (Q (v, v))` commutes with a linear bundle map, then so does
its linear part `L`. -/
private theorem apply_clmApply_eq_of_forall_add_bilin
    {τ : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    (hτ : ∀ v, L (τ.clmApply v) + R ((Q.clmApply (τ.clmApply v)).clmApply (τ.clmApply v)) =
      τ.clmApply (L v + R ((Q.clmApply v).clmApply v))) (v : Cₛ^∞⟮I₀; F, V⟯) :
    L (τ.clmApply v) = τ.clmApply (L v) := by
  -- Compare the identity at `v` and at `-v`.
  have h₁ := hτ v
  have h₂ := hτ (-v)
  have hneg (w : Cₛ^∞⟮I₀; F, V⟯) : (Q.clmApply (-w)).clmApply (-w) = (Q.clmApply w).clmApply w := by
    ext x
    simp
  have hτneg (w : Cₛ^∞⟮I₀; F, V⟯) : τ.clmApply (-w) = -τ.clmApply w := by
    simpa using map_neg τ.clmApplyLinearMap w
  rw [hτneg, hneg, hneg, map_neg, map_neg] at h₂
  rw [ContMDiffSection.clmApply_add] at h₁ h₂
  rw [hτneg] at h₂
  have h := congrArg (fun w ↦ (2⁻¹ : ℝ) • w) (congrArg₂ (· - ·) h₁ h₂)
  simp only [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ, smul_smul] at h
  simpa using h

/-- If a differential operator `L` commutes on smooth sections with a smooth bundle endomorphism `τ`
of `V`, then its extension `H^r → H^r'` commutes with the action of `τ` on Sobolev sections. -/
private theorem sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall
    {τ : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    (hτ : ∀ v, L (τ.clmApply v) = τ.clmApply (L v)) {r r' : ℝ} (hr : r' + l ≤ r)
    (u : A.sobolevSpace r) :
    A.sobolevDifferentialOperatorCLM A hL hr (A.sobolevMapCLM A τ.contMDiff r u) =
      A.sobolevMapCLM A τ.contMDiff r' (A.sobolevDifferentialOperatorCLM A hL hr u) := by
  refine DFunLike.congr_fun (DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection r).equalizer
    ((A.sobolevDifferentialOperatorCLM A hL hr).comp (A.sobolevMapCLM A τ.contMDiff r)).continuous
    ((A.sobolevMapCLM A τ.contMDiff r').comp (A.sobolevDifferentialOperatorCLM A hL hr)).continuous
    (funext fun v ↦ ?_)) u
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
    SquareChartPartition.sobolevMapCLM_ofContMDiffSection,
    SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection]
  exact congrArg (A.ofContMDiffSection r') (hτ v)

omit [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] in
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

/-- A map `φ` of `H^s` with `L (φ u) = L u + R (Q (u, u))` and `φ u - u ∈ L H^(s + l)` commutes with
the smooth bundle endomorphisms of `V` with which `v ↦ L v + R (Q (v, v))` commutes, as
`L H^(s + l)` meets the kernel of `L` trivially. -/
private theorem sobolevMapCLM_apply_eq_of_forall_sub_mem (hLe : IsSectionElliptic ⟨L, hL⟩)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hsplit : IsCompl (LinearMap.range L) (LinearMap.ker L)) (h : t + l = s) (hk : t + k ≤ s)
    {τ : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯}
    (hτ : ∀ v, L (τ.clmApply v) + R ((Q.clmApply (τ.clmApply v)).clmApply (τ.clmApply v)) =
      τ.clmApply (L v + R ((Q.clmApply v).clmApply v)))
    {φ : A.sobolevSpace s → A.sobolevSpace s}
    (hφ : ∀ u, A.sobolevDifferentialOperatorCLM A hL h.le (φ u) =
      A.sobolevDifferentialOperatorCLM A hL h.le u + B.sobolevDifferentialOperatorCLM A hR hk
        (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs u u))
    (hφ' : ∀ u, φ u - u ∈ (A.sobolevDifferentialOperatorCLM A hL (le_refl (s + l))).range)
    (u : A.sobolevSpace s) :
    φ (A.sobolevMapCLM A τ.contMDiff s u) = A.sobolevMapCLM A τ.contMDiff s (φ u) := by
  have hT {r r' : ℝ} (hr : r' + l ≤ r) :=
    sobolevDifferentialOperatorCLM_sobolevMapCLM_of_forall A (hL := hL)
      (apply_clmApply_eq_of_forall_add_bilin Q hτ) hr
  -- The identity for `L + R ∘ Q` passes from smooth sections to Sobolev sections by density.
  have hF : A.sobolevDifferentialOperatorCLM A hL h.le (φ (A.sobolevMapCLM A τ.contMDiff s u)) =
      A.sobolevDifferentialOperatorCLM A hL h.le (A.sobolevMapCLM A τ.contMDiff s (φ u)) := by
    rw [hT, hφ, hφ]
    set T := A.sobolevMapCLM A τ.contMDiff s
    have hc : Continuous fun u ↦ A.sobolevDifferentialOperatorCLM A hL h.le u +
        B.sobolevDifferentialOperatorCLM A hR hk
          (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs u u) := by fun_prop
    refine congrFun ((A.denseRange_ofContMDiffSection s).equalizer (hc.comp T.continuous)
      ((A.sobolevMapCLM A τ.contMDiff t).continuous.comp hc) (funext fun v ↦ ?_)) u
    simp only [Function.comp_apply, T, SquareChartPartition.sobolevMapCLM_ofContMDiffSection,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
      SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection, ← map_add]
    exact congrArg (A.ofContMDiffSection t) (hτ v)
  refine sub_eq_zero.1 (Submodule.disjoint_def.1
    (hLe.isCompl_range_sobolevDifferentialOperatorCLM_map A A (rfl : s + l = s + l)
      hsplit).disjoint _ ?_ ?_)
  · -- Both sides differ from the image of `u` by elements of `L H^(s + l)`.
    obtain ⟨w, hw⟩ := hφ' u
    have hw' : A.sobolevMapCLM A τ.contMDiff s (φ u - u) ∈
        (A.sobolevDifferentialOperatorCLM A hL (le_refl (s + l))).range :=
      ⟨A.sobolevMapCLM A τ.contMDiff (s + l) w,
        (hT le_rfl w).trans (congrArg (A.sobolevMapCLM A τ.contMDiff s) hw)⟩
    have h' := Submodule.sub_mem _ (hφ' (A.sobolevMapCLM A τ.contMDiff s u)) hw'
    rwa [map_sub, sub_sub_sub_cancel_right] at h'
  · rw [← hLe.ker_sobolevDifferentialOperatorCLM A A h.le]
    exact LinearMap.mem_ker.2 (by simpa [sub_eq_zero] using hF)

include hR in
/-- **Kuranishi's local model.** Let `L` be an elliptic operator of order `l` on the smooth
sections of `V → M`, where `M` is compact of dimension `n`, with `Γ(V) = im L ⊕ ker L`. Let `R` be
an operator of order `k < l` with `im R ⊆ im L`, let `Q` be a smooth fibrewise bilinear map
`V × V → W`, and let `n < 2 s`. Then there is a local homeomorphism `φ` of `H^s` at `0`, analytic
with analytic inverse and tangent to the identity, that moves every point along the complement
`L (H^(s + l))` of `ker L`. It sends `u` into the finite-dimensional space `ker L` if and only if
`u` is the class of a smooth `v` with `L v + R (Q (v, v)) = 0`. For the regularity of solutions of
class `H^s` see `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin`. The map `φ`
commutes with the action on `H^s` of every smooth bundle endomorphism of `V` with which
`v ↦ L v + R (Q (v, v))` commutes. -/
theorem exists_openPartialHomeomorph_add_bilin (hLe : IsSectionElliptic ⟨L, hL⟩) (hkl : k < l)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s)
    (hsplit : IsCompl (LinearMap.range L) (LinearMap.ker L))
    (hRL : LinearMap.range R ≤ LinearMap.range L) :
    ∃ φ : OpenPartialHomeomorph (A.sobolevSpace s) (A.sobolevSpace s),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ HasStrictFDerivAt φ (.id ℝ (A.sobolevSpace s)) 0 ∧
      ContDiff ℝ ω φ ∧ ContDiffOn ℝ ω φ.symm φ.target ∧
      (∀ u, φ u - u ∈ (A.sobolevDifferentialOperatorCLM A hL (le_refl (s + l))).range) ∧
      (∀ τ : Cₛ^∞⟮I₀; F →L[ℝ] F, fun x ↦ V x →L[ℝ] V x⟯,
        (∀ v, L (τ.clmApply v) + R ((Q.clmApply (τ.clmApply v)).clmApply (τ.clmApply v)) =
          τ.clmApply (L v + R ((Q.clmApply v).clmApply v))) →
        ∀ u, φ (A.sobolevMapCLM A τ.contMDiff s u) = A.sobolevMapCLM A τ.contMDiff s (φ u)) ∧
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
  -- `F` takes values in the range of `T`.
  have hrange (u) : T u + S (b u u) - (T 0 + S (b 0 0)) ∈ T.range := by
    rw [hf0, sub_zero]
    exact T.range.add_mem ⟨u, rfl⟩
      (hLe.sobolevDifferentialOperatorCLM_mem_range_of_range_le A A h B hR hRL hk _)
  have hsub (u) := hf.lyapunovSchmidtChart_sub_sub_mem hT hC hK u
  simp only [sub_zero] at hsub
  refine ⟨hf.lyapunovSchmidtChart hT hC hK, hf.mem_lyapunovSchmidtChart_source hT hC hK,
    hf.lyapunovSchmidtChart_self hT hC hK, hf.hasStrictFDerivAt_lyapunovSchmidtChart hT hC hK, ?_,
    hf.contDiffOn_lyapunovSchmidtChart_symm hT hC hK hfC.contDiffOn, hsub, fun τ hτ ↦ ?_,
    fun u ↦ ?_⟩
  · rw [hf.coe_lyapunovSchmidtChart]
    exact contDiff_iff_contDiffAt.2 fun u ↦
      ContinuousLinearMap.HasGeneralizedInverse.contDiffAt_lyapunovSchmidtMap hT hC hK
        hfC.contDiffAt
  · refine sobolevMapCLM_apply_eq_of_forall_sub_mem A B hR Q hLe hs hsplit h hk hτ (fun u ↦ ?_) hsub
    rw [hf.coe_lyapunovSchmidtChart,
      ContinuousLinearMap.HasGeneralizedInverse.apply_lyapunovSchmidtMap,
      (Submodule.projectionL_eq_self_iff hK.symm _).2 (hrange u), hf0, sub_zero]
  · rw [← hker, hf.lyapunovSchmidtChart_mem_ker_iff hT hC hK (hrange u), hf0]
    exact add_bilin_eq_zero_iff A B hR Q hLe hkl hs h hk u

end IsSectionElliptic

end TauCeti
