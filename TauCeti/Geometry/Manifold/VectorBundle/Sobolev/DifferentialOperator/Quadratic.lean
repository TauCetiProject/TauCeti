/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Algebra
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Elliptic
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection

/-!
# Elliptic equations with a quadratic term of lower order

Let `M` be a compact manifold of dimension `n` modelled on `ℝⁿ` and let `V`, `W`, `U` be smooth real
vector bundles of finite rank over `M`. Let `L : Γ(V) → Γ(U)` be an elliptic differential operator
of order at most `l`, `R : Γ(W) → Γ(U)` a differential operator of order at most `k < l`, and
`Q : V × V → W` a smooth fibrewise bilinear map. This file shows that a solution `u ∈ H^s(V)`,
`s > n / 2`, of

`L u + R (Q (u, u)) = f`

with `f` smooth is a smooth section
(`TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin`).

The proof is the elliptic bootstrap. Above half the dimension, `H^r` sections are closed under
smooth fibrewise bilinear maps, so for `u ∈ H^r` with `r ≥ s` the term `R (Q (u, u))` is `H^(r - k)`
and hence `u ∈ H^(r - k + l)` by elliptic regularity: each step gains `l - k ≥ 1` derivatives.

The operator `R` accommodates systems of first-order equations. If `D u + Q (u, u) = f₁` and
`D' u = f₂` for first-order operators `D`, `D'`, neither of them elliptic, and `L = R ∘ D + R' ∘ D'`
is elliptic of order two for some first-order `R`, `R'`, then `L u + R (Q (u, u)) = R f₁ + R' f₂`.
The equations of a flat connection in Coulomb gauge are of this form.

For `U = W` and `R = -1` the equation is `L u = Q (u, u) + f`. Its linearization at `u` is the
operator `v ↦ L v - Q (u, v) - Q (v, u)` (`TauCeti.quadraticLinearization`), which has the order of
`L`, and is elliptic if `L` is elliptic of positive order
(`TauCeti.IsSectionElliptic.quadraticLinearization`).

## Main definitions

* `TauCeti.quadraticLinearization`: the operator `v ↦ L v - Q (u, v) - Q (v, u)`.

## Main results

* `TauCeti.quadraticLinearization_mem_differentialOperators`: the linearization has the order of
  `L`.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_quadraticLinearization`: on Sobolev
  spaces above half the dimension the linearization is `v ↦ L v - (Q (u, v) + Q (v, u))`.
* `TauCeti.IsSectionElliptic.quadraticLinearization`: the linearizations are elliptic.
* `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin`: solutions `u ∈ H^s`,
  `n < 2 s`, of `L u + R (Q (u, u)) = f` with `f` smooth are smooth.

## References

* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 14, §1 (elliptic bootstrapping for semilinear
  equations).
* S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Oxford University Press,
  1990, §2.3 (the bootstrap for the equations of a connection in Coulomb gauge).
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti

section Linearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearization of a quadratic equation.** The operator `v ↦ L v - Q (u, v) - Q (v, u)` on
smooth sections, the derivative at `u` of `u ↦ L u - Q (u, u)`. -/
def quadraticLinearization (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯) (u : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯ :=
  L - ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap).restrictScalars ℝ

variable {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯}
  {Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯}

/-- The linearization on sections. -/
theorem quadraticLinearization_apply (u v : Cₛ^∞⟮I; F, V⟯) :
    quadraticLinearization L Q u v =
      L v - ((Q.clmApply u).clmApply v + (Q.clmApply v).clmApply u) := by
  ext x
  simp [quadraticLinearization]

/-- The value of the linearization at a point. -/
@[simp]
theorem quadraticLinearization_apply_apply (u v : Cₛ^∞⟮I; F, V⟯) (x : M) :
    quadraticLinearization L Q u v x = L v x - (Q x (u x) (v x) + Q x (v x) (u x)) := by
  simp [quadraticLinearization_apply]

/-- The linearization of a quadratic equation has the order of its linear part `L`. -/
theorem quadraticLinearization_mem_differentialOperators
    (Q : Cₛ^∞⟮I; F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯) (u : Cₛ^∞⟮I; F, V⟯)
    {m : ℕ} (hL : L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m) :
    quadraticLinearization L Q u ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m := by
  rw [quadraticLinearization]
  exact sub_mem hL (differentialOperators_mono (Nat.zero_le m)
    (LinearMap.restrictScalars_mem_differentialOperators_zero _))

end Linearization

section Elliptic

variable {M : Type*} [TopologicalSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearizations are elliptic**: the operator `v ↦ L v - Q (u, v) - Q (v, u)` differs from
the elliptic operator `L` of positive order by an operator of order zero. -/
theorem IsSectionElliptic.quadraticLinearization {n : ℕ}
    [ChartedSpace (CoordinateSpace n) M] [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
    {hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ (m + 1)}
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] G,
      fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (hLe : IsSectionElliptic ⟨L, hL⟩) :
    IsSectionElliptic ⟨TauCeti.quadraticLinearization L Q u,
      quadraticLinearization_mem_differentialOperators Q u hL⟩ := by
  have h₀ := neg_mem (LinearMap.restrictScalars_mem_differentialOperators_zero (R := ℝ)
    ((Q.clmApply u).clmApplyLinearMap + (Q.flip.clmApply u).clmApplyLinearMap))
  convert hLe.add (Q := ⟨_, differentialOperators_mono (Nat.zero_le _) h₀⟩)
    (differentialOperators_mono (Nat.zero_le m) h₀) using 1
  rw [Subtype.ext_iff, Submodule.coe_add]
  simp only [TauCeti.quadraticLinearization]
  exact sub_eq_add_neg _ _

end Elliptic

section Sobolev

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

/-- **The linearization on Sobolev spaces.** Let `L` have order at most `m`, and let `n < 2 r` and
`t + m ≤ r`. The extension `H^r(V) → H^t(W)` of the linearization at a smooth section `u` is
`v ↦ L v - (Q (u, v) + Q (v, u))`, where `L` and `Q` stand for their extensions to Sobolev spaces.
So it is the derivative at `u` of the map `u ↦ L u - Q (u, u)` from `H^r(V)` to `H^t(W)`. -/
theorem SquareChartPartition.sobolevDifferentialOperatorCLM_quadraticLinearization
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} {m : ℕ}
    (hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ m)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] G,
      fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) {r t : ℝ}
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) (h : t + m ≤ r) (v : A.sobolevSpace r) :
    A.sobolevDifferentialOperatorCLM B
        (quadraticLinearization_mem_differentialOperators Q u hL) h v =
      A.sobolevDifferentialOperatorCLM B hL h v -
        B.inclusion ((le_add_of_nonneg_right m.cast_nonneg).trans h)
          (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr (A.ofContMDiffSection r u) v +
            A.sobolevBilinOfFinrankLtTwoMulL A B Q hr v (A.ofContMDiffSection r u)) := by
  have hle : t ≤ r := (le_add_of_nonneg_right m.cast_nonneg).trans h
  let q := A.sobolevBilinOfFinrankLtTwoMulL A B Q hr
  let w := A.ofContMDiffSection r u
  -- Both sides are continuous in `v`, and they agree on the dense set of smooth sections.
  refine congrFun ((A.denseRange_ofContMDiffSection r).equalizer
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous
      (A.sobolevDifferentialOperatorCLM B hL h - B.inclusion hle ∘L (q w + q.flip w)))
    (funext fun v ↦ ?_)) v
  simp [q, w, quadraticLinearization_apply]

end Sobolev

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
  {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle K U] [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
  {L : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯} {l : ℕ}
  {hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯ l}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯} {k : ℕ}
  {hR : R ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); K, U⟯ k}
  (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
  {s r : ℝ}

include B in
/-- One step of the bootstrap: a solution of `L u + R (Q (u, u)) = f` of class `H^r`,
`n < 2 r`, is `H^(r - k + l)`, where `l` is the order of `L` and `k` that of `R`. -/
private theorem memSobolev_of_add_bilin (hLe : IsSectionElliptic ⟨L, hL⟩) (hr : (n : ℝ) < 2 * r)
    {u : ∀ x, V x} (hu : LocallyIntegrableSection I₀ F u)
    {f : Cₛ^∞⟮I₀; K, U⟯}
    (heq : BundleDistribution.differentialOperatorCLM hL (BundleDistribution.ofSection I₀ F u) +
      BundleDistribution.differentialOperatorCLM hR
        (BundleDistribution.ofSection I₀ G fun x ↦ Q x (u x) (u x)) =
      BundleDistribution.ofSection I₀ K f)
    (huA : A.MemSobolev r (BundleDistribution.ofSection I₀ F u)) :
    A.MemSobolev (r - k + l) (BundleDistribution.ofSection I₀ F u) := by
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := I₀) (F := K →L[ℝ] ℝ)
    (V := fun x ↦ U x →L[ℝ] DensityBundle I₀ M x)
  refine hLe.memSobolev_of_differentialOperatorCLM A C ?_
  rw [eq_sub_of_add_eq heq]
  have hQ := SquareChartPartition.memSobolev_ofSection_bilin_of_finrank_lt_two_mul B Q
    (by simpa using hr) hu hu huA huA
  exact (C.mem_memSobolevSubmodule _).1 <| Submodule.sub_mem _
    ((C.mem_memSobolevSubmodule _).2 (C.memSobolev_ofSection _ f))
    ((C.mem_memSobolevSubmodule _).2
      (hQ.differentialOperatorCLM C hR (sub_add_cancel r (k : ℝ)).le))

/-- **Regularity for elliptic equations with a quadratic term of lower order.** Let `L` be an
elliptic operator of order at most `l`, `R` a differential operator of order at most `k < l`, and
`Q : V × V → W` a smooth fibrewise bilinear map, on a compact manifold of dimension `n`. If
`u ∈ H^s(V)`, `n < 2 s`, solves `L u + R (Q (u, u)) = f` in the sense of distributions, with `f` a
smooth section, then `u` is a smooth section. -/
theorem exists_ofContMDiffSection_eq_of_add_bilin (hLe : IsSectionElliptic ⟨L, hL⟩) (hkl : k < l)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {u : A.sobolevSpace s} {f : Cₛ^∞⟮I₀; K, U⟯}
    (hu : BundleDistribution.differentialOperatorCLM hL (A.toDistribution s u) +
      BundleDistribution.differentialOperatorCLM hR
        (B.toDistribution s (A.sobolevBilinOfFinrankLtTwoMulL A B Q hs u u)) =
      BundleDistribution.ofSection I₀ K f) :
    ∃ v, A.ofContMDiffSection s v = u := by
  have hn : (n : ℝ) < 2 * s := by simpa using hs
  -- `u` is given by a locally integrable section `w`, and `Q (u, u)` by `Q (w, w)`.
  obtain ⟨w, hw, hwu⟩ := A.exists_ofSection_eq_toDistribution
    (by linarith [n.cast_nonneg (α := ℝ)]) u
  rw [SquareChartPartition.toDistribution_sobolevBilinOfFinrankLtTwoMulL A A B Q hs hw hw hwu.symm
    hwu.symm, ← hwu] at hu
  -- Each step of the bootstrap gains at least one derivative.
  have hstep (j : ℕ) : A.MemSobolev (s + j) (BundleDistribution.ofSection I₀ F w) := by
    induction j with
    | zero => simpa [hwu] using A.memSobolev_toDistribution s u
    | succ j ih =>
      refine (memSobolev_of_add_bilin A B Q hLe (by linarith [j.cast_nonneg (α := ℝ)]) hw hu
        ih).mono ?_
      have : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      push_cast
      linarith
  obtain ⟨v, hv⟩ := BundleDistribution.singularSupport_eq_empty_iff_exists_contMDiffSection.1 <|
    A.forall_memSobolev_iff_singularSupport_eq_empty.1 fun q ↦ by
      obtain ⟨j, hj⟩ := exists_nat_ge (q - s)
      exact (hstep j).mono (by linarith)
  exact ⟨v, A.toDistribution_injective s
    ((A.toDistribution_ofContMDiffSection s v).trans (hv.symm.trans hwu))⟩

end IsSectionElliptic

end TauCeti
