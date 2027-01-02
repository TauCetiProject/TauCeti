/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.QuadraticLinearization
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

The same steps, with the elliptic estimate applied to differences of solutions, show that all the
Sobolev topologies of order above `n / 2` agree on the set of smooth solutions.

The operator `R` accommodates systems of first-order equations. If `D u + Q (u, u) = f₁` and
`D' u = f₂` for first-order operators `D`, `D'`, neither of them elliptic, and `L = R ∘ D + R' ∘ D'`
is elliptic of order two for some first-order `R`, `R'`, then `L u + R (Q (u, u)) = R f₁ + R' f₂`.
The equations of a flat connection in Coulomb gauge are of this form.

For `U = W` and `R = -1` the equation is `L u = Q (u, u) + f`. Its linearization at `u` is the
operator `v ↦ L v - Q (u, v) - Q (v, u)` (`TauCeti.quadraticLinearization`). This file computes its
extension to Sobolev spaces.

## Main results

* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_quadraticLinearization`: on Sobolev
  spaces above half the dimension the linearization is `v ↦ L v - (Q (u, v) + Q (v, u))`.
* `TauCeti.IsSectionElliptic.exists_ofContMDiffSection_eq_of_add_bilin`: solutions `u ∈ H^s`,
  `n < 2 s`, of `L u + R (Q (u, u)) = f` with `f` smooth are smooth.
* `TauCeti.IsSectionElliptic.continuous_ofContMDiffSection_of_add_bilin`: a family of smooth
  solutions which is continuous in `H^s`, `n < 2 s`, is continuous in every `H^q`.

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

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]

/-- **The linearization on Sobolev spaces.** Let `L` have order at most `m`, let the dimension of
`M` be less than `2 r`, and let `t + m ≤ r`. The extension `H^r(V) → H^t(W)` of the linearization
at a smooth section `u` is `v ↦ L v - (Q (u, v) + Q (v, u))`, where `L` and `Q` stand for their
extensions to Sobolev spaces. So it is the derivative at `u` of the map `u ↦ L u - Q (u, u)` from
`H^r(V)` to `H^t(W)`. -/
theorem SquareChartPartition.sobolevDifferentialOperatorCLM_quadraticLinearization
    (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    {L : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯} {m : ℕ}
    (hL : L ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ m)
    (Q : Cₛ^∞⟮𝓘(ℝ, E); F →L[ℝ] F →L[ℝ] G, fun x ↦ V x →L[ℝ] V x →L[ℝ] W x⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) {r t : ℝ}
    (hr : finrank ℝ E < 2 * r) (h : t + m ≤ r) (v : A.sobolevSpace r) :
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

include B in
/-- One step of the continuity of the bootstrap: a family of smooth solutions of
`L u + R (Q (u, u)) = f` which is continuous in `H^r`, `n < 2 r`, is continuous in
`H^(r - k + l)`, where `l` is the order of `L` and `k` that of `R`. -/
private theorem continuous_ofContMDiffSection_step (hLe : IsSectionElliptic ⟨L, hL⟩)
    (hR : R ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; K, U⟯ k) (hkl : k ≤ l)
    (hr : finrank ℝ (CoordinateSpace n) < 2 * r) {X : Type*} [TopologicalSpace X]
    {u : X → Cₛ^∞⟮I₀; F, V⟯} {f : Cₛ^∞⟮I₀; K, U⟯}
    (hu : ∀ x, L (u x) + R ((Q.clmApply (u x)).clmApply (u x)) = f)
    (hc : Continuous fun x ↦ A.ofContMDiffSection r (u x)) :
    Continuous fun x ↦ A.ofContMDiffSection (r - k + l) (u x) := by
  obtain ⟨_, ⟨C⟩⟩ := exists_squareChartPartition (I := I₀) (F := K →L[ℝ] ℝ)
    (V := fun x ↦ U x →L[ℝ] DensityBundle I₀ M x)
  have hkl' : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
  have hLu (x : X) : C.ofContMDiffSection (r - k) (L (u x)) = C.ofContMDiffSection (r - k) f -
      B.sobolevDifferentialOperatorCLM C hR (sub_add_cancel r (k : ℝ)).le
        (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr (A.ofContMDiffSection r (u x))
          (A.ofContMDiffSection r (u x))) := by
    rw [← hu x, map_add, SquareChartPartition.sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
      SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection, add_sub_cancel_right]
  have hLc : Continuous fun x ↦ C.ofContMDiffSection (r - k) (L (u x)) := by
    simp only [hLu]
    exact continuous_const.sub <| (B.sobolevDifferentialOperatorCLM C hR _).continuous.comp <|
      (A.sobolevBilinOfFinrankLtTwoMulL A B Q hr).continuous₂.comp (hc.prodMk hc)
  obtain ⟨c, hcb⟩ := hLe.exists_norm_le_mul_norm_sobolevDifferentialOperatorCLM_add A C
    (t := r - k) (r := r) rfl (by linarith)
  -- Apply the elliptic estimate to the differences `u x - u x₀`.
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (g := fun x ↦ c * (‖C.ofContMDiffSection (r - k) (L (u x)) -
        C.ofContMDiffSection (r - k) (L (u x₀))‖ +
        ‖A.ofContMDiffSection r (u x) - A.ofContMDiffSection r (u x₀)‖))
      (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) ?_
  · have hx := hcb (A.ofContMDiffSection _ (u x - u x₀))
    rwa [SquareChartPartition.sobolevDifferentialOperatorCLM_ofContMDiffSection,
      SquareChartPartition.inclusion_ofContMDiffSection,
      map_sub, map_sub, map_sub, map_sub] at hx
  · simpa only [sub_self, norm_zero, add_zero, mul_zero] using
      ((tendsto_iff_norm_sub_tendsto_zero.1 (hLc.tendsto x₀)).add
        (tendsto_iff_norm_sub_tendsto_zero.1 (hc.tendsto x₀))).const_mul c

/-- **The elliptic bootstrap is continuous.** Let `L` be an elliptic operator of order at most `l`,
`R` a differential operator of order at most `k < l`, and `Q : V × V → W` a smooth fibrewise
bilinear map, on a compact manifold of dimension `n`. If a family `u x` of smooth solutions of
`L u + R (Q (u, u)) = f`, with `f` a fixed smooth section, is continuous in `H^s`, `n < 2 s`, then
it is continuous in `H^q` for every `q`. So on the set of smooth solutions the topologies of all the
Sobolev spaces above half the dimension agree. -/
theorem continuous_ofContMDiffSection_of_add_bilin (hLe : IsSectionElliptic ⟨L, hL⟩)
    (hR : R ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; K, U⟯ k) (hkl : k < l)
    (hs : finrank ℝ (CoordinateSpace n) < 2 * s) {X : Type*} [TopologicalSpace X]
    {u : X → Cₛ^∞⟮I₀; F, V⟯} {f : Cₛ^∞⟮I₀; K, U⟯}
    (hu : ∀ x, L (u x) + R ((Q.clmApply (u x)).clmApply (u x)) = f)
    (hc : Continuous fun x ↦ A.ofContMDiffSection s (u x)) (q : ℝ) :
    Continuous fun x ↦ A.ofContMDiffSection q (u x) := by
  obtain ⟨_, ⟨B⟩⟩ := exists_squareChartPartition (I := I₀) (F := G →L[ℝ] ℝ)
    (V := fun x ↦ W x →L[ℝ] DensityBundle I₀ M x)
  have hmono {p r : ℝ} (hpr : p ≤ r) (h : Continuous fun x ↦ A.ofContMDiffSection r (u x)) :
      Continuous fun x ↦ A.ofContMDiffSection p (u x) :=
    ((A.inclusion hpr).continuous.comp h).congr fun x ↦ A.inclusion_ofContMDiffSection hpr (u x)
  -- Each step of the bootstrap gains at least one derivative.
  have hstep (j : ℕ) : Continuous fun x ↦ A.ofContMDiffSection (s + j) (u x) := by
    induction j with
    | zero => rwa [Nat.cast_zero, add_zero]
    | succ j ih =>
      have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
      exact hmono (by push_cast; linarith) <| continuous_ofContMDiffSection_step A B Q hLe hR
        hkl.le (by linarith [j.cast_nonneg (α := ℝ)]) hu ih
  obtain ⟨j, hj⟩ := exists_nat_ge (q - s)
  exact hmono (by linarith) (hstep j)

end IsSectionElliptic

end TauCeti
