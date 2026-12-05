/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.LinearAlgebra.Eigenspace.Isolated

/-!
# Uniform spectral gaps at zero for symmetric operators of constant nullity

A symmetric operator `T` on a finite-dimensional inner product space has finitely many
eigenvalues, so its nonzero eigenvalues are bounded away from zero: there is `g > 0` with
`g ≤ ‖μ‖` for every nonzero eigenvalue `μ` of `T`. This file asks when such a gap can be chosen
uniformly along a continuous family of symmetric operators.

Small eigenvalues may appear under perturbation, as for the family `t • id` at `t = 0`, but only at
the expense of the kernel. By Weyl's inequality the sorted eigenvalues of `T` and of a symmetric `S`
differ by at most `‖S - T‖`. If `‖S - T‖` is smaller than the gap `g` of `T`, the eigenvalues of
`S` that vanish therefore sit at indices where those of `T` vanish, so the nullity of `S` is at
most that of `T` (`LinearMap.IsSymmetric.finrank_ker_le_of_norm_sub_lt`). When the two nullities
are equal, the zero eigenvalues of `S` occupy exactly those indices, and every nonzero eigenvalue
`μ` of `S` satisfies `g - ‖S - T‖ ≤ ‖μ‖`
(`LinearMap.IsSymmetric.sub_norm_sub_le_norm_of_hasEigenvalue`).

For a family `T : X → E →L[𝕜] E`, continuous within `s` at `x`, a gap holds uniformly near `x`
exactly when the nullity is eventually equal to its value at `x`
(`ContinuousWithinAt.exists_pos_eventually_le_norm_of_hasEigenvalue_iff_eventually_finrank_ker_eq`).
By compactness, a family continuous on a compact set `K`, with nullity locally constant on `K`, has
one gap `δ > 0` valid at every point of `K`
(`IsCompact.exists_pos_forall_le_norm_of_hasEigenvalue`).

This is the uniform choice of exponential weights for Morse–Bott trajectories. Along a critical
manifold `C` of a Morse–Bott function, the kernel of the Hessian is the tangent space of `C`, of
locally constant dimension, so the nonzero eigenvalues of the Hessian, which are those of the normal
Hessian, are bounded away from zero uniformly on compact subsets of `C`. Weights below this gap
then work for all trajectories with ends in such a set at once.

## Main results

* `LinearMap.IsSymmetric.finrank_ker_le_of_norm_sub_lt`: a symmetric operator closer to `T` than
  the gap of `T` has nullity at most that of `T`.
* `LinearMap.IsSymmetric.sub_norm_sub_le_norm_of_hasEigenvalue`: if it has the same nullity, its
  nonzero eigenvalues have norm at least the gap of `T` minus the distance.
* `ContinuousWithinAt.exists_pos_eventually_le_norm_of_hasEigenvalue_iff_eventually_finrank_ker_eq`:
  a family has a gap uniformly near `x` if and only if its nullity is eventually constant near `x`.
* `IsCompact.exists_pos_forall_le_norm_of_hasEigenvalue`: a uniform gap on a compact set on which
  the nullity is locally constant.

## References

* H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller
  Differentialgleichungen*, Math. Ann. 71 (1912), 441–479.
* T. Kato, *Perturbation theory for linear operators*, 2nd ed., Springer, 1976, Chapter II, §5.
-/

public section

open Filter Module Module.End Topology
open scoped Finset

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

namespace LinearMap.IsSymmetric

/-- The number of vanishing sorted eigenvalues of a symmetric operator is its nullity. -/
private theorem card_filter_eigenvalues_eq_zero {A : E →ₗ[𝕜] E} (hA : A.IsSymmetric) {n : ℕ}
    (hn : finrank 𝕜 E = n) : #{i | hA.eigenvalues hn i = 0} = finrank 𝕜 (ker A) := by
  rw [← eigenspace_zero, ← hA.card_filter_eigenvalues_eq hn 0]
  simp

variable {T S : E →L[𝕜] E}

/-- Weyl's inequality at an index where the eigenvalue of `T` is nonzero, and hence at least the
gap `g` of `T` in absolute value. -/
private theorem sub_norm_sub_le_abs_eigenvalues (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hS : (S : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) {g : ℝ}
    (hg : ∀ μ : 𝕜, HasEigenvalue (T : E →ₗ[𝕜] E) μ → μ ≠ 0 → g ≤ ‖μ‖) {i : Fin n}
    (hi : hT.eigenvalues hn i ≠ 0) :
    g - ‖S - T‖ ≤ |hS.eigenvalues hn i| := by
  have hgi : g ≤ |hT.eigenvalues hn i| := by
    simpa using hg _ (hT.hasEigenvalue_eigenvalues hn i) (by simpa using hi)
  have hweyl := hS.abs_eigenvalue_sub_eigenvalue_le_norm hT hn i
  have habs := abs_sub_abs_le_abs_sub (hT.eigenvalues hn i) (hS.eigenvalues hn i)
  rw [abs_sub_comm] at habs
  linarith

/-- Closer to `T` than its gap, the eigenvalues of `S` vanish only where those of `T` do. -/
private theorem filter_eigenvalues_eq_zero_subset (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hS : (S : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) {g : ℝ}
    (hg : ∀ μ : 𝕜, HasEigenvalue (T : E →ₗ[𝕜] E) μ → μ ≠ 0 → g ≤ ‖μ‖) (h : ‖S - T‖ < g) :
    ({i | hS.eigenvalues hn i = 0} : Finset (Fin n)) ⊆
      ({i | hT.eigenvalues hn i = 0} : Finset (Fin n)) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  by_contra hTi
  have := sub_norm_sub_le_abs_eigenvalues hT hS hn hg hTi
  rw [hi, abs_zero] at this
  linarith

/-- **Nullity cannot grow within the spectral gap.** Let `T` be a symmetric operator on a
finite-dimensional inner product space whose nonzero eigenvalues all have norm at least `g`. A
symmetric operator `S` with `‖S - T‖ < g` has nullity at most that of `T`. -/
theorem finrank_ker_le_of_norm_sub_lt (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hS : (S : E →ₗ[𝕜] E).IsSymmetric) {g : ℝ}
    (hg : ∀ μ : 𝕜, HasEigenvalue (T : E →ₗ[𝕜] E) μ → μ ≠ 0 → g ≤ ‖μ‖) (h : ‖S - T‖ < g) :
    finrank 𝕜 (ker (S : E →ₗ[𝕜] E)) ≤ finrank 𝕜 (ker (T : E →ₗ[𝕜] E)) := by
  rw [← card_filter_eigenvalues_eq_zero hS rfl, ← card_filter_eigenvalues_eq_zero hT rfl]
  exact Finset.card_le_card (filter_eigenvalues_eq_zero_subset hT hS rfl hg h)

/-- **Perturbing a spectral gap at constant nullity.** Let `T` be a symmetric operator on a
finite-dimensional inner product space whose nonzero eigenvalues all have norm at least `g`, and
let `S` be a symmetric operator with `‖S - T‖ < g` whose nullity is at least that of `T` (hence
equal to it, by `LinearMap.IsSymmetric.finrank_ker_le_of_norm_sub_lt`). Then every nonzero
eigenvalue `μ` of `S` satisfies `g - ‖S - T‖ ≤ ‖μ‖`. -/
theorem sub_norm_sub_le_norm_of_hasEigenvalue (hT : (T : E →ₗ[𝕜] E).IsSymmetric)
    (hS : (S : E →ₗ[𝕜] E).IsSymmetric) {g : ℝ}
    (hg : ∀ μ : 𝕜, HasEigenvalue (T : E →ₗ[𝕜] E) μ → μ ≠ 0 → g ≤ ‖μ‖) (h : ‖S - T‖ < g)
    (hker : finrank 𝕜 (ker (T : E →ₗ[𝕜] E)) ≤ finrank 𝕜 (ker (S : E →ₗ[𝕜] E)))
    {μ : 𝕜} (hμ : HasEigenvalue (S : E →ₗ[𝕜] E) μ) (hμ0 : μ ≠ 0) :
    g - ‖S - T‖ ≤ ‖μ‖ := by
  obtain ⟨i, rfl⟩ := hS.exists_eigenvalues_eq rfl hμ
  -- The zero eigenvalues of `S` sit where those of `T` do, and there are as many of them.
  have heq := Finset.eq_of_subset_of_card_le (filter_eigenvalues_eq_zero_subset hT hS rfl hg h)
    (by rwa [card_filter_eigenvalues_eq_zero hS rfl, card_filter_eigenvalues_eq_zero hT rfl])
  have hi : hT.eigenvalues rfl i ≠ 0 := fun h0 ↦ hμ0 <| by
    have hmem : i ∈ ({i | hT.eigenvalues rfl i = 0} : Finset (Fin (finrank 𝕜 E))) := by simpa
    rw [← heq] at hmem
    simpa using hmem
  simpa using sub_norm_sub_le_abs_eigenvalues hT hS rfl hg hi

end LinearMap.IsSymmetric

/-- Every endomorphism of a finite-dimensional space has a positive gap below the norms of its
nonzero eigenvalues. -/
private theorem exists_pos_forall_le_norm_of_hasEigenvalue (A : E →ₗ[𝕜] E) :
    ∃ g > 0, ∀ μ : 𝕜, HasEigenvalue A μ → μ ≠ 0 → g ≤ ‖μ‖ := by
  obtain ⟨g, hg, h⟩ := Module.End.exists_pos_forall_dist_lt_not_hasEigenvalue A 0
  exact ⟨g, hg, fun μ hμ hμ0 ↦ not_lt.1 fun hlt ↦ h μ hμ0 (by simpa using hlt) hμ⟩

variable {X : Type*} [TopologicalSpace X] {T : X → E →L[𝕜] E} {s : Set X} {x : X}

namespace ContinuousWithinAt

/-- **A spectral gap near a point of constant nullity.** Let `T` be a family of symmetric
operators on a finite-dimensional inner product space, continuous within `s` at `x ∈ s`, whose
nullity near `x` within `s` is eventually at least its value at `x`. Then the nonzero eigenvalues
of `T y` are bounded away from zero uniformly for `y` near `x` within `s`. -/
theorem exists_pos_eventually_le_norm_of_hasEigenvalue (hT : ContinuousWithinAt T s x)
    (hsym : ∀ y ∈ s, (T y : E →ₗ[𝕜] E).IsSymmetric) (hx : x ∈ s)
    (hker : ∀ᶠ y in 𝓝[s] x,
      finrank 𝕜 (LinearMap.ker (T x : E →ₗ[𝕜] E)) ≤
        finrank 𝕜 (LinearMap.ker (T y : E →ₗ[𝕜] E))) :
    ∃ δ > 0, ∀ᶠ y in 𝓝[s] x,
      ∀ μ : 𝕜, HasEigenvalue (T y : E →ₗ[𝕜] E) μ → μ ≠ 0 → δ ≤ ‖μ‖ := by
  obtain ⟨g, hg, hgap⟩ := exists_pos_forall_le_norm_of_hasEigenvalue (T x : E →ₗ[𝕜] E)
  refine ⟨g / 2, half_pos hg, ?_⟩
  filter_upwards [hT (Metric.ball_mem_nhds (T x) (half_pos hg)), hker, self_mem_nhdsWithin]
    with y hy hky hys μ hμ hμ0
  rw [Set.mem_preimage, mem_ball_iff_norm] at hy
  have := (hsym x hx).sub_norm_sub_le_norm_of_hasEigenvalue (hsym y hys) hgap
    (hy.trans (half_lt_self hg)) hky hμ hμ0
  linarith

/-- **Spectral gaps near a point are governed by the nullity.** Let `T` be a family of symmetric
operators on a finite-dimensional inner product space, continuous within `s` at `x ∈ s`. The
nonzero eigenvalues of `T y` are bounded away from zero uniformly for `y` near `x` within `s` if
and only if the nullity of `T y` is eventually equal to that of `T x`. -/
theorem exists_pos_eventually_le_norm_of_hasEigenvalue_iff_eventually_finrank_ker_eq
    (hT : ContinuousWithinAt T s x)
    (hsym : ∀ y ∈ s, (T y : E →ₗ[𝕜] E).IsSymmetric) (hx : x ∈ s) :
    (∃ δ > 0, ∀ᶠ y in 𝓝[s] x,
        ∀ μ : 𝕜, HasEigenvalue (T y : E →ₗ[𝕜] E) μ → μ ≠ 0 → δ ≤ ‖μ‖) ↔
      ∀ᶠ y in 𝓝[s] x,
        finrank 𝕜 (LinearMap.ker (T y : E →ₗ[𝕜] E)) =
          finrank 𝕜 (LinearMap.ker (T x : E →ₗ[𝕜] E)) := by
  refine ⟨fun ⟨δ, hδ, hgap⟩ ↦ ?_, fun hker ↦
    hT.exists_pos_eventually_le_norm_of_hasEigenvalue hsym hx (hker.mono fun _ h ↦ h.ge)⟩
  obtain ⟨g, hg, hgapx⟩ := exists_pos_forall_le_norm_of_hasEigenvalue (T x : E →ₗ[𝕜] E)
  filter_upwards [hT (Metric.ball_mem_nhds (T x) (lt_min hδ hg)), hgap, self_mem_nhdsWithin]
    with y hy hgapy hys
  rw [Set.mem_preimage, mem_ball_iff_norm, lt_min_iff] at hy
  exact le_antisymm ((hsym x hx).finrank_ker_le_of_norm_sub_lt (hsym y hys) hgapx hy.2)
    ((hsym y hys).finrank_ker_le_of_norm_sub_lt (hsym x hx) hgapy
      (by rw [norm_sub_rev]; exact hy.1))

end ContinuousWithinAt

/-- **A uniform spectral gap on a compact set of constant nullity.** Let `T` be a family of
symmetric operators on a finite-dimensional inner product space, continuous on a compact set `K`,
whose nullity is locally constant on `K` (it suffices that near each `x ∈ K` within `K` it is
eventually at least its value at `x`). Then there is one `δ > 0` such that every nonzero
eigenvalue `μ` of every `T x` with `x ∈ K` satisfies `δ ≤ ‖μ‖`. -/
theorem IsCompact.exists_pos_forall_le_norm_of_hasEigenvalue {K : Set X} (hK : IsCompact K)
    (hT : ContinuousOn T K) (hsym : ∀ x ∈ K, (T x : E →ₗ[𝕜] E).IsSymmetric)
    (hker : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x,
      finrank 𝕜 (LinearMap.ker (T x : E →ₗ[𝕜] E)) ≤
        finrank 𝕜 (LinearMap.ker (T y : E →ₗ[𝕜] E))) :
    ∃ δ > 0, ∀ x ∈ K, ∀ μ : 𝕜, HasEigenvalue (T x : E →ₗ[𝕜] E) μ → μ ≠ 0 → δ ≤ ‖μ‖ := by
  refine hK.induction_on
    (p := fun t ↦ ∃ δ > 0, ∀ x ∈ t, ∀ μ : 𝕜, HasEigenvalue (T x : E →ₗ[𝕜] E) μ → μ ≠ 0 → δ ≤ ‖μ‖)
    ⟨1, one_pos, by simp⟩ (fun t t' htt' ⟨δ, hδ, h⟩ ↦ ⟨δ, hδ, fun x hx ↦ h x (htt' hx)⟩)
    (fun t t' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ ↦ ⟨min δ δ', lt_min hδ hδ', fun x hx μ hμ hμ0 ↦
      hx.elim (fun hx ↦ (min_le_left _ _).trans (h x hx μ hμ hμ0))
        (fun hx ↦ (min_le_right _ _).trans (h' x hx μ hμ hμ0))⟩) fun x hx ↦ ?_
  obtain ⟨δ, hδ, hev⟩ :=
    (hT x hx).exists_pos_eventually_le_norm_of_hasEigenvalue hsym hx (hker x hx)
  exact ⟨_, hev, δ, hδ, fun _ hy ↦ hy⟩
