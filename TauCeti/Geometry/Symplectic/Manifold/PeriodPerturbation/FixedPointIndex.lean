/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FixedPointIndex.Basic
public import TauCeti.Geometry.Symplectic.Manifold.PeriodPerturbation
import Mathlib.Dynamics.FixedPoints.Topology
import TauCeti.Geometry.Manifold.FixedPointIndex.Homotopy
import TauCeti.Geometry.Manifold.FixedPointIndex.Persistence

/-!
# Nondegenerate perturbations of a symplectic surface map count compact fixed sets by their index

Let `(M, σ)` be a boundaryless Hausdorff symplectic surface and `φ` a smooth map preserving `σ`.
Robinson's argument finds an element `Φ` of the compactly supported Hamiltonian group
`Ham_c(M, σ)` making every point of a compact set `K` of period at most a cutoff `N`
nondegenerate for `φ ∘ Φ`
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp`).
The periodic points of `φ` itself may be degenerate, and need not even be isolated. This file adds
the control of the fixed-point index: the perturbation can be chosen so that, for finitely many
compact isolated parts of the fixed sets of the iterates `φ^[k]`, `k ≤ N`, the signed count of the
fixed points of `(φ ∘ Φ)^[k]` in each part is the fixed-point index of `φ^[k]` there
(`TauCeti.SmoothTwoForm.IsSymplectic.exists_sum_fixedPointSign_eq_retractFixedPointIndex`).

An isolated part is given by an open set `W` with compact closure inside `K` whose frontier carries
no fixed point of `φ^[k]`; the fixed-point index of `φ^[k]` on `W`
(`ContinuousMap.retractFixedPointIndex`) is defined although the fixed points in `W` may be
degenerate, and it is the number with which they are counted. On a closed surface, for a degenerate
area-preserving map, this computes the index of each compact isolated fixed set of an iterate,
for instance the fixed points of a given homology class in the mapping torus, by the nondegenerate
fixed points of a Hamiltonian perturbation, each counted with its Lefschetz sign
`sgn det (1 - d((φ ∘ Φ)^[k])_x)`.

**The proof.** That `φ^[k]` has no fixed point on the frontier of `W` and has a given index on `W`
is stable under perturbations in charts
(`TauCeti.isStableUnderChartPerturbation_retractFixedPointIndex_iterate`), and so are finitely
many such conditions together. Robinson's perturbation keeps every such property, so `(φ ∘ Φ)^[k]`
has the index of `φ^[k]` on `W` and no fixed point on its frontier. Its fixed points in `W` are
then those in the compact closure of `W`, inside `K`, so they are nondegenerate, hence finitely
many, and the index on `W` is the sum of their Lefschetz signs
(`TauCeti.retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign`).

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_sum_fixedPointSign_eq_retractFixedPointIndex`:
  a Hamiltonian perturbation making the periodic points of period at most `N` in `K`
  nondegenerate and counting each given compact isolated part of the fixed set of an iterate by
  its fixed-point index.

## References

* R. C. Robinson, *Generic properties of conservative systems*, Amer. J. Math. 92 (1970),
  562–603.
* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5.
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] [IsEuclideanNeighborhoodRetract M]
  {σ : SmoothTwoForm I M}

/-- **Nondegenerate perturbations count compact isolated fixed sets by their index.** Let
`(M, σ)` be a boundaryless symplectic surface that is a Euclidean neighbourhood retract,
such as a closed symplectic surface, `φ : M → M` a smooth map preserving `σ`, `K ⊆ M` compact, `U`
an open neighbourhood of `K` and `N` a period cutoff. Let `W i`, `i ∈ s`, be finitely many open sets
with closure in `K`, with periods `1 ≤ k i ≤ N`, such that `φ^[k i]` has no fixed point on the
frontier of `W i`. Then some element `Φ` of `Ham_c(M, σ)`, the identity outside a compact subset
of `U`, makes every point of `K` of period `1 ≤ j ≤ N` a nondegenerate fixed point of
`(φ ∘ Φ)^[j]`, and for every `i ∈ s` the fixed points of `(φ ∘ Φ)^[k i]` in `W i` are finitely many,
with `∑ sgn det (1 - d((φ ∘ Φ)^[k i])_x)` equal to the fixed-point index of `φ^[k i]` on `W i`. -/
theorem IsSymplectic.exists_sum_fixedPointSign_eq_retractFixedPointIndex
    (hσ : σ.IsSymplectic) (hE : Module.finrank ℝ E = 2) {φ : M → M} (hφ : ContMDiff I I ∞ φ)
    (hφσ : SmoothForm.mpullback φ hφ σ = σ) {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (N : ℕ) {ι : Type*} (s : Finset ι) (k : ι → ℕ) (W : ι → Opens M)
    (hk : ∀ i ∈ s, k i ∈ Finset.Icc 1 N) (hWK : ∀ i ∈ s, closure (W i : Set M) ⊆ K)
    (hW : ∀ i ∈ s, ∀ x ∈ frontier (W i : Set M), ¬IsFixedPt φ^[k i] x) :
    ∃ Φ ∈ SmoothForm.compactHamiltonianGroup σ, (∃ L, IsCompact L ∧ L ⊆ U ∧ ∀ x ∉ L, Φ x = x) ∧
      (∀ j ∈ Finset.Icc 1 N, ∀ x ∈ K, IsFixedPt (φ ∘ Φ)^[j] x →
        IsNondegenerateFixedPt I (φ ∘ Φ)^[j] x) ∧
      ∀ i ∈ s, ∃ t : Finset M, (∀ x, x ∈ t ↔ x ∈ W i ∧ IsFixedPt (φ ∘ Φ)^[k i] x) ∧
        ∑ x ∈ t, fixedPointSign I (φ ∘ Φ)^[k i] x =
          ((⟨φ^[k i], hφ.continuous.iterate (k i)⟩ : C(M, M)).comp
            (W i).subtypeVal).retractFixedPointIndex := by
  have hWc (i : ι) (hi : i ∈ s) : IsCompact (closure (W i : Set M)) :=
    hK.of_isClosed_subset isClosed_closure (hWK i hi)
  -- Robinson's perturbation, keeping the isolation and the index of every `W i`.
  obtain ⟨Φ, hΦ, hΦL, hPΦ, hnd⟩ := hσ.exists_forall_mem_Icc_isNondegenerateFixedPt_iterate_comp
    hE hφ hφσ hK hU hKU N (isStableUnderChartPerturbation_forall_mem_finset fun i hi ↦
      isStableUnderChartPerturbation_retractFixedPointIndex_iterate I E (hWc i hi) (k i)
        ((⟨φ^[k i], hφ.continuous.iterate (k i)⟩ : C(M, M)).comp
          (W i).subtypeVal).retractFixedPointIndex)
    fun i hi ↦ ⟨hφ.continuous, hW i hi, rfl⟩
  refine ⟨Φ, hΦ, hΦL, hnd, fun i hi ↦ ?_⟩
  obtain ⟨hc, hfr, hidx⟩ := hPΦ i hi
  set F : C(M, M) := ⟨(φ ∘ Φ)^[k i], hc.iterate (k i)⟩
  have hF : ⇑F = (φ ∘ Φ)^[k i] := ContinuousMap.coe_mk _ _
  rw [← hF]
  -- The fixed points of `F` in `W i` are those in its compact closure, inside `K`.
  have hmem (x : M) : x ∈ closure (W i : Set M) ∩ fixedPoints F ↔ x ∈ W i ∧ F x = x :=
    ⟨fun ⟨hx, hFx⟩ ↦ ⟨hFx.mem_of_mem_closure (W i).isOpen hx (hF ▸ hfr), hFx⟩,
      fun ⟨hx, hFx⟩ ↦ ⟨subset_closure hx, hFx⟩⟩
  have hndF (x : M) (hx : x ∈ closure (W i : Set M) ∩ fixedPoints F) :
      IsNondegenerateFixedPt I F x := by
    rw [hF] at hx ⊢
    exact hnd (k i) (hk i hi) x (hWK i hi hx.1) hx.2
  have hfin : (closure (W i : Set M) ∩ fixedPoints F).Finite :=
    ((hWc i hi).inter_right (isClosed_fixedPoints F.continuous)).finite_of_isNondegenerateFixedPt
      hndF
  refine ⟨hfin.toFinset, fun x ↦ by rw [Finite.mem_toFinset, hmem, IsFixedPt], ?_⟩
  -- The index of `F` on `W i` is the signed count of its nondegenerate fixed points there.
  rw [← hidx]
  refine (retractFixedPointIndex_comp_subtypeVal_eq_sum_fixedPointSign I (ℓ := (· ∈ W i))
    (g := True) (fun x _ ↦ ⟨eq_true, of_eq_true⟩) (fun x ↦ ?_)
    fun x hx ↦ hndF x (hfin.mem_toFinset.1 hx)).symm
  rw [Finite.mem_toFinset, hmem, eq_iff_iff, iff_true, and_comm]

end TauCeti.SmoothTwoForm
