/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Abel

/-!
# Gluing local solutions of linear equations over smooth functions

For a linear map between free modules of smooth functions, local solutions after
multiplication by functions locally equal to one give a global solution if the
source has a finite basis and the space is Lindelöf. Extract a countable family
of multipliers and correct the residual one term at a time. Around each point a
single multiplier is one, so the sum of corrections is locally a finite sum.
The same construction glues local cutoffs while keeping their topological
support inside a prescribed set. No smooth partition of unity is needed.
-/

public section

noncomputable section

open Filter Topology
open scoped ContDiff Manifold

namespace ContMDiffMap

variable {E H X M N ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]

local notation "R" => C^∞⟮I, X; ℝ⟯

variable [AddCommGroup M] [Module C^∞⟮I, X; ℝ⟯ M] [AddCommGroup N] [Module C^∞⟮I, X; ℝ⟯ N]
  (b : Module.Basis ι C^∞⟮I, X; ℝ⟯ M) (c : Module.Basis κ C^∞⟮I, X; ℝ⟯ N)
  (T : M →ₗ[C^∞⟮I, X; ℝ⟯] N)

private theorem coord_sum_apply [Fintype ι] (a : ι → R) (j : κ) (y : X) :
    c.coord j (T (∑ i, a i • b i)) y = ∑ i, a i y * c.coord j (T (b i)) y := by
  simp only [map_sum, map_smul, smul_eq_mul, coe_sum, Finset.sum_apply, coe_mul, Pi.mul_apply]

private theorem exists_cover [LindelofSpace X] [Nonempty X] (σ : X → R)
    (hσ : ∀ x, ∀ᶠ y in 𝓝 x, σ x y = 1) :
    ∃ p : ℕ → X, ∀ x, ∃ n, ∀ᶠ y in 𝓝 x, σ (p n) y = 1 := by
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds_interior
    (U := fun x ↦ {y | σ x y = 1}) hσ
  have he (x : X) : ∃ u ∈ s, x ∈ interior {y | σ u y = 1} := by
    have hm : x ∈ ⋃ u ∈ s, interior {y | σ u y = 1} := by
      rw [hcov]
      exact Set.mem_univ _
    obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hm
    exact ⟨u, hu, hx⟩
  obtain ⟨p, hp⟩ := hs.exists_eq_range (by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨u, hu, _⟩ := he x
    exact ⟨u, hu⟩)
  refine ⟨p, fun x ↦ ?_⟩
  obtain ⟨u, hu, hx⟩ := he x
  rw [hp] at hu
  obtain ⟨n, rfl⟩ := hu
  exact ⟨n, mem_interior_iff_mem_nhds.mp hx⟩

private def residual (σ : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => residual σ n * (1 - σ n)

private def partialSolution (σ : ℕ → R) (w : ℕ → M) (n : ℕ) : M :=
  ∑ i ∈ Finset.range n, residual σ i • w i

private theorem map_partialSolution (σ : ℕ → R) (w : ℕ → M) (z : N)
    (hw : ∀ i, T (w i) = σ i • z) (n : ℕ) :
    T (partialSolution σ w n) = (1 - residual σ n) • z := by
  unfold partialSolution
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    rw [Finset.sum_range_succ, map_add, ih, map_smul, hw, smul_smul,
      ← add_smul, residual, mul_sub, mul_one]
    congr 1
    abel

private theorem residual_eq_zero (σ : ℕ → R) {y : X} {n m : ℕ}
    (h : σ n y = 1) (hle : n + 1 ≤ m) : residual σ m y = 0 := by
  induction m, hle using Nat.le_induction with
  | base => simp [residual, h]
  | succ m _ ih => simp [residual, ih]

private theorem partialSolution_stable (φ : M →ₗ[R] R) (σ : ℕ → R) (w : ℕ → M)
    {y : X} {n m : ℕ} (hy : σ n y = 1) (hle : n + 1 ≤ m) :
    φ (partialSolution σ w m) y = φ (partialSolution σ w (n + 1)) y := by
  induction m, hle using Nat.le_induction with
  | base => rfl
  | succ m hle ih =>
    unfold partialSolution at ih ⊢
    rw [Finset.sum_range_succ, map_add, map_smul, smul_eq_mul, coe_add, Pi.add_apply,
      coe_mul, Pi.mul_apply, residual_eq_zero σ hy hle, zero_mul, add_zero, ih]

private theorem exists_smooth_coeff (φ : M →ₗ[R] R) (σ : ℕ → R) (w : ℕ → M)
    (n : X → ℕ) (hn : ∀ x, ∀ᶠ y in 𝓝 x, σ (n x) y = 1) :
    ∃ a : R, ∀ x, ∀ᶠ y in 𝓝 x, a y = φ (partialSolution σ w (n x + 1)) y := by
  let a := fun x ↦ φ (partialSolution σ w (n x + 1)) x
  have ha (x : X) : ∀ᶠ y in 𝓝 x, a y = φ (partialSolution σ w (n x + 1)) y := by
    filter_upwards [hn x] with y hy
    rcases le_total (n x + 1) (n y + 1) with h | h
    · exact partialSolution_stable φ σ w hy h
    · exact (partialSolution_stable φ σ w (hn y).self_of_nhds h).symm
  refine ⟨⟨a, ?_⟩, ha⟩
  intro x
  exact ((φ (partialSolution σ w (n x + 1))).contMDiff x).congr_of_eventuallyEq (ha x)

include b c in
/-- On a Lindelöf space a right hand side in the image after multiplication by
functions locally equal to one around each point is already in the image. -/
theorem mem_range_of_locally_one_smul_mem_range [Finite ι] [LindelofSpace X] (z : N)
    (h : ∀ x : X, ∃ σ : R, (∀ᶠ y in 𝓝 x, σ y = 1) ∧ σ • z ∈ LinearMap.range T) :
    z ∈ LinearMap.range T := by
  classical
  let _ := Fintype.ofFinite ι
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    exact ⟨0, c.ext_elem fun _ ↦ ContMDiffMap.ext fun x ↦ isEmptyElim x⟩
  | inr hne =>
    choose σ hσ hr using h
    choose w hw using hr
    obtain ⟨p, hp⟩ := exists_cover σ hσ
    choose n hn using hp
    choose a ha using fun i ↦ exists_smooth_coeff (b.coord i) (σ ∘ p) (w ∘ p) n hn
    refine ⟨∑ i, a i • b i, c.ext_elem fun j ↦ ContMDiffMap.ext fun x ↦ ?_⟩
    let s := partialSolution (σ ∘ p) (w ∘ p) (n x + 1)
    have hs : T s = (1 - residual (σ ∘ p) (n x + 1)) • z :=
      map_partialSolution T _ _ z (fun i ↦ hw (p i)) _
    change c.coord j (T (∑ i, a i • b i)) x = c.coord j z x
    rw [coord_sum_apply b c T a]
    have he : ∑ i, a i x * c.coord j (T (b i)) x =
        ∑ i, b.repr s i x * c.coord j (T (b i)) x :=
      Finset.sum_congr rfl fun i _ ↦
        congrArg (· * c.coord j (T (b i)) x) (ha i x).self_of_nhds
    rw [he, ← coord_sum_apply b c T (fun i ↦ b.repr s i), b.sum_repr, hs, map_smul,
      smul_eq_mul, coe_mul, Pi.mul_apply, coe_sub, Pi.sub_apply,
      residual_eq_zero (σ ∘ p) (hn x).self_of_nhds le_rfl, sub_zero, coe_one, Pi.one_apply, one_mul]

/-- Suppose each point admits a multiplier equal to one nearby and a function
supported in `u` matching it on `s`. Then one smooth function supported in `u` equals one on `s`.
Near each point only finitely many terms enter the support calculation. -/
theorem exists_tsupport_subset_eq_one_of_locally [LindelofSpace X] {s u : Set X}
    (h : ∀ x : X, ∃ σ w : R, (∀ᶠ y in 𝓝 x, σ y = 1) ∧
      tsupport (⇑w) ⊆ u ∧ ∀ y ∈ s, w y = σ y) :
    ∃ a : R, tsupport (⇑a) ⊆ u ∧ ∀ x ∈ s, a x = 1 := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hempty => exact ⟨0, fun x _ ↦ isEmptyElim x, fun x _ ↦ isEmptyElim x⟩
  | inr hne =>
    choose σ w hσ hw he using h
    obtain ⟨p, hp⟩ := exists_cover σ hσ
    choose n hn using hp
    obtain ⟨a, ha⟩ := exists_smooth_coeff LinearMap.id (σ ∘ p) (w ∘ p) n hn
    refine ⟨a, ?_, ?_⟩
    · intro x hx
      by_contra hu
      suffices hz : ⇑a =ᶠ[𝓝 x] 0 from (notMem_tsupport_iff_eventuallyEq.mpr hz) hx
      have hz : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range (n x + 1), w (p i) y = 0 := by
        rw [eventually_all_finset]
        intro i _
        exact notMem_tsupport_iff_eventuallyEq.mp
          (show x ∉ tsupport (⇑(w (p i))) from fun hmem ↦ hu (hw (p i) hmem))
      filter_upwards [ha x, hz] with y hy hyw
      rw [hy, LinearMap.id_apply]
      simp only [partialSolution, coe_sum, Finset.sum_apply, smul_eq_mul, coe_mul,
        Pi.mul_apply, Pi.zero_apply, Function.comp_apply]
      exact Finset.sum_eq_zero fun i hi ↦ by rw [hyw i hi, mul_zero]
    · intro x hx
      have hsum : partialSolution (σ ∘ p) (w ∘ p) (n x + 1) x =
          partialSolution (σ ∘ p) (σ ∘ p) (n x + 1) x := by
        simp only [partialSolution, coe_sum, Finset.sum_apply, smul_eq_mul, coe_mul, Pi.mul_apply]
        exact Finset.sum_congr rfl fun i _ ↦
          congrArg (residual (σ ∘ p) i x * ·) (he (p i) x hx)
      have ht : partialSolution (σ ∘ p) (σ ∘ p) (n x + 1) =
          1 - residual (σ ∘ p) (n x + 1) := by
        simpa only [LinearMap.id_apply, smul_eq_mul, mul_one] using
          map_partialSolution (LinearMap.id : R →ₗ[R] R) (σ ∘ p) (σ ∘ p) 1
            (fun i ↦ by simp) (n x + 1)
      rw [(ha x).self_of_nhds, LinearMap.id_apply, hsum, ht, coe_sub, Pi.sub_apply,
        residual_eq_zero (σ ∘ p) (hn x).self_of_nhds le_rfl, sub_zero, coe_one, Pi.one_apply]

end ContMDiffMap
