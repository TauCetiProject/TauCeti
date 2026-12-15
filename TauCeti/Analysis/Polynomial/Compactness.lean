/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.Path
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Compactness of polynomial paths from finitely many samples

A common compact set for the samples at times zero through the degree
bound suffices. The limit remains a polynomial. The evaluation points
may vary along the convergent subsequence.
-/

public section

open Set Polynomial Filter
open scoped Topology

namespace TauCeti.Polynomial.IsPolynomialPath

variable {J : Type*} {d : ℕ} {P : ℝ → J → ℝ}

private noncomputable def interpolate (d : ℕ) (f : Fin (d + 1) → J → ℝ) (j : J) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (fun i ↦ (i.val : ℝ)) (fun i ↦ f i j)

private theorem inj_nat :
    InjOn (fun i : Fin (d + 1) ↦ (i.val : ℝ)) ↑(Finset.univ : Finset (Fin (d + 1))) :=
  (Function.Injective.comp (Nat.cast_injective (R := ℝ)) Fin.val_injective).injOn

private theorem eval_interpolate (hp : IsPolynomialPath d P) (j : J) (t : ℝ) :
    (interpolate d (fun i ↦ P i.val) j).eval t = P t j := by
  obtain ⟨p, hdeg, he⟩ := isPolynomialPath_iff.mp hp j
  have h : p.degree < ↑(Finset.univ : Finset (Fin (d + 1))).card :=
    degree_le_natDegree.trans_lt (by
      rw [Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.lt_succ_of_le hdeg)
  unfold interpolate
  simp only [← he]
  exact congrArg (eval t) (Lagrange.eq_interpolate inj_nat h).symm

private theorem interpolate_degree (f : Fin (d + 1) → J → ℝ) (j : J) :
    (interpolate d f j).natDegree ≤ d := by
  have h := Lagrange.degree_interpolate_lt (fun i ↦ f i j) inj_nat
  rw [Finset.card_univ, Fintype.card_fin] at h
  by_cases he : interpolate d f j = 0
  · simp [he]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr h)

private theorem tendsto_interpolate {f : ℕ → Fin (d + 1) → J → ℝ} {g : Fin (d + 1) → J → ℝ}
    (hf : Tendsto f atTop (𝓝 g)) {t : ℕ → ℝ} {u : ℝ} (ht : Tendsto t atTop (𝓝 u))
    (j : J) :
    Tendsto (fun n ↦ (interpolate d (f n) j).eval (t n)) atTop
      (𝓝 ((interpolate d g j).eval u)) := by
  simp only [interpolate, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j
  have hb := (Lagrange.basis Finset.univ (fun k ↦ (k.val : ℝ)) i).continuous
  exact hi.mul (hb.continuousAt.tendsto.comp ht)

variable {K : Set (J → ℝ)}

/-- Convergence at moving arguments from compactness of the samples. -/
theorem exists_tendsto_subseq [Countable J] {P : ℕ → ℝ → J → ℝ}
    (hp : ∀ᶠ i in atTop, IsPolynomialPath d (P i))
    (hk : IsCompact K) (hs : ∃ᶠ i in atTop, ∀ j : ℕ, j ≤ d → P i j ∈ K) :
    ∃ (φ : ℕ → ℕ) (Q : ℝ → J → ℝ), StrictMono φ ∧ IsPolynomialPath d Q ∧
      ∀ {t : ℕ → ℝ} {u : ℝ}, Tendsto t atTop (𝓝 u) →
        Tendsto (fun i ↦ P (φ i) (t i)) atTop (𝓝 (Q u)) := by
  let f : ℕ → Fin (d + 1) → J → ℝ := fun i j ↦ P i j.val
  have hc := isCompact_univ_pi (fun _ : Fin (d + 1) ↦ hk)
  have hv : ∃ᶠ i in atTop, f i ∈ univ.pi (fun _ ↦ K) :=
    hs.mono fun i hi j _ ↦ hi j.val (Nat.le_of_lt_succ j.isLt)
  obtain ⟨g, _, φ, hφ, hg⟩ := hc.tendsto_subseq' hv
  refine ⟨φ, fun t j ↦ (interpolate d g j).eval t, hφ,
    isPolynomialPath_iff.mpr fun j ↦ ⟨_, interpolate_degree g j, fun _ ↦ rfl⟩, ?_⟩
  intro t u ht
  refine tendsto_pi_nhds.mpr fun j ↦ ?_
  exact (tendsto_interpolate hg ht j).congr'
    ((hφ.tendsto_atTop.eventually hp).mono fun _ hi ↦ eval_interpolate hi j _)

variable [Fintype J]

/-- There is a positive integer `N` such that every path with the given sample
bounds satisfies the `ε` estimate at time `1/N`. -/
theorem exists_inv_scale (d : ℕ) (hk : Bornology.IsBounded K) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ P : ℝ → J → ℝ, IsPolynomialPath d P →
      (∀ j : ℕ, j ≤ d → P j ∈ K) → dist (P (N : ℝ)⁻¹) (P 0) < ε := by
  by_contra! h
  choose P hp hK he using fun i ↦ h (i + 1) (Nat.succ_pos i)
  obtain ⟨φ, Q, hφ, -, ht⟩ := exists_tendsto_subseq (.of_forall hp)
    hk.isCompact_closure
    (Eventually.frequently (.of_forall fun i j hj ↦ subset_closure (hK i j hj)))
  have h0 : Tendsto (fun i ↦ ((φ i + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have hd := (ht h0).dist (ht (u := 0) tendsto_const_nhds)
  have := ge_of_tendsto hd (.of_forall fun i ↦ he (φ i))
  exact hε.not_ge (by simpa using this)

end TauCeti.Polynomial.IsPolynomialPath
