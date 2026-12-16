/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Order.Polynomial
public import TauCeti.Topology.Algebra.Module.InnerLimitOfSelections
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Limits of subspaces along polynomial curves

A family of subspaces can change direction without admitting enough convergent selections.
A polynomial frame of size `d` gives at least `d` independent limit vectors. For conjugate
Lie algebras this bounds the dimension of the limiting subgroup from below.
-/

public section

open Filter Set Polynomial Module Submodule
open scoped Topology

namespace TauCeti

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K] {ι κ : Type*} [Finite ι] [Finite κ] {d : ℕ}
  {V : K → Submodule K (Matrix ι κ K)}

/-- A nonzero rectangular polynomial matrix admits a power rescaling with a nonzero limit. -/
theorem exists_tendsto_inv_pow_smul_of_polynomial {f : K → Matrix ι κ K}
    (hp : ∀ i j, ∃ p : K[X], ∀ t, p.eval t = f t i j)
    (hn : ∃ t, f t ≠ 0) :
    ∃ (d : ℕ) (x : Matrix ι κ K) (i : ι) (j : κ), x i j ≠ 0 ∧
      Tendsto (fun t : K ↦ (t ^ d)⁻¹ • f t) atTop (𝓝 x) := by
  choose p he using hp
  let S := {a : ι × κ | p a.1 a.2 ≠ 0}
  have hs : S.Nonempty := by
    obtain ⟨t, ht⟩ := hn
    by_contra h
    apply ht
    ext i j
    have hz : p i j = 0 := by
      by_contra hne
      exact h ⟨(i, j), hne⟩
    rw [← he, hz, eval_zero, Matrix.zero_apply]
  obtain ⟨⟨i, j⟩, hij, hm⟩ := Set.exists_max_image S
    (fun a ↦ (p a.1 a.2).natDegree) (Set.toFinite _) hs
  let d := (p i j).natDegree
  let x := Matrix.of fun a b ↦ (p a b).coeff d
  refine ⟨d, x, i, j, leadingCoeff_ne_zero.mpr hij, ?_⟩
  refine Matrix.tendsto_iff_tendsto_apply.mpr fun a b ↦ ?_
  have hle : (p a b).natDegree ≤ d := by
    by_cases hz : p a b = 0
    · simp [hz]
    · exact hm (a, b) hz
  have ht : Tendsto (fun t : K ↦ (p a b).eval t / t ^ d) atTop (𝓝 ((p a b).coeff d)) := by
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq, coeff_natDegree]
      exact (p a b).tendsTo_atTop_div_nhds_leadingCoeff
    · rw [coeff_eq_zero_of_natDegree_lt hlt]
      have hdeg : (p a b).degree < ((X : K[X]) ^ d).degree :=
        degree_lt_degree (by rwa [natDegree_X_pow])
      simpa only [eval_pow, eval_X] using div_tendsto_atTop_zero_of_degree_lt hdeg
  simpa only [x, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, he, div_eq_mul_inv,
    mul_comm] using ht

/-- Polynomially varying independent vectors cannot lose dimension
in the inner limit obtained from convergent selections. -/
theorem le_finrank_innerLimitOfSelections_of_polynomial {f : K → Fin d → Matrix ι κ K}
    (hp : ∀ k i j, ∃ p : K[X], ∀ t, p.eval t = f t k i j)
    (hi : ∃ᶠ t in atTop, LinearIndependent K (f t))
    (hm : ∀ᶠ t in atTop, ∀ k, f t k ∈ V t) :
    d ≤ finrank K (innerLimitOfSelections atTop V) := by
  classical
  induction d generalizing V with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    obtain ⟨m, x, i, j, hx, ht⟩ := exists_tendsto_inv_pow_smul_of_polynomial (f := fun t ↦ f t 0)
      (hp 0) (hi.mono fun _ h ↦ h.ne_zero 0).exists
    let l := Matrix.entryLinearMap K K i j
    have hx' : l x ≠ 0 := by simpa only [l, Matrix.entryLinearMap_apply] using hx
    have ht' : Tendsto (fun t ↦ l ((t ^ m)⁻¹ • f t 0)) atTop (𝓝 (l x)) :=
      Matrix.tendsto_iff_tendsto_apply.mp ht i j
    have hne : ∀ᶠ t in atTop, l (f t 0) ≠ 0 := by
      filter_upwards [ht'.eventually_ne hx'] with t h
      intro he
      exact h (by rw [map_smul, he, smul_zero])
    let W := fun t ↦ V t ⊓ LinearMap.ker l
    have hlt : innerLimitOfSelections atTop W < innerLimitOfSelections atTop V := by
      refine lt_of_le_not_ge
        (Filter.Eventually.innerLimitOfSelections_mono (.of_forall fun _ ↦ inf_le_left)) ?_
      intro hle
      have hxV : x ∈ innerLimitOfSelections atTop V :=
        mem_innerLimitOfSelections_iff.mpr
          ⟨_, hm.mono fun t h ↦ (V t).smul_mem _ (h 0), ht⟩
      have hl : Continuous l := by
        change Continuous (fun a ↦ l a)
        simp only [l, Matrix.entryLinearMap_apply]
        exact continuous_id.matrix_elem i j
      have hc : IsClosed (LinearMap.ker l : Set (Matrix ι κ K)) := by
        have hk : (LinearMap.ker l : Set (Matrix ι κ K)) = l ⁻¹' {0} := by
          ext a
          simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hk]
        exact isClosed_singleton.preimage hl
      have hk : innerLimitOfSelections atTop W ≤ LinearMap.ker l :=
        hc.innerLimitOfSelections_le
          (Eventually.of_forall fun _ ↦ inf_le_right).frequently
      exact hx' (LinearMap.mem_ker.mp (hk (hle hxV)))
    let g := fun t (k : Fin d) ↦ l (f t 0) • f t k.succ - l (f t k.succ) • f t 0
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt _ (Submodule.finrank_lt_finrank_of_lt hlt)
    apply ih (f := g)
    · intro k a b
      choose p he using hp
      refine ⟨p 0 i j * p k.succ a b - p k.succ i j * p 0 a b, fun t ↦ ?_⟩
      simp only [eval_sub, eval_mul, he, g, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, l, Matrix.entryLinearMap_apply]
    · exact (hi.and_eventually hne).mono fun _ h ↦
        h.1.fin_succ_smul_sub_smul l (fun _ _ he ↦ mul_right_cancel₀ h.2 he)
    · filter_upwards [hm] with t h
      intro k
      refine ⟨(V t).sub_mem ((V t).smul_mem _ (h _)) ((V t).smul_mem _ (h _)), ?_⟩
      apply LinearMap.mem_ker.mpr
      simp [g, mul_comm]

end TauCeti
