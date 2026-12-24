/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Probability.Independence.Process.Basic
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Independent increments over disjoint windows

For a process `X` and times `a ≤ b`, the *window* of `X` over `[a, b]` is the increment process
`s ↦ X s - X a`, `s ∈ [a, b]`. Having independent increments says that the increments
`X (t (i + 1)) - X (t i)` over consecutive intervals of a grid are independent. This file upgrades
the increments to the whole windows: for a monotone grid `t`, the windows of `X` over the intervals
`[t i, t (i + 1)]` are mutually independent random paths
(`ProbabilityTheory.HasIndepIncrements.iIndepFun_window`). Consequently, a process whose
increments over `[a, b]` are almost surely measurable functions of the window of `X` over
`[a, b]` again has independent increments
(`ProbabilityTheory.HasIndepIncrements.of_ae_sub_eq_window`).

This lets path functionals inherit independent increments. For instance, the increment over
`[a, b]` of the sum of the jumps of a càdlàg path with sizes in a given set, or of what remains
after removing these jumps, is a function of the window over `[a, b]`; taking values in a product
handles such a pair of processes jointly.

No initial value `X 0 = 0` and no stationarity are needed: windows do not involve the value of
the process at the start of time.

The proof sorts the finitely many times involved into one monotone grid, writes each coordinate
of a window as a telescoping sum of grid increments, and groups the grid increments into disjoint
blocks (`ProbabilityTheory.iIndepFun.iIndep_blockSigma`); Mathlib's
`ProbabilityTheory.iIndepFun.iIndepFun_process` passes from finite-dimensional vectors to the
whole windows.

## Main results

* `ProbabilityTheory.HasIndepIncrements.iIndepFun_window`: the windows of a process with
  independent increments over consecutive intervals of a monotone grid are mutually independent.
* `ProbabilityTheory.HasIndepIncrements.of_ae_sub_eq_window`: a process whose increments are
  almost surely measurable functions of the windows of a process with independent increments
  has independent increments.
-/

public section

open MeasureTheory Set TauCeti.Probability
open scoped Finset

namespace ProbabilityTheory

attribute [local instance] TauCeti.measurableAdd₂_of_measurableSub₂

variable {T Ω E : Type*} [LinearOrder T] [MeasurableSpace Ω] [MeasurableSpace E]
  [AddCommGroup E] [MeasurableSub₂ E] {P : Measure Ω} {X : T → Ω → E}

/-- Finite-dimensional form of `HasIndepIncrements.iIndepFun_window`: finitely many coordinates
of the windows over the intervals of a monotone grid form independent vectors. -/
private theorem HasIndepIncrements.iIndepFun_finset_window (hX : HasIndepIncrements X P)
    (hm : ∀ t, Measurable (X t)) {n : ℕ} {t : Fin (n + 1) → T} (ht : Monotone t)
    (J : Fin n → Finset T) (hJ : ∀ i, ∀ j ∈ J i, t i.castSucc ≤ j ∧ j ≤ t i.succ) :
    iIndepFun (fun i ω (j : J i) ↦ X j ω - X (t i.castSucc) ω) P := by
  classical
  -- Sort the grid points and all window coordinates into one monotone sequence `τ`.
  let F : Finset T := Finset.univ.image t ∪ Finset.univ.biUnion J
  have htF (k : Fin (n + 1)) : t k ∈ F :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ k))
  have hJF (i : Fin n) (j : T) (hj : j ∈ J i) : j ∈ F :=
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hj⟩)
  obtain ⟨τ, hτ, hτs, -, hτF, -, -⟩ := F.exists_strictMonoOn_Iic_surj ⟨t 0, htF 0⟩
  have hex (x : T) (hx : x ∈ F) : ∃ k ∈ Iic (#F - 1), τ k = x := hτF.superset (Finset.mem_coe.2 hx)
  choose! idx hidx_le hidx using hex
  -- The position of a point of `F` in the sequence is monotone in the point.
  have hidx_mono {x y : T} (hx : x ∈ F) (hy : y ∈ F) (hxy : x ≤ y) : idx x ≤ idx y := by
    by_contra! h
    have hlt := hτs (hidx_le y hy) (hidx_le x hx) h
    rw [hidx y hy, hidx x hx] at hlt
    exact hlt.not_ge hxy
  -- The increments of `X` along `τ` are independent, and so are their disjoint blocks.
  let D : ℕ → Ω → E := fun k ω ↦ X (τ (k + 1)) ω - X (τ k) ω
  have hD : iIndepFun D P := hX.nat hτ
  let B : Fin n → Set ℕ := fun i ↦ Set.Ico (idx (t i.castSucc)) (idx (t i.succ))
  have hB : Pairwise (Function.onFun Disjoint B) := by
    apply Pairwise.of_lt
    intro i i' hii'
    have h := hidx_mono (htF _) (htF _) (ht (Fin.succ_le_castSucc_iff.mpr hii'))
    exact Set.disjoint_left.2 fun k hk hk' ↦ by
      simp only [B, Set.mem_Ico] at hk hk'
      omega
  have hblock := hD.iIndep_blockSigma (fun _ _ _ ↦ (hm _).sub (hm _)) hB
  refine iIndep_of_iIndep_of_le hblock fun i ↦ Measurable.comap_le ?_
  let : MeasurableSpace Ω := blockSigma D (B i)
  refine Measurable.of_eval fun j ↦ ?_
  -- Each window coordinate telescopes into the block of grid increments of its window.
  obtain ⟨hj₁, hj₂⟩ := hJ i j j.property
  have hjF := hJF i j j.property
  have ha := hidx_mono (htF _) hjF hj₁
  have hb := hidx_mono hjF (htF _) hj₂
  have hsum : (fun ω ↦ X j ω - X (t i.castSucc) ω) =
      fun ω ↦ ∑ k ∈ Finset.Ico (idx (t i.castSucc)) (idx j), D k ω := by
    funext ω
    rw [Finset.sum_Ico_sub (fun k ↦ X (τ k) ω) ha, hidx _ hjF, hidx _ (htF _)]
  rw [hsum]
  refine Finset.measurable_sum _ fun k hk ↦ measurable_blockSigma_of_mem ?_
  simp only [Finset.mem_Ico] at hk
  simp only [B, Set.mem_Ico]
  omega

/-- The windows `s ↦ X s - X (t i)`, `s ∈ [t i, t (i + 1)]`, of a process with independent
increments over the consecutive intervals of a monotone grid `t` are mutually independent. -/
theorem HasIndepIncrements.iIndepFun_window (hX : HasIndepIncrements X P)
    (hm : ∀ t, Measurable (X t)) {n : ℕ} {t : Fin (n + 1) → T} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω (s : Icc (t i.castSucc) (t i.succ)) ↦
      X s ω - X (t i.castSucc) ω) P := by
  classical
  refine iIndepFun.iIndepFun_process (fun _ _ ↦ (hm _).sub (hm _)) fun I J ↦ ?_
  -- Collect the chosen coordinates of each window as a finite set of times.
  let J' : Fin n → Finset T := fun i ↦
    if h : i ∈ I then (J ⟨i, h⟩).image Subtype.val else ∅
  have hJ' (i : Fin n) (j : T) (hj : j ∈ J' i) : t i.castSucc ≤ j ∧ j ≤ t i.succ := by
    simp only [J'] at hj
    split_ifs at hj
    · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
      exact s.property
    · simp at hj
  have hmem (i : I) (j : J i) : j.val.val ∈ J' i := by
    simp only [J', dite_eq_left i.property]
    exact Finset.mem_image_of_mem _ j.property
  have h := (hX.iIndepFun_finset_window hm ht J' hJ').precomp
    (g := (Subtype.val : I → Fin n)) Subtype.val_injective
  exact h.comp (fun i z j ↦ z ⟨_, hmem i j⟩)
    fun i ↦ measurable_pi_iff.2 fun j ↦ measurable_pi_apply _

/-- If every increment `Y b - Y a` of a process `Y` is almost surely a measurable function of the
window `s ↦ X s - X a`, `s ∈ [a, b]`, of a process `X` with independent increments, then `Y` has
independent increments. -/
theorem HasIndepIncrements.of_ae_sub_eq_window {F : Type*} [MeasurableSpace F] [Sub F]
    {Y : T → Ω → F} (hX : HasIndepIncrements X P) (hm : ∀ t, Measurable (X t))
    (f : ∀ a b : T, (Icc a b → E) → F) (hf : ∀ a b, a ≤ b → Measurable (f a b))
    (hY : ∀ a b, a ≤ b →
      (fun ω ↦ Y b ω - Y a ω) =ᵐ[P] fun ω ↦ f a b fun s ↦ X s ω - X a ω) :
    HasIndepIncrements Y P := fun _ _ ht ↦
  ((hX.iIndepFun_window hm ht).comp (fun _ ↦ f _ _) fun i ↦
    hf _ _ (ht (Fin.castSucc_le_succ i))).congr fun i ↦
    (hY _ _ (ht (Fin.castSucc_le_succ i))).symm

end ProbabilityTheory
