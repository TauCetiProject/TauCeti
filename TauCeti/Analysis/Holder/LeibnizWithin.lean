/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Hölder bounds for bilinear products within a set

This file proves the Leibniz rule for Hölder bounds of derivatives taken within a set with unique
derivatives, such as the relative balls `Set.range I ∩ Metric.ball z r` of a model with corners.
If all derivatives within `s` of two maps through order `k` are bounded and `α`-Hölder on `s`,
then the `k`-th derivative within `s` of their pointwise bilinear product `B (f x) (g x)` is
`α`-Hölder on `s` (`ContinuousLinearMap.exists_holderOnWith_iteratedFDerivWithin_comp₂`). On a
bounded convex set and for `α ≤ 1`, the lower-order hypotheses follow from a Hölder bound on the
top derivative (`exists_bound_holderOnWith_iteratedFDerivWithin_of_le`), by the mean value
inequality; together these give
`ContinuousLinearMap.exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex`.

The open-set version with derivatives `iteratedFDeriv` is
`ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp₂`.
-/

public section

open Set
open scoped NNReal

universe uE uF uG uK w

namespace TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {α : ℝ≥0}

section Transfer

variable {F F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {f : E → F}

/-- A Hölder bound on the derivative within `s` of order `j` transfers to the derivative of order
`j` within `s` of the composition with a continuous linear equivalence. -/
private theorem exists_holderOnWith_iteratedFDerivWithin_comp_left (L : F ≃L[ℝ] F₂) {j : ℕ}
    (hs : UniqueDiffOn ℝ s) {H : ℝ≥0} (h : HolderOnWith H α (iteratedFDerivWithin ℝ j f s) s) :
    ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j (L ∘ f) s) s := by
  let Λ := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j ↦ E) F F₂
    (L : F →L[ℝ] F₂)
  exact ⟨‖Λ‖₊ * H, (Λ.lipschitzWith.comp_holderOnWith h).congr fun x hx ↦
    (L.iteratedFDerivWithin_comp_left f hs hx j).symm⟩

/-- A Hölder bound on the derivative of order `j + 1` within `s` is a Hölder bound on the
derivative of order `j` within `s` of the derivative within `s`, and conversely. -/
private theorem holderOnWith_iteratedFDerivWithin_fderivWithin_iff (hs : UniqueDiffOn ℝ s)
    {j : ℕ} {H : ℝ≥0} :
    HolderOnWith H α (iteratedFDerivWithin ℝ j (fderivWithin ℝ f s) s) s ↔
      HolderOnWith H α (iteratedFDerivWithin ℝ (j + 1) f s) s := by
  let e := continuousMultilinearCurryRightEquiv' ℝ j E F
  constructor
  · intro h
    exact (e.symm.isometry.comp_holderOnWith h).congr fun x hx ↦
      (iteratedFDerivWithin_succ_eq_comp_right hs hx).symm
  · intro h
    refine (e.isometry.comp_holderOnWith h).congr fun x hx ↦ ?_
    simp only [Function.comp_apply, iteratedFDerivWithin_succ_eq_comp_right hs hx]
    exact LinearIsometryEquiv.apply_symm_apply e _

/-- A Hölder bound on the derivative of order zero within `s` is a Hölder bound on the map. -/
private theorem holderOnWith_iteratedFDerivWithin_zero_iff {H : ℝ≥0} :
    HolderOnWith H α (iteratedFDerivWithin ℝ 0 f s) s ↔ HolderOnWith H α f s := by
  rw [iteratedFDerivWithin_zero_eq_comp]
  let e := continuousMultilinearCurryFin0 ℝ E F
  refine ⟨fun h ↦ ?_, fun h ↦ e.symm.isometry.comp_holderOnWith h⟩
  simpa [e, Function.comp_def] using e.isometry.comp_holderOnWith h

/-- Composing with the inverse of a linear isometry equivalence of the values preserves
smoothness on `s` and the bounds and Hölder bounds on `s` of the derivatives within `s`. -/
private theorem jet_comp_linearIsometryEquiv_symm {H H' : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [NormedAddCommGroup H'] [NormedSpace ℝ H'] (hs : UniqueDiffOn ℝ s)
    (e : H' ≃ₗᵢ[ℝ] H) {k : ℕ} {φ : E → H} (hφ : ContDiffOn ℝ k φ s)
    (hb : ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j φ s x‖ ≤ M)
    (hH : ∀ j ≤ k, ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j φ s) s) :
    ContDiffOn ℝ k (e.symm ∘ φ) s ∧
      (∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (e.symm ∘ φ) s x‖ ≤ M) ∧
      ∀ j ≤ k, ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j (e.symm ∘ φ) s) s :=
  ⟨e.symm.contDiff.comp_contDiffOn hφ,
    fun j hj ↦ (hb j hj).imp fun M hM x hx ↦ by
      rw [e.symm.norm_iteratedFDerivWithin_comp_left φ hs hx]
      exact hM x hx,
    fun j hj ↦ let ⟨_, hC⟩ := hH j hj
      exists_holderOnWith_iteratedFDerivWithin_comp_left e.symm.toContinuousLinearEquiv hs hC⟩

end Transfer

/-- On a bounded convex set with unique derivatives, a Hölder bound on the top derivative within
the set of a `C^k` map bounds all its derivatives within the set through order `k`, and for
`α ≤ 1` each of them is `α`-Hölder on the set, by the mean value inequality. -/
theorem exists_bound_holderOnWith_iteratedFDerivWithin_of_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {k : ℕ} {H : ℝ≥0} (hs : UniqueDiffOn ℝ s) (hconv : Convex ℝ s)
    (hbdd : Bornology.IsBounded s) (hα : α ≤ 1) (hf : ContDiffOn ℝ k f s)
    (hH : HolderOnWith H α (iteratedFDerivWithin ℝ k f s) s) :
    ∀ j ≤ k, (∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M) ∧
      ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j f s) s := by
  have key : ∀ d j, j + d = k → (∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M) ∧
      ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j f s) s := by
    intro d
    induction d with
    | zero =>
      rintro j rfl
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hH.isBounded_image hbdd)
      exact ⟨⟨M, fun x hx ↦ hM _ ⟨x, hx, rfl⟩⟩, H, hH⟩
    | succ d ih =>
      intro j hj
      obtain ⟨⟨M, hM⟩, -⟩ := ih (j + 1) (by omega)
      have hjk : (j : WithTop ℕ∞) < k := by exact_mod_cast (by omega : j < k)
      have hlip : LipschitzOnWith M.toNNReal (iteratedFDerivWithin ℝ j f s) s :=
        hconv.lipschitzOnWith_of_nnNorm_fderivWithin_le
          (hf.differentiableOn_iteratedFDerivWithin hjk hs) fun x hx ↦ by
            rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderivWithin_iteratedFDerivWithin]
            exact (hM x hx).trans (Real.le_coe_toNNReal M)
      obtain ⟨M', hM'⟩ := isBounded_iff_forall_norm_le.1 (hlip.holderOnWith.isBounded_image hbdd)
      refine ⟨⟨M', fun x hx ↦ hM' _ ⟨x, hx, rfl⟩⟩, _, hlip.holderOnWith_of_norm_le
        (M := M'.toNNReal) (fun x hx ↦ ?_) hα⟩
      exact (hM' _ ⟨x, hx, rfl⟩).trans (Real.le_coe_toNNReal M')
  exact fun j hj ↦ key (k - j) j (by omega)

end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {α : ℝ≥0}

/-- The Leibniz Hölder bound within a set, for spaces of values in a common universe. -/
private theorem exists_holderOnWith_iteratedFDerivWithin_comp₂_aux (hs : UniqueDiffOn ℝ s)
    (k : ℕ) {F G K : Type (max uE w)} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (B : F →L[ℝ] G →L[ℝ] K) {f : E → F} {g : E → G}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s)
    (hfb : ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ M)
    (hfH : ∀ j ≤ k, ∃ H, HolderOnWith H α (iteratedFDerivWithin ℝ j f s) s)
    (hgH : ∀ j ≤ k, ∃ H, HolderOnWith H α (iteratedFDerivWithin ℝ j g s) s) :
    ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ k (fun x ↦ B (f x) (g x)) s) s := by
  induction k generalizing F G K with
  | zero =>
    obtain ⟨Mf, hMf⟩ := hfb 0 le_rfl
    obtain ⟨Mg, hMg⟩ := hgb 0 le_rfl
    obtain ⟨Hf, hHf⟩ := hfH 0 le_rfl
    obtain ⟨Hg, hHg⟩ := hgH 0 le_rfl
    simp only [norm_iteratedFDerivWithin_zero] at hMf hMg
    rw [holderOnWith_iteratedFDerivWithin_zero_iff] at hHf hHg
    exact ⟨_, holderOnWith_iteratedFDerivWithin_zero_iff.2 (B.holderOnWith_comp₂ hHf hHg
      (Mf := Mf.toNNReal) (Mg := Mg.toNNReal) (fun x hx ↦ (hMf x hx).trans (Real.le_coe_toNNReal _))
      fun x hx ↦ (hMg x hx).trans (Real.le_coe_toNNReal _))⟩
  | succ k ih =>
    have hk : (k : WithTop ℕ∞) + 1 ≤ (k + 1 : ℕ) := by simp
    have hf' : ContDiffOn ℝ k (fderivWithin ℝ f s) s := hf.fderivWithin hs hk
    have hg' : ContDiffOn ℝ k (fderivWithin ℝ g s) s := hg.fderivWithin hs hk
    have hf₀ : ContDiffOn ℝ k f s := hf.of_le (by simp)
    have hg₀ : ContDiffOn ℝ k g s := hg.of_le (by simp)
    have hb' {H : Type (max uE w)} [NormedAddCommGroup H] [NormedSpace ℝ H] {φ : E → H}
        (hφ : ∀ j ≤ k + 1, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j φ s x‖ ≤ M) :
        ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j (fderivWithin ℝ φ s) s x‖ ≤ M :=
      fun j hj ↦ (hφ (j + 1) (by omega)).imp fun M hM x hx ↦ by
        rw [norm_iteratedFDerivWithin_fderivWithin hs hx]
        exact hM x hx
    have hH' {H : Type (max uE w)} [NormedAddCommGroup H] [NormedSpace ℝ H] {φ : E → H}
        (hφ : ∀ j ≤ k + 1, ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j φ s) s) :
        ∀ j ≤ k, ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ j (fderivWithin ℝ φ s) s) s :=
      fun j hj ↦ (hφ (j + 1) (by omega)).imp fun C hC ↦
        (holderOnWith_iteratedFDerivWithin_fderivWithin_iff hs).2 hC
    obtain ⟨CR, hR⟩ := ih (B.precompR E) hf₀ hg' (fun j hj ↦ hfb j (by omega)) (hb' hgb)
      (fun j hj ↦ hfH j (by omega)) (hH' hgH)
    obtain ⟨CL, hL⟩ := ih (B.precompL E) hf' hg₀ (hb' hfb) (fun j hj ↦ hgb j (by omega))
      (hH' hfH) (fun j hj ↦ hgH j (by omega))
    have hRd : ContDiffOn ℝ k (fun x ↦ B.precompR E (f x) (fderivWithin ℝ g s x)) s :=
      (B.precompR E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf₀ hg'
    have hLd : ContDiffOn ℝ k (fun x ↦ B.precompL E (fderivWithin ℝ f s x) (g x)) s :=
      (B.precompL E).isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf' hg₀
    refine ⟨CR + CL, (holderOnWith_iteratedFDerivWithin_fderivWithin_iff hs).1
      ((hR.add hL).congr fun x hx ↦ ?_)⟩
    rw [iteratedFDerivWithin_congr (fun y hy ↦ B.fderivWithin_of_bilinear
        (hf.differentiableOn (by simp) y hy) (hg.differentiableOn (by simp) y hy) (hs y hy)) hx,
      fun_iteratedFDerivWithin_add_apply (hRd x hx) (hLd x hx) hs hx]
    rfl

/-- **Leibniz rule for Hölder bounds within a set.** If all derivatives within a set `s` with
unique derivatives of `f` and `g` through order `k` are bounded and `α`-Hölder on `s`, then the
`k`-th derivative within `s` of the bilinear product `x ↦ B (f x) (g x)` is `α`-Hölder on `s`. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp₂ {F : Type uF} {G : Type uG} {K : Type uK}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : F →L[ℝ] G →L[ℝ] K) (hs : UniqueDiffOn ℝ s)
    {k : ℕ} {f : E → F} {g : E → G} (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s)
    (hfb : ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j f s x‖ ≤ M)
    (hgb : ∀ j ≤ k, ∃ M : ℝ, ∀ x ∈ s, ‖iteratedFDerivWithin ℝ j g s x‖ ≤ M)
    (hfH : ∀ j ≤ k, ∃ H, HolderOnWith H α (iteratedFDerivWithin ℝ j f s) s)
    (hgH : ∀ j ≤ k, ∃ H, HolderOnWith H α (iteratedFDerivWithin ℝ j g s) s) :
    ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ k (fun x ↦ B (f x) (g x)) s) s := by
  -- Lift the spaces of values to a common universe containing the source, and transfer.
  let a : ULift.{max uE uG uK, uF} F ≃ₗᵢ[ℝ] F := LinearIsometryEquiv.ulift ℝ F
  let b : ULift.{max uE uF uK, uG} G ≃ₗᵢ[ℝ] G := LinearIsometryEquiv.ulift ℝ G
  let c : ULift.{max uE uF uG, uK} K ≃ₗᵢ[ℝ] K := LinearIsometryEquiv.ulift ℝ K
  let Bu₀ := ((B.comp (a : ULift.{max uE uG uK, uF} F →L[ℝ] F)).flip.comp
    (b : ULift.{max uE uF uK, uG} G →L[ℝ] G)).flip
  let Bu := compL ℝ (ULift.{max uE uG uK, uF} F) (ULift.{max uE uF uK, uG} G →L[ℝ] K)
    (ULift.{max uE uF uK, uG} G →L[ℝ] ULift.{max uE uF uG, uK} K)
    (compL ℝ (ULift.{max uE uF uK, uG} G) K (ULift.{max uE uF uG, uK} K)
      (c.symm : K →L[ℝ] ULift.{max uE uF uG, uK} K)) Bu₀
  have hBu : (fun x ↦ Bu (a.symm (f x)) (b.symm (g x))) = c.symm ∘ fun x ↦ B (f x) (g x) := by
    ext x
    simp [Bu, Bu₀]
  obtain ⟨hfu, hfub, hfuH⟩ := jet_comp_linearIsometryEquiv_symm hs a hf hfb hfH
  obtain ⟨hgu, hgub, hguH⟩ := jet_comp_linearIsometryEquiv_symm hs b hg hgb hgH
  obtain ⟨C, hC⟩ := exists_holderOnWith_iteratedFDerivWithin_comp₂_aux.{uE, max uF uG uK} hs k
    Bu hfu hgu hfub hgub hfuH hguH
  have hC' : HolderOnWith C α (iteratedFDerivWithin ℝ k (c.symm ∘ fun x ↦ B (f x) (g x)) s) s :=
    hBu ▸ hC
  obtain ⟨C', hC''⟩ := exists_holderOnWith_iteratedFDerivWithin_comp_left
    c.toContinuousLinearEquiv hs hC'
  refine ⟨C', hC''.congr fun x _ ↦ ?_⟩
  congr 1

/-- **Leibniz rule for Hölder bounds on a bounded convex set.** For `α ≤ 1`, if `f` and `g` are
`C^k` on a bounded convex set `s` with unique derivatives and their `k`-th derivatives within `s`
are `α`-Hölder on `s`, so is the `k`-th derivative within `s` of `x ↦ B (f x) (g x)`. -/
theorem exists_holderOnWith_iteratedFDerivWithin_comp₂_of_convex {F : Type uF} {G : Type uG}
    {K : Type uK} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K] (B : F →L[ℝ] G →L[ℝ] K)
    (hs : UniqueDiffOn ℝ s) (hconv : Convex ℝ s) (hbdd : Bornology.IsBounded s) (hα : α ≤ 1)
    {k : ℕ} {f : E → F} {g : E → G} {Hf Hg : ℝ≥0} (hf : ContDiffOn ℝ k f s)
    (hg : ContDiffOn ℝ k g s) (hfH : HolderOnWith Hf α (iteratedFDerivWithin ℝ k f s) s)
    (hgH : HolderOnWith Hg α (iteratedFDerivWithin ℝ k g s) s) :
    ∃ C, HolderOnWith C α (iteratedFDerivWithin ℝ k (fun x ↦ B (f x) (g x)) s) s := by
  have hf' := exists_bound_holderOnWith_iteratedFDerivWithin_of_le hs hconv hbdd hα hf hfH
  have hg' := exists_bound_holderOnWith_iteratedFDerivWithin_of_le hs hconv hbdd hα hg hgH
  exact B.exists_holderOnWith_iteratedFDerivWithin_comp₂ hs hf hg (fun j hj ↦ (hf' j hj).left)
    (fun j hj ↦ (hg' j hj).left) (fun j hj ↦ (hf' j hj).right) fun j hj ↦ (hg' j hj).right

end ContinuousLinearMap
