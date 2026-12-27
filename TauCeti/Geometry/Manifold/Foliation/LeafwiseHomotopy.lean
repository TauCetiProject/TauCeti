/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.LeafwisePath
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Leafwise homotopies

A leafwise homotopy from a leafwise path `γ₀` to a leafwise path `γ₁` is a family `Ψ s`,
`s ∈ [0, 1]`, of leafwise paths with the ends of `γ₀`, jointly continuous into the manifold, with
`Ψ 0 = γ₀` and `Ψ 1 = γ₁` (`TauCeti.Foliation.IsLeafwiseHomotopy`). Leafwise homotopy is
reflexive, symmetric and transitive, and it is compatible with reversal and concatenation of paths.

## Main definitions

* `TauCeti.Foliation.IsLeafwiseHomotopy F Ψ γ₀ γ₁`: `Ψ` is a leafwise homotopy with fixed ends
  from `γ₀` to `γ₁`.

## Main results

* `TauCeti.Foliation.IsLeafwiseHomotopy.refl`, `TauCeti.Foliation.IsLeafwiseHomotopy.symm`,
  `TauCeti.Foliation.IsLeafwiseHomotopy.trans`: leafwise homotopy is an equivalence relation on
  leafwise paths.
* `TauCeti.Foliation.IsLeafwiseHomotopy.reverse`,
  `TauCeti.Foliation.IsLeafwiseHomotopy.curveConcatIcc`: reversing the paths of a leafwise
  homotopy, and concatenating the paths of two leafwise homotopies, gives a leafwise homotopy.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2,
  arXiv:math/0504095v2, p. 8.
* A. Candel, L. Conlon, *Foliations I*, AMS GSM 23 (2000), Chapter 2.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}

variable (F) in
/-- A leafwise homotopy with fixed ends from the leafwise path `γ₀` to the leafwise path `γ₁`: the
paths `Ψ s`, for `s ∈ [0, 1]`, are leafwise paths from `γ₀ 0` to `γ₀ 1`, the map `(s, t) ↦ Ψ s t`
is continuous on `[0, 1] × [0, 1]`, and `Ψ 0 = γ₀`, `Ψ 1 = γ₁` on `[0, 1]`. -/
structure IsLeafwiseHomotopy (Ψ : ℝ → ℝ → M) (γ₀ γ₁ : ℝ → M) : Prop where
  /-- A leafwise homotopy is jointly continuous on the unit square. -/
  continuousOn_uncurry : ContinuousOn (Function.uncurry Ψ) (Icc 0 1 ×ˢ Icc 0 1)
  /-- The paths of a leafwise homotopy are leafwise. -/
  isLeafwisePath : ∀ s ∈ Icc (0 : ℝ) 1, F.IsLeafwisePath (Ψ s)
  /-- The paths of a leafwise homotopy start where `γ₀` starts. -/
  apply_zero : ∀ s ∈ Icc (0 : ℝ) 1, Ψ s 0 = γ₀ 0
  /-- The paths of a leafwise homotopy end where `γ₀` ends. -/
  apply_one : ∀ s ∈ Icc (0 : ℝ) 1, Ψ s 1 = γ₀ 1
  /-- A leafwise homotopy from `γ₀` starts with `γ₀`. -/
  eqOn_zero : EqOn (Ψ 0) γ₀ (Icc 0 1)
  /-- A leafwise homotopy to `γ₁` ends with `γ₁`. -/
  eqOn_one : EqOn (Ψ 1) γ₁ (Icc 0 1)

variable {Ψ : ℝ → ℝ → M} {γ γ₀ γ₁ : ℝ → M}

/-- The constant homotopy of a leafwise path is a leafwise homotopy from the path to itself. -/
theorem IsLeafwiseHomotopy.refl (hγ : F.IsLeafwisePath γ) :
    F.IsLeafwiseHomotopy (fun _ ↦ γ) γ γ where
  continuousOn_uncurry := hγ.continuousOn.comp continuousOn_snd mapsTo_snd_prod
  isLeafwisePath _ _ := hγ
  apply_zero _ _ := rfl
  apply_one _ _ := rfl
  eqOn_zero := eqOn_refl _ _
  eqOn_one := eqOn_refl _ _

namespace IsLeafwiseHomotopy

/-- The two paths of a leafwise homotopy start at the same point. -/
theorem path_zero_eq (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) : γ₁ 0 = γ₀ 0 :=
  (hΨ.eqOn_one (left_mem_Icc.2 zero_le_one)).symm.trans
    (hΨ.apply_zero 1 (right_mem_Icc.2 zero_le_one))

/-- The two paths of a leafwise homotopy end at the same point. -/
theorem path_one_eq (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) : γ₁ 1 = γ₀ 1 :=
  (hΨ.eqOn_one (right_mem_Icc.2 zero_le_one)).symm.trans
    (hΨ.apply_one 1 (right_mem_Icc.2 zero_le_one))

/-- The path at which a leafwise homotopy starts is leafwise. -/
theorem isLeafwisePath_left (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) : F.IsLeafwisePath γ₀ :=
  (hΨ.isLeafwisePath 0 (left_mem_Icc.2 zero_le_one)).congr hΨ.eqOn_zero.symm

/-- The path at which a leafwise homotopy ends is leafwise. -/
theorem isLeafwisePath_right (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) : F.IsLeafwisePath γ₁ :=
  (hΨ.isLeafwisePath 1 (right_mem_Icc.2 zero_le_one)).congr hΨ.eqOn_one.symm

/-- A leafwise homotopy depends on the two paths it joins only through their values on `[0, 1]`. -/
theorem congr (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) {γ₀' γ₁' : ℝ → M} (h₀ : EqOn γ₀ γ₀' (Icc 0 1))
    (h₁ : EqOn γ₁ γ₁' (Icc 0 1)) : F.IsLeafwiseHomotopy Ψ γ₀' γ₁' where
  continuousOn_uncurry := hΨ.continuousOn_uncurry
  isLeafwisePath := hΨ.isLeafwisePath
  apply_zero s hs := (hΨ.apply_zero s hs).trans (h₀ (left_mem_Icc.2 zero_le_one))
  apply_one s hs := (hΨ.apply_one s hs).trans (h₀ (right_mem_Icc.2 zero_le_one))
  eqOn_zero := hΨ.eqOn_zero.trans h₀
  eqOn_one := hΨ.eqOn_one.trans h₁

/-- Running a leafwise homotopy backwards gives a leafwise homotopy in the opposite direction. -/
theorem symm (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) :
    F.IsLeafwiseHomotopy (fun s ↦ Ψ (1 - s)) γ₁ γ₀ where
  continuousOn_uncurry := hΨ.continuousOn_uncurry.comp
    ((continuousOn_const.sub continuousOn_fst).prodMk continuousOn_snd)
    fun _ hp ↦ ⟨Icc.one_sub_mem hp.1, hp.2⟩
  isLeafwisePath _ hs := hΨ.isLeafwisePath _ (Icc.one_sub_mem hs)
  apply_zero _ hs := (hΨ.apply_zero _ (Icc.one_sub_mem hs)).trans hΨ.path_zero_eq.symm
  apply_one _ hs := (hΨ.apply_one _ (Icc.one_sub_mem hs)).trans hΨ.path_one_eq.symm
  eqOn_zero _ ht := by simpa only [sub_zero] using hΨ.eqOn_one ht
  eqOn_one _ ht := by simpa only [sub_self] using hΨ.eqOn_zero ht

/-- Running two leafwise homotopies one after the other, by concatenating them in the homotopy
parameter with `TauCeti.curveConcatIcc`, gives a leafwise homotopy. -/
theorem trans {Ψ' : ℝ → ℝ → M} {γ₂ : ℝ → M} (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁)
    (hΨ' : F.IsLeafwiseHomotopy Ψ' γ₁ γ₂) :
    F.IsLeafwiseHomotopy
      (fun s t ↦ TauCeti.curveConcatIcc (fun s ↦ Ψ s t) (fun s ↦ Ψ' s t) s) γ₀ γ₂ where
  continuousOn_uncurry :=
    (ContinuousOn.curveConcatIcc (f := fun t s ↦ Ψ s t) (g := fun t s ↦ Ψ' s t)
      (hΨ.continuousOn_uncurry.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
      (hΨ'.continuousOn_uncurry.comp continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
      fun _ ht ↦ (hΨ.eqOn_one ht).trans (hΨ'.eqOn_zero ht).symm).comp
      continuous_swap.continuousOn fun _ hp ↦ ⟨hp.2, mem_univ _⟩
  isLeafwisePath s _ := by
    rcases le_or_gt s 2⁻¹ with h | h
    · simpa only [curveConcatIcc_of_le h] using
        hΨ.isLeafwisePath _ (Real.smoothTransition.mem_Icc _)
    · simpa only [curveConcatIcc_of_lt h] using
        hΨ'.isLeafwisePath _ (Real.smoothTransition.mem_Icc _)
  apply_zero s _ := by
    rcases le_or_gt s 2⁻¹ with h | h
    · rw [curveConcatIcc_of_le h, hΨ.apply_zero _ (Real.smoothTransition.mem_Icc _)]
    · rw [curveConcatIcc_of_lt h, hΨ'.apply_zero _ (Real.smoothTransition.mem_Icc _),
        hΨ.path_zero_eq]
  apply_one s _ := by
    rcases le_or_gt s 2⁻¹ with h | h
    · rw [curveConcatIcc_of_le h, hΨ.apply_one _ (Real.smoothTransition.mem_Icc _)]
    · rw [curveConcatIcc_of_lt h, hΨ'.apply_one _ (Real.smoothTransition.mem_Icc _),
        hΨ.path_one_eq]
  eqOn_zero _ ht := curveConcatIcc_zero.trans (hΨ.eqOn_zero ht)
  eqOn_one _ ht := curveConcatIcc_one.trans (hΨ'.eqOn_one ht)

/-- Reversing the paths of a leafwise homotopy gives a leafwise homotopy between the reversed
paths. -/
theorem reverse (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁) :
    F.IsLeafwiseHomotopy (fun s t ↦ Ψ s (1 - t)) (fun t ↦ γ₀ (1 - t)) fun t ↦ γ₁ (1 - t) where
  continuousOn_uncurry := hΨ.continuousOn_uncurry.comp
    (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
    fun _ hp ↦ ⟨hp.1, Icc.one_sub_mem hp.2⟩
  isLeafwisePath s hs := (hΨ.isLeafwisePath s hs).reverse
  apply_zero s hs := by simpa only [sub_zero] using hΨ.apply_one s hs
  apply_one s hs := by simpa only [sub_self] using hΨ.apply_zero s hs
  eqOn_zero _ ht := hΨ.eqOn_zero (Icc.one_sub_mem ht)
  eqOn_one _ ht := hΨ.eqOn_one (Icc.one_sub_mem ht)

/-- If the paths of a first leafwise homotopy end where the paths of a second one start, then
concatenating the paths of the two homotopies gives a leafwise homotopy between the concatenated
paths. -/
theorem curveConcatIcc {Ψ' : ℝ → ℝ → M} {γ₀' γ₁' : ℝ → M} (hΨ : F.IsLeafwiseHomotopy Ψ γ₀ γ₁)
    (hΨ' : F.IsLeafwiseHomotopy Ψ' γ₀' γ₁') (h : γ₀ 1 = γ₀' 0) :
    F.IsLeafwiseHomotopy (fun s ↦ TauCeti.curveConcatIcc (Ψ s) (Ψ' s))
      (TauCeti.curveConcatIcc γ₀ γ₀') (TauCeti.curveConcatIcc γ₁ γ₁') := by
  have hjoin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Ψ s 1 = Ψ' s 0 :=
    (hΨ.apply_one s hs).trans (h.trans (hΨ'.apply_zero s hs).symm)
  exact
    { continuousOn_uncurry := (hΨ.continuousOn_uncurry.curveConcatIcc hΨ'.continuousOn_uncurry
        hjoin).mono (prod_mono subset_rfl (subset_univ _))
      isLeafwisePath := fun s hs ↦
        (hΨ.isLeafwisePath s hs).curveConcatIcc (hΨ'.isLeafwisePath s hs) (hjoin s hs)
      apply_zero := fun s hs ↦ by rw [curveConcatIcc_zero, curveConcatIcc_zero, hΨ.apply_zero s hs]
      apply_one := fun s hs ↦ by rw [curveConcatIcc_one, curveConcatIcc_one, hΨ'.apply_one s hs]
      eqOn_zero := by rw [curveConcatIcc_congr hΨ.eqOn_zero hΨ'.eqOn_zero]; exact eqOn_refl _ _
      eqOn_one := by rw [curveConcatIcc_congr hΨ.eqOn_one hΨ'.eqOn_one]; exact eqOn_refl _ _ }

end IsLeafwiseHomotopy

end TauCeti.Foliation
