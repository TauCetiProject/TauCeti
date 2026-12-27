/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas
public import TauCeti.Geometry.Manifold.Transversality.RelativeTranslate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Simultaneous relative transverse perturbations

Let `M` and `N` be boundaryless Lindelöf manifolds over finite-dimensional real models and
`V` a finite-dimensional real normed space. Consider a countable family `f i : M → V`, a map
`j : N → V` and a nonnegative cutoff `β : M → ℝ`, all of class `C^n` with
`n ≥ max 0 (dim M + dim N - dim V) + 1`.
Assume each `f i` is transverse to `j` at every zero of `β`.

A single vector then makes all the relative translates transverse to `j`.
The displacement is the same for every member, so its size in a
finite atlas can be controlled uniformly even for an infinite family. On a compact source
one can take chart pieces covering the source and thus control the full finite-order norm.

The endpoint is transverse. Along the straight-line homotopy the maps stay close and
agree with the original maps on the zero set of the cutoff. See J. M. Lee, *Introduction
to Smooth Manifolds*, 2nd ed., Theorems 6.35 and 6.36 for the classical transversality
and homotopy theorems.
-/

public section

open Set Module MeasureTheory Measure ContMDiffMap
open scoped Manifold ContDiff

namespace TauCeti

variable {E F H G M N V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M]
  [TopologicalSpace N] [ChartedSpace G N] [LindelofSpace N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N] {ι : Type*} [Countable ι]

/-- **Simultaneous relative transversality with finite-order control.**
Suppose the countable family `f i`, the nonnegative cutoff `β` and the map `j` are `C^n` with
`n ≥ max 0 (dim M + dim N - dim V) + 1`, and each `f i` is transverse to `j` wherever `β` vanishes.
Then one parameter `p` makes every `relativeTranslate (f i) β p` transverse to `j`.
At each time in the straight-line homotopy, the bundled map
`g` agrees with the original on the zero set of `β` and differs from it by less than `ε`
in the given finite-atlas seminorm of order `k`. The chart pieces need not cover the source. -/
theorem exists_forall_isTransverseAt_relativeTranslate_finiteAtlasSeminorm_lt
    {α : Type*} [Fintype α] (c : α → M)
    (K : ∀ a, TopologicalSpace.Compacts (extChartAt I (c a)).target)
    (k : ℕ) (hk : k ≤ n) (f : ι → C^n⟮I, M; 𝓘(ℝ, V), V⟯) (β : C^n⟮I, M; ℝ⟯)
    {j : N → V} (hj : ContMDiff J 𝓘(ℝ, V) n j) (hnonneg : ∀ x, 0 ≤ β x)
    (hgood : ∀ i x, β x = 0 → IsTransverseAt I J (f i) j x)
    (hn : ((finrank ℝ E + finrank ℝ F - finrank ℝ V + 1 : ℕ) : ℕ∞ω) ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : V, (∀ i x, IsTransverseAt I J (relativeTranslate (f i) β p) j x) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : C^n⟮I, M; 𝓘(ℝ, V), V⟯,
        ⇑g = AffineMap.lineMap (⇑(f i)) (relativeTranslate (f i) β p) t ∧
        EqOn g (f i) {x | β x = 0} ∧ finiteAtlasSeminorm c K k hk (g - f i) < ε := by
  borelize V
  have hd := Measure.dense_of_ae (ae_forall_isTransverseAt_relativeTranslate
    (addHaar : Measure V) (f := fun i ↦ ⇑(f i)) (fun i ↦ (f i).contMDiff) β.contMDiff hj
    hnonneg hgood hn)
  let B := finiteAtlasSeminorm c K k hk β
  have hopen : IsOpen {p : V | B * ‖p‖ < ε} :=
    isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  obtain ⟨p, hp, hsmall⟩ := hd.exists_mem_open hopen ⟨0, by simpa using hε⟩
  refine ⟨p, hp, fun i t ht ↦ ?_⟩
  let g : C^n⟮I, M; 𝓘(ℝ, V), V⟯ := f i + β • const (t • p)
  have hg : ⇑g = relativeTranslate (f i) β (t • p) := by
    funext x
    simp only [g, ContMDiffMap.coe_add, coe_smul', Pi.add_apply, Pi.smul_apply',
      const_apply, relativeTranslate_apply]
  refine ⟨g, by rw [lineMap_relativeTranslate, hg], ?_, ?_⟩
  · rw [hg]
    exact eqOn_relativeTranslate_of_eq_zero _ fun _ h ↦ h
  · rw [add_sub_cancel_left, finiteAtlasSeminorm_smul_const, norm_smul, Real.norm_of_nonneg ht.1]
    have htp : t * ‖p‖ ≤ ‖p‖ := mul_le_of_le_one_left (norm_nonneg p) ht.2
    exact (mul_le_mul_of_nonneg_left htp (apply_nonneg _ _)).trans_lt hsmall

end TauCeti
