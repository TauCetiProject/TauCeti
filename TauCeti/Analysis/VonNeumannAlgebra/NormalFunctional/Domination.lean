/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.NormalFunctional
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Analysis.InnerProductSpace.Positive.Monotone

/-!
# Local domination of normal functionals

Every nonzero positive operator in a concrete von Neumann algebra dominates a nonzero
positive operator on whose order interval a normal functional is bounded above in real
part by a multiple of a vector functional. The intermediate comparison works with any
normal functional which is strictly positive in real part at the original operator.
-/

public section

open Filter Topology Set
open scoped InnerProductSpace ComplexOrder
open ContinuousLinearMap (toPointwiseConvergenceCLM)

universe u

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- An order bounded above, nonempty set in a von Neumann algebra has a maximal element
if it contains limits of its increasing strongly convergent nets. -/
theorem exists_maximal_of_monotone_stronglyClosed
    {s : Set M.toStarSubalgebra} (hs : s.Nonempty) (hb : BddAbove s)
    (hc : ∀ (ι : Type u) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
      (x : ι → M.toStarSubalgebra) (y : M.toStarSubalgebra), (∀ i, x i ∈ s) → Monotone x →
      Tendsto (fun i ↦ toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (x i : H →L[ℂ] H))
        atTop (𝓝 (toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (y : H →L[ℂ] H))) →
      y ∈ s) :
    ∃ a, Maximal (· ∈ s) a := by
  obtain ⟨x, hx⟩ := hs
  refine (zorn_le_nonempty₀ s ?_ x hx).imp fun _ h ↦ h.2
  intro c hcs hchain y hy
  let := hchain.directedOn.isDirectedOrder
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let f : c → H →L[ℂ] H := fun i ↦ (i.val : H →L[ℂ] H)
  have hf : Monotone f := fun _ _ h ↦ h
  obtain ⟨b, hb⟩ := hb
  have hbd : BddAbove (range f) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hb (hcs i.property)
  have hlim := ContinuousLinearMap.tendsto_toPointwiseConvergenceCLM_ciSup hf hbd
  obtain ⟨T, hT, heq⟩ := M.isClosed_image_toPointwiseConvergenceCLM.mem_of_tendsto hlim
    (.of_forall fun i ↦ ⟨f i, i.val.property, rfl⟩)
  have hmem : (⨆ i, f i) ∈ M := ContinuousLinearMap.toPointwiseConvergenceCLM_injective heq ▸ hT
  refine ⟨⟨_, hmem⟩, hc c Subtype.val _ (fun i ↦ hcs i.property) (Subtype.val_monotone _) hlim,
    fun z hz ↦ ?_⟩
  exact (hf.directed_le.isLUB_ciSup hbd).1 (mem_range_self (⟨z, hz⟩ : c))

variable {φ ψ : M.toStarSubalgebra →ₗ[ℂ] ℂ}

/-- On a nontrivial subinterval of the positive interval below `t`, the real part of a
normal functional is dominated by a positive multiple of that of any normal functional
strictly positive in real part at `t`. -/
theorem IsNormalFunctional.exists_le_mul_re_on_Icc
    (hφ : M.IsNormalFunctional φ) (hψ : M.IsNormalFunctional ψ)
    {t : M.toStarSubalgebra} (ht : 0 ≤ t) (hψt : 0 < (ψ t).re) :
    ∃ b : M.toStarSubalgebra, 0 < b ∧ b ≤ t ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Icc 0 b, (φ x).re ≤ r * (ψ x).re := by
  obtain ⟨r, hr⟩ := exists_gt (max 0 ((φ t).re / (ψ t).re))
  have hr₀ := (max_lt_iff.mp hr).1
  have hr₁ := (div_lt_iff₀ hψt).mp (max_lt_iff.mp hr).2
  let s : Set M.toStarSubalgebra := {a | 0 ≤ a ∧ a ≤ t ∧ r * (ψ a).re ≤ (φ a).re}
  have hs : (0 : M.toStarSubalgebra) ∈ s := by simp [s, ht]
  suffices ∃ a, Maximal (· ∈ s) a by
    obtain ⟨a, ⟨ha, hat, ha'⟩, hmax⟩ := this
    have hne : a ≠ t := by
      rintro rfl
      exact hr₁.not_ge ha'
    refine ⟨t - a, sub_pos.mpr (lt_of_le_of_ne hat hne), sub_le_self _ ha, r, hr₀, ?_⟩
    intro x hx
    by_contra! h
    have hax : a + x ∈ s := by
      refine ⟨add_nonneg ha hx.1, le_sub_iff_add_le'.mp hx.2, ?_⟩
      rw [map_add, map_add, Complex.add_re, Complex.add_re, mul_add]
      exact add_le_add ha' h.le
    have hx₀ := (add_le_add_iff_left a).mp (show a + x ≤ a + 0 by
      rw [add_zero]
      exact hmax hax (le_add_of_nonneg_right hx.1))
    simp [le_antisymm hx₀ hx.1] at h
  refine exists_maximal_of_monotone_stronglyClosed ⟨0, hs⟩ ⟨t, fun _ h ↦ h.2.1⟩ ?_
  intro ι _ _ _ x y hx hm hl
  have hm' : Monotone (fun i ↦ (x i : H →L[ℂ] H)) := hm
  have hy := ContinuousLinearMap.isLUB_of_tendsto_pointwise hm'
    (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp hl)
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine ⟨(hx i).1.trans (hy.1 (mem_range_self i)), hy.2 ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact (hx j).2.1
  exact le_of_tendsto_of_tendsto (tendsto_const_nhds.mul
    (hψ.tendsto (x := x) (y := y) hm' hl).re)
    (hφ.tendsto (x := x) (y := y) hm' hl).re (.of_forall fun i ↦ (hx i).2.2)

/-- Vector functionals detect nonzero positive elements of a concrete von Neumann algebra. -/
theorem exists_innerLinearMap_re_pos {t : M.toStarSubalgebra} (ht : 0 < t) :
    ∃ ξ, 0 < (M.innerLinearMap ξ ξ t).re := by
  by_contra! h
  simp only [innerLinearMap_apply] at h
  apply ht.ne'
  refine Subtype.ext (ContinuousLinearMap.ext fun ξ ↦ ?_)
  have hpos : (t : H →L[ℂ] H).IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp ht.le
  apply (ContinuousLinearMap.IsPositive.toLinearMap _ hpos).apply_eq_zero_of_inner_map_self_eq_zero
  rw [ContinuousLinearMap.coe_coe, hpos.isSymmetric.apply_clm]
  exact Complex.ext (le_antisymm (h ξ) (hpos.re_inner_nonneg_right ξ))
    (Complex.nonneg_iff.mp (hpos.inner_nonneg_right ξ)).2.symm

/-- Every positive nonzero operator dominates a positive nonzero operator on whose lower
positive interval a normal functional is dominated in real part by a vector functional
times a fixed positive constant. -/
theorem IsNormalFunctional.exists_le_mul_inner_on_Icc
    (hφ : M.IsNormalFunctional φ) {t : M.toStarSubalgebra} (ht : 0 < t) :
    ∃ b : M.toStarSubalgebra, 0 < b ∧ b ≤ t ∧
      ∃ (ξ : H) (r : ℝ), 0 < r ∧ ∀ x ∈ Icc 0 b, (φ x).re ≤ r * (⟪ξ, (x : H →L[ℂ] H) ξ⟫_ℂ).re := by
  obtain ⟨ξ, hξ⟩ := exists_innerLinearMap_re_pos ht
  obtain ⟨b, hb, hbt, hr⟩ := hφ.exists_le_mul_re_on_Icc
    (M.isNormalFunctional_innerLinearMap ξ ξ) ht.le hξ
  simp only [innerLinearMap_apply] at hr
  exact ⟨b, hb, hbt, ξ, hr⟩

end VonNeumannAlgebra
