/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Functional descent for spans along an algebra map

This file provides criteria for descending a finite linear combination or a span over an `S`-algebra
`A` to a span over `S` along `algebraMap S A`, using a family of `A`-linear functionals into a
commutative ring `Y` and an additive map `ext : B →+ B` fixing a subalgebra `SB` and acting on
products `algebraMap A B a * w` (`w ∈ SB`) via a coordinate map `coord : A → S`.

## Main results

* `TauCeti.apply_sum_sub_algebraMap_coord_smul_eq_zero`: under `hext_mul`, `hext_fix`, injectivity
  of `algebraMap B Y`, and regularity of `c₁ * c₂` on `Y`, an `A`-linear functional mapping
  `c₁ • v i` and `c₂ • ∑ i ∈ s, u i • v i` into the image of `SB` under `algebraMap B Y`
  annihilates `∑ i ∈ s, (u i - algebraMap S A (coord (u i))) • v i`.
* `TauCeti.mem_span_range_of_mem_span_range_of_forall_apply_mem`: if `x ∈ Submodule.span A
  (Set.range v)` and a separating family of `A`-linear functionals maps `c₁ • v i` and `c₂ • x`
  into the image of `SB` under `algebraMap B Y`, then `x ∈ Submodule.span S (Set.range v)`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean` (`apply_sum_sub_coord₀_smul_eq_zero_of_mem_crysForms`
and `mem_kisinModule_iff_crysForms`).
-/

public section

namespace TauCeti

variable {S A B Y X : Type*} [CommSemiring S] [CommRing A] [CommRing B] [CommRing Y]
  [Algebra S A] [Algebra A B] [Algebra B Y] [Algebra S B] [Algebra A Y]
  [IsScalarTower S A B] [IsScalarTower A B Y] [AddCommGroup X] [Module A X]

/-- If `ext : B →+ B` is an additive map fixing a subalgebra `SB` and sending
`algebraMap A B a * w` (`w ∈ SB`) to `algebraMap S B (coord a) * w`, `algebraMap B Y` is
injective, `algebraMap A B c₁` and `algebraMap A B c₂` lie in `SB`, `c₁ * c₂` acts regularly on
`Y`, and `μ : X →ₗ[A] Y` maps `c₁ • v i` (`i ∈ s`) and `c₂ • ∑ i ∈ s, u i • v i` into the image of
`SB` under `algebraMap B Y`, then `μ` annihilates
`∑ i ∈ s, (u i - algebraMap S A (coord (u i))) • v i`. -/
theorem apply_sum_sub_algebraMap_coord_smul_eq_zero {ι : Type*} {SB : Subalgebra S B}
    {coord : A → S} {ext : B →+ B}
    (hext_mul : ∀ (a : A), ∀ w ∈ SB, ext (algebraMap A B a * w) = algebraMap S B (coord a) * w)
    (hext_fix : ∀ y ∈ SB, ext y = y) (hBY : Function.Injective (algebraMap B Y))
    {c₁ c₂ : A} (hc₁ : algebraMap A B c₁ ∈ SB) (hc₂ : algebraMap A B c₂ ∈ SB)
    (hreg : IsSMulRegular Y (c₁ * c₂)) {μ : X →ₗ[A] Y} {s : Finset ι} {v : ι → X} {u : ι → A}
    (hv : ∀ i ∈ s, ∃ q ∈ SB, c₁ • μ (v i) = algebraMap B Y q)
    (hu : ∃ t ∈ SB, c₂ • μ (∑ i ∈ s, u i • v i) = algebraMap B Y t) :
    μ (∑ i ∈ s, (u i - algebraMap S A (coord (u i))) • v i) = 0 := by
  have hq' (i : ι) : ∃ q : B, i ∈ s → q ∈ SB ∧ c₁ • μ (v i) = algebraMap B Y q := by
    by_cases hi : i ∈ s
    · exact (hv i hi).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose q hq using hq'
  obtain ⟨t, ht_mem, ht⟩ := hu
  let w : ι → B := fun i ↦ algebraMap A B c₂ * q i
  have hw_mem (i : ι) (hi : i ∈ s) : w i ∈ SB := SB.mul_mem hc₂ (hq i hi).left
  have h_val (r : ι → A) : (c₁ * c₂) • μ (∑ i ∈ s, r i • v i) =
      algebraMap B Y (∑ i ∈ s, algebraMap A B (r i) * w i) := by
    rw [map_sum, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hq_i : algebraMap A Y c₁ * μ (v i) = algebraMap B Y (q i) := by
      simpa only [Algebra.smul_def] using (hq i hi).right
    simp only [map_smul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A B Y, w]
    calc algebraMap A Y c₁ * algebraMap A Y c₂ * (algebraMap A Y (r i) * μ (v i))
        = algebraMap A Y (r i) * (algebraMap A Y c₂ * (algebraMap A Y c₁ * μ (v i))) := by ring
      _ = algebraMap A Y (r i) * (algebraMap A Y c₂ * algebraMap B Y (q i)) := by rw [hq_i]
  have h_eq : ∑ i ∈ s, algebraMap A B (u i) * w i = algebraMap A B c₁ * t := by
    apply hBY
    rw [← h_val, mul_smul, ht]
    simp [Algebra.smul_def, IsScalarTower.algebraMap_apply A B Y]
  have h_fix : ∑ i ∈ s, algebraMap S B (coord (u i)) * w i =
      ∑ i ∈ s, algebraMap A B (u i) * w i := by
    calc ∑ i ∈ s, algebraMap S B (coord (u i)) * w i
        = ∑ i ∈ s, ext (algebraMap A B (u i) * w i) :=
          Finset.sum_congr rfl fun i hi ↦ (hext_mul (u i) (w i) (hw_mem i hi)).symm
      _ = ext (∑ i ∈ s, algebraMap A B (u i) * w i) := (map_sum ext _ s).symm
      _ = ∑ i ∈ s, algebraMap A B (u i) * w i := by rw [h_eq, hext_fix _ (SB.mul_mem hc₁ ht_mem)]
  apply hreg
  dsimp only
  rw [smul_zero, h_val]
  simp only [map_sub, ← IsScalarTower.algebraMap_apply S A B, sub_mul, Finset.sum_sub_distrib,
    h_fix, sub_self, map_zero]

/-- Descent from an `A`-span to an `S`-span along `algebraMap S A`: if `ext : B →+ B` is an
additive map fixing a subalgebra `SB` and sending `algebraMap A B a * w` (`w ∈ SB`) to
`algebraMap S B (coord a) * w`, `algebraMap B Y` is injective, `algebraMap A B c₁` and
`algebraMap A B c₂` lie in `SB`, `c₁ * c₂` acts regularly on `Y`, `x ∈ Submodule.span A
(Set.range v)`, and a separating family `F` of `A`-linear functionals maps `c₁ • v i` and `c₂ • x`
into the image of `SB` under `algebraMap B Y`, then `x ∈ Submodule.span S (Set.range v)`. -/
theorem mem_span_range_of_mem_span_range_of_forall_apply_mem {ι : Type*} [Module S X]
    [IsScalarTower S A X] {SB : Subalgebra S B} {coord : A → S} {ext : B →+ B}
    (hext_mul : ∀ (a : A), ∀ w ∈ SB, ext (algebraMap A B a * w) = algebraMap S B (coord a) * w)
    (hext_fix : ∀ y ∈ SB, ext y = y) (hBY : Function.Injective (algebraMap B Y))
    {c₁ c₂ : A} (hc₁ : algebraMap A B c₁ ∈ SB) (hc₂ : algebraMap A B c₂ ∈ SB)
    (hreg : IsSMulRegular Y (c₁ * c₂)) {F : Set (X →ₗ[A] Y)} {v : ι → X} {x : X}
    (hx : x ∈ Submodule.span A (Set.range v))
    (hsep : ∀ y ∈ Submodule.span A (Set.range v), (∀ μ ∈ F, μ y = 0) → y = 0)
    (hv : ∀ μ ∈ F, ∀ i : ι, ∃ q ∈ SB, c₁ • μ (v i) = algebraMap B Y q)
    (hval : ∀ μ ∈ F, ∃ t ∈ SB, c₂ • μ x = algebraMap B Y t) :
    x ∈ Submodule.span S (Set.range v) := by
  obtain ⟨u, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := A)).mp hx
  have h_mem : ∑ i ∈ u.support, (u i - algebraMap S A (coord (u i))) • v i ∈
      Submodule.span A (Set.range v) :=
    Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩
  have h_diff : ∑ i ∈ u.support, (u i - algebraMap S A (coord (u i))) • v i = 0 :=
    hsep _ h_mem fun μ hμ ↦ apply_sum_sub_algebraMap_coord_smul_eq_zero hext_mul hext_fix hBY hc₁
      hc₂ hreg (fun i _ ↦ hv μ hμ i) (hval μ hμ)
  have h_eq : ∑ i ∈ u.support, u i • v i = ∑ i ∈ u.support, coord (u i) • v i := by
    simpa only [sub_smul, Finset.sum_sub_distrib, algebraMap_smul, sub_eq_zero] using h_diff
  rw [Finsupp.sum, h_eq]
  exact Submodule.sum_smul_mem _ _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

end TauCeti

end
