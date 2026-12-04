/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Matrix-factored functional evaluations, subsemiring descent, and almost-invariant spans

This file studies finite spans `Submodule.span S (Set.range v)` with `S`-linear functionals
`μ : M →ₗ[S] L` whose scaled evaluations on the generators `v i` factor through a matrix
`Z : Matrix κ ι B` and coordinates `coords : κ → L`,
`e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)`.

## Main results

* `TauCeti.mul_map_sum_smul_eq_dotProduct_mulVec`: expands `e * μ (∑ i, c i • v i)` as
  `coords ⬝ᵥ (algebraMap B L ∘ (Z *ᵥ (algebraMap S B ∘ c)))`.
* `TauCeti.exists_mem_subsemiring_mul_apply_eq_of_mem_span`: lifts `e * μ y` to `A : Subsemiring B`
  for every `y ∈ Submodule.span S (Set.range v)` when `algebraMap S B`, `Z`, and `coords` lift to
  `A`.
* `TauCeti.smul_sub_apply_sum_mem_of_mulVec_eq_add_smul`: shows
  `g • μ (∑ i, y i • v i) - μ (∑ i, y i • v i) ∈ W` for a `G`-stable `W : AddSubgroup L` when
  `Z = D * V` with `G`-fixed `coords`, `D` and `V *ᵥ (algebraMap S B ∘ y) = r + ε • w`.
* `TauCeti.smul_mem_span_almostInvariant_of_mem_span`: transports a coordinate-space span bound
  for `c₀ • c` to a module-level span bound for `c₀ • x` by `W`-almost-invariant vectors.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicHodge/Kisin/FrameTheorem.lean` (`pow_smul_mem_span_of_mem_valueFieldPoints` and
`exists_mem_bicommutant_of_mem_kisinModule`, clauses (b) and (d) of `frame_theorem`).
-/

public section

namespace TauCeti

open scoped Matrix

section FactoredEvaluation

variable {S B L M ι κ : Type*} [CommSemiring S] [CommSemiring B] [CommSemiring L]
  [Algebra S B] [Algebra B L] [Algebra S L] [IsScalarTower S B L]
  [AddCommMonoid M] [Module S M] [Fintype κ]

/-- If `e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)` for every `i`, then
`e * μ (∑ i, c i • v i)` equals `coords ⬝ᵥ (algebraMap B L ∘ (Z *ᵥ (algebraMap S B ∘ c)))`. -/
theorem mul_map_sum_smul_eq_dotProduct_mulVec [Fintype ι] {μ : M →ₗ[S] L} {v : ι → M} {e : L}
    {coords : κ → L} {Z : Matrix κ ι B}
    (hZ : ∀ i, e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)) (c : ι → S) :
    e * μ (∑ i, c i • v i) =
      coords ⬝ᵥ fun ν ↦ algebraMap B L ((Z *ᵥ (algebraMap S B ∘ c)) ν) := by
  calc
    e * μ (∑ i, c i • v i)
        = ∑ i, algebraMap S L (c i) * (e * μ (v i)) := by
          simp only [map_sum, LinearMap.map_smul, Algebra.smul_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm ..
    _ = ∑ i, algebraMap B L (algebraMap S B (c i)) * ∑ ν, coords ν * algebraMap B L (Z ν i) := by
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hZ i, IsScalarTower.algebraMap_apply S B L]
    _ = ∑ ν, coords ν * ∑ i, algebraMap B L (Z ν i * algebraMap S B (c i)) := by
          simp_rw [Finset.mul_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_left_comm, mul_comm (algebraMap B L (Z ν i))]
    _ = coords ⬝ᵥ fun ν ↦ algebraMap B L ((Z *ᵥ (algebraMap S B ∘ c)) ν) := by
          simp [dotProduct, Matrix.mulVec, map_sum]

/-- If `algebraMap S B`, every entry of `Z`, and every `coords ν` lift to `A : Subsemiring B`,
and `e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)`, then `e * μ y` lifts to `A` for every
`y ∈ Submodule.span S (Set.range v)`. -/
theorem exists_mem_subsemiring_mul_apply_eq_of_mem_span [Finite ι] {A : Subsemiring B}
    {μ : M →ₗ[S] L} {v : ι → M} {e : L} {coords : κ → L} {Z : Matrix κ ι B}
    (hS : ∀ s : S, algebraMap S B s ∈ A) (hZ_mem : ∀ ν i, Z ν i ∈ A)
    (hcoords : ∀ ν, ∃ b ∈ A, algebraMap B L b = coords ν)
    (hZ : ∀ i, e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i))
    {y : M} (hy : y ∈ Submodule.span S (Set.range v)) :
    ∃ s ∈ A, e * μ y = algebraMap B L s := by
  have := Fintype.ofFinite ι
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hy
  choose b hb_mem hb using hcoords
  refine ⟨b ⬝ᵥ (Z *ᵥ (algebraMap S B ∘ c)), ?_, ?_⟩
  · exact A.sum_mem fun ν _ ↦ A.mul_mem (hb_mem ν) <|
      A.sum_mem fun i _ ↦ A.mul_mem (hZ_mem ν i) (hS (c i))
  · rw [mul_map_sum_smul_eq_dotProduct_mulVec hZ c]
    simp [dotProduct, map_sum, map_mul, hb]

end FactoredEvaluation

section AlmostInvariantSpan

variable {S B L M G ι κ : Type*} [CommSemiring S] [CommSemiring B] [CommRing L]
  [Algebra S B] [Algebra B L] [Algebra S L] [IsScalarTower S B L]
  [AddCommMonoid M] [Module S M] [Monoid G] [MulSemiringAction G L] [Fintype ι] [Fintype κ]

/-- If `μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i)` with `G`-fixed `coords` and `D`,
`W : AddSubgroup L` is `G`-stable and contains every `coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w))`,
and `V *ᵥ (algebraMap S B ∘ y) = r + ε • w` with `G`-fixed `r` in `L`, then
`g • μ (∑ i, y i • v i) - μ (∑ i, y i • v i) ∈ W`. -/
theorem smul_sub_apply_sum_mem_of_mulVec_eq_add_smul {W : AddSubgroup L}
    (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W) {μ : M →ₗ[S] L} {v : ι → M} {coords : κ → L}
    {D : Matrix κ ι B} {V : Matrix ι ι B} {ε : B}
    (hDV : ∀ i, μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i))
    (hcoords_fix : ∀ ν (g : G), g • coords ν = coords ν)
    (hD_fix : ∀ ν i (g : G), g • algebraMap B L (D ν i) = algebraMap B L (D ν i))
    (herr : ∀ ν (w : ι → B), coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w)) ∈ W)
    {y : ι → S} {r w : ι → B}
    (hr_fix : ∀ i (g : G), g • algebraMap B L (r i) = algebraMap B L (r i))
    (hy : V *ᵥ (algebraMap S B ∘ y) = r + ε • w) (g : G) :
    g • μ (∑ i, y i • v i) - μ (∑ i, y i • v i) ∈ W := by
  have h_eval : μ (∑ i, y i • v i) = (∑ ν, coords ν * algebraMap B L (D ν ⬝ᵥ r)) +
      ∑ ν, coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w)) := by
    have h1 := mul_map_sum_smul_eq_dotProduct_mulVec (e := (1 : L))
      (fun i ↦ by simpa using hDV i) y
    rw [one_mul] at h1
    rw [h1, dotProduct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← mul_add, ← map_add]
    congr 2
    rw [← Matrix.mulVec_mulVec, hy, Matrix.mulVec_add, Matrix.mulVec_smul]
    simp [Matrix.mulVec, smul_eq_mul]
  set main := ∑ ν, coords ν * algebraMap B L (D ν ⬝ᵥ r)
  set err := ∑ ν, coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w))
  have hmain_fix : g • main = main := by
    simp only [main, Finset.smul_sum, smul_mul', hcoords_fix]
    refine Finset.sum_congr rfl fun ν _ ↦ congrArg _ ?_
    simp only [dotProduct, map_sum, map_mul, Finset.smul_sum, smul_mul', hD_fix, hr_fix]
  have herr_mem : err ∈ W := W.sum_mem fun ν _ ↦ herr ν w
  rw [h_eval, smul_add, hmain_fix, add_sub_add_left_eq_sub]
  exact W.sub_mem (hW g err herr_mem) herr_mem

/-- Span transport for almost-invariant elements: if every `μ ∈ F` factors through `D * V` with
`G`-fixed coordinates and error controlled in a `G`-stable `W : AddSubgroup L`, and `c₀` scales
every coordinate vector into the `S`-span of vectors whose `V`-image is congruent modulo `ε` to a
`G`-fixed vector, then `c₀ • x` lies in the `S`-span of the `W`-almost-invariant elements of
`Submodule.span S (Set.range v)`. -/
theorem smul_mem_span_almostInvariant_of_mem_span {R₀ : Type*} [CommSemiring R₀]
    [Algebra R₀ S] [Module R₀ M] [IsScalarTower R₀ S M]
    {W : AddSubgroup L} (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    {F : Set (M →ₗ[S] L)} {v : ι → M} {D : Matrix κ ι B} {V : Matrix ι ι B} {ε : B}
    (hD_fix : ∀ ν i (g : G), g • algebraMap B L (D ν i) = algebraMap B L (D ν i))
    (hF : ∀ μ ∈ F, ∃ coords : κ → L,
      (∀ i, μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i)) ∧
      (∀ ν (g : G), g • coords ν = coords ν) ∧
      (∀ ν (w : ι → B), coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w)) ∈ W))
    {c₀ : R₀} (hrad : ∀ c : ι → S, c₀ • c ∈ Submodule.span S {y : ι → S | ∃ r w : ι → B,
      (∀ i (g : G), g • algebraMap B L (r i) = algebraMap B L (r i)) ∧
      V *ᵥ (algebraMap S B ∘ y) = r + ε • w})
    {x : M} (hx : x ∈ Submodule.span S (Set.range v)) :
    c₀ • x ∈ Submodule.span S
      {z ∈ Submodule.span S (Set.range v) | ∀ μ ∈ F, ∀ g : G, g • μ z - μ z ∈ W} := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
  rw [← Fintype.linearCombination_apply S v c, ← LinearMap.map_smul_of_tower]
  refine Submodule.mapsTo_span (f := Fintype.linearCombination S v) (fun y hy ↦ ?_) (hrad c)
  obtain ⟨r, w, hr_fix, hy_eq⟩ := hy
  refine ⟨(Submodule.mem_span_range_iff_exists_fun S).mpr ⟨y, rfl⟩, fun μ hμ g ↦ ?_⟩
  obtain ⟨coords, hDV, hcoords_fix, herr⟩ := hF μ hμ
  rw [Fintype.linearCombination_apply]
  exact smul_sub_apply_sum_mem_of_mulVec_eq_add_smul hW hDV hcoords_fix hD_fix herr hr_fix hy_eq g

end AlmostInvariantSpan

end TauCeti
