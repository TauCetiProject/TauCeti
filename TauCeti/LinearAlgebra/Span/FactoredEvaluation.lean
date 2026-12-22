/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: weiwensangsang
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Matrix-factored functional evaluations, subsemiring descent, and almost-invariant spans

This file studies spans `Submodule.span S (Set.range v)` with `S`-linear functionals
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
  `g • μ (∑ i, y i • v i) - μ (∑ i, y i • v i) ∈ W` for a `g`-stable `W : AddSubgroup L` when
  `Z = D * V` with `coords` and the `algebraMap B L`-images of `D` and `r` fixed by `g`,
  `V *ᵥ (algebraMap S B ∘ y) = r + ε • w`, and the error terms
  `coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w))` lie in `W`.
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

variable {S B L M ι κ : Type*} [CommSemiring S] [CommSemiring B] [Semiring L]
  [Algebra S B] [Algebra B L] [Algebra S L] [IsScalarTower S B L]
  [AddCommMonoid M] [Module S M] [Fintype κ]

/-- If `e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)` for every `i`, then
`e * μ (∑ i, c i • v i)` equals `coords ⬝ᵥ (algebraMap B L ∘ (Z *ᵥ (algebraMap S B ∘ c)))`. -/
theorem mul_map_sum_smul_eq_dotProduct_mulVec [Fintype ι] {μ : M →ₗ[S] L} {v : ι → M} {e : L}
    {coords : κ → L} {Z : Matrix κ ι B}
    (hZ : ∀ i, e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)) (c : ι → S) :
    e * μ (∑ i, c i • v i) =
      coords ⬝ᵥ fun ν ↦ algebraMap B L ((Z *ᵥ (algebraMap S B ∘ c)) ν) := by
  have hmul : (fun ν ↦ algebraMap B L ((Z *ᵥ (algebraMap S B ∘ c)) ν)) =
      Z.map (algebraMap B L) *ᵥ (algebraMap B L ∘ (algebraMap S B ∘ c)) :=
    funext fun ν ↦ RingHom.map_mulVec (algebraMap B L) Z (algebraMap S B ∘ c) ν
  rw [hmul, Matrix.dotProduct_mulVec]
  simp only [map_sum, LinearMap.map_smul, Algebra.smul_def, Finset.mul_sum, dotProduct,
    Matrix.vecMul, Function.comp_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply S B L]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.commutes (c i) (μ (v i)), ← mul_assoc, hZ i]

/-- If `algebraMap S B`, every entry of `Z`, and every `coords ν` lift to `A : Subsemiring B`,
and `e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i)`, then `e * μ y` lifts to `A` for every
`y ∈ Submodule.span S (Set.range v)`. -/
theorem exists_mem_subsemiring_mul_apply_eq_of_mem_span {A : Subsemiring B}
    {μ : M →ₗ[S] L} {v : ι → M} {e : L} {coords : κ → L} {Z : Matrix κ ι B}
    (hS : ∀ s : S, algebraMap S B s ∈ A) (hZ_mem : ∀ ν i, Z ν i ∈ A)
    (hcoords : ∀ ν, ∃ b ∈ A, algebraMap B L b = coords ν)
    (hZ : ∀ i, e * μ (v i) = ∑ ν, coords ν * algebraMap B L (Z ν i))
    {y : M} (hy : y ∈ Submodule.span S (Set.range v)) :
    ∃ s ∈ A, e * μ y = algebraMap B L s := by
  choose b hb_mem hb using hcoords
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    refine ⟨b ⬝ᵥ fun ν ↦ Z ν i, A.sum_mem fun ν _ ↦ A.mul_mem (hb_mem ν) (hZ_mem ν i), ?_⟩
    rw [hZ i, RingHom.map_dotProduct]
    simp only [dotProduct, Function.comp_apply, hb]
  · exact ⟨0, A.zero_mem, by simp⟩
  · rintro x₁ x₂ _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
    exact ⟨s₁ + s₂, A.add_mem hs₁ hs₂, by rw [map_add, mul_add, h₁, h₂, map_add]⟩
  · rintro c x _ ⟨s, hs, h⟩
    refine ⟨algebraMap S B c * s, A.mul_mem (hS c) hs, ?_⟩
    rw [LinearMap.map_smul, Algebra.smul_def, ← mul_assoc, ← Algebra.commutes c e, mul_assoc, h,
      map_mul, IsScalarTower.algebraMap_apply S B L]

end FactoredEvaluation

section AlmostInvariantSpan

variable {S B L M G ι κ η : Type*} [CommSemiring S] [CommSemiring B] [Ring L]
  [Algebra S B] [Algebra B L] [Algebra S L] [IsScalarTower S B L]
  [AddCommMonoid M] [Module S M] [Monoid G] [MulSemiringAction G L]
  [Fintype ι] [Fintype κ] [Fintype η]

/-- If `μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i)` where `g` fixes `coords` and the
`algebraMap B L`-images of the entries of `D` and `r`, `W : AddSubgroup L` is `g`-stable and
contains `coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w))` for every `ν`, and
`V *ᵥ (algebraMap S B ∘ y) = r + ε • w`, then
`g • μ (∑ i, y i • v i) - μ (∑ i, y i • v i) ∈ W`. -/
theorem smul_sub_apply_sum_mem_of_mulVec_eq_add_smul {W : AddSubgroup L} {g : G}
    (hW : ∀ x ∈ W, g • x ∈ W) {μ : M →ₗ[S] L} {v : ι → M} {coords : κ → L}
    {D : Matrix κ η B} {V : Matrix η ι B} {ε : B}
    (hDV : ∀ i, μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i))
    (hcoords_fix : ∀ ν, g • coords ν = coords ν)
    (hD_fix : ∀ ν j, g • algebraMap B L (D ν j) = algebraMap B L (D ν j))
    {y : ι → S} {r w : η → B}
    (herr : ∀ ν, coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w)) ∈ W)
    (hr_fix : ∀ j, g • algebraMap B L (r j) = algebraMap B L (r j))
    (hy : V *ᵥ (algebraMap S B ∘ y) = r + ε • w) :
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
  have herr_mem : err ∈ W := W.sum_mem fun ν _ ↦ herr ν
  rw [h_eval, smul_add, hmain_fix, add_sub_add_left_eq_sub]
  exact W.sub_mem (hW err herr_mem) herr_mem

/-- Span transport for almost-invariant elements: if every `μ ∈ F` factors through `D * V` with
`G`-fixed `coords`, `G`-fixed `algebraMap B L`-images of the entries of `D`, and error controlled in
a `G`-stable `W : AddSubgroup L`, and `c₀` scales every coordinate vector into the `S`-span of
vectors whose `V`-image is congruent modulo `ε` to a vector whose entries are fixed by `G` after
applying `algebraMap B L`, then `c₀ • x` lies in the `S`-span of the `W`-almost-invariant elements
of `Submodule.span S (Set.range v)`. -/
theorem smul_mem_span_almostInvariant_of_mem_span {R₀ : Type*} [SMul R₀ S] [SMul R₀ M]
    [LinearMap.CompatibleSMul (ι → S) M R₀ S]
    {W : AddSubgroup L} (hW : ∀ g : G, ∀ x ∈ W, g • x ∈ W)
    {F : Set (M →ₗ[S] L)} {v : ι → M} {D : Matrix κ η B} {V : Matrix η ι B} {ε : B}
    (hD_fix : ∀ ν j (g : G), g • algebraMap B L (D ν j) = algebraMap B L (D ν j))
    (hF : ∀ μ ∈ F, ∃ coords : κ → L,
      (∀ i, μ (v i) = ∑ ν, coords ν * algebraMap B L ((D * V) ν i)) ∧
      (∀ ν (g : G), g • coords ν = coords ν) ∧
      (∀ ν (w : η → B), coords ν * algebraMap B L (ε * (D ν ⬝ᵥ w)) ∈ W))
    {c₀ : R₀} (hrad : ∀ c : ι → S, c₀ • c ∈ Submodule.span S {y : ι → S | ∃ r w : η → B,
      (∀ j (g : G), g • algebraMap B L (r j) = algebraMap B L (r j)) ∧
      V *ᵥ (algebraMap S B ∘ y) = r + ε • w})
    {x : M} (hx : x ∈ Submodule.span S (Set.range v)) :
    c₀ • x ∈ Submodule.span S
      {z ∈ Submodule.span S (Set.range v) | ∀ μ ∈ F, ∀ g : G, g • μ z - μ z ∈ W} := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp hx
  rw [← Fintype.linearCombination_apply S v c, ← LinearMap.map_smul_of_tower]
  refine Submodule.mapsTo_span (f := Fintype.linearCombination S v) (fun y hy ↦ ?_) (hrad c)
  obtain ⟨r, w, hr_fix, hy_eq⟩ := hy
  refine ⟨(Submodule.mem_span_range_iff_exists_fun S).mpr
    ⟨y, (Fintype.linearCombination_apply S v y).symm⟩, fun μ hμ g ↦ ?_⟩
  obtain ⟨coords, hDV, hcoords_fix, herr⟩ := hF μ hμ
  rw [Fintype.linearCombination_apply]
  exact smul_sub_apply_sum_mem_of_mulVec_eq_add_smul (hW g) hDV (fun ν ↦ hcoords_fix ν g)
    (fun ν j ↦ hD_fix ν j g) (fun ν ↦ herr ν w) (fun j ↦ hr_fix j g) hy_eq

end AlmostInvariantSpan

end TauCeti
