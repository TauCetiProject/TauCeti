/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal

import TauCeti.Algebra.Star.Free

/-!
# The multidegree of the skew derivatives and of the reversal

Let `T` be the free algebra on generators `θᵢ`, graded by multidegree in `I →₀ ℕ`, and let `f` be
Lusztig's half algebra, a graded quotient of `T`. On both, the left and right skew derivatives `Lᵢ`
and `Rᵢ` lower the multidegree by `αᵢ`, the `i`th unit vector: they map the component of degree
`ν + αᵢ` to the one of degree `ν`, and they vanish on the components whose degree does not involve
`αᵢ`. So the component of `Lᵢ x` in degree `ν` is `Lᵢ` of the component of `x` in degree `ν + αᵢ`.
Consequently `Lᵢⁿ` and `Rᵢⁿ` vanish on the component of degree `ν` for `n > νᵢ`. The reversal
preserves the multidegree.

## Main results

* `TauCeti.freeRemove_mem_wordSpan`, `TauCeti.halfRemove_mem_halfGradedPiece`: `Lᵢ` lowers the
  multidegree by `αᵢ`, on `T` and on `f`.
* `TauCeti.decompose_freeRemove`, `TauCeti.decompose_halfRemove`: the components of `Lᵢ x`.
* `TauCeti.iterate_halfRemove_eq_zero_of_mem_halfGradedPiece`: `Lᵢⁿ` vanishes in degree `ν` for
  `n > νᵢ`.
* `TauCeti.halfReverse_mem_halfGradedPiece_iff`: the reversal preserves the multidegree.

The statements on `Lᵢ` have versions for `Rᵢ`, with `freeRemoveRight` and `halfRemoveRight`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.DirectSum Finsupp FreeAlgebra

open TauCeti.GradedAlgebra (prod_mem_wordSpan_of_eq wordSpan wordSpan_induction)

variable {R I : Type*}

/-- A linear map which lowers the degree by `αᵢ`, and vanishes in the degrees not involving `αᵢ`,
lowers the degrees of the components by `αᵢ`. -/
private theorem decompose_apply_of_lower [DecidableEq I] [CommSemiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] (𝒜 : (I →₀ ℕ) → Submodule R M) [Decomposition 𝒜] {i : I}
    (g : M →ₗ[R] M) (hg : ∀ {ν x}, x ∈ 𝒜 (ν + single i 1) → g x ∈ 𝒜 ν)
    (hg0 : ∀ {ν x}, ν i = 0 → x ∈ 𝒜 ν → g x = 0) (ν : I →₀ ℕ) (x : M) :
    (decompose 𝒜 (g x) ν : M) = g (decompose 𝒜 x (ν + single i 1)) := by
  induction x using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp only [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add,
      hx, hy]
  | @homogeneous μ x =>
    rcases Nat.eq_zero_or_pos (μ i) with h0 | h0
    · have hne : μ ≠ ν + single i 1 := by
        rintro rfl
        simp at h0
      rw [hg0 h0 x.property, decompose_of_mem_ne 𝒜 x.property hne, decompose_zero, map_zero,
        DirectSum.zero_apply, Submodule.coe_zero]
    · obtain ⟨μ, rfl⟩ : ∃ μ', μ = μ' + single i 1 :=
        ⟨μ - single i 1, (tsub_add_cancel_of_le (single_le_iff.2 h0)).symm⟩
      rcases eq_or_ne μ ν with rfl | hne
      · rw [decompose_of_mem_same 𝒜 x.property, decompose_of_mem_same 𝒜 (hg x.property)]
      · rw [decompose_of_mem_ne 𝒜 x.property (add_left_injective _ |>.ne hne),
          decompose_of_mem_ne 𝒜 (hg x.property) hne, map_zero]

/-! ### The free algebra -/

section Free

variable [CommSemiring R]

local notation "𝒯" => wordSpan R (ι R : I → FreeAlgebra R I) fun i => single i (1 : ℕ)

/-- The word reversal of the free algebra preserves the multidegree. -/
theorem _root_.FreeAlgebra.star_mem_wordSpan {ν : I →₀ ℕ} {x : FreeAlgebra R I} (hx : x ∈ 𝒯 ν) :
    star x ∈ 𝒯 ν := by
  simpa using GradedAlgebra.unop_map_mem_of_mem_wordSpan (ℬ := 𝒯) (starHom (R := R) (X := I))
    (AddMonoidHom.id _) (fun i => by simpa using GradedAlgebra.mem_wordSpan_self (ι R) _ i) hx

variable [DecidableEq I] (χ : I → I → R) {i : I} {ν : I →₀ ℕ} {x : FreeAlgebra R I}

private theorem freeRemove_word (i : I) (l : List I) :
    (∀ ν, (l.map fun j => single j 1).sum = ν + single i 1 →
      freeRemove χ i (l.map (ι R)).prod ∈ 𝒯 ν) ∧
    ((l.map fun j => single j 1).sum i = 0 → freeRemove χ i (l.map (ι R)).prod = 0) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons, freeRemove_ι_mul, List.sum_cons]
    by_cases hij : i = j
    · subst hij
      refine ⟨fun ν hν => ?_, fun h => by simp at h⟩
      rw [add_comm] at hν
      have hl := add_right_cancel hν
      rw [ite_eq_left rfl]
      refine add_mem (prod_mem_wordSpan_of_eq hl) (Submodule.smul_mem _ _ ?_)
      rcases Nat.eq_zero_or_pos (ν i) with h0 | h0
      · rw [ih.2 (hl ▸ h0), mul_zero]
        exact zero_mem _
      · have h1 : single i 1 + (ν - single i 1) = ν := add_tsub_cancel_of_le (single_le_iff.2 h0)
        have h2 := SetLike.mul_mem_graded (A := 𝒯) (GradedAlgebra.mem_wordSpan_self (ι R) _ i)
          (ih.1 (ν - single i 1) (by rw [hl, add_comm, h1]))
        rwa [h1] at h2
    · rw [ite_eq_right hij, zero_add]
      refine ⟨fun ν hν => Submodule.smul_mem _ _ ?_, fun h => ?_⟩
      · have hj : single j 1 ≤ ν := single_le_iff.2 <| by
          have h := DFunLike.congr_fun hν j
          rw [_root_.add_apply, _root_.add_apply, single_eq_same,
            single_eq_of_ne (Ne.symm hij)] at h
          omega
        have h1 : single j 1 + (ν - single j 1) = ν := add_tsub_cancel_of_le hj
        have h2 := SetLike.mul_mem_graded (A := 𝒯) (GradedAlgebra.mem_wordSpan_self (ι R) _ j)
          (ih.1 (ν - single j 1) (add_left_cancel (a := single j 1)
            (by rw [hν, ← add_assoc, h1])))
        rwa [h1] at h2
      · rw [ih.2 (by simpa [hij, Ne.symm hij] using h), mul_zero, smul_zero]

/-- The left skew derivative `Lᵢ` of the free algebra lowers the multidegree by `αᵢ`. -/
theorem freeRemove_mem_wordSpan (hx : x ∈ 𝒯 (ν + single i 1)) : freeRemove χ i x ∈ 𝒯 ν := by
  induction hx using wordSpan_induction with
  | word l hl => exact (freeRemove_word χ i l).1 ν hl
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The left skew derivative `Lᵢ` of the free algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem freeRemove_eq_zero_of_mem_wordSpan (hν : ν i = 0) (hx : x ∈ 𝒯 ν) :
    freeRemove χ i x = 0 := by
  induction hx using wordSpan_induction with
  | word l hl => exact (freeRemove_word χ i l).2 (by rw [hl, hν])
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The right skew derivative `Rᵢ` of the free algebra lowers the multidegree by `αᵢ`. -/
theorem freeRemoveRight_mem_wordSpan (hx : x ∈ 𝒯 (ν + single i 1)) :
    freeRemoveRight χ i x ∈ 𝒯 ν := by
  rw [freeRemoveRight_eq_star]
  exact star_mem_wordSpan (freeRemove_mem_wordSpan χ (star_mem_wordSpan hx))

/-- The right skew derivative `Rᵢ` of the free algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem freeRemoveRight_eq_zero_of_mem_wordSpan (hν : ν i = 0) (hx : x ∈ 𝒯 ν) :
    freeRemoveRight χ i x = 0 := by
  rw [freeRemoveRight_eq_star, freeRemove_eq_zero_of_mem_wordSpan χ hν (star_mem_wordSpan hx),
    star_zero]

variable (i ν x)

/-- The component of `Lᵢ x` in multidegree `ν` is `Lᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in the free algebra. -/
theorem decompose_freeRemove :
    (decompose 𝒯 (freeRemove χ i x) ν : FreeAlgebra R I) =
      freeRemove χ i (decompose 𝒯 x (ν + single i 1)) :=
  decompose_apply_of_lower 𝒯 (freeRemove χ i).toLinearMap (freeRemove_mem_wordSpan χ)
    (freeRemove_eq_zero_of_mem_wordSpan χ) ν x

/-- The component of `Rᵢ x` in multidegree `ν` is `Rᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in the free algebra. -/
theorem decompose_freeRemoveRight :
    (decompose 𝒯 (freeRemoveRight χ i x) ν : FreeAlgebra R I) =
      freeRemoveRight χ i (decompose 𝒯 x (ν + single i 1)) :=
  decompose_apply_of_lower 𝒯 (freeRemoveRight χ i) (freeRemoveRight_mem_wordSpan χ)
    (freeRemoveRight_eq_zero_of_mem_wordSpan χ) ν x

end Free

/-! ### The half algebra -/

section Half

variable [DecidableEq I] [CommRing R] {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i} {i : I}
  {ν : I →₀ ℕ} {x : Half χ hχ}

local notation "𝒜" => halfGradedPiece χ hχ

/-- The reversal of the half algebra preserves the multidegree. -/
theorem halfReverse_mem_halfGradedPiece_iff : halfReverse χ hχ x ∈ 𝒜 ν ↔ x ∈ 𝒜 ν := by
  have h {x : Half χ hχ} (hx : x ∈ 𝒜 ν) : halfReverse χ hχ x ∈ 𝒜 ν := by
    obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).1 hx
    exact (mem_halfGradedPiece_iff χ hχ).2
      ⟨star a, star_mem_wordSpan ha, (halfReverse_halfMk χ hχ a).symm⟩
  exact ⟨fun hx => by simpa using h hx, h⟩

/-- The left skew derivative `Lᵢ` of the half algebra lowers the multidegree by `αᵢ`. -/
theorem halfRemove_mem_halfGradedPiece (hx : x ∈ 𝒜 (ν + single i 1)) :
    halfRemove χ hχ i x ∈ 𝒜 ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).1 hx
  exact (mem_halfGradedPiece_iff χ hχ).2
    ⟨_, freeRemove_mem_wordSpan χ ha, (halfRemove_halfMk χ hχ i a).symm⟩

/-- The left skew derivative `Lᵢ` of the half algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem halfRemove_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hx : x ∈ 𝒜 ν) :
    halfRemove χ hχ i x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).1 hx
  rw [halfRemove_halfMk, freeRemove_eq_zero_of_mem_wordSpan χ hν ha, map_zero]

/-- The right skew derivative `Rᵢ` of the half algebra lowers the multidegree by `αᵢ`. -/
theorem halfRemoveRight_mem_halfGradedPiece (hx : x ∈ 𝒜 (ν + single i 1)) :
    halfRemoveRight χ hχ i x ∈ 𝒜 ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).1 hx
  exact (mem_halfGradedPiece_iff χ hχ).2
    ⟨_, freeRemoveRight_mem_wordSpan χ ha, (halfRemoveRight_halfMk χ hχ i a).symm⟩

/-- The right skew derivative `Rᵢ` of the half algebra vanishes in the multidegrees `ν` with
`νᵢ = 0`. -/
theorem halfRemoveRight_eq_zero_of_mem_halfGradedPiece (hν : ν i = 0) (hx : x ∈ 𝒜 ν) :
    halfRemoveRight χ hχ i x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_halfGradedPiece_iff χ hχ).1 hx
  rw [halfRemoveRight_halfMk, freeRemoveRight_eq_zero_of_mem_wordSpan χ hν ha, map_zero]

/-- A linear map which lowers the degree by `αᵢ`, and vanishes in the degrees not involving `αᵢ`,
has `n`th iterate zero in degree `ν` for `n > νᵢ`. -/
private theorem iterate_eq_zero_of_lower (g : Half χ hχ →ₗ[R] Half χ hχ)
    (hg : ∀ {ν x}, x ∈ 𝒜 (ν + single i 1) → g x ∈ 𝒜 ν)
    (hg0 : ∀ {ν x}, ν i = 0 → x ∈ 𝒜 ν → g x = 0) {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒜 ν) :
    g^[n] x = 0 := by
  induction n generalizing ν x with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos (ν i) with h0 | h0
    · rw [hg0 h0 hx, iterate_map_zero]
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + single i 1 :=
        ⟨ν - single i 1, (tsub_add_cancel_of_le (single_le_iff.2 h0)).symm⟩
      exact ih (by simpa using hn) (hg hx)

/-- `Lᵢⁿ` vanishes in multidegree `ν` for `n > νᵢ`. -/
theorem iterate_halfRemove_eq_zero_of_mem_halfGradedPiece {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒜 ν) :
    (halfRemove χ hχ i)^[n] x = 0 :=
  iterate_eq_zero_of_lower (halfRemove χ hχ i).toLinearMap halfRemove_mem_halfGradedPiece
    halfRemove_eq_zero_of_mem_halfGradedPiece hn hx

/-- `Rᵢⁿ` vanishes in multidegree `ν` for `n > νᵢ`. -/
theorem iterate_halfRemoveRight_eq_zero_of_mem_halfGradedPiece {n : ℕ} (hn : ν i < n)
    (hx : x ∈ 𝒜 ν) : (halfRemoveRight χ hχ i)^[n] x = 0 :=
  iterate_eq_zero_of_lower (halfRemoveRight χ hχ i) halfRemoveRight_mem_halfGradedPiece
    halfRemoveRight_eq_zero_of_mem_halfGradedPiece hn hx

variable (i ν x)

/-- The component of `Lᵢ x` in multidegree `ν` is `Lᵢ` of the component of `x` in multidegree
`ν + αᵢ`. -/
theorem decompose_halfRemove :
    (decompose 𝒜 (halfRemove χ hχ i x) ν : Half χ hχ) =
      halfRemove χ hχ i (decompose 𝒜 x (ν + single i 1)) :=
  decompose_apply_of_lower 𝒜 (halfRemove χ hχ i).toLinearMap halfRemove_mem_halfGradedPiece
    halfRemove_eq_zero_of_mem_halfGradedPiece ν x

/-- The component of `Rᵢ x` in multidegree `ν` is `Rᵢ` of the component of `x` in multidegree
`ν + αᵢ`. -/
theorem decompose_halfRemoveRight :
    (decompose 𝒜 (halfRemoveRight χ hχ i x) ν : Half χ hχ) =
      halfRemoveRight χ hχ i (decompose 𝒜 x (ν + single i 1)) :=
  decompose_apply_of_lower 𝒜 (halfRemoveRight χ hχ i) halfRemoveRight_mem_halfGradedPiece
    halfRemoveRight_eq_zero_of_mem_halfGradedPiece ν x

/-- The reversal commutes with the projections to the multidegrees. -/
theorem decompose_halfReverse :
    (decompose 𝒜 (halfReverse χ hχ x) ν : Half χ hχ) = halfReverse χ hχ (decompose 𝒜 x ν) :=
  (map_decompose_shift 𝒜 𝒜 (halfReverse χ hχ).toLinearMap.toAddMonoidHom id
    Function.injective_id (fun _ _ hx => halfReverse_mem_halfGradedPiece_iff.2 hx) ν x).symm

end Half

end TauCeti
