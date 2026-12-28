/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.FreeAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative

import TauCeti.Algebra.DirectSum.Lowering

/-!
# The multidegree of the skew derivatives of the free algebra

Let `T` be the free algebra on generators `θᵢ`, graded by multidegree in `I →₀ ℕ`. The left and
right skew derivatives `Lᵢ` and `Rᵢ` lower the multidegree by `αᵢ`, the `i`th unit vector: they map
the component of degree `ν + αᵢ` to the one of degree `ν`, and they vanish on the components whose
degree does not involve `αᵢ`. So the component of `Lᵢ x` in degree `ν` is `Lᵢ` of the component of
`x` in degree `ν + αᵢ`, and `Lᵢⁿ` and `Rᵢⁿ` vanish on the component of degree `ν` for `n > νᵢ`.

The same statements for the quotients of `T` to which the skew derivatives descend are in
`TauCeti.QuantumGroups.HalfAlgebra.Quotient.Grading`, and for Lusztig's half algebra in
`TauCeti.QuantumGroups.HalfAlgebra.Grading`.

## Main results

* `TauCeti.freeRemove_mem_wordSpan`: `Lᵢ` lowers the multidegree by `αᵢ`.
* `TauCeti.freeRemove_eq_zero_of_mem_wordSpan`,
  `TauCeti.iterate_freeRemove_eq_zero_of_mem_wordSpan`: `Lᵢⁿ` vanishes in degree `ν` for `n > νᵢ`.
* `TauCeti.decompose_freeRemove`: the components of `Lᵢ x`.

The statements on `Lᵢ` have versions for `Rᵢ`, with `freeRemoveRight`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

noncomputable section

namespace TauCeti

open _root_.DirectSum Finsupp FreeAlgebra

open TauCeti.GradedAlgebra (prod_mem_wordSpan_of_eq wordSpan wordSpan_induction)

variable {R I : Type*} [CommSemiring R] [DecidableEq I] (χ : I → I → R) {i : I} {ν : I →₀ ℕ}
  {x : FreeAlgebra R I}

local notation "𝒯" => wordSpan R (ι R : I → FreeAlgebra R I) fun i => single i (1 : ℕ)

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

/-- The iterate `Lᵢⁿ` of the left skew derivative of the free algebra vanishes in multidegree `ν`
for `n > νᵢ`. -/
theorem iterate_freeRemove_eq_zero_of_mem_wordSpan {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒯 ν) :
    (freeRemove χ i)^[n] x = 0 :=
  iterate_eq_zero_of_mem_of_lower 𝒯 _ (fun _ _ => freeRemove_mem_wordSpan χ)
    (fun _ _ => freeRemove_eq_zero_of_mem_wordSpan χ) hn hx

/-- The iterate `Rᵢⁿ` of the right skew derivative of the free algebra vanishes in multidegree `ν`
for `n > νᵢ`. -/
theorem iterate_freeRemoveRight_eq_zero_of_mem_wordSpan {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒯 ν) :
    (freeRemoveRight χ i)^[n] x = 0 :=
  iterate_eq_zero_of_mem_of_lower 𝒯 _ (fun _ _ => freeRemoveRight_mem_wordSpan χ)
    (fun _ _ => freeRemoveRight_eq_zero_of_mem_wordSpan χ) hn hx

variable (i ν x)

/-- The component of `Lᵢ x` in multidegree `ν` is `Lᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in the free algebra. -/
theorem decompose_freeRemove :
    (decompose 𝒯 (freeRemove χ i x) ν : FreeAlgebra R I) =
      freeRemove χ i (decompose 𝒯 x (ν + single i 1)) :=
  decompose_map_of_lower 𝒯 _ (fun _ _ => freeRemove_mem_wordSpan χ)
    (fun _ _ => freeRemove_eq_zero_of_mem_wordSpan χ) ν x

/-- The component of `Rᵢ x` in multidegree `ν` is `Rᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in the free algebra. -/
theorem decompose_freeRemoveRight :
    (decompose 𝒯 (freeRemoveRight χ i x) ν : FreeAlgebra R I) =
      freeRemoveRight χ i (decompose 𝒯 x (ν + single i 1)) :=
  decompose_map_of_lower 𝒯 _ (fun _ _ => freeRemoveRight_mem_wordSpan χ)
    (fun _ _ => freeRemoveRight_eq_zero_of_mem_wordSpan χ) ν x

end TauCeti
