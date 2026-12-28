/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Quotient
public import TauCeti.QuantumGroups.HalfAlgebra.SkewDerivative.Grading
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import TauCeti.Algebra.DirectSum.Lowering

/-!
# The multidegree on quotients of the free algebra

Let `T` be the free algebra on generators `θᵢ`, graded by multidegree in `I →₀ ℕ`, and let `𝔍` be a
two-sided ideal of `T`. The image in `T / 𝔍` of the component of degree `ν` is
`GradedAlgebra.quotientPiece 𝒯 𝔍 ν`. The descended skew derivatives `Lᵢ` and `Rᵢ` map the image of
degree `ν + αᵢ` to the one of degree `ν`, with `αᵢ` the `i`th unit vector, and vanish on those whose
degree does not involve `αᵢ`. The descended word reversal preserves these images. No homogeneity of
`𝔍` is needed for this.

If the images form a decomposition of `T / 𝔍`, as they do for a homogeneous ideal
(`GradedAlgebra.gradedAlgebraQuotientPiece`), the components of `Lᵢ x`, `Rᵢ x` and of the reversal
of `x` follow.

These statements apply to every quotient treated in `TauCeti.HalfQuotient`; for Lusztig's half
algebra they are stated in terms of `TauCeti.halfRemove`, `TauCeti.halfRemoveRight` and
`TauCeti.halfReverse`.

## Main results

* `TauCeti.HalfQuotient.reverse_mem_quotientPiece_iff`: the reversal preserves the multidegree.
* `TauCeti.HalfQuotient.remove_mem_quotientPiece`: `Lᵢ` lowers the multidegree by `αᵢ`.
* `TauCeti.HalfQuotient.remove_eq_zero_of_mem_quotientPiece`,
  `TauCeti.HalfQuotient.iterate_remove_eq_zero_of_mem_quotientPiece`: `Lᵢⁿ` vanishes in degree `ν`
  for `n > νᵢ`.
* `TauCeti.HalfQuotient.decompose_remove`: the components of `Lᵢ x`.

The statements on `Lᵢ` have versions for `Rᵢ`, with `removeRight`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §1.2.
-/

public section

namespace TauCeti.HalfQuotient

open _root_.DirectSum Finsupp FreeAlgebra

open TauCeti.GradedAlgebra (mem_quotientPiece_iff mk_mem_quotientPiece quotientPiece wordSpan)

variable {R I : Type*} [CommRing R] (𝔍 : Ideal (FreeAlgebra R I)) [𝔍.IsTwoSided]

local notation "𝒯" => wordSpan R (ι R : I → FreeAlgebra R I) fun i => single i (1 : ℕ)
local notation "𝒬" => quotientPiece 𝒯 𝔍

/-! ### Word reversal -/

section Reverse

variable (hstar : ∀ x ∈ 𝔍, star x ∈ 𝔍)

/-- The descended word reversal preserves the multidegree. -/
@[simp high]
theorem reverse_mem_quotientPiece_iff {ν : I →₀ ℕ} {x : FreeAlgebra R I ⧸ 𝔍} :
    reverse 𝔍 hstar x ∈ 𝒬 ν ↔ x ∈ 𝒬 ν := by
  have h {x} (hx : x ∈ 𝒬 ν) : reverse 𝔍 hstar x ∈ 𝒬 ν := by
    obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒯 𝔍).1 hx
    rw [reverse_mk]
    exact mk_mem_quotientPiece 𝒯 𝔍 (star_mem_wordSpan ha)
  exact ⟨fun hx => reverse_reverse 𝔍 hstar x ▸ h hx, h⟩

/-- The descended word reversal commutes with the projections to the multidegrees. -/
theorem decompose_reverse [DecidableEq I] [Decomposition 𝒬] (ν : I →₀ ℕ)
    (x : FreeAlgebra R I ⧸ 𝔍) :
    (decompose 𝒬 (reverse 𝔍 hstar x) ν : FreeAlgebra R I ⧸ 𝔍) =
      reverse 𝔍 hstar (decompose 𝒬 x ν) :=
  decompose_map_of_comap 𝒬 𝒬 (reverse 𝔍 hstar) id
    (fun _ _ => (reverse_mem_quotientPiece_iff 𝔍 hstar).2) (by simp) ν x

end Reverse

/-! ### Skew derivatives -/

variable [DecidableEq I] (hσ : ∀ (c : I → R) x, x ∈ 𝔍 → diagScale c x ∈ 𝔍) {χ : I → I → R} {i : I}
  (hL : ∀ x, x ∈ 𝔍 → freeRemove χ i x ∈ 𝔍) (hR : ∀ x, x ∈ 𝔍 → freeRemoveRight χ i x ∈ 𝔍)

section Mem

variable {ν : I →₀ ℕ} {x : FreeAlgebra R I ⧸ 𝔍}

/-- The descended left skew derivative `Lᵢ` lowers the multidegree by `αᵢ`. -/
theorem remove_mem_quotientPiece (hx : x ∈ 𝒬 (ν + single i 1)) : remove 𝔍 hσ χ i hL x ∈ 𝒬 ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒯 𝔍).1 hx
  rw [remove_mk]
  exact mk_mem_quotientPiece 𝒯 𝔍 (freeRemove_mem_wordSpan χ ha)

/-- The descended left skew derivative `Lᵢ` vanishes in the multidegrees `ν` with `νᵢ = 0`. -/
theorem remove_eq_zero_of_mem_quotientPiece (hν : ν i = 0) (hx : x ∈ 𝒬 ν) :
    remove 𝔍 hσ χ i hL x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒯 𝔍).1 hx
  rw [remove_mk, freeRemove_eq_zero_of_mem_wordSpan χ hν ha, map_zero]

/-- The descended right skew derivative `Rᵢ` lowers the multidegree by `αᵢ`. -/
theorem removeRight_mem_quotientPiece (hx : x ∈ 𝒬 (ν + single i 1)) :
    removeRight 𝔍 χ i hR x ∈ 𝒬 ν := by
  obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒯 𝔍).1 hx
  rw [removeRight_mk]
  exact mk_mem_quotientPiece 𝒯 𝔍 (freeRemoveRight_mem_wordSpan χ ha)

/-- The descended right skew derivative `Rᵢ` vanishes in the multidegrees `ν` with `νᵢ = 0`. -/
theorem removeRight_eq_zero_of_mem_quotientPiece (hν : ν i = 0) (hx : x ∈ 𝒬 ν) :
    removeRight 𝔍 χ i hR x = 0 := by
  obtain ⟨a, ha, rfl⟩ := (mem_quotientPiece_iff 𝒯 𝔍).1 hx
  rw [removeRight_mk, freeRemoveRight_eq_zero_of_mem_wordSpan χ hν ha, map_zero]

/-- The iterate `Lᵢⁿ` of the descended left skew derivative vanishes in multidegree `ν` for
`n > νᵢ`. -/
theorem iterate_remove_eq_zero_of_mem_quotientPiece {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒬 ν) :
    (remove 𝔍 hσ χ i hL)^[n] x = 0 :=
  iterate_eq_zero_of_mem_of_lower 𝒬 _ (fun _ _ => remove_mem_quotientPiece 𝔍 hσ hL)
    (fun _ _ => remove_eq_zero_of_mem_quotientPiece 𝔍 hσ hL) hn hx

/-- The iterate `Rᵢⁿ` of the descended right skew derivative vanishes in multidegree `ν` for
`n > νᵢ`. -/
theorem iterate_removeRight_eq_zero_of_mem_quotientPiece {n : ℕ} (hn : ν i < n) (hx : x ∈ 𝒬 ν) :
    (removeRight 𝔍 χ i hR)^[n] x = 0 :=
  iterate_eq_zero_of_mem_of_lower 𝒬 _ (fun _ _ => removeRight_mem_quotientPiece 𝔍 hR)
    (fun _ _ => removeRight_eq_zero_of_mem_quotientPiece 𝔍 hR) hn hx

end Mem

variable (ν : I →₀ ℕ) (x : FreeAlgebra R I ⧸ 𝔍)

/-- The component of `Lᵢ x` in multidegree `ν` is `Lᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in a quotient of the free algebra decomposed by multidegree. -/
theorem decompose_remove [Decomposition 𝒬] :
    (decompose 𝒬 (remove 𝔍 hσ χ i hL x) ν : FreeAlgebra R I ⧸ 𝔍) =
      remove 𝔍 hσ χ i hL (decompose 𝒬 x (ν + single i 1)) :=
  decompose_map_of_lower 𝒬 _ (fun _ _ => remove_mem_quotientPiece 𝔍 hσ hL)
    (fun _ _ => remove_eq_zero_of_mem_quotientPiece 𝔍 hσ hL) ν x

/-- The component of `Rᵢ x` in multidegree `ν` is `Rᵢ` of the component of `x` in multidegree
`ν + αᵢ`, in a quotient of the free algebra decomposed by multidegree. -/
theorem decompose_removeRight [Decomposition 𝒬] :
    (decompose 𝒬 (removeRight 𝔍 χ i hR x) ν : FreeAlgebra R I ⧸ 𝔍) =
      removeRight 𝔍 χ i hR (decompose 𝒬 x (ν + single i 1)) :=
  decompose_map_of_lower 𝒬 _ (fun _ _ => removeRight_mem_quotientPiece 𝔍 hR)
    (fun _ _ => removeRight_eq_zero_of_mem_quotientPiece 𝔍 hR) ν x

end TauCeti.HalfQuotient
