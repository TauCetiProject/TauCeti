/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.MultipleZeta.EndpointLimit
public import TauCeti.NumberTheory.MultipleZeta.Stuffle

/-!
# The shuffle relation between multiple zeta values

An admissible index `k = (k₁, …, k_r)` is encoded by the word `0^(k₁-1) 1 ⋯ 0^(k_r-1) 1`, and
`ζ(k)` is the limit of the iterated integral `I_{a,b}` of that word as `a → 0⁺` and `b → 1⁻`
(`TauCeti.MultipleZeta.tendsto_iteratedIntegral_kernel_encode`). On every compact subinterval of
`(0, 1)` the iterated integrals multiply by the shuffle product of words
(`TauCeti.MultipleZeta.iteratedIntegral_kernel_mul`). The shuffles of two admissible words (empty,
or starting in `0` and ending in `1`) are again admissible, so each of them is the word of an
admissible index, and passing to the endpoint limit gives the *shuffle relation*
```text
ζ(k) ζ(l) = ∑_{w ∈ encode k sh encode l} ζ(decode w),
```
the shuffles counted with multiplicity. Together with the stuffle relation
`ζ(k) ζ(l) = ∑_{w ∈ k * l} ζ(w)` (`TauCeti.multipleZeta_mul_eq_sum_stuffles`) these are the
convergent double shuffle relations of Ihara, Kaneko and Zagier.

The smallest instance is in weight four: `01 sh 01 = 4 · 0011 + 2 · 0101`, so
`ζ(2)² = 4 ζ(3, 1) + 2 ζ(2, 2)`, while the stuffle relation gives `ζ(2)² = 2 ζ(2, 2) + ζ(4)`.
Hence `4 ζ(3, 1) = ζ(4)`, that is `ζ(3, 1) = π⁴ / 360`.

## Main statements

* `TauCeti.MultipleZeta.IsIndexWord.of_mem_shuffles`,
  `TauCeti.MultipleZeta.IsAdmissibleWord.of_mem_shuffles`: shuffles of index words are index
  words, and shuffles of admissible words are admissible words.
* `TauCeti.multipleZeta_mul_eq_sum_shuffles`: the shuffle relation
  `ζ(k) ζ(l) = ∑_{w ∈ encode k sh encode l} ζ(decode w)` for admissible `k` and `l`.
* `TauCeti.sum_shuffles_eq_sum_stuffles`: the convergent double shuffle relation
  `∑_{w ∈ encode k sh encode l} ζ(decode w) = ∑_{w ∈ k * l} ζ(w)`.
* `TauCeti.multipleZeta_three_one`: `ζ(3, 1) = π⁴ / 360`.

## References

* K. Ihara, M. Kaneko, D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compositio Math. 142 (2006), §§1–2.
-/

public section

noncomputable section

open Real Filter Topology Set

namespace TauCeti

namespace MultipleZeta

/-! ### Shuffles of index words and of admissible words -/

/-- Every shuffle of two index words (empty or ending in `1`) is an index word. -/
theorem IsIndexWord.of_mem_shuffles {u v w : List Bool} (hu : IsIndexWord u) (hv : IsIndexWord v)
    (hw : w ∈ List.shuffles u v) : IsIndexWord w := by
  induction u generalizing v w with
  | nil => simp_all
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp_all
    | cons b v ihv =>
      simp only [List.shuffles_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · have hne : w ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_of_mem_shuffles hw])
        exact (isIndexWord_cons hne).mpr (ihu hu.of_cons.1 hv hw)
      · have hne : w ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_of_mem_shuffles hw])
        exact (isIndexWord_cons hne).mpr (ihv hv.of_cons.1 hw)

/-- Every shuffle of two admissible words (empty, or starting in `0` and ending in `1`) is an
admissible word. -/
theorem IsAdmissibleWord.of_mem_shuffles {u v w : List Bool} (hu : IsAdmissibleWord u)
    (hv : IsAdmissibleWord v) (hw : w ∈ List.shuffles u v) : IsAdmissibleWord w := by
  rcases u with _ | ⟨a, u⟩
  · simpa [List.eq_of_mem_singleton (by simpa using hw)] using hv
  rcases v with _ | ⟨b, v⟩
  · simpa [List.eq_of_mem_singleton (by simpa using hw)] using hu
  have hw' := IsIndexWord.of_mem_shuffles hu.isIndexWord hv.isIndexWord hw
  obtain ⟨rfl, -, -⟩ := (isAdmissibleWord_cons a u).mp hu
  obtain ⟨rfl, -, -⟩ := (isAdmissibleWord_cons b v).mp hv
  simp only [List.shuffles_cons_cons, List.mem_append, List.mem_map] at hw
  rcases hw with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;>
  · have hne : w ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_of_mem_shuffles hw])
    exact (isAdmissibleWord_cons _ _).mpr ⟨rfl, hne, (isIndexWord_cons hne).mp hw'⟩

end MultipleZeta

open MultipleZeta

/-! ### The shuffle relation -/

/-- **Shuffle relation.** For admissible indices `k` and `l`, the product of their multiple zeta
values is the sum of the multiple zeta values of the shuffles of their words, counted with
multiplicity: `ζ(k) ζ(l) = ∑_{w ∈ encode k sh encode l} ζ(decode w)`. Each shuffle is the word of
an admissible index (`TauCeti.MultipleZeta.IsAdmissibleWord.of_mem_shuffles`). For example
`01 sh 01 = 4 · 0011 + 2 · 0101` gives `ζ(2)² = 4 ζ(3, 1) + 2 ζ(2, 2)`. -/
theorem multipleZeta_mul_eq_sum_shuffles {k l : List ℕ} (hk : Admissible k) (hl : Admissible l) :
    multipleZeta k * multipleZeta l =
      ((List.shuffles (encode k) (encode l)).map (multipleZeta ∘ decode)).sum := by
  have hadm : ∀ w ∈ List.shuffles (encode k) (encode l), IsAdmissibleWord w := fun w hw ↦
    .of_mem_shuffles ((isAdmissibleWord_encode_iff hk.positiveIndex).mpr hk)
      ((isAdmissibleWord_encode_iff hl.positiveIndex).mpr hl) hw
  have hlim : ∀ w ∈ List.shuffles (encode k) (encode l),
      Tendsto (fun p : ℝ × ℝ ↦ iteratedIntegral kernel p.1 p.2 w) (𝓝[>] 0 ×ˢ 𝓝[<] 1)
        (𝓝 ((multipleZeta ∘ decode) w)) := fun w hw ↦ by
    simpa [encode_decode (hadm w hw).isIndexWord] using
      tendsto_iteratedIntegral_kernel_encode ((admissible_decode_iff (hadm w hw).isIndexWord).mpr
        (hadm w hw))
  refine tendsto_nhds_unique ((tendsto_iteratedIntegral_kernel_encode hk).mul
    (tendsto_iteratedIntegral_kernel_encode hl)) ((tendsto_list_sum _ hlim).congr' ?_)
  filter_upwards [(eventually_mem_set.2 (Ioo_mem_nhdsGT zero_lt_one)).prod_mk
    (eventually_mem_set.2 (Ioo_mem_nhdsLT zero_lt_one))] with p ⟨hp₁, hp₂⟩
  rw [iteratedIntegral_kernel_mul hp₁ hp₂]

/-- **Convergent double shuffle relation.** For admissible indices `k` and `l`, the shuffle and
stuffle expansions of `ζ(k) ζ(l)` agree:
`∑_{w ∈ encode k sh encode l} ζ(decode w) = ∑_{w ∈ k * l} ζ(w)`. -/
theorem sum_shuffles_eq_sum_stuffles {k l : List ℕ} (hk : Admissible k) (hl : Admissible l) :
    ((List.shuffles (encode k) (encode l)).map (multipleZeta ∘ decode)).sum =
      ((stuffles k l).map multipleZeta).sum := by
  rw [← multipleZeta_mul_eq_sum_shuffles hk hl, multipleZeta_mul_eq_sum_stuffles hk hl]

/-- `ζ(3, 1) = π⁴ / 360`, so that `4 ζ(3, 1) = ζ(4)`: the double shuffle relation for `ζ(2)²`
reads `4 ζ(3, 1) + 2 ζ(2, 2) = 2 ζ(2, 2) + ζ(4)`. -/
theorem multipleZeta_three_one : multipleZeta [3, 1] = π ^ 4 / 360 := by
  have h := sum_shuffles_eq_sum_stuffles (k := [2]) (l := [2]) (by simp) (by simp)
  have hsh : List.shuffles (encode [2]) (encode [2]) =
      [[false, true, false, true], [false, false, true, true], [false, false, true, true],
        [false, false, true, true], [false, false, true, true], [false, true, false, true]] := by
    simp [List.replicate_succ]
  have hst : stuffles [2] [2] = [[2, 2], [2, 2], [4]] := by simp [stuffles_cons_cons]
  simp only [hsh, hst, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_apply, decode_false, decodeAux_false, decodeAux_true, decode_true, decode_nil,
    multipleZeta_four] at h
  linear_combination (1 / 4 : ℝ) * h

end TauCeti
