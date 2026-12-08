/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Additive.Equivalence
public import TauCeti.InformationTheory.Coding.Binary.Golay.Basic

/-!
# Sextets of the extended binary Golay code

A *sextet* of the extended binary Golay code is a partition of the twenty-four coordinates into
six *tetrads*, sets of four coordinates, such that the union of any two of them is an octad, the
support of a codeword of weight eight. Sextets are the cosets of the code of minimum weight four,
and every set of four coordinates lies in exactly one of them; neither fact is proved here.

A sextet is recorded by a labelling `τ : Fin 24 → Fin 6` of the coordinates by their tetrads, and
`TauCeti.BinaryGolay.IsSextet τ` says that the six fibres of `τ` form a sextet. Two properties of
sextets are what the constructions built on them use. Since the code is self-dual and contains
the union of any two tetrads, a codeword meets all six tetrads in the same parity. And since the
sum of two tetrads is a codeword, so is the union of any even number of tetrads.

Conway's isometry of the Leech lattice attached to a sextet, defined in
`TauCeti.GroupTheory.SpecificGroups.Sporadic.Conway.Sextet`, rests on these two properties.

## Main declarations

* `TauCeti.BinaryGolay.IsSextet`: a labelling of the coordinates whose fibres form a sextet.
* `TauCeti.BinaryGolay.IsSextet.sum_filter_eq`: a codeword meets all tetrads in the same parity.
* `TauCeti.BinaryGolay.IsSextet.comp_mem_code`: a word constant on the tetrads, with values
  summing to zero, is a codeword.
* `TauCeti.BinaryGolay.IsSextet.sum_comp`: a function constant on the tetrads sums to four times
  the sum of its six values.
* `TauCeti.BinaryGolay.IsSextet.comp_symm`: a permutation automorphism of the code carries a
  sextet to a sextet.
* `TauCeti.BinaryGolay.standardSextet` and `TauCeti.BinaryGolay.isSextet_standardSextet`: the
  sextet containing the tetrad `{0, 1, 2, 3}`.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapters 10 and 11.
* R. A. Wilson, *The Finite Simple Groups*, §5.2.
-/

public section

namespace TauCeti.BinaryGolay

open Finset Matrix

/-- A labelling `τ` of the twenty-four coordinates by six labels is a **sextet** of the extended
binary Golay code when each of its six fibres, the *tetrads*, has four elements and the union of
any two distinct tetrads is the support of a codeword, necessarily an octad. -/
structure IsSextet (τ : Fin 24 → Fin 6) : Prop where
  /-- Each tetrad has four elements. -/
  card_filter_eq (k : Fin 6) : #{i | τ i = k} = 4
  /-- The union of two distinct tetrads is the support of a codeword. -/
  ite_mem_code (k l : Fin 6) (hkl : k ≠ l) :
    (fun i ↦ if τ i = k ∨ τ i = l then (1 : ZMod 2) else 0) ∈ code

namespace IsSextet

variable {τ : Fin 24 → Fin 6}

/-- **A Golay codeword meets the six tetrads of a sextet in the same parity**: the union of two
tetrads is a codeword, and the code is self-orthogonal. -/
theorem sum_filter_eq (hτ : IsSextet τ) {c : Fin 24 → ZMod 2} (hc : c ∈ code) (k l : Fin 6) :
    ∑ i with τ i = k, c i = ∑ i with τ i = l, c i := by
  obtain rfl | hkl := eq_or_ne k l
  · rfl
  have h := Submodule.isSelfOrthogonal_iff.mp isSelfDual_code.isSelfOrthogonal c hc _
    (hτ.ite_mem_code k l hkl)
  have hdisj : Disjoint (univ.filter fun i ↦ τ i = k) (univ.filter fun i ↦ τ i = l) :=
    disjoint_filter.mpr fun i _ (hik : τ i = k) (hil : τ i = l) ↦ hkl (hik.symm.trans hil)
  rw [dotProduct] at h
  simp only [mul_ite, mul_one, mul_zero] at h
  rwa [← sum_filter, filter_or, sum_union hdisj, CharTwo.add_eq_zero] at h

/-- **The union of an even number of tetrads of a sextet is a Golay codeword**: a binary word
which is constant on the tetrads, with values summing to zero, lies in the code. -/
theorem comp_mem_code (hτ : IsSextet τ) {a : Fin 6 → ZMod 2} (ha : ∑ k, a k = 0) :
    a ∘ τ ∈ code := by
  have key : a ∘ τ = ∑ k ∈ univ.erase 0,
      a k • fun i ↦ if τ i = k ∨ τ i = 0 then (1 : ZMod 2) else 0 := by
    funext i
    rw [Function.comp_apply, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h0 : τ i = 0
    · rw [← add_sum_erase _ _ (mem_univ 0), CharTwo.add_eq_zero] at ha
      simp only [h0, or_true, ite_true, ha]
    · simp only [h0, or_false]
      rw [sum_ite_eq, ite_eq_left (mem_erase.mpr ⟨h0, mem_univ _⟩)]
  rw [key]
  exact Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (hτ.ite_mem_code k 0 (ne_of_mem_erase hk))

/-- A function which is constant on the tetrads of a sextet sums to four times the sum of its six
values. -/
theorem sum_comp {M : Type*} [AddCommMonoid M] (hτ : IsSextet τ) (g : Fin 6 → M) :
    ∑ i, g (τ i) = 4 • ∑ k, g k := by
  rw [← sum_fiberwise' univ τ g, smul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [sum_const, hτ.card_filter_eq]

/-- A coordinate permutation preserving the Golay code carries a sextet to a sextet. -/
theorem comp_symm (hτ : IsSextet τ) {σ : Equiv.Perm (Fin 24)}
    (hσ : σ ∈ AdditiveCode.permutationAut code.toAddSubgroup) : IsSextet (τ ∘ σ.symm) where
  card_filter_eq k := (card_equiv σ.symm (by simp)).trans (hτ.card_filter_eq k)
  ite_mem_code k l hkl :=
    AdditiveCode.comp_symm_mem_of_mem_permutationAut hσ (hτ.ite_mem_code k l hkl)

end IsSextet

/-- The labelling of the coordinates by the six tetrads

```text
{0, 1, 2, 3}, {4, 17, 21, 23}, {5, 8, 12, 19}, {6, 14, 15, 20}, {7, 9, 10, 16}, {11, 13, 18, 22}
```

of the sextet of the extended binary Golay code containing the tetrad `{0, 1, 2, 3}`. -/
def standardSextet : Fin 24 → Fin 6 :=
  ![0, 0, 0, 0, 1, 2, 3, 4, 2, 4, 4, 5, 2, 5, 3, 3, 4, 1, 5, 2, 3, 1, 5, 1]

/-- The labelling `standardSextet`, listed coordinate by coordinate. -/
theorem standardSextet_def : standardSextet =
    ![0, 0, 0, 0, 1, 2, 3, 4, 2, 4, 4, 5, 2, 5, 3, 3, 4, 1, 5, 2, 3, 1, 5, 1] := (rfl)

/-- **The six tetrads of `standardSextet` form a sextet** of the extended binary Golay code: each
has four elements, and each of the fifteen unions of two of them is annihilated by the
parity-check matrix of the code. -/
theorem isSextet_standardSextet : IsSextet standardSextet where
  card_filter_eq := by decide
  ite_mem_code := by
    have hb : block = fun i j ↦ if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else
        if (i.val + j.val - 2) % 11 ∈ ({0, 1, 3, 4, 5, 9} : Finset ℕ) then 1 else 0 := by
      ext i j
      exact block_apply i j
    have key : ∀ k l : Fin 6, k ≠ l →
        generator *ᵥ (fun i ↦ if standardSextet i = k ∨ standardSextet i = l then (1 : ZMod 2)
          else 0) = 0 := by
      rw [generator_def, hb]
      decide +kernel
    intro k l hkl
    rw [← checkedBy_generator, Matrix.mem_checkedBy_iff]
    exact key k l hkl

end TauCeti.BinaryGolay
