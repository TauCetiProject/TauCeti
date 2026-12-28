/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
public import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Character.Basic
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.Induction.Character

/-!
# Character sums of parabolically induced Hall-algebra characters

Let `k` be a finite field, `b : n → ι` a ranking of the indices into a linear order with all levels
in a finset `s`, and `F a` elements of the Hall algebra whose restrictions to the diagonal blocks
`GL_{b⁻¹(a)}(k)` are characters of representations. The restriction to `GL_n(k)` of the
Hall-algebra product `Ξ = ∏ a ∈ s, rankPart #b⁻¹(a) (F a)` is the parabolic induction of
`p ↦ ∏ a ∈ s, F a (p_a)` (`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun`), so
by Frobenius reciprocity its character sum `∑ g, Ξ(g⁻¹) • A g` kills a vector `v` exactly when the
sum over the block upper triangular matrices `∑ p, (∏ a ∈ s, F a (p_a⁻¹)) • A p` kills every
translate `A y v`. Here `A g` need only act like a representation on the orbit of `v`.

## Main results

* `TauCeti.BlockTriangularGroup.exists_character_eq_prod_diagBlock`: a product of characters of
  the diagonal blocks is a character of the block upper triangular group.
* `TauCeti.HallAlgebra.exists_character_eq_prod_toClassFunction`: the same for the restrictions of
  the `F a` to the blocks.
* `TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart`: `conj (Ξ g) = Ξ g⁻¹`.
* `TauCeti.HallAlgebra.sum_toClassFunction_prod_rankPart_inv_smul_apply_eq_zero_iff`: the
  vanishing criterion above.

## References

Adapted from `New.sum_evalGL_prod_eq_zero_iff` in
`src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis) at `bc0e48a9c6` (Apache 2.0), which
descends from lsernau/grh-lean (Copyright 2026 Anthropic, PBC). There the characters `F a` are
asked to lift to themselves in Shintani's sense, which makes them characters, and the sums are
written with `conj (Ξ g)`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.BlockTriangularGroup

variable {K k : Type*} [Field K] [Field k] {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- **Products of block characters are characters.** For representations `V a` over a field `K` of
the diagonal blocks `GL_{b⁻¹(a)}(k)`, the product over `a ∈ s` of their characters at the diagonal
blocks is the character of a representation of the block upper triangular group. -/
theorem exists_character_eq_prod_diagBlock (b : n → ι) (s : Finset ι)
    (V : ∀ a, FDRep K (GL {i // b i = a} k)) :
    ∃ U : FDRep K (blockTriangularGroup k b), ∀ p,
      U.character p = ∏ a ∈ s, (V a).character (diagBlock b a p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨FDRep.of (Representation.trivial K _ K), fun p ↦ by
      rw [FDRep.character_of_trivial, Finset.prod_empty]⟩
  | insert a s ha ih =>
    obtain ⟨U, hU⟩ := ih
    refine ⟨FDRep.of ((V a).ρ.comp (diagBlock b a)) ⊗ U, fun p ↦ ?_⟩
    rw [FDRep.char_tensor, Pi.mul_apply, hU, Finset.prod_insert ha, FDRep.character_of,
      Representation.character_comp, Function.comp_apply, FDRep.character_ρ]

end TauCeti.BlockTriangularGroup

namespace TauCeti.HallAlgebra

open Matrix

variable {k : Type*} [Field k] {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The block product is a character.** If each `F a`, `a ∈ s`, restricts on `GL_{b⁻¹(a)}(k)` to
the character of a representation, then `p ↦ ∏ a ∈ s, F a (p_a)` is the character of a
representation of the block upper triangular group. -/
theorem exists_character_eq_prod_toClassFunction (b : n → ι) (F : ι → HallAlgebra k)
    {s : Finset ι} (hF : ∀ a ∈ s, ∃ V : FDRep ℂ (GL {i // b i = a} k),
      V.character = ((F a).toClassFunction {i // b i = a}).val) :
    ∃ U : FDRep ℂ (blockTriangularGroup k b), U.character = fun p ↦ ∏ a ∈ s,
      ((F a).toClassFunction {i // b i = a}).val (BlockTriangularGroup.diagBlock b a p) := by
  have (a : ι) : Nonempty (FDRep ℂ (GL {i // b i = a} k)) :=
    ⟨FDRep.of (Representation.trivial ℂ _ ℂ)⟩
  choose! V hV using hF
  obtain ⟨U, hU⟩ := BlockTriangularGroup.exists_character_eq_prod_diagBlock b s V
  exact ⟨U, funext fun p ↦ by
    rw [hU]
    exact Finset.prod_congr rfl fun a ha ↦ by rw [hV a ha]⟩

section Finite

variable [Finite k]

/-- **Conjugate values of parabolically induced characters.** Let `b : n → ι` have all levels in
`s`, and let each `F a`, `a ∈ s`, restrict on `GL_{b⁻¹(a)}(k)` to the character of a
representation. Then the values of the Hall-algebra product
`Ξ = ∏ a ∈ s, rankPart #b⁻¹(a) (F a)` on `GL_n(k)` satisfy `conj (Ξ g) = Ξ g⁻¹`. -/
theorem star_toClassFunction_prod_rankPart (b : n → ι) (F : ι → HallAlgebra k) {s : Finset ι}
    (hs : ∀ i, b i ∈ s)
    (hF : ∀ a ∈ s, ∃ V : FDRep ℂ (GL {i // b i = a} k),
      V.character = ((F a).toClassFunction {i // b i = a}).val) (g : GL n k) :
    star (((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val g) =
      ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val g⁻¹ := by
  obtain ⟨U, hU⟩ := exists_character_eq_prod_toClassFunction b F hF
  rw [toClassFunction_prod_rankPart_eq_indClassFun b F hs, ← hU,
    Subgroup.indClassFun_ofFDRep_character]
  exact FDRep.conj_char _ g

end Finite

variable [Fintype k] [DecidableEq k] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Character sums of parabolically induced characters.** Let `b : n → ι` have all levels in
`s`, and let each `F a`, `a ∈ s`, restrict on `GL_{b⁻¹(a)}(k)` to the character of a representation.
Let `A g` be linear maps acting on the orbit of `v` like a representation of `GL_n(k)`. Then the
character sum of the Hall-algebra product `Ξ = ∏ a ∈ s, rankPart #b⁻¹(a) (F a)` kills `v`,
`∑ g, Ξ(g⁻¹) • A g v = 0`, exactly when for every `y` the sum over the block upper triangular `p`
of `∏ a ∈ s, F a ((p⁻¹)_a) • A (p * y) v` vanishes. -/
theorem sum_toClassFunction_prod_rankPart_inv_smul_apply_eq_zero_iff (b : n → ι)
    (F : ι → HallAlgebra k) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hF : ∀ a ∈ s, ∃ V : FDRep ℂ (GL {i // b i = a} k),
      V.character = ((F a).toClassFunction {i // b i = a}).val)
    [DecidablePred (· ∈ blockTriangularGroup k b)]
    (A : GL n k → Module.End ℂ W) {v : W} (hA : ∀ g x, A g (A x v) = A (g * x) v) :
    ∑ g, ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val g⁻¹ •
        A g v = 0 ↔
      ∀ y, ∑ p : blockTriangularGroup k b, (∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val
        (BlockTriangularGroup.diagBlock b a p⁻¹)) • A (p * y) v = 0 := by
  obtain ⟨U, hU⟩ := exists_character_eq_prod_toClassFunction b F hF
  rw [toClassFunction_prod_rankPart_eq_indClassFun b F hs, ← hU,
    FDRep.sum_indClassFun_character_inv_smul_apply_eq_zero_iff U A hA]
  simp only [hU]

end TauCeti.HallAlgebra
