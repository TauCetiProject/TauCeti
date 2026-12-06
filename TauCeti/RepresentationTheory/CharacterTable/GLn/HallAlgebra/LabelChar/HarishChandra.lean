/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.HarishChandra
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Basic
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction

/-!
# Harish-Chandra induction and degree formula for Green's class functions `Ξ_c`

This file expresses the restriction of Green's class function `Ξ_c = labelChar T c` to `GL_n(k)`
in terms of Harish-Chandra induction from block upper triangular parabolic subgroups, and records
the resulting degree formulas.

## Main results

* `TauCeti.HallAlgebra.toClassFunction_labelChar_mul_eq_harishChandraInd`: for polynomials
  `c₁, c₂ ∈ k[X]` and index types of cardinalities `deg c₁` and `deg c₂`, the restriction of
  `Ξ_{c₁ * c₂}` to `GL (n₁ ⊕ n₂) k` is the binary Harish-Chandra induction of `Ξ_{c₁}` and
  `Ξ_{c₂}`.
* `TauCeti.HallAlgebra.toClassFunction_labelChar_prod_eq_indClassFun`: for a finite ordered family
  of polynomials `P : ι → k[X]` and a block ranking `b : n → ι` whose block sizes equal
  `(P a).natDegree`, the restriction of `Ξ_{∏ a ∈ s, P a}` to `GL n k` is the class function
  induced from the block upper triangular parabolic subgroup `blockTriangularGroup k b` of the
  product of the restrictions of `Ξ_{P a}` on the diagonal blocks.
* `TauCeti.HallAlgebra.toClassFunction_labelChar_prod_greenTau_eq_indClassFun`: when each `P a`
  is irreducible, `Ξ_{∏ a ∈ s, P a}` on `GL n k` is the Harish-Chandra induction from
  `blockTriangularGroup k b` of the product of Green's cuspidal functions `τ_{P a}` on the
  diagonal blocks.
* `TauCeti.HallAlgebra.toClassFunction_labelChar_prod_one_eq_index_mul_prod_greenTau`: evaluating
  at `1 ∈ GL n k` expresses the degree of `Ξ_{∏ a ∈ s, P a}` as the parabolic index
  `[GL n k : blockTriangularGroup k b]` times the product of the cuspidal degrees `τ_{P a}(1)`.
* `TauCeti.HallAlgebra.toClassFunction_labelChar_one_eq_div`: for nonzero `c ∈ k[X]` splitting
  over `K` and `|n| = deg c`, the explicit division form of Green's degree formula
  `Ξ_c(1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1) / ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1)`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, *Representations of finite classical groups: a Hopf algebra approach*,
  Lecture Notes in Math. 869 (1981).

## Provenance

* New comparison results built on `TauCeti.HallAlgebra.labelChar`,
  `TauCeti.HallAlgebra.harishChandraInd`, and
  `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun` (whose underlying
  `HallAlgebra` framework is adapted from `src/Lib/LocalGL/Green/` in `grh-lean`,
  https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix Polynomial UniqueFactorizationMonoid Finset
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {K : Type*} [Field K] [Algebra k K]

/-- On `GL (n₁ ⊕ n₂) k`, the restriction of `Ξ_{c₁ * c₂}` is the binary Harish-Chandra induction
of the restrictions of `Ξ_{c₁}` and `Ξ_{c₂}` when `|n₁| = deg c₁` and `|n₂| = deg c₂`. -/
theorem toClassFunction_labelChar_mul_eq_harishChandraInd [Fintype k] (T : MulChar K ℂ)
    {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
    {c₁ c₂ : k[X]} (h₁ : Fintype.card n₁ = c₁.natDegree) (h₂ : Fintype.card n₂ = c₂.natDegree) :
    (labelChar T (c₁ * c₂)).toClassFunction (n₁ ⊕ n₂) =
      harishChandraInd ((labelChar T c₁).toClassFunction n₁)
        ((labelChar T c₂).toClassFunction n₂) := by
  have hmul : labelChar T (c₁ * c₂) =
      rankPart (Fintype.card n₁) (labelChar T c₁) *
        rankPart (Fintype.card n₂) (labelChar T c₂) := by
    rw [map_mul, h₁, h₂, rankPart_labelChar, rankPart_labelChar]
  rw [hmul]
  exact toClassFunction_rankPart_mul_rankPart_eq_harishChandraInd (labelChar T c₁) (labelChar T c₂)

/-- On `GL n k`, the restriction of `Ξ_{∏ a ∈ s, P a}` is the class function induced from the
parabolic subgroup `blockTriangularGroup k b` of the product of the restrictions of `Ξ_{P a}` on
the diagonal blocks, whenever each block has cardinality `(P a).natDegree`. -/
theorem toClassFunction_labelChar_prod_eq_indClassFun (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((labelChar T (P a)).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  have hprod : labelChar T (∏ a ∈ s, P a) =
      ∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (labelChar T (P a)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun a ha ↦ by rw [hdeg a ha, rankPart_labelChar]
  rw [hprod]
  exact toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ labelChar T (P a)) hs

/-- On `GL n k`, when `P : ι → k[X]` is a family of irreducible polynomials whose degrees match
the block sizes of `b : n → ι`, the restriction of `Ξ_{∏ a ∈ s, P a}` is the Harish-Chandra
induction from `blockTriangularGroup k b` of the product of Green's cuspidal functions `τ_{P a}`
on the diagonal blocks. -/
theorem toClassFunction_labelChar_prod_greenTau_eq_indClassFun (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hirr : ∀ a ∈ s, Irreducible (P a))
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((greenTau T (P a)).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  rw [toClassFunction_labelChar_prod_eq_indClassFun T b P hs hdeg]
  congr 1
  funext p
  exact Finset.prod_congr rfl fun a ha ↦ by rw [labelChar_eq_greenTau T (hirr a ha)]

/-- Evaluating `Ξ_{∏ a ∈ s, P a}` at `1 ∈ GL n k` gives the parabolic index
`[GL n k : blockTriangularGroup k b]` times the product of the cuspidal degrees `τ_{P a}(1)`. -/
theorem toClassFunction_labelChar_prod_one_eq_index_mul_prod_greenTau (T : MulChar K ℂ)
    {ι : Type*} [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (P : ι → k[X]) {s : Finset ι} (hs : ∀ i, b i ∈ s)
    (hirr : ∀ a ∈ s, Irreducible (P a))
    (hdeg : ∀ a ∈ s, Fintype.card {i // b i = a} = (P a).natDegree) :
    ((labelChar T (∏ a ∈ s, P a)).toClassFunction n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) *
        ∏ a ∈ s, ((greenTau T (P a)).toClassFunction {i // b i = a}).val 1 := by
  rw [congrFun (toClassFunction_labelChar_prod_greenTau_eq_indClassFun T b P hs hirr hdeg) 1]
  classical
  let _ := Fintype.ofFinite (GL n k ⧸ blockTriangularGroup k b)
  simp [Subgroup.indClassFun_apply, Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]

open scoped Classical in
/-- **Green's degree formula in division form** for `Ξ_c = labelChar T c`: for nonzero `c ∈ k[X]`
splitting over `K` and `|n| = deg c`,
`Ξ_c(1) = ∏_{i < |n|} (|k| ^ (i + 1) - 1) / ∏_{P ∈ normalizedFactors c} (|k| ^ deg P - 1)`. -/
theorem toClassFunction_labelChar_one_eq_div (T : MulChar K ℂ) {c : k[X]} (hc : c ≠ 0)
    (hsplits : (c.map (algebraMap k K)).Splits) {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Fintype.card n = c.natDegree) :
    ((labelChar T c).toClassFunction n).val 1 =
      (∏ i ∈ range (Fintype.card n), ((Nat.card k : ℂ) ^ (i + 1) - 1)) /
        ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod := by
  have hden :
      ((normalizedFactors c).map fun P ↦ (Nat.card k : ℂ) ^ P.natDegree - 1).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun hx ↦ ?_
    obtain ⟨P, hP, hPx⟩ := Multiset.mem_map.mp hx
    have hq : 1 < Nat.card k := Finite.one_lt_card
    have hd : 0 < P.natDegree := (irreducible_of_normalized_factor P hP).natDegree_pos
    have hpow : (1 : ℕ) < Nat.card k ^ P.natDegree := one_lt_pow₀ hq hd.ne'
    have hne : ((Nat.card k ^ P.natDegree : ℕ) : ℂ) ≠ (1 : ℂ) := by exact_mod_cast hpow.ne'
    exact hne (by simpa [sub_eq_zero] using hPx)
  exact eq_div_of_mul_eq hden (toClassFunction_labelChar_one_mul_prod T hc hsplits hn)

end TauCeti.HallAlgebra
