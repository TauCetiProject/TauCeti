/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import Mathlib.Data.Int.Interval
import TauCeti.Data.Fintype.Fiber.Numbering
import TauCeti.Order.Monotone.Basic

/-!
# K-dominant weights for indefinite unitary groups

For a labelling `ε` of the indices (for `U(p, q)`, the signs of `diag ε`) and an injective ranking
`o`, the weight `w` is `K`-dominant for `o` (`TauCeti.IsKDominant ε o w`) if `w b ≤ w a` whenever
`ε a = ε b` and `o a < o b`. Then a matrix `b` that is block diagonal for `ε` and triangular for
`o` satisfies `m_w(x b) = m_w(x) · ∏_a b_aa ^ w_a`
(`TauCeti.IsKDominant.principalMinorProd_mul_right`), and one that is block diagonal for `ε` and
triangular for the reversed ranking satisfies `m_w(b x) = (∏_a b_aa ^ w_a) · m_w(x)`
(`TauCeti.IsKDominant.principalMinorProd_mul_left`).

These equivariance identities are used in the holomorphic extension of coefficients of highest
vectors for `U(p, q)` and in Flensted-Jensen's integral formula for discrete series coefficients.

For an injective ranking `l` let `δ a = TauCeti.lowerCount ε l a` be the number of the `b` with
`ε b = ε a` and `l b < l a`. This is the half sum of the positive roots up to a constant on each
label. A weight `ν` is `K`-dominant for the order opposite to `l` if and only if `ν + δ` is strictly
increasing in `l` on each label (`TauCeti.isKDominant_toDual_iff_add_lowerCount`). In a numbering
of the labels by decreasing `l`, a dominant weight is antitone and `δ` counts the later indices
(`TauCeti.IsKDominant.antitone_comp_fiberNumbering`, `TauCeti.lowerCount_fiberNumbering`).

## Main definitions

* `TauCeti.IsKDominant ε o w`: `w` is antitone along `o` on each fibre of `ε`.
* `TauCeti.lowerCount ε l`: the weight `δ`.

## Main results

* `TauCeti.IsKDominant.blockTriangular_toDual`, `TauCeti.IsKDominant.blockTriangular`: a block
  diagonal triangular matrix is block triangular for the order given by `w`.
* `TauCeti.IsKDominant.principalMinorProd_mul_right`,
  `TauCeti.IsKDominant.principalMinorProd_mul_left`: equivariance under block diagonal triangular
  matrices.
* `TauCeti.isKDominant_toDual_iff_add_lowerCount`: `ν` is dominant for the order opposite
  to `l` if and only if `ν + δ` is strictly increasing in `l` on each label.
* `TauCeti.IsKDominant.antitone_comp_fiberNumbering`, `TauCeti.lowerCount_fiberNumbering`: a
  dominant weight and `δ` in a numbering of the labels by decreasing `l`.

## References

* M. Flensted-Jensen, *Discrete series for semisimple symmetric spaces*, Ann. of Math. 111 (1980),
  253–311.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0): the definition here follows `New.IsKDominant` in
  `src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean`, and the equivariance statements follow
  `New.IsKDominant.weightMinors_mul_borel` and `New.IsKDominant.weightMinors_oppBorel_mul` in
  `src/Lib/DiscreteSeries/Holomorphic/MaximalCompactMinors.lean`.
* `TauCeti.lowerCount` and `TauCeti.isKDominant_toDual_iff_add_lowerCount` are adapted from
  `New.HCParam.lowerCount` and `New.Orbital.isKDominant_sub_lowerCount` in
  `src/Lib/DiscreteSeries/Character/WeylCharacterFormula.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  Copyright 2026 Anthropic, PBC; descended from https://github.com/lsernau/grh-lean), where the
  labels are signs and `l` is integral and injective. The numbering lemmas are extracted from the
  proof of `New.Orbital.weyl_character_kTypeChar` in the same file.
-/

public section

open Finset

namespace TauCeti

variable {ι α β : Type*} [LinearOrder α]

/-- A weight `w` is **`K`-dominant** for a labelling `ε` and a ranking `o` of the indices if it is
antitone along `o` on each fibre of `ε`: `w b ≤ w a` whenever `ε a = ε b` and `o a < o b`. For the
unitary group of `diag ε`, whose maximal compact subgroup consists of the matrices that are block
diagonal for `ε`, these are the weights dominant for the Borel subgroup of that compact subgroup
determined by `o`. -/
def IsKDominant (ε : ι → β) (o : ι → α) (w : ι → ℤ) : Prop :=
  ∀ a b, ε a = ε b → o a < o b → w b ≤ w a

theorem isKDominant_iff {ε : ι → β} {o : ι → α} {w : ι → ℤ} :
    IsKDominant ε o w ↔ ∀ a b, ε a = ε b → o a < o b → w b ≤ w a :=
  Iff.rfl

/-- The number of the indices `b` with the label of `a` and `l b < l a`, as an integral weight. For
`l` injective on each label this is, up to a constant on each label, the half sum of the positive
roots `e_a - e_b`, where `ε b = ε a` and `l b < l a`. It is denoted by `δ`. -/
def lowerCount {ι α β : Type*} [Fintype ι] [DecidableEq β] [LT α] [DecidableLT α] (ε : ι → β)
    (l : ι → α) (a : ι) : ℤ :=
  #{b | ε b = ε a ∧ l b < l a}

theorem lowerCount_apply {ι α β : Type*} [Fintype ι] [DecidableEq β] [LT α] [DecidableLT α]
    (ε : ι → β) (l : ι → α) (a : ι) : lowerCount ε l a = #{b | ε b = ε a ∧ l b < l a} :=
  (rfl)

/-- Let `l` be injective on each label. A weight `ν` is dominant for the order opposite to `l`, that
is increasing in `l` on each label, if and only if `ν + δ` is strictly increasing in `l` on each
label, for `δ = TauCeti.lowerCount ε l`. -/
theorem isKDominant_toDual_iff_add_lowerCount [Fintype ι] [DecidableEq β] {ε : ι → β} {l : ι → α}
    (hl : Function.Injective fun a ↦ (ε a, l a)) {ν : ι → ℤ} :
    IsKDominant ε (OrderDual.toDual ∘ l) ν ↔ ∀ a b, ε a = ε b → l a < l b →
      (ν + lowerCount ε l) a < (ν + lowerCount ε l) b := by
  classical
  let below (a : ι) : Finset ι := {c | ε c = ε a ∧ l c < l a}
  have hsub {a b : ι} (hε : ε a = ε b) (hab : l a < l b) : below a ⊂ below b := by
    refine (ssubset_iff_of_subset fun c hc ↦ ?_).2 ⟨a, by simp [below, hε, hab], by simp [below]⟩
    simp only [below, mem_filter_univ] at hc ⊢
    exact ⟨hc.1.trans hε, hc.2.trans hab⟩
  rw [isKDominant_iff]
  have hδ (a : ι) : lowerCount ε l a = #(below a) := lowerCount_apply ε l a
  simp only [Pi.add_apply, hδ]
  refine ⟨fun hν a b hε hab ↦ ?_, fun h b a hε hab ↦ ?_⟩
  · exact add_lt_add_of_le_of_lt (hν b a hε.symm (OrderDual.toDual_lt_toDual.2 hab))
      (Int.ofNat_lt.2 (card_lt_card (hsub hε hab)))
  · -- The indices `c` with `l a ≤ l c < l b` have distinct values `ν c + δ c` in an interval.
    replace hab : l a < l b := OrderDual.toDual_lt_toDual.1 hab
    let κ (c : ι) : ℤ := ν c + #(below c)
    have hmem {c : ι} (hc : c ∈ below b \ below a) : ε c = ε b ∧ l c < l b ∧ l a ≤ l c := by
      simp only [below, mem_sdiff, mem_filter_univ, not_and, not_lt] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2 (hc.1.1.trans hε)⟩
    have hmaps : Set.MapsTo κ ↑(below b \ below a) ↑(Ico (κ a) (κ b)) := fun c hc ↦ by
      obtain ⟨hcε, hcb, hac⟩ := hmem hc
      refine coe_Ico (κ a) (κ b) ▸ ⟨?_, h c b hcε hcb⟩
      rcases hac.lt_or_eq with hlt | heq
      · exact (h a c (hε.symm.trans hcε.symm) hlt).le
      · exact (congrArg κ (hl (Prod.ext (hε.symm.trans hcε.symm) heq))).le
    have hinj : Set.InjOn κ ↑(below b \ below a) := fun c hc d hd hcd ↦
      hl.prodMk_of_forall_lt_imp_lt h (Prod.ext ((hmem hc).1.trans (hmem hd).1.symm) hcd)
    have hcard := card_le_card_of_injOn κ hmaps hinj
    have hsdiff := card_sdiff_add_card_eq_card (hsub hε.symm hab).subset
    have hIco := Int.card_Ico_of_le _ _ (h a b hε.symm hab).le
    simp only [κ] at hcard hIco
    omega

namespace IsKDominant

variable {R : Type*} [Zero R] {ε : ι → β} {o : ι → α} {w : ι → ℤ} {b : Matrix ι ι R}

/-- For a `K`-dominant weight `w`, a matrix that is block diagonal for `ε` and triangular for an
injective ranking `o` is block upper triangular for the decreasing values of `w`. -/
theorem blockTriangular_toDual (hw : IsKDominant ε o w) (ho : Function.Injective o)
    (hbε : ∀ a c, ε a ≠ ε c → b a c = 0) (hbo : b.BlockTriangular o) :
    b.BlockTriangular (OrderDual.toDual ∘ w) := by
  intro i j hij
  simp only [Function.comp_apply, OrderDual.toDual_lt_toDual] at hij
  by_cases hε : ε i = ε j
  · rcases lt_trichotomy (o i) (o j) with h | h | h
    · exact absurd (hw i j hε h) (not_le.mpr hij)
    · exact absurd (ho h ▸ hij) (lt_irrefl _)
    · exact hbo h
  · exact hbε i j hε

/-- For a `K`-dominant weight `w`, a matrix that is block diagonal for `ε` and triangular for the
reverse of an injective ranking `o` is block upper triangular for the increasing values of `w`. -/
theorem blockTriangular (hw : IsKDominant ε o w) (ho : Function.Injective o)
    (hbε : ∀ a c, ε a ≠ ε c → b a c = 0) (hbo : b.BlockTriangular (OrderDual.toDual ∘ o)) :
    b.BlockTriangular w := by
  intro i j hij
  by_cases hε : ε i = ε j
  · rcases lt_trichotomy (o i) (o j) with h | h | h
    · exact hbo (OrderDual.toDual_lt_toDual.mpr h)
    · exact absurd (ho h ▸ hij) (lt_irrefl _)
    · exact absurd (hw j i hε.symm h) (not_le.mpr hij)
  · exact hbε i j hε

variable {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {b : Matrix ι ι K}

/-- **Equivariance on the right.** For a `K`-dominant weight `w` and a matrix `b` that is block
diagonal for `ε` and triangular for an injective ranking `o`, with nonzero diagonal entries,
`m_w(x * b) = m_w(x) * Matrix.diagChar w b`. -/
theorem principalMinorProd_mul_right (hw : IsKDominant ε o w) (ho : Function.Injective o)
    (hbε : ∀ a c, ε a ≠ ε c → b a c = 0) (hbo : b.BlockTriangular o) (hd : ∀ a, b a a ≠ 0)
    (x : Matrix ι ι K) :
    (x * b).principalMinorProd w = x.principalMinorProd w * Matrix.diagChar w b := by
  rw [(hw.blockTriangular_toDual ho hbε hbo).principalMinorProd_mul_right,
    hbo.principalMinorProd_eq_diagChar ho hd]

/-- **Equivariance on the left.** For a `K`-dominant weight `w` and a matrix `b` that is block
diagonal for `ε` and triangular for the reverse of an injective ranking `o`, with nonzero
diagonal entries, `m_w(b * x) = Matrix.diagChar w b * m_w(x)`. -/
theorem principalMinorProd_mul_left (hw : IsKDominant ε o w) (ho : Function.Injective o)
    (hbε : ∀ a c, ε a ≠ ε c → b a c = 0) (hbo : b.BlockTriangular (OrderDual.toDual ∘ o))
    (hd : ∀ a, b a a ≠ 0) (x : Matrix ι ι K) :
    (b * x).principalMinorProd w = Matrix.diagChar w b * x.principalMinorProd w := by
  rw [(hw.blockTriangular ho hbε hbo).principalMinorProd_mul_left,
    hbo.principalMinorProd_eq_diagChar (OrderDual.toDual.injective.comp ho) hd]

end IsKDominant

/-! ### Numbering the fibres by decreasing `l` -/

section Numbering

variable {l : ι → α} {ε : ι → β} {N : β → ℕ}
  {e : ∀ τ, Fin (N τ) ≃ {i // ε i = τ}} (he : ∀ τ, StrictAnti fun a ↦ l (e τ a))
include he

/-- A weight that is dominant for the order opposite to `l` decreases along a numbering of the
fibres by decreasing `l`. -/
theorem IsKDominant.antitone_comp_fiberNumbering {ν : ι → ℤ}
    (hν : IsKDominant ε (OrderDual.toDual ∘ l) ν) (τ : β) : Antitone fun a ↦ ν (e τ a) := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact isKDominant_iff.1 hν _ _ ((e τ a).property.trans (e τ b).property.symm)
      (OrderDual.toDual_lt_toDual.2 (he τ hlt))

/-- In a numbering of the fibres by decreasing `l`, `δ` at the `i`-th index of the fibre `τ` is the
number of indices after it. -/
theorem lowerCount_fiberNumbering [Fintype ι] [DecidableEq β] (τ : β) (i : Fin (N τ)) :
    lowerCount ε l (e τ i) = N τ - 1 - i := by
  rw [lowerCount_apply, Function.filter_fiber_lt_eq_map_Ioi he, card_map, Fin.card_Ioi]
  have := i.isLt
  omega

end Numbering

end TauCeti
