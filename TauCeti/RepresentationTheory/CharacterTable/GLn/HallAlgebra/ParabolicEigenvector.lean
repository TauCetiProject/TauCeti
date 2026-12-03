/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Monotone.Monovary
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.ParabolicInduction
public import TauCeti.RepresentationTheory.Induction.Eigenvector

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Order
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Parabolic eigenvectors from Hall-algebra determinant-character products

For a finite field `k`, a finite index type `n`, a finite linear order `ι`, a ranking `b : n → ι`,
and characters `χ : ι → MulChar k ℂ`, the restriction to `GL n k` of
`∏ a : ι, rankPart #{i | b i = a} (χ a).detChar` equals `(blockTriangularGroup k b).indClassFun` of
`BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)`. Conjugating replaces `detProdChar`
by its inverse, so `Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section`
extracts a nonzero parabolic `detProdChar`-eigenvector from any nonvanishing conjugate character
sum, and combining with a monotone ranking of prescribed fiber sizes `m` produces both `b` and `y`.

## Main results

* `TauCeti.HallAlgebra.exists_monotone_card_fiber`, `exists_monovary_card_fiber`: monotone /
  `Monovary e` rankings `b : n → ι` with prescribed fiber sizes `m`.
* `TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_indClassFun`,
  `star_toClassFunction_prod_rankPart_detChar`: `indClassFun` formulas for the Hall-algebra
  determinant-character product and its complex conjugate.
* `TauCeti.HallAlgebra.exists_parabolic_eigenvector_section`, `exists_parabolic_eigenvector`,
  `exists_monotone_parabolic_eigenvector_section`: parabolic `detProdChar`-eigenvector extraction.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.exists_monovary_card_fiber` and
  `New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero`.
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

section MonotoneFiber

/-- For finite linear orders `n` and `ι` and `m : ι → ℕ` summing to `Fintype.card n`, there exists
a monotone map `b : n → ι` whose fiber over each `a : ι` has cardinality `m a`. -/
theorem exists_monotone_card_fiber {n ι : Type*} [Fintype n] [LinearOrder n]
    [Fintype ι] [LinearOrder ι] {m : ι → ℕ} (hm : ∑ a : ι, m a = Fintype.card n) :
    ∃ b : n → ι, Monotone b ∧ ∀ a : ι, Fintype.card {i : n // b i = a} = m a := by
  let e : n ≃o Fin (Fintype.card n) := (Fintype.orderIsoFinOfCardEq n rfl).symm
  let u : Fin (Fintype.card n) ≃ Σ a : ι, Fin (m a) := Fintype.equivOfCardEq (by simp [hm])
  let τ : Equiv.Perm (Fin (Fintype.card n)) := Tuple.sort (Sigma.fst ∘ u)
  refine ⟨Sigma.fst ∘ u ∘ τ ∘ e, (Tuple.monotone_sort (Sigma.fst ∘ u)).comp e.monotone,
    fun a ↦ ?_⟩
  let h_fiber : {i : n // (Sigma.fst ∘ u ∘ τ ∘ e) i = a} ≃ Fin (m a) :=
    (Equiv.subtypeEquivOfSubtype (e.toEquiv.trans (τ.trans u))).trans (Equiv.sigmaSubtype a)
  simpa using Fintype.card_congr h_fiber

/-- An index type `n` ordered via `e : n ≃ α` into a finite linear order `α` admits a map
`b : n → ι` with `Monovary e b` and prescribed fiber cardinalities `m : ι → ℕ`. -/
theorem exists_monovary_card_fiber {n α ι : Type*} [Fintype n] [Fintype α] [LinearOrder α]
    [Fintype ι] [LinearOrder ι] (e : n ≃ α) {m : ι → ℕ} (hm : ∑ a : ι, m a = Fintype.card α) :
    ∃ b : n → ι, Monovary e b ∧ ∀ a : ι, Fintype.card {i : n // b i = a} = m a := by
  obtain ⟨b₀, hb₀, hcard⟩ := exists_monotone_card_fiber hm
  refine ⟨b₀ ∘ e, (monotone_id.monovary hb₀).comp_right e, fun a ↦ ?_⟩
  exact (Fintype.card_congr (Equiv.subtypeEquiv e fun _ ↦ Iff.rfl)).trans (hcard a)

end MonotoneFiber

section ParabolicEigenvector

variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] [LinearOrder ι]

/-- On `GL n k`, the Hall-algebra product of `(χ a).detChar` in the block sizes of `b : n → ι`
equals `(blockTriangularGroup k b).indClassFun` of `BlockTriangularGroup.detProdChar`. -/
theorem toClassFunction_prod_rankPart_detChar_eq_indClassFun {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) :
    ((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ)) := by
  rw [toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ (χ a).detChar)
    (fun _ ↦ Finset.mem_univ _)]
  congr 1; funext p
  rw [BlockTriangularGroup.detProdChar_apply, ← Units.coeHom_apply, map_prod (Units.coeHom ℂ)]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [MulChar.toClassFunction_detChar, Units.coeHom_apply, MulChar.coe_toUnitHom,
      Matrix.GeneralLinearGroup.val_det_apply]

/-- Complex conjugation of the Hall-algebra determinant-character product on `GL n k` equals the
induced class function of the inverse determinant-product character on `blockTriangularGroup k b`.
-/
theorem star_toClassFunction_prod_rankPart_detChar {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (χ : ι → MulChar k ℂ) (g : GL n k) :
    star (((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction
        n).val g) =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ ((BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p⁻¹ : ℂˣ) : ℂ))
        g := by
  rw [toClassFunction_prod_rankPart_detChar_eq_indClassFun, Subgroup.indClassFun_apply,
    Subgroup.indClassFun_apply, star_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with h
  · rw [map_inv, BlockTriangularGroup.detProdChar_apply, Units.val_inv_eq_inv_val,
      ← Units.coeHom_apply, map_prod (Units.coeHom ℂ), star_prod, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Units.coeHom_apply, MulChar.coe_toUnitHom, MulChar.star_apply', MulChar.inv_apply',
        ← Units.val_inv_eq_inv_val, ← MulChar.coe_toUnitHom, map_inv, Units.val_inv_eq_inv_val,
        MulChar.coe_toUnitHom]
  · exact star_zero ℂ

/-- Nonvanishing of the conjugate Hall-algebra determinant-character sum along a section `s` of
`φ : H →* GL n k` on a `φ.ker`-fixed vector `x` produces a nonzero `(blockTriangularGroup k b)`-
eigenvector in the cyclic `H`-span of `x` with eigencharacter `detProdChar`. -/
theorem exists_parabolic_eigenvector_section {n H V : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] [Group H] [AddCommMonoid V] [Module ℂ V] (φ : H →* GL n k) {s : GL n k → H}
    (hs : ∀ g : GL n k, φ (s g) = g) (ρ : Representation ℂ H V) {x : V}
    (hx : ∀ u ∈ φ.ker, ρ u x = x) (b : n → ι) (χ : ι → MulChar k ℂ)
    (hne : ∑ g : GL n k,
        star (((∏ a : ι, rankPart (Fintype.card {i // b i = a})
          (χ a).detChar).toClassFunction n).val g) • ρ (s g) x ≠ 0) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun h : H ↦ ρ h x), y ≠ 0 ∧
      ∀ (h : H) (hh : φ h ∈ blockTriangularGroup k b),
        ρ h y = (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) ⟨φ h, hh⟩ : ℂ) • y
    := by
  simp_rw [star_toClassFunction_prod_rankPart_detChar] at hne
  exact Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section
    φ hs ρ hx (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)) hne

/-- Specialization of `exists_parabolic_eigenvector_section` to `H = GL n k`, `φ = id`, `s = id`.
-/
theorem exists_parabolic_eigenvector {n V : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] [AddCommMonoid V] [Module ℂ V] (ρ : Representation ℂ (GL n k) V) {x : V}
    (b : n → ι) (χ : ι → MulChar k ℂ)
    (hne : ∑ g : GL n k,
        star (((∏ a : ι, rankPart (Fintype.card {i // b i = a})
          (χ a).detChar).toClassFunction n).val g) • ρ g x ≠ 0) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun g : GL n k ↦ ρ g x), y ≠ 0 ∧
      ∀ p : blockTriangularGroup k b,
        ρ p y = (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ) • y := by
  obtain ⟨y, hy, hy_ne, heig⟩ :=
    exists_parabolic_eigenvector_section (MonoidHom.id (GL n k)) (fun _ ↦ rfl) ρ
      (fun _ hu ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hu; simp [hu]) b χ hne
  exact ⟨y, hy, hy_ne, fun p ↦ heig p p.property⟩

/-- Given block sizes `m : ι → ℕ` summing to `Fintype.card n` on a finite linear order `n`, a
nonvanishing conjugate Hall-algebra determinant-character sum along `s` produces both a monotone
ranking `b : n → ι` with fiber sizes `m` and a nonzero parabolic `detProdChar`-eigenvector. -/
theorem exists_monotone_parabolic_eigenvector_section {n H V : Type*} [Fintype n] [LinearOrder n]
    [Fintype (GL n k)] [Group H] [AddCommMonoid V] [Module ℂ V] (φ : H →* GL n k) {s : GL n k → H}
    (hs : ∀ g : GL n k, φ (s g) = g) (ρ : Representation ℂ H V) {x : V}
    (hx : ∀ u ∈ φ.ker, ρ u x = x) {m : ι → ℕ} (hm : ∑ a : ι, m a = Fintype.card n)
    (χ : ι → MulChar k ℂ)
    (hne : ∑ g : GL n k,
        star (((∏ a : ι, rankPart (m a) (χ a).detChar).toClassFunction n).val g) •
          ρ (s g) x ≠ 0) :
    ∃ b : n → ι, Monotone b ∧ (∀ a : ι, Fintype.card {i : n // b i = a} = m a) ∧
      ∃ y ∈ Submodule.span ℂ (Set.range fun h : H ↦ ρ h x), y ≠ 0 ∧
        ∀ (h : H) (hh : φ h ∈ blockTriangularGroup k b),
          ρ h y = (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) ⟨φ h, hh⟩ : ℂ) •
            y := by
  obtain ⟨b, hb, hcard⟩ := exists_monotone_card_fiber hm
  exact ⟨b, hb, hcard, exists_parabolic_eigenvector_section φ hs ρ hx b χ
    (by simpa only [hcard] using hne)⟩

end ParabolicEigenvector

end TauCeti.HallAlgebra
