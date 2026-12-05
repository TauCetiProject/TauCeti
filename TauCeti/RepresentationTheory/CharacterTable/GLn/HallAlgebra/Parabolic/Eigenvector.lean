/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
public import TauCeti.RepresentationTheory.Induction.Eigenvector

import TauCeti.Order.Monotone.FiberCard

/-!
# Parabolic eigenvectors from Hall-algebra determinant-character products

For a finite field `k`, a finite index type `n`, a finite linear order `ι`, a ranking `b : n → ι`,
and characters `χ : ι → MulChar k ℂ`, conjugating the Hall-algebra determinant-character product
gives `(blockTriangularGroup k b).indClassFun` of the inverse of
`BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)`
(`TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart_detChar`). Combining this with
`Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section` extracts a nonzero
parabolic `detProdChar`-eigenvector from any nonvanishing conjugate character sum, and combining
with `Fintype.exists_monotone_card_fiber` produces both `b` and `y` from prescribed block sizes `m`.

## Main results

* `TauCeti.HallAlgebra.exists_parabolic_eigenvector_section`,
  `TauCeti.HallAlgebra.exists_parabolic_eigenvector`,
  `TauCeti.HallAlgebra.exists_monotone_parabolic_eigenvector_section`: parabolic
  `detProdChar`-eigenvector extraction.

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

variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] [LinearOrder ι]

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
  simp_rw [star_toClassFunction_prod_rankPart_detChar] at hne
  exact Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero
    ρ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)) hne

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
  obtain ⟨b, hb, hcard⟩ := (TauCeti.existsUnique_monotone_card_fiber hm).exists
  have hcard' : ∀ a : ι, Fintype.card {i : n // b i = a} = m a := fun a ↦ by
    simpa only [Fintype.card_subtype] using hcard a
  exact ⟨b, hb, hcard', exists_parabolic_eigenvector_section φ hs ρ hx b χ
    (by simpa only [hcard'] using hne)⟩

end TauCeti.HallAlgebra
