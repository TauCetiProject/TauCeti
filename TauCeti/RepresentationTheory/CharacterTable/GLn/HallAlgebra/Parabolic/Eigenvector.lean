/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction
public import TauCeti.RepresentationTheory.Induction.Eigenvector

/-!
# Parabolic eigenvectors from Hall-algebra determinant-character products

For a finite field `k`, a finite index type `n`, a finite linear order `ι`, a ranking `b : n → ι`,
and characters `χ : ι → MulChar k ℂ`, conjugating the Hall-algebra determinant-character product
gives `(blockTriangularGroup k b).indClassFun` of the inverse of
`BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom)`
(`TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart_detChar`). Combining this with
`Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section` extracts a nonzero
parabolic `detProdChar`-eigenvector from any nonvanishing conjugate character sum.

## Main results

* `TauCeti.HallAlgebra.exists_parabolic_eigenvector_section`: parabolic `detProdChar`-eigenvector
  extraction along a section of `φ : H →* GL n k`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Iwahori/SortedExponents.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.exists_reindexGL_apply_eq_smul_of_finsum_ne_zero`.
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

end TauCeti.HallAlgebra
