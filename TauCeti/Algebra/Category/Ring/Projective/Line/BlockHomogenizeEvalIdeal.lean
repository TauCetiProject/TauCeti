/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.RingTheory.MvPolynomial.Block.EvalIdeal

/-!
# Block-homogenization evaluation ideals on products of the projective line

This file evaluates `MvPolynomial.blockHomogenizeEvalIdeal` on the chosen unimodular rows of a
point `q : ι → projLine.obj B` of `(ℙ¹)^ι`. Because unit rescaling of coordinate pairs preserves
the ideal, the resulting ideal is compatible with ring morphisms
(`TauCeti.projLine.map_blockHomogenizeEvalIdeal_unimodularRow`). On affine points it reduces to
`Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J`
(`TauCeti.projLine.blockHomogenizeEvalIdeal_unimodularRow_affinePt`), and for `J = ⊥` it equals `⊤`
precisely when every `q i` is an affine point `affinePt (x i)` and `MvPolynomial.eval₂ φ x Φ` is a
unit (`TauCeti.projLine.blockHomogenizeEvalIdeal_bot_unimodularRow_eq_top_iff`).

## Main results

* `TauCeti.projLine.map_blockHomogenizeEvalIdeal_unimodularRow`: base-change compatibility on
  `(ℙ¹)^ι`.
* `TauCeti.projLine.blockHomogenizeEvalIdeal_unimodularRow_affinePt`: evaluation on affine points.
* `TauCeti.projLine.blockHomogenizeEvalIdeal_bot_unimodularRow_eq_top_iff`: unit-ideal criterion
  for `J = ⊥`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`New.Variety.map_multihomogeneousIdeal` and
`New.Variety.multihomogeneousIdeal_eq_top_iff`).
-/

public section

open CategoryTheory Finset

namespace TauCeti.projLine

universe u

section BlockHomogenizeEvalIdeal

variable {B B' : CommRingCat.{u}} {ι A : Type*} [Fintype ι] [CommSemiring A]

/-- Mapping `Φ.blockHomogenizeEvalIdeal J φ` evaluated on `fun i ↦ unimodularRow (q i)` along
`f : B ⟶ B'` gives the corresponding ideal at `fun i ↦ unimodularRow (projLine.map f (q i))`. -/
theorem map_blockHomogenizeEvalIdeal_unimodularRow (Φ : MvPolynomial ι A) (J : Ideal A)
    (φ : A →+* B) (f : B ⟶ B') (q : ι → projLine.obj B) :
    (Φ.blockHomogenizeEvalIdeal J φ (fun i ↦ unimodularRow (q i))).map f.hom =
      Φ.blockHomogenizeEvalIdeal J (f.hom.comp φ)
        (fun i ↦ unimodularRow (projLine.map f (q i))) :=
  Φ.map_blockHomogenizeEvalIdeal f.hom fun i ↦ unimodularRow_map f (q i)

/-- Evaluating `Φ.blockHomogenizeEvalIdeal J φ` on the unimodular rows of `fun i ↦ affinePt (x i)`
gives `Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J`. -/
@[simp]
theorem blockHomogenizeEvalIdeal_unimodularRow_affinePt (Φ : MvPolynomial ι A) (J : Ideal A)
    (φ : A →+* B) (x : ι → B) :
    Φ.blockHomogenizeEvalIdeal J φ (fun i ↦ unimodularRow (affinePt (x i))) =
      Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J := by
  have h_row (i : ι) :
      ∃ ε : Bˣ, Prod.map (RingHom.id B) (RingHom.id B) (1, x i) =
        ε.val • unimodularRow (affinePt (x i)) := by
    simpa using exists_unit_smul_unimodularRow_affinePt (x i)
  choose ε hε using h_row
  have h_map := Φ.map_blockHomogenizeEvalIdeal (J := J) (φ := φ) (RingHom.id B) hε
  rw [Ideal.map_id, RingHom.id_comp, MvPolynomial.blockHomogenizeEvalIdeal_one_pair] at h_map
  exact h_map.symm

/-- For `J = ⊥`, `Φ.blockHomogenizeEvalIdeal ⊥ φ (fun i ↦ unimodularRow (q i)) = ⊤` if and only if
every `q i` is an affine point `affinePt (x i)` and `MvPolynomial.eval₂ φ x Φ` is a unit. -/
theorem blockHomogenizeEvalIdeal_bot_unimodularRow_eq_top_iff (Φ : MvPolynomial ι A)
    (φ : A →+* B) (q : ι → projLine.obj B) :
    Φ.blockHomogenizeEvalIdeal ⊥ φ (fun i ↦ unimodularRow (q i)) = ⊤ ↔
      ∃ x : ι → B, (∀ i, affinePt (x i) = q i) ∧ IsUnit (MvPolynomial.eval₂ φ x Φ) := by
  constructor
  · intro h_top
    have h_fst (i : ι) : q i ∈ affineChart.obj B := by
      rw [mem_affineChart_iff]
      rw [MvPolynomial.blockHomogenizeEvalIdeal_bot, Ideal.span_singleton_eq_top] at h_top
      exact isUnit_of_dvd_unit
        (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j ↦ (unimodularRow (q j)).fst) (mem_univ i)) _)
        h_top
    choose x hx using fun i ↦ (mem_affineChart_iff_exists_affinePt (q i)).mp (h_fst i)
    refine ⟨x, hx, ?_⟩
    have hq : (fun i ↦ affinePt (x i)) = q := funext hx
    rw [← hq, blockHomogenizeEvalIdeal_unimodularRow_affinePt, Ideal.map_bot (f := φ), sup_bot_eq,
      Ideal.span_singleton_eq_top] at h_top
    exact h_top
  · rintro ⟨x, hx, h_unit⟩
    have hq : (fun i ↦ affinePt (x i)) = q := funext hx
    rw [← hq, blockHomogenizeEvalIdeal_unimodularRow_affinePt, Ideal.map_bot (f := φ), sup_bot_eq,
      Ideal.span_singleton_eq_top]
    exact h_unit

end BlockHomogenizeEvalIdeal

end TauCeti.projLine
