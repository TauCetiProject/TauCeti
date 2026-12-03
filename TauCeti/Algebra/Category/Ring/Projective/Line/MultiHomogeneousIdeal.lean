/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Projective.Line
public import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Ideal

/-!
# Multihomogeneous ideals on products of the projective line

This file evaluates `MvPolynomial.multiHomogeneousIdeal` on the swapped unimodular rows
`fun i ↦ (unimodularRow (q i)).swap` of a point `q : ι → projLine.obj B` of `(ℙ¹)^ι` (swapping
because `projLine.unimodularRow` places the homogenizing coordinate in `.fst`, whereas
`MvPolynomial.multiHomogeneousIdeal` places it in `.snd`). Because unit rescaling of coordinate
pairs preserves the ideal, the resulting ideal is compatible with ring morphisms
(`TauCeti.projLine.map_multiHomogeneousIdeal_unimodularRow`). On affine points it reduces to
`Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J`
(`TauCeti.projLine.multiHomogeneousIdeal_unimodularRow_affinePt`), and for `J = ⊥` it equals `⊤`
precisely when every `q i` is an affine point `affinePt (x i)` and `MvPolynomial.eval₂ φ x Φ` is a
unit (`TauCeti.projLine.multiHomogeneousIdeal_bot_unimodularRow_eq_top_iff`).

## Main results

* `TauCeti.projLine.map_multiHomogeneousIdeal_unimodularRow`: base-change compatibility on
  `(ℙ¹)^ι`.
* `TauCeti.projLine.multiHomogeneousIdeal_unimodularRow_affinePt`: evaluation on affine points.
* `TauCeti.projLine.multiHomogeneousIdeal_bot_unimodularRow_eq_top_iff`: unit-ideal criterion
  for `J = ⊥`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Duality/GoodPairs.lean` (`New.Variety.map_multihomogeneousIdeal` and
`New.Variety.multihomogeneousIdeal_eq_top_iff`).
-/

public section

open CategoryTheory

namespace TauCeti.projLine

universe u

section MultiHomogeneousIdeal

variable {B B' : CommRingCat.{u}} {ι A : Type*} [Fintype ι] [CommSemiring A]

/-- Mapping `Φ.multiHomogeneousIdeal J φ` evaluated on `fun i ↦ (unimodularRow (q i)).swap` along
`f : B ⟶ B'` gives the corresponding ideal at
`fun i ↦ (unimodularRow (projLine.map f (q i))).swap`. -/
theorem map_multiHomogeneousIdeal_unimodularRow (Φ : MvPolynomial ι A) (J : Ideal A)
    (φ : A →+* B) (f : B ⟶ B') (q : ι → projLine.obj B) :
    (Φ.multiHomogeneousIdeal J φ (fun i ↦ (unimodularRow (q i)).swap)).map f.hom =
      Φ.multiHomogeneousIdeal J (f.hom.comp φ)
        (fun i ↦ (unimodularRow (projLine.map f (q i))).swap) :=
  Φ.map_multiHomogeneousIdeal f.hom fun i ↦ by
    simpa [Prod.map_def] using congrArg Prod.swap (unimodularRow_map f (q i))

/-- Evaluating `Φ.multiHomogeneousIdeal J φ` on the swapped unimodular rows of
`fun i ↦ affinePt (x i)` gives `Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J`. -/
@[simp]
theorem multiHomogeneousIdeal_unimodularRow_affinePt (Φ : MvPolynomial ι A) (J : Ideal A)
    (φ : A →+* B) (x : ι → B) :
    Φ.multiHomogeneousIdeal J φ (fun i ↦ (unimodularRow (affinePt (x i))).swap) =
      Ideal.span {MvPolynomial.eval₂ φ x Φ} ⊔ Ideal.map φ J := by
  have h_row (i : ι) :
      ∃ ε : Bˣ, Prod.map (RingHom.id B) (RingHom.id B) (x i, 1) =
        ε.val • (unimodularRow (affinePt (x i))).swap := by
    obtain ⟨ε, hε⟩ := exists_unit_smul_unimodularRow_affinePt (x i)
    exact ⟨ε, by simpa using congrArg Prod.swap hε⟩
  choose ε hε using h_row
  have h_map := Φ.map_multiHomogeneousIdeal (J := J) (φ := φ) (RingHom.id B) hε
  simpa [MvPolynomial.multiHomogeneousIdeal_def] using h_map.symm

/-- For `J = ⊥`, `Φ.multiHomogeneousIdeal ⊥ φ (fun i ↦ (unimodularRow (q i)).swap) = ⊤` if and only
if every `q i` is an affine point `affinePt (x i)` and `MvPolynomial.eval₂ φ x Φ` is a unit. -/
theorem multiHomogeneousIdeal_bot_unimodularRow_eq_top_iff (Φ : MvPolynomial ι A)
    (φ : A →+* B) (q : ι → projLine.obj B) :
    Φ.multiHomogeneousIdeal ⊥ φ (fun i ↦ (unimodularRow (q i)).swap) = ⊤ ↔
      ∃ x : ι → B, (∀ i, affinePt (x i) = q i) ∧ IsUnit (MvPolynomial.eval₂ φ x Φ) := by
  constructor
  · intro h_top
    have h_fst (i : ι) : q i ∈ affineChart.obj B := by
      rw [mem_affineChart_iff]
      exact ((MvPolynomial.multiHomogeneousIdeal_bot_eq_top_iff Φ φ _).mp h_top).left i
    choose x hx using fun i ↦ (mem_affineChart_iff_exists_affinePt (q i)).mp (h_fst i)
    refine ⟨x, hx, ?_⟩
    have hq : (fun i ↦ affinePt (x i)) = q := funext hx
    rw [← hq, multiHomogeneousIdeal_unimodularRow_affinePt, Ideal.map_bot (f := φ), sup_bot_eq,
      Ideal.span_singleton_eq_top] at h_top
    exact h_top
  · rintro ⟨x, hx, h_unit⟩
    have hq : (fun i ↦ affinePt (x i)) = q := funext hx
    rw [← hq, multiHomogeneousIdeal_unimodularRow_affinePt, Ideal.map_bot (f := φ), sup_bot_eq,
      Ideal.span_singleton_eq_top]
    exact h_unit

end MultiHomogeneousIdeal

end TauCeti.projLine
