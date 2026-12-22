/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.PermanentCycle
public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic

/-!
# Vanishing of differentials of a filtered space from liftable classes

Let `X : ℤ → Set Y` be an increasing family of subsets of a space `Y`, with spectral sequence
`TauCeti.filteredSpaceSpectralSequence`, whose first page at `(p, q)` is `Hₙ(X (q + 1), X q)` for
`p + q = -n`. The cycles of the first differential there are the classes coming from
`Hₙ(X (q + 1), X (q - 1))`, by the exact sequence of the triple `(X (q + 1), X q, X (q - 1))`.
If each of them comes from `Hₙ(X (q + 1), X a)` for some `a ≤ q - r + 1`, then the differential
`d_r` of page `r ≥ 3` out of `(p, q)` vanishes
(`TauCeti.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero`). This is
`CochainComplex.spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero` for the filtration of the
singular chains of `Y` by the singular chains of the `X q`, read through the identifications of the
quotients of the filtration with relative singular chains
(`TauCeti.homologyMap_cokernelMapOfLE_comp_filteredSpaceCokernelHomologyIso_hom`).

The lifting hypothesis is stated without elements: every morphism out of `Hₙ(X (q + 1), X q)` that
vanishes on the classes coming from `Hₙ(X (q + 1), X a)` vanishes on those coming from
`Hₙ(X (q + 1), X (q - 1))`.

If the inclusion `X q ⊆ X (q + 1)` is injective on homology in degree `n - 1`, for instance because
`X q` is a retract of `X (q + 1)`, then every class of `Hₙ(X (q + 1), X q)` comes from an absolute
class, by the exact sequence of the pair. So all the differentials out of `(p, q)` vanish, those of
the first page included
(`TauCeti.filteredSpaceSpectralSequence_page_d_eq_zero_of_mono`).

## Main results

* `TauCeti.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero`: if the cycles of
  the first differential at `(p, q)` come from `Hₙ(X (q + 1), X a)`, the differential `d_r` out of
  `(p, q)` vanishes for `3 ≤ r ≤ q - a + 1`.
* `TauCeti.filteredSpaceSpectralSequence_page_d_eq_zero_of_mono`: if `X q ⊆ X (q + 1)` is injective
  on homology in degree `n - 1`, every differential out of `(p, q)` vanishes.

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, §2.2.
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [Abelian A] [HasCoproducts.{w} A] (R : A)
  {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X)

/-- **Liftable first-page cycles of a filtered space have vanishing higher differentials.** Let
`r ≥ 3`, `a ≤ q - r + 1` and `p + q = -n`. Suppose that every morphism out of `Hₙ(X (q + 1), X q)`
which vanishes on the image of `Hₙ(X (q + 1), X a)` vanishes on the image of
`Hₙ(X (q + 1), X (q - 1))`, that is, every cycle of the first differential at `(p, q)` comes from
`Hₙ(X (q + 1), X a)`. Then the differential of page `r` of the spectral sequence of the filtered
space from `(p, q)` to `(p + r, q - r + 1)` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero (r : ℤ) (hr : 3 ≤ r)
    (p q a : ℤ) (ha : a ≤ q - r + 1) (n : ℕ) (hn : p + q = -n)
    (h : ∀ ⦃Z : A⦄
      (φ : (TopPair.ofInclusion (hX (show q ≤ q + 1 by lia))).singularHomology R n ⟶ Z),
      TopPair.singularHomologyMap (TopTriple.totalToOuter.app
          (TopTriple.ofInclusions (hX (show a ≤ q by lia)) (hX (show q ≤ q + 1 by lia)))) R n ≫
          φ = 0 →
        TopPair.singularHomologyMap (TopTriple.totalToOuter.app
          (TopTriple.ofInclusions (hX (show q - 1 ≤ q by lia)) (hX (show q ≤ q + 1 by lia)))) R n ≫
          φ = 0) :
    ((filteredSpaceSpectralSequence R hX).page r).d (p, q) (p + r, q - r + 1) = 0 := by
  have h₁ : a ≤ q := by lia
  have h₂ : q ≤ q + 1 := by lia
  have h₃ : q - 1 ≤ q := by lia
  refine CochainComplex.spectralSequence_page_d_eq_zero_of_forall_comp_eq_zero _ r hr p q a
    (p + q) ha rfl ?_
  intro Z φ hφ
  have e₁ := homologyMap_cokernelMapOfLE_comp_filteredSpaceCokernelHomologyIso_hom R hX h₁ h₂
    (p + q) n hn
  have e₂ := homologyMap_cokernelMapOfLE_comp_filteredSpaceCokernelHomologyIso_hom R hX h₃ h₂
    (p + q) n hn
  -- Transport `φ` to the relative homology of `(X (q + 1), X q)` and apply the hypothesis there.
  -- The pairs are indexed through proofs of the inequalities, so the composites agree only up to
  -- unfolding and are rewritten as terms.
  have key := h ((filteredSpaceCokernelHomologyIso R hX h₂ (p + q) n hn).inv ≫ φ) <|
    (congrArg (· ≫ _) ((Iso.eq_inv_comp _).2 e₁.symm)).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ φ)))).trans <|
        (congrArg (_ ≫ ·) hφ).trans comp_zero
  refine (congrArg (_ ≫ ·)
    (Iso.hom_inv_id_assoc (filteredSpaceCokernelHomologyIso R hX h₂ (p + q) n hn) φ).symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) e₂).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) key).trans comp_zero

/-- **The differentials out of a step that is injective in homology vanish.** Let `p + q = -n`, and
suppose that the inclusion `X q ⊆ X (q + 1)` is injective on homology in degree `n - 1` (nothing is
asked for `n = 0`). Then on every page `r` of the spectral sequence of the filtered space the
differential from `(p, q)` to `(p + r, q - r + 1)` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_mono (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) (n : ℕ)
    (hn : p + q = -n)
    (h : ∀ m : ℕ, m + 1 = n → Mono (SSet.homologyMap (TopCat.toSSet.map
      (TopPair.ofInclusion (hX (Int.le_add_one le_rfl : q ≤ q + 1))).map) R m)) :
    ((filteredSpaceSpectralSequence R hX).page r).d (p, q) (p + r, q - r + 1) = 0 := by
  have hπ := TopPair.epi_singularHomologyπ_of_mono _ R n h
  -- Every class of the first page at `(p, q)` lifts to `Hₙ(X (q + 1), X a)`, for every `a ≤ q`.
  -- The outer pair of the triple is the pair `(X (q + 1), X q)` of `hπ`, definitionally
  -- (`TopTriple.outerPair_obj_ofInclusions`).
  have hepi (a : ℤ) (ha : a ≤ q) := TopTriple.epi_singularHomologyMap_totalToOuter_of_epi
    (TopTriple.ofInclusions (hX ha) (hX (show q ≤ q + 1 by lia))) R n hπ
  rcases hr.eq_or_lt with rfl | hr
  · -- The first differential is the connecting map of a triple, which vanishes on these lifts.
    rcases n with _ | n
    · exact (isZero_filteredSpaceSpectralSequence_page_two_X R hX _ (by dsimp only; lia)).eq_of_tgt
        _ _
    have := hepi (q - 1) (by lia)
    have hδ := (cancel_epi _).1 ((TopTriple.comp_singularHomologyδ (TopTriple.ofInclusions
      (hX (show q - 1 ≤ q by lia)) (hX (show q ≤ q + 1 by lia))) R (n + 1) n).trans comp_zero.symm)
    rw [show q - 2 + 1 = q - 1 by lia, filteredSpaceSpectralSequence_first_page_d_eq R hX q p n hn,
      hδ, zero_comp, comp_zero]
  · refine filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_comp_eq_zero R hX r hr p q
      (q - r + 1) le_rfl n hn fun Z φ hφ ↦ ?_
    have := hepi (q - r + 1) (by lia)
    rw [(cancel_epi _).1 (hφ.trans comp_zero.symm), comp_zero]

end TauCeti
