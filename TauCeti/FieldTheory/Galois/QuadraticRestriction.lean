/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.Algebra.Algebra.Equiv
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Galois groups over a quadratic subextension

Let `F ⊆ E ⊆ Ω` be a tower of fields with `E/F` quadratic. Restriction of scalars embeds
`Gal(Ω/E)` in `Gal(Ω/F)` as the kernel of restriction to `E`, a subgroup of index at most `2`: the
product of two automorphisms of `Ω/F` that do not come from `Gal(Ω/E)` comes from it
(`AlgEquiv.mul_mem_range_restrictScalarsHom_of_notMem`).

Fix `c` in `Gal(Ω/F)` not coming from `Gal(Ω/E)`. Then `Gal(Ω/F)` is the union of the image of
`Gal(Ω/E)` and its coset by `c`, and the **retraction along `c`**
(`AlgEquiv.restrictScalarsRetraction`) sends `σ` to the element of `Gal(Ω/E)` acting as `σ` if
`σ` comes from `Gal(Ω/E)`, and as `σ c` otherwise. It is a left inverse of restriction of scalars
(`AlgEquiv.restrictScalarsRetraction_restrictScalars`), continuous for the Krull topologies
(`AlgEquiv.continuous_restrictScalarsRetraction`) and multiplicative on the image of `Gal(Ω/E)`
(`AlgEquiv.restrictScalarsRetraction_mul_of_mem`). When `c * c = 1`, as for a complex
conjugation, it sends `σ c` to the image of `σ` (`AlgEquiv.restrictScalarsRetraction_mul_self`),
and on the other coset it is multiplicative up to conjugating the second factor by `c`
(`AlgEquiv.restrictScalarsRetraction_mul_of_notMem`). Conjugation by `c` is Tau Ceti's
`RingEquiv.algAutCongr` along `c` and the restriction of `c` to `E`, which restricts to
conjugation by `c` in `Gal(Ω/F)` (`AlgEquiv.restrictScalarsHom_algAutCongr`).

For a CM field `E` over its maximal real subfield `F` and a complex conjugation `c` of `Ω`, the
retraction along `c` is what extends functions on `Gal(Ω/E)` to `Gal(Ω/F)`.

## Provenance

Adapted from `New.Selmer.ofGalPlus`, `New.Selmer.ofGalPlus_toGalPlus`,
`New.Selmer.continuous_ofGalPlus` and `New.Selmer.ofGalPlus_mul_eq_or` in
`src/New/Congruences/FirstOrder/KummerMaps.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `Ω` is the algebraic closure of `ℚ`,
`E` a CM field with a primitive `5040`-th root of unity, `F` its maximal real subfield and `c` one
fixed complex conjugation; here the tower is any one with `E/F` quadratic and `c` any element not
fixing `E`.
-/

public noncomputable section

namespace AlgEquiv

variable {F E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω] [Algebra.IsQuadraticExtension F E]

/-- In a group with at most two elements, the product of two elements other than `1` is `1`. -/
private theorem mul_eq_one_of_natCard_le_two {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G ≤ 2) {a b : G} (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
  classical
  by_contra hab
  have : Fintype G := Fintype.ofFinite G
  have h3 : ({1, a, a * b} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h ↦ hb (by simpa using h)
    · simp [Ne.symm ha, Ne.symm hab]
  have := Finset.card_le_univ ({1, a, a * b} : Finset G)
  rw [h3, ← Nat.card_eq_fintype_card] at this
  omega

/-- **`Gal(Ω/E)` has index at most `2` in `Gal(Ω/F)`**: the product of two automorphisms of `Ω/F`
that do not come from `Gal(Ω/E)` comes from it. -/
theorem mul_mem_range_restrictScalarsHom_of_notMem {g h : Gal(Ω/F)}
    (hg : g ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range)
    (hh : h ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    g * h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range := by
  rw [mem_range_restrictScalarsHom_iff_restrictNormal_eq_one] at hg hh ⊢
  have hcard : Nat.card Gal(E/F) ≤ 2 := by
    rw [Nat.card_eq_fintype_card, ← Algebra.IsQuadraticExtension.finrank_eq_two F E]
    exact AlgEquiv.card_le
  have h := mul_eq_one_of_natCard_le_two hcard hg hh
  rwa [← restrictNormalHom_apply_eq_restrictNormal, ← restrictNormalHom_apply_eq_restrictNormal,
    ← map_mul, restrictNormalHom_apply_eq_restrictNormal] at h

/-- If `g` does not come from `Gal(Ω/E)`, then `g h` comes from it exactly when `h` does not. -/
theorem mul_mem_range_restrictScalarsHom_iff_of_notMem {g : Gal(Ω/F)}
    (hg : g ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) {h : Gal(Ω/F)} :
    g * h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range ↔
      h ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range :=
  ⟨fun hgh hh ↦ hg (by simpa using Subgroup.mul_mem _ hgh (Subgroup.inv_mem _ hh)),
    mul_mem_range_restrictScalarsHom_of_notMem hg⟩

variable {c : Gal(Ω/F)} (hc : c ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range)

open Classical in
/-- **The retraction along `c`**, for `c` not coming from `Gal(Ω/E)`: the element of `Gal(Ω/E)`
acting as `σ` if `σ` comes from `Gal(Ω/E)`, and as `σ c` otherwise. -/
def restrictScalarsRetraction (σ : Gal(Ω/F)) : Gal(Ω/E) :=
  if hσ : σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range then
    (MonoidHom.ofInjective (restrictScalarsHom_injective F)).symm ⟨σ, hσ⟩
  else
    (MonoidHom.ofInjective (restrictScalarsHom_injective F)).symm
      ⟨σ * c, mul_mem_range_restrictScalarsHom_of_notMem hσ hc⟩

include hc

/-- The retraction of an automorphism coming from `Gal(Ω/E)` restricts back to it. -/
theorem restrictScalarsHom_restrictScalarsRetraction_of_mem {σ : Gal(Ω/F)}
    (hσ : σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    restrictScalarsHom F (restrictScalarsRetraction hc σ) = σ := by
  rw [restrictScalarsRetraction, dite_eq_left_of_eq_true (eq_true hσ)]
  exact congrArg Subtype.val (MulEquiv.apply_symm_apply (MonoidHom.ofInjective _) ⟨σ, hσ⟩)

/-- The retraction of an automorphism not coming from `Gal(Ω/E)` restricts to `σ c`. -/
theorem restrictScalarsHom_restrictScalarsRetraction_of_notMem {σ : Gal(Ω/F)}
    (hσ : σ ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    restrictScalarsHom F (restrictScalarsRetraction hc σ) = σ * c := by
  rw [restrictScalarsRetraction, dite_eq_right_of_eq_false (eq_false hσ)]
  exact congrArg Subtype.val (MulEquiv.apply_symm_apply (MonoidHom.ofInjective _) _)

/-- The retraction is a left inverse of restriction of scalars. -/
@[simp]
theorem restrictScalarsRetraction_restrictScalars (τ : Gal(Ω/E)) :
    restrictScalarsRetraction hc (τ.restrictScalars F) = τ :=
  restrictScalarsHom_injective F <| by
    rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc (σ := τ.restrictScalars F)
      ⟨τ, by rw [restrictScalarsHom_apply]⟩, restrictScalarsHom_apply]

/-- On an automorphism coming from `Gal(Ω/E)`, the retraction is multiplicative. -/
theorem restrictScalarsRetraction_mul_of_mem {g : Gal(Ω/F)}
    (hg : g ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) (h : Gal(Ω/F)) :
    restrictScalarsRetraction hc (g * h) =
      restrictScalarsRetraction hc g * restrictScalarsRetraction hc h := by
  refine restrictScalarsHom_injective F ?_
  rw [map_mul, restrictScalarsHom_restrictScalarsRetraction_of_mem hc hg]
  by_cases hh : h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
  · rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc hh,
      restrictScalarsHom_restrictScalarsRetraction_of_mem hc (Subgroup.mul_mem _ hg hh)]
  · rw [restrictScalarsHom_restrictScalarsRetraction_of_notMem hc hh,
      restrictScalarsHom_restrictScalarsRetraction_of_notMem hc
        (fun hgh ↦ hh (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hgh)),
      mul_assoc]

/-- The retraction is continuous for the Krull topologies. -/
theorem continuous_restrictScalarsRetraction : Continuous (restrictScalarsRetraction hc) := by
  classical
  have : FiniteDimensional F E :=
    .of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  -- the image of `Gal(Ω/E)` is open, hence closed
  have hopen := isOpen_range_restrictScalarsHom F E Ω
  have hS : IsClopen ((restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range : Set Gal(Ω/F)) :=
    ⟨Subgroup.isClosed_of_isOpen _ hopen, hopen⟩
  refine (isOpenEmbedding_restrictScalarsHom F E Ω).isInducing.continuous_iff.2 ?_
  have hf : (restrictScalarsHom F ∘ restrictScalarsRetraction hc) = fun σ : Gal(Ω/F) ↦
      if σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range then σ else σ * c := by
    funext σ
    split_ifs with h
    · exact restrictScalarsHom_restrictScalarsRetraction_of_mem hc h
    · exact restrictScalarsHom_restrictScalarsRetraction_of_notMem hc h
  rw [hf]
  refine continuous_id.if (fun σ hσ ↦ ?_) (continuous_id.mul continuous_const)
  rw [SetLike.setOfPred_mem_eq, hS.frontier_eq] at hσ
  simp at hσ

omit hc in
/-- Conjugation by `c` (`RingEquiv.algAutCongr` along `c` and its restriction to `E`) restricts to
conjugation by `c` in `Gal(Ω/F)`. -/
theorem restrictScalarsHom_algAutCongr (c : Gal(Ω/F)) (τ : Gal(Ω/E)) :
    restrictScalarsHom F ((c.restrictNormal E).toRingEquiv.algAutCongr c.toRingEquiv
        (fun x ↦ (c.restrictNormal_commutes E x).symm) τ) =
      c * restrictScalarsHom F τ * c⁻¹ := by
  ext x
  simp [RingEquiv.algAutCongr_apply]

variable (hcc : c * c = 1)
include hcc

/-- For `c * c = 1`, the retraction sends `σ c` to the retraction of `σ`. -/
theorem restrictScalarsRetraction_mul_self (σ : Gal(Ω/F)) :
    restrictScalarsRetraction hc (σ * c) = restrictScalarsRetraction hc σ := by
  refine restrictScalarsHom_injective F ?_
  by_cases hσ : σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
  · have hσc : σ * c ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range := fun h ↦
      hc (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) h)
    rw [restrictScalarsHom_restrictScalarsRetraction_of_notMem hc hσc,
      restrictScalarsHom_restrictScalarsRetraction_of_mem hc hσ, mul_assoc, hcc, mul_one]
  · rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc
      (mul_mem_range_restrictScalarsHom_of_notMem hσ hc),
      restrictScalarsHom_restrictScalarsRetraction_of_notMem hc hσ]

/-- For `c * c = 1`, the retraction sends `τ c` to `τ ∈ Gal(Ω/E)`. -/
@[simp]
theorem restrictScalarsRetraction_restrictScalars_mul (τ : Gal(Ω/E)) :
    restrictScalarsRetraction hc (τ.restrictScalars F * c) = τ := by
  rw [restrictScalarsRetraction_mul_self hc hcc, restrictScalarsRetraction_restrictScalars]

/-- For `c * c = 1`, the retraction sends `c` to `1`. -/
@[simp]
theorem restrictScalarsRetraction_self : restrictScalarsRetraction hc c = 1 := by
  have h1 : (1 : Gal(Ω/F)) = (1 : Gal(Ω/E)).restrictScalars F := by
    rw [← restrictScalarsHom_apply, map_one]
  have h := restrictScalarsRetraction_restrictScalars_mul hc hcc 1
  rwa [← h1, one_mul] at h

/-- For `c * c = 1`, on an automorphism `g` not coming from `Gal(Ω/E)` the retraction is
multiplicative up to conjugating the second factor by `c`. -/
theorem restrictScalarsRetraction_mul_of_notMem {g : Gal(Ω/F)}
    (hg : g ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) (h : Gal(Ω/F)) :
    restrictScalarsRetraction hc (g * h) = restrictScalarsRetraction hc g *
      (c.restrictNormal E).toRingEquiv.algAutCongr c.toRingEquiv
        (fun x ↦ (c.restrictNormal_commutes E x).symm) (restrictScalarsRetraction hc h) := by
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  refine restrictScalarsHom_injective F ?_
  rw [map_mul, restrictScalarsHom_algAutCongr,
    restrictScalarsHom_restrictScalarsRetraction_of_notMem hc hg, hci]
  by_cases hh : h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
  · rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc hh,
      restrictScalarsHom_restrictScalarsRetraction_of_notMem hc
        (mt (mul_mem_range_restrictScalarsHom_iff_of_notMem hg).1 (not_not.2 hh))]
    simp only [mul_assoc, ← mul_assoc c c, hcc, one_mul]
  · rw [restrictScalarsHom_restrictScalarsRetraction_of_notMem hc hh,
      restrictScalarsHom_restrictScalarsRetraction_of_mem hc
        ((mul_mem_range_restrictScalarsHom_iff_of_notMem hg).2 hh)]
    simp only [mul_assoc, ← mul_assoc c c, hcc, one_mul, mul_one]

end AlgEquiv
