/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.GroupTheory.TransversalWord
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.GroupTheory.Index.Two
import TauCeti.Topology.Algebra.Group.TransversalWord

/-!
# Galois groups over a quadratic subextension

Let `F ⊆ E ⊆ Ω` be a tower of fields with `E/F` quadratic. Restriction of scalars embeds
`Gal(Ω/E)` in `Gal(Ω/F)` as the kernel of restriction to `E`, a subgroup of index at most `2`: the
product of two automorphisms of `Ω/F` that do not come from `Gal(Ω/E)` comes from it
(`AlgEquiv.mul_mem_range_restrictScalarsHom_of_notMem`).

Fix `c` in `Gal(Ω/F)` not coming from `Gal(Ω/E)`. Then the image `U` of `Gal(Ω/E)` has index `2`
(`AlgEquiv.index_range_restrictScalarsHom_eq_two_of_notMem`), `{1, c}` is a transversal of it, and
the **retraction along `c`** (`AlgEquiv.restrictScalarsRetraction`) sends `σ` to the element of
`Gal(Ω/E)` whose image is the transversal word `TauCeti.lWord` of `σ` at the trivial coset: it acts
as `σ` if `σ` comes from `Gal(Ω/E)`, and as `σ c` otherwise. It is a left inverse of restriction
of scalars (`AlgEquiv.restrictScalarsRetraction_restrictScalars`), continuous for the Krull
topologies (`AlgEquiv.continuous_restrictScalarsRetraction`) and multiplicative on the image of
`Gal(Ω/E)` (`AlgEquiv.restrictScalarsRetraction_mul_of_mem`). When `c * c = 1`, as for a complex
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

/-- **`Gal(Ω/E)` has index at most `2` in `Gal(Ω/F)`**: the product of two automorphisms of `Ω/F`
that do not come from `Gal(Ω/E)` comes from it. -/
theorem mul_mem_range_restrictScalarsHom_of_notMem {g h : Gal(Ω/F)}
    (hg : g ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range)
    (hh : h ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    g * h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range := by
  rw [mem_range_restrictScalarsHom_iff_restrictNormal_eq_one] at hg hh ⊢
  have h : g.restrictNormal E * h.restrictNormal E = 1 := by
    rw [(Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq F E hg _).resolve_left hh,
      Algebra.IsQuadraticExtension.algEquiv_mul_self]
  rwa [← restrictNormalHom_apply_eq_restrictNormal, ← restrictNormalHom_apply_eq_restrictNormal,
    ← map_mul, restrictNormalHom_apply_eq_restrictNormal] at h

variable {c : Gal(Ω/F)} (hc : c ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range)

include hc in
/-- For `c` not coming from `Gal(Ω/E)`, the image of `Gal(Ω/E)` in `Gal(Ω/F)` has index `2`. -/
theorem index_range_restrictScalarsHom_eq_two_of_notMem :
    (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range.index = 2 :=
  Subgroup.index_eq_two_of_mul_mem (fun _ _ ↦ mul_mem_range_restrictScalarsHom_of_notMem) hc

/-- **The retraction along `c`**, for `c` not coming from `Gal(Ω/E)`: the element of `Gal(Ω/E)`
whose image is the transversal word of `σ` for the transversal `{1, c}`, at the trivial coset. It
acts as `σ` if `σ` comes from `Gal(Ω/E)`, and as `σ c` otherwise. -/
def restrictScalarsRetraction (σ : Gal(Ω/F)) : Gal(Ω/E) :=
  (MonoidHom.ofInjective (restrictScalarsHom_injective F)).symm
    ⟨TauCeti.lWord _ ((restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range.indexTwoTransversal c)
      (QuotientGroup.mk 1) σ,
      TauCeti.lWord_mem _ _
        (Subgroup.indexTwoTransversal_mk (index_range_restrictScalarsHom_eq_two_of_notMem hc) hc)
        _ σ⟩

include hc

/-- The retraction of `σ` restricts to the transversal word of `σ` for the transversal `{1, c}`
at the trivial coset. -/
theorem restrictScalarsHom_restrictScalarsRetraction (σ : Gal(Ω/F)) :
    restrictScalarsHom F (restrictScalarsRetraction hc σ) =
      TauCeti.lWord (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
        ((restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range.indexTwoTransversal c)
        (QuotientGroup.mk 1) σ :=
  congrArg Subtype.val (MulEquiv.apply_symm_apply (MonoidHom.ofInjective _) _)

/-- The retraction of an automorphism coming from `Gal(Ω/E)` restricts back to it. -/
theorem restrictScalarsHom_restrictScalarsRetraction_of_mem {σ : Gal(Ω/F)}
    (hσ : σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    restrictScalarsHom F (restrictScalarsRetraction hc σ) = σ := by
  rw [restrictScalarsHom_restrictScalarsRetraction,
    TauCeti.lWord_indexTwoTransversal_mk_one_of_mem c hσ]

/-- The retraction of an automorphism not coming from `Gal(Ω/E)` restricts to `σ c`. -/
theorem restrictScalarsHom_restrictScalarsRetraction_of_notMem {σ : Gal(Ω/F)}
    (hσ : σ ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) :
    restrictScalarsHom F (restrictScalarsRetraction hc σ) = σ * c := by
  rw [restrictScalarsHom_restrictScalarsRetraction,
    TauCeti.lWord_indexTwoTransversal_mk_one_of_notMem c hσ]

/-- The retraction is a left inverse of restriction of scalars. -/
@[simp]
theorem restrictScalarsRetraction_restrictScalars (τ : Gal(Ω/E)) :
    restrictScalarsRetraction hc (τ.restrictScalars F) = τ :=
  restrictScalarsHom_injective F <| by
    rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc (σ := τ.restrictScalars F)
      ⟨τ, by rw [restrictScalarsHom_apply]⟩, restrictScalarsHom_apply]

/-- The retraction sends `1` to `1`. -/
@[simp]
theorem restrictScalarsRetraction_one : restrictScalarsRetraction hc 1 = 1 :=
  restrictScalarsHom_injective F <| by
    rw [restrictScalarsHom_restrictScalarsRetraction_of_mem hc (one_mem _), map_one]

/-- On an automorphism coming from `Gal(Ω/E)`, the retraction is multiplicative. -/
theorem restrictScalarsRetraction_mul_of_mem {g : Gal(Ω/F)}
    (hg : g ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) (h : Gal(Ω/F)) :
    restrictScalarsRetraction hc (g * h) =
      restrictScalarsRetraction hc g * restrictScalarsRetraction hc h := by
  refine restrictScalarsHom_injective F ?_
  -- `g⁻¹` fixes the trivial coset, so the cocycle law of the transversal word applies
  have hg' : g⁻¹ • QuotientGroup.mk 1 =
      (QuotientGroup.mk 1 : Gal(Ω/F) ⧸ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) := by
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]
    exact hg
  rw [map_mul]
  simp only [restrictScalarsHom_restrictScalarsRetraction hc]
  rw [← TauCeti.lWord_mul_lWord, hg']

/-- The retraction is continuous for the Krull topologies. -/
theorem continuous_restrictScalarsRetraction : Continuous (restrictScalarsRetraction hc) := by
  refine (isOpenEmbedding_restrictScalarsHom F E Ω).isInducing.continuous_iff.2 ?_
  have hf : (restrictScalarsHom F ∘ restrictScalarsRetraction hc) =
      TauCeti.lWord _ ((restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range.indexTwoTransversal c)
        (QuotientGroup.mk 1) :=
    funext (restrictScalarsHom_restrictScalarsRetraction hc)
  rw [hf]
  exact TauCeti.continuous_lWord _ _ (isOpen_range_restrictScalarsHom F E Ω) _

variable (hcc : c * c = 1)
include hcc

/-- For `c * c = 1`, the retraction sends `σ c` to the retraction of `σ`. -/
theorem restrictScalarsRetraction_mul_self (σ : Gal(Ω/F)) :
    restrictScalarsRetraction hc (σ * c) = restrictScalarsRetraction hc σ := by
  have hU := index_range_restrictScalarsHom_eq_two_of_notMem hc
  refine restrictScalarsHom_injective F ?_
  simp only [restrictScalarsHom_restrictScalarsRetraction hc]
  -- the transversal word of `c` at the coset of `σ⁻¹` is `1`
  rw [← TauCeti.lWord_mul_lWord]
  by_cases hσ : σ ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
  · have hσ' : σ⁻¹ • QuotientGroup.mk 1 =
      (QuotientGroup.mk 1 : Gal(Ω/F) ⧸ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]
      exact hσ
    rw [hσ', TauCeti.lWord_indexTwoTransversal_mk_one_of_notMem c hc, hcc, mul_one]
  · rw [TauCeti.smul_mk_one_of_notMem_of_index_two hU hc (mt (Subgroup.inv_mem_iff _).1 hσ),
      TauCeti.lWord_indexTwoTransversal_mk_of_notMem hU hc hc, inv_mul_cancel, mul_one]

/-- For `c * c = 1`, the retraction sends `τ c` to `τ ∈ Gal(Ω/E)`. -/
@[simp]
theorem restrictScalarsRetraction_restrictScalars_mul (τ : Gal(Ω/E)) :
    restrictScalarsRetraction hc (τ.restrictScalars F * c) = τ := by
  rw [restrictScalarsRetraction_mul_self hc hcc, restrictScalarsRetraction_restrictScalars]

/-- For `c * c = 1`, the retraction sends `c` to `1`. -/
@[simp]
theorem restrictScalarsRetraction_self : restrictScalarsRetraction hc c = 1 := by
  simpa using restrictScalarsRetraction_mul_self hc hcc 1

/-- For `c * c = 1`, on an automorphism `g` not coming from `Gal(Ω/E)` the retraction is
multiplicative up to conjugating the second factor by `c`. -/
theorem restrictScalarsRetraction_mul_of_notMem {g : Gal(Ω/F)}
    (hg : g ∉ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range) (h : Gal(Ω/F)) :
    restrictScalarsRetraction hc (g * h) = restrictScalarsRetraction hc g *
      (c.restrictNormal E).toRingEquiv.algAutCongr c.toRingEquiv
        (fun x ↦ (c.restrictNormal_commutes E x).symm) (restrictScalarsRetraction hc h) := by
  have hU := index_range_restrictScalarsHom_eq_two_of_notMem hc
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
  refine restrictScalarsHom_injective F ?_
  rw [map_mul, restrictScalarsHom_algAutCongr]
  simp only [restrictScalarsHom_restrictScalarsRetraction hc]
  -- `g⁻¹` carries the trivial coset to that of `c`
  rw [← TauCeti.lWord_mul_lWord,
    TauCeti.smul_mk_one_of_notMem_of_index_two hU hc (mt (Subgroup.inv_mem_iff _).1 hg)]
  congr 1
  by_cases hh : h ∈ (restrictScalarsHom F : Gal(Ω/E) →* Gal(Ω/F)).range
  · rw [TauCeti.lWord_indexTwoTransversal_mk_of_mem hc hh,
      TauCeti.lWord_indexTwoTransversal_mk_one_of_mem c hh, hci]
  · rw [TauCeti.lWord_indexTwoTransversal_mk_of_notMem hU hc hh,
      TauCeti.lWord_indexTwoTransversal_mk_one_of_notMem c hh, hci, mul_assoc c, mul_assoc h, hcc,
      mul_one]

end AlgEquiv
