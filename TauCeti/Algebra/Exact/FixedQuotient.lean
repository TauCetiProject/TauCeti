/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Short exact sequence transfer for endomorphism-fixed subgroups modulo a subgroup

Let `φC : C →+ C` be an additive endomorphism, `ι : C →+ M` an injective additive homomorphism
intertwining `φC` with a function `φM : M → M` (not required to be additive) whose fixed points lie
in the range of `ι` (for example when `Set.range φM ⊆ Set.range ι`), `kC : Q →+ C` an additive map
landing in `φC.eqLocus (.id C)`, and `j : M →+ D` an additive map into an abelian group `D` with
subgroup `S : AddSubgroup D`.

This file proves that exactness and surjectivity of the sequence
`0 → Q → φC.eqLocus (.id C) → D ⧸ S → 0`
are equivalent to the corresponding fixed-point properties in `M`:
* membership of `c` in `φC.eqLocus (.id C)` is equivalent to `φM (ι c) = ι c`
  (`TauCeti.mem_eqLocus_id_iff_apply_eq`);
* exactness at `φC.eqLocus (.id C)` holds if and only if `j (ι (kC q)) ∈ S` for all `q : Q` and
  every `y : M` with `φM y = y` and `j y ∈ S` lies in `Set.range (ι.comp kC)`
  (`TauCeti.exact_codRestrict_eqLocus_quotientMk_iff`);
* surjectivity of `φC.eqLocus (.id C) → D ⧸ S` holds if and only if every `β : D` admits `y : M`
  with `φM y = y` and `j y - β ∈ S`
  (`TauCeti.quotientMk_comp_eqLocus_surjective_iff`);
* combining injectivity, exactness, and surjectivity gives the full short exact sequence
  equivalence (`TauCeti.shortExact_eqLocus_quotientMk_iff`).

In `p`-adic Hodge theory (`Q = ℚ_p`, `C = B_cris`, `M = B_max`, `D = B_dR`, `S = B_dR⁺`), this
identifies the fundamental exact sequence `0 → ℚ_p → B_cris^{φ=1} → B_dR / B_dR⁺ → 0` with the
fixed-point kernel and coset-lifting statements for `B_max`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque **223** (1994), 59–111.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  **148** (1998), 485–571.
-/

public section

namespace TauCeti

section FixedQuotient

variable {C M : Type*} [AddGroup C] [AddZeroClass M]
  {φC : C →+ C} {φM : M → M} {ι : C →+ M}

/-- When `ι : C →+ M` is injective and intertwines `φC` with `φM`, an element `c : C` lies in
`φC.eqLocus (.id C)` if and only if `ι c` is fixed by `φM`. -/
theorem mem_eqLocus_id_iff_apply_eq
    (hι : Function.Injective ι) (hφ : ∀ c : C, ι (φC c) = φM (ι c)) (c : C) :
    c ∈ φC.eqLocus (.id C) ↔ φM (ι c) = ι c := by
  have hmem : c ∈ φC.eqLocus (.id C) ↔ φC c = c := Iff.rfl
  rw [hmem, ← hι.eq_iff, hφ]

variable {D : Type*} [AddCommGroup D] {S : AddSubgroup D} {j : M →+ D}

/-- **Exactness at the fixed subgroup transfers along `ι : C →+ M`.** When `ι` is injective,
intertwines `φC` with `φM`, and captures every fixed point of `φM`, the pair
`Q → φC.eqLocus (.id C) → D ⧸ S` is exact if and only if `j ∘ ι ∘ kC` lands in `S` and every
`φM`-fixed element of `M` mapping into `S` lies in `Set.range (ι.comp kC)`. -/
theorem exact_codRestrict_eqLocus_quotientMk_iff {Q : Type*} [AddZeroClass Q]
    {kC : Q →+ C} (hkC : ∀ q : Q, kC q ∈ φC.eqLocus (.id C))
    (hι : Function.Injective ι) (hφ : ∀ c : C, ι (φC c) = φM (ι c))
    (hfix : ∀ y : M, φM y = y → y ∈ Set.range ι) :
    Function.Exact (kC.codRestrict (φC.eqLocus (.id C)) hkC)
        (((QuotientAddGroup.mk' S).comp (j.comp ι)).comp (φC.eqLocus (.id C)).subtype) ↔
      (∀ q : Q, j (ι (kC q)) ∈ S) ∧
        ∀ y : M, φM y = y → j y ∈ S → y ∈ Set.range (ι.comp kC) := by
  constructor
  · intro hex
    refine ⟨fun q ↦ ?_, fun y hy hjy ↦ ?_⟩
    · have h0 := (hex (kC.codRestrict (φC.eqLocus (.id C)) hkC q)).mpr ⟨q, rfl⟩
      simpa [QuotientAddGroup.eq_zero_iff] using h0
    · obtain ⟨c, rfl⟩ := hfix y hy
      have hc : c ∈ φC.eqLocus (.id C) := (mem_eqLocus_id_iff_apply_eq hι hφ c).mpr hy
      obtain ⟨q, hq⟩ := (hex ⟨c, hc⟩).mp (by simpa [QuotientAddGroup.eq_zero_iff] using hjy)
      exact ⟨q, congrArg (ι ·) (congrArg Subtype.val hq)⟩
  · rintro ⟨hQ, hker⟩ ⟨c, hc⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, Set.mem_range, Subtype.ext_iff, AddMonoidHom.codRestrict_apply]
    constructor
    · intro hjc
      obtain ⟨q, hq⟩ := hker (ι c) ((mem_eqLocus_id_iff_apply_eq hι hφ c).mp hc) hjc
      exact ⟨q, hι hq⟩
    · rintro ⟨q, rfl⟩
      exact hQ q

/-- **Surjectivity onto `D ⧸ S` transfers along `ι : C →+ M`.** When `ι` is injective, intertwines
`φC` with `φM`, and captures every fixed point of `φM`, the map `φC.eqLocus (.id C) → D ⧸ S` is
surjective if and only if every `β : D` is congruent modulo `S` to `j y` for some `φM`-fixed
`y : M`. -/
theorem quotientMk_comp_eqLocus_surjective_iff
    (hι : Function.Injective ι) (hφ : ∀ c : C, ι (φC c) = φM (ι c))
    (hfix : ∀ y : M, φM y = y → y ∈ Set.range ι) :
    Function.Surjective
        (((QuotientAddGroup.mk' S).comp (j.comp ι)).comp (φC.eqLocus (.id C)).subtype) ↔
      ∀ β : D, ∃ y : M, φM y = y ∧ j y - β ∈ S := by
  constructor
  · intro hsurj β
    obtain ⟨⟨c, hc⟩, hq⟩ := hsurj (QuotientAddGroup.mk' S β)
    exact ⟨ι c, (mem_eqLocus_id_iff_apply_eq hι hφ c).mp hc,
      QuotientAddGroup.eq_iff_sub_mem.mp (by simpa using hq)⟩
  · intro hlift q
    obtain ⟨β, rfl⟩ := QuotientAddGroup.mk'_surjective S q
    obtain ⟨y, hy, hmem⟩ := hlift β
    obtain ⟨c, rfl⟩ := hfix y hy
    refine ⟨⟨c, (mem_eqLocus_id_iff_apply_eq hι hφ c).mpr hy⟩, ?_⟩
    simp only [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, QuotientAddGroup.mk'_apply]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr hmem

/-- **Short exact sequence transfer for `0 → Q → φC.eqLocus (.id C) → D ⧸ S → 0`.** Combines
injectivity, exactness at `φC.eqLocus (.id C)`, and surjectivity onto `D ⧸ S` into the equivalent
fixed-point conditions on `M`. -/
theorem shortExact_eqLocus_quotientMk_iff {Q : Type*} [AddZeroClass Q]
    {kC : Q →+ C} (hkC : ∀ q : Q, kC q ∈ φC.eqLocus (.id C))
    (hι : Function.Injective ι) (hφ : ∀ c : C, ι (φC c) = φM (ι c))
    (hfix : ∀ y : M, φM y = y → y ∈ Set.range ι) :
    (Function.Injective (kC.codRestrict (φC.eqLocus (.id C)) hkC) ∧
        Function.Exact (kC.codRestrict (φC.eqLocus (.id C)) hkC)
          (((QuotientAddGroup.mk' S).comp (j.comp ι)).comp (φC.eqLocus (.id C)).subtype) ∧
        Function.Surjective
          (((QuotientAddGroup.mk' S).comp (j.comp ι)).comp (φC.eqLocus (.id C)).subtype)) ↔
      (Function.Injective (ι.comp kC) ∧
        (∀ q : Q, j (ι (kC q)) ∈ S) ∧
        (∀ y : M, φM y = y → j y ∈ S → y ∈ Set.range (ι.comp kC)) ∧
        (∀ β : D, ∃ y : M, φM y = y ∧ j y - β ∈ S)) := by
  have hinj : Function.Injective (kC.codRestrict (φC.eqLocus (.id C)) hkC) ↔
      Function.Injective (ι.comp kC) :=
    (Set.injective_codRestrict hkC).trans (hι.of_comp_iff kC).symm
  rw [hinj, exact_codRestrict_eqLocus_quotientMk_iff hkC hι hφ hfix,
    quotientMk_comp_eqLocus_surjective_iff hι hφ hfix, and_assoc]

end FixedQuotient

end TauCeti
