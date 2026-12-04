/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic

/-!
# Rows tied modulo a left ideal

For elements `gen_i` of a monoid `G` and a left ideal `𝔞` of the monoid algebra `R[G]`, a row
`(r_i)` over `R[G]` is **tied** modulo `𝔞` if `∑_i r_i (gen_i - 1)` lies in `𝔞`
(`TauCeti.MonoidAlgebra.tiedRows`). The tied rows form a left `R[G]`-submodule, the preimage of
`𝔞` under the map `R[G]^ι → R[G]`, `e_i ↦ gen_i - 1`; modulo `0` they are the relation module
`TauCeti.MonoidAlgebra.relationModule` of the `gen_i`. A square matrix `B` whose rows are tied
has every entry of `B y` in `𝔞`, for `y` the column of the `gen_i - 1`; this is how the matrices of
Ribet's method are built.

When the elements `z g` of `R[G]^ι` are coordinates of the `g - 1` in the `gen_i - 1` modulo `𝔞`,
these coordinates extend linearly to every combination `∑_g θ_g (g - 1)`
(`TauCeti.MonoidAlgebra.sum_linearCombination_mul_sub_mem`). Hence the rows given by the linear
relations among the `g - 1`, and in particular by the cocycle rule, are tied
(`TauCeti.MonoidAlgebra.linearCombination_mem_tiedRows`,
`TauCeti.MonoidAlgebra.sub_sub_smul_mem_tiedRows`); a row gives coordinates of a generator exactly
when it differs from the unit row by a tied row
(`TauCeti.MonoidAlgebra.sub_single_mem_tiedRows_iff`).
The coordinates are needed only on a finite set containing the elements that occur.

## Main definitions

* `TauCeti.MonoidAlgebra.tiedRows gen 𝔞`: the rows `r` with `∑_i r_i (gen_i - 1) ∈ 𝔞`.

## Main results

* `TauCeti.MonoidAlgebra.mem_tiedRows`, `TauCeti.MonoidAlgebra.tiedRows_mono`,
  `TauCeti.MonoidAlgebra.single_mem_tiedRows_iff`, and `TauCeti.MonoidAlgebra.tiedRows_bot`: tied
  modulo `0` means a relation.
* `TauCeti.MonoidAlgebra.sum_linearCombination_mul_sub_mem`: coordinates modulo `𝔞` extend
  linearly.
* `TauCeti.MonoidAlgebra.linearCombination_mem_tiedRows`,
  `TauCeti.MonoidAlgebra.sub_sub_smul_mem_tiedRows`: the linear relations and the cocycle rows are
  tied modulo `𝔞` when the `z g` are coordinates modulo `𝔞`.
* `TauCeti.MonoidAlgebra.sub_single_mem_tiedRows_iff`: the generator rows.

## Provenance

The tied rows and the tied relations are adapted from grh-lean
(https://github.com/lsernau/grh-lean, file `src/New/Congruences/FirstOrder/RibetMatrices.lean`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.Selmer.tiedRows` and the lemmas
`New.Selmer.coordRows_cocycle_mem_tiedRows`, `New.Selmer.coordRows_gen_sub_single_mem_tiedRows`
and `New.Selmer.coordRows_linearCombination_mem_tiedRows`. Here coordinates are taken modulo an
arbitrary left ideal, and only at the elements that occur.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

variable {R G ι : Type*} [Ring R] [Monoid G] [Fintype ι]

/-- The rows tied modulo a left ideal `𝔞` of `R[G]`, for elements `gen i` of `G`: the rows `r` over
`R[G]` with `∑ i, r i * (gen i - 1) ∈ 𝔞`. They form a left `R[G]`-submodule. -/
noncomputable def tiedRows (gen : ι → G) (𝔞 : Ideal R[G]) : Submodule R[G] (ι → R[G]) :=
  Submodule.comap (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) 𝔞

variable {gen : ι → G} {𝔞 𝔟 : Ideal R[G]}

/-- The tied rows are the preimage of `𝔞` under the map `R[G]^ι → R[G]`, `e_i ↦ gen i - 1`. -/
theorem tiedRows_def :
    tiedRows gen 𝔞 =
      Submodule.comap (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) 𝔞 := by
  rw [tiedRows]

/-- A row `r` is tied modulo `𝔞` exactly when its weighted sum `∑ i, r i * (gen i - 1)` against
the `gen i - 1` lies in `𝔞`. -/
@[simp]
theorem mem_tiedRows {r : ι → R[G]} :
    r ∈ tiedRows gen 𝔞 ↔ ∑ i, r i * (single (gen i) 1 - 1) ∈ 𝔞 := by
  simp [tiedRows_def, Fintype.linearCombination_apply]

/-- Rows tied modulo `𝔞` are tied modulo every larger left ideal. -/
theorem tiedRows_mono (h : 𝔞 ≤ 𝔟) : tiedRows gen 𝔞 ≤ tiedRows gen 𝔟 :=
  Submodule.comap_mono h

/-- The rows tied modulo `0` are the relation module of the `gen i`. -/
@[simp]
theorem tiedRows_bot : tiedRows gen (⊥ : Ideal R[G]) = relationModule R G gen := by
  ext r
  simp

/-- The relations among the `gen i - 1` are tied modulo every left ideal. -/
theorem relationModule_le_tiedRows : relationModule R G gen ≤ tiedRows gen 𝔞 :=
  (tiedRows_bot (R := R) (gen := gen)).symm.le.trans (tiedRows_mono bot_le)

/-- The row with the single entry `c` at `i` is tied exactly when `c (gen i - 1)` lies in `𝔞`. -/
@[simp high]
theorem single_mem_tiedRows_iff [DecidableEq ι] {i : ι} {c : R[G]} :
    Pi.single i c ∈ tiedRows gen 𝔞 ↔ c * (single (gen i) 1 - 1) ∈ 𝔞 := by
  rw [tiedRows_def, Submodule.mem_comap, Fintype.linearCombination_apply_single, smul_eq_mul]

/-- A row `w` gives coordinates of `gen i - 1` in the `gen j - 1` modulo `𝔞` exactly when `w`
minus the unit row at `i` is tied modulo `𝔞`. -/
@[simp high]
theorem sub_single_mem_tiedRows_iff [DecidableEq ι] {w : ι → R[G]} {i : ι} :
    w - Pi.single i 1 ∈ tiedRows gen 𝔞 ↔
      ∑ j, w j * (single (gen j) 1 - 1) - (single (gen i) 1 - 1) ∈ 𝔞 := by
  rw [tiedRows_def, Submodule.mem_comap, map_sub, Fintype.linearCombination_apply_single, one_smul,
    Fintype.linearCombination_apply]
  simp only [smul_eq_mul]

variable {z : G → ι → R[G]}

/-- Coordinates extend linearly. If the rows `z g` are coordinates of the `g - 1` in the
`gen i - 1` modulo `𝔞` for the `g` in a finite set `s` containing the support of `θ`, then the row
`∑_g θ g z g` gives coordinates of `∑_g θ g (g - 1)` modulo `𝔞`. -/
theorem sum_linearCombination_mul_sub_mem (θ : G →₀ R[G]) {s : Finset G} (hs : θ.support ⊆ s)
    (hz : ∀ g ∈ s, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞) :
    ∑ i, Finsupp.linearCombination R[G] z θ i * (single (gen i) 1 - 1) -
      Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞 := by
  have h := Finsupp.apply_linearCombination R[G]
    (Fintype.linearCombination R[G] fun i ↦ single (gen i) (1 : R) - 1) z θ
  simp only [Fintype.linearCombination_apply, smul_eq_mul] at h
  rw [h, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, ← Finsupp.sum_sub]
  refine Submodule.sum_mem _ fun g hg ↦ ?_
  simp only [Function.comp_apply, ← smul_sub]
  exact Submodule.smul_mem _ _ (by simpa [Fintype.linearCombination_apply] using hz g (hs hg))

/-- The linear relations. If the rows `z g` are coordinates of the `g - 1` in the `gen i - 1`
modulo `𝔞` for the `g` in a finite set `s` containing the support of `θ`, and `∑_g θ g (g - 1)`
lies in `𝔞`, then the row `∑_g θ g z g` is tied modulo `𝔞`. -/
theorem linearCombination_mem_tiedRows (θ : G →₀ R[G]) {s : Finset G} (hs : θ.support ⊆ s)
    (hz : ∀ g ∈ s, ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    (hθ : Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ ∈ 𝔞) :
    Finsupp.linearCombination R[G] z θ ∈ tiedRows gen 𝔞 :=
  mem_tiedRows.mpr (by simpa using add_mem (sum_linearCombination_mul_sub_mem θ hs hz) hθ)

/-- The cocycle rule. If the rows `z (g h)`, `z g` and `z h` are coordinates of the `g h - 1`,
`g - 1` and `h - 1` in the `gen i - 1` modulo `𝔞`, then the row `z (g h) - z g - g z h` is tied
modulo `𝔞`. -/
theorem sub_sub_smul_mem_tiedRows {g h : G}
    (hgh : ∑ i, z (g * h) i * (single (gen i) 1 - 1) - (single (g * h) 1 - 1) ∈ 𝔞)
    (hg : ∑ i, z g i * (single (gen i) 1 - 1) - (single g 1 - 1) ∈ 𝔞)
    (hh : ∑ i, z h i * (single (gen i) 1 - 1) - (single h 1 - 1) ∈ 𝔞) :
    z (g * h) - z g - single g (1 : R) • z h ∈ tiedRows gen 𝔞 := by
  classical
  have h := linearCombination_mem_tiedRows (gen := gen) (z := z)
    (Finsupp.single (g * h) 1 - Finsupp.single g 1 - Finsupp.single h (single g (1 : R)))
    (s := {g * h} ∪ {g} ∪ {h})
    (Finsupp.support_sub.trans <| Finset.union_subset_union
      (Finsupp.support_sub.trans <| Finset.union_subset_union
        Finsupp.support_single_subset Finsupp.support_single_subset)
      Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨⟨hgh, hg⟩, hh⟩)
    (by simp [mul_sub, single_mul_single])
  simpa using h

end TauCeti.MonoidAlgebra
