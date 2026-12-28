/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.OverN
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.LevelCosets
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ScaledRows
import Mathlib.Tactic.FieldSimp

/-!
# The adelic neighbour lattice and its coset representatives

Let `E` be a CM field, `P` a finite set of finite places of `E`, and `π` a split squarefree witness
along `P` (`TauCeti.IsSplitSquarefree P π`) with `N = π * conj π` in `𝔸ᶠ[E]`. Fix two distinct
indices `e, e''` of a finite index type `ι`, an integral finite idele `η` of norm `-1`
(`conj η * η = -1`), and row scaling factors `κ : ι → 𝔸ᶠ[E]` that equal `1` on
`S = conjClosure P = P ∪ conj P`.

This file specializes the algebraic neighbour matrix `γ = neighborMatrix e e'' j η π`
(`TauCeti.ThetaLift.neighborMatrix`, with `j = indicatorOne P`) to the finite adeles of `E` and
assembles the **neighbour lattice** `TauCeti.ThetaLift.neighborLattice` of `ι × X'` matrices,
defined as the image of `Ô^{ι × X'}` under columnwise multiplication by `γ · diag(κ)`:
- away from `S`, `γ` is the identity, so the elements of `neighborLattice` vanishing on `S`
  coincide with `IsDedekindDomain.FiniteAdeleRing.awayRowLattice S κ X'`;
- on `P`, `γ` is integral and the residue translation `T_y = neighborTranslation e e'' P N η y`
  (with row `η · conj y / N` at `e`, `-conj y / N` at `e''`, and `0` elsewhere) vanishes;
- on `conj P`, each column of `γ · diag(κ)` reduces to `TauCeti.ThetaLift.neighborLevelColumn` and
  `T_y` reduces to `TauCeti.ThetaLift.neighborLevelTranslation`.

Combining the local coset theorem (`TauCeti.ThetaLift.LevelCosets`) on `conj P` with the
away-from-level representative count (`IsDedekindDomain.FiniteAdeleRing.ScaledRows`) off `S` yields
a finite set of away-lattice representatives `t` whose cardinality divides
`Nat.card (ι × X' → Ô / (β))` such that every element of `neighborLattice` differs by an integral
matrix from `T_y + r` for a unique pair `(y, r)` with `y : X' → P → ZMod N` and `r ∈ t`.

## Main definitions

* `TauCeti.ThetaLift.neighborLatticeMap`: columnwise multiplication of `ι × X'` matrices over
  `𝔸ᶠ[E]` by `γ · diag(κ)`.
* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{ι × X'}` under `neighborLatticeMap`.
* `TauCeti.ThetaLift.neighborTranslation`: the residue translation matrix `T_y` with row
  `η · star (y / N)` at `e`, `-star (y / N)` at `e''`, and `0` elsewhere.

## Main results

* `TauCeti.ThetaLift.mem_awayRowLattice_iff_mem_neighborLattice`: the elements of `neighborLattice`
  vanishing on `conjClosure P` are exactly `awayRowLattice (conjClosure P) κ X'`.
* `TauCeti.ThetaLift.neighborTranslation_mem_neighborLattice`: every `T_y` lies in
  `neighborLattice`.
* `TauCeti.ThetaLift.existsUnique_sub_neighborTranslation_mem_conjClosure`: every element of
  `neighborLattice` differs by a matrix integral on `conjClosure P` from `T_y` for a unique `y`.
* `TauCeti.ThetaLift.exists_finset_neighborLattice_representatives`: existence of a finite set of
  away-lattice representatives `t` with `t.card ∣ Nat.card (ι × X' → Ô / (β))` such that every
  element of `neighborLattice` differs by an integral matrix from `T_y + r` for a unique `(y, r)`.

## Provenance

Adapted from grh-lean, file `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean`
(https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.neighbourLattice`,
`New.Seesaw.neighbourTranslation`, `New.Seesaw.neighbourTranslation_mem_neighbourLattice`,
`New.Seesaw.existsUnique_add_neighbourTranslation_mem`, `New.Seesaw.card_awayLatticeQuotient_dvd`
and `New.Seesaw.existsUnique_sub_neighbourCosetRep_mem`. Here the construction is built over
arbitrary distinct indices `e, e''` of a finite index type `ι` by combining
`TauCeti.ThetaLift.neighborMatrix`, `TauCeti.ThetaLift.neighborLevelColumn` and
`IsDedekindDomain.FiniteAdeleRing.awayRowLattice`.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E ι X' : Type*} [Field E] [NumberField E] [IsCMField E]

section Definitions

variable [DecidableEq ι]

/-- Off `conjClosure P = P ∪ conj P`, the neighbour matrix evaluates to the identity matrix. -/
theorem neighborMatrix_map_eval_eq_one_of_notMem (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E))) (π : 𝔸ᶠ[E]ˣ) (η : 𝔸ᶠ[E])
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ conjClosure P) :
    (neighborMatrix e e'' (indicatorOne (K := E) P) η π).map (fun a ↦ a v) = 1 := by
  have hvP : v ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := fun h ↦ hv (Or.inl h)
  have hvcP : v.conjPlace ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := fun h ↦ hv (Or.inr h)
  have hscale : neighborScale (indicatorOne (K := E) P) π v = 0 := by
    simp [neighborScale_def, star_indicatorOne, hvP, hvcP]
  ext i m
  simp only [Matrix.map_apply, neighborMatrix_apply, Matrix.one_apply, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply, hscale, zero_mul, add_zero]
  split_ifs <;> simp

variable [Fintype ι]

/-- Columnwise left multiplication of `ι × X'` matrices over `𝔸ᶠ[E]` by `γ · diag(κ)`, where
`γ = neighborMatrix e e'' (indicatorOne P) η π`. -/
def neighborLatticeMap (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (π : 𝔸ᶠ[E]ˣ)
    (η : 𝔸ᶠ[E]) (κ : ι → 𝔸ᶠ[E]) (X' : Type*) : (ι × X' → 𝔸ᶠ[E]) →+ (ι × X' → 𝔸ᶠ[E]) where
  toFun z ij :=
    (neighborMatrix e e'' (indicatorOne (K := E) P) η π *ᵥ fun l ↦ κ l * z (l, ij.2)) ij.1
  map_zero' := funext fun ⟨i, j⟩ ↦ by simp [mulVec, dotProduct]
  map_add' z₁ z₂ := funext fun ⟨i, j⟩ ↦ by
    have hfun : (fun l ↦ κ l * (z₁ + z₂) (l, j)) =
        (fun l ↦ κ l * z₁ (l, j)) + fun l ↦ κ l * z₂ (l, j) :=
      funext fun l ↦ mul_add _ _ _
    rw [hfun, mulVec_add]
    rfl

/-- Entrywise formula for `neighborLatticeMap`. -/
@[simp]
theorem neighborLatticeMap_apply (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (π : 𝔸ᶠ[E]ˣ)
    (η : 𝔸ᶠ[E]) (κ : ι → 𝔸ᶠ[E]) (z : ι × X' → 𝔸ᶠ[E]) (ij : ι × X') :
    neighborLatticeMap e e'' P π η κ X' z ij =
      (neighborMatrix e e'' (indicatorOne (K := E) P) η π *ᵥ fun l ↦ κ l * z (l, ij.2)) ij.1 :=
  (rfl)

/-- The **neighbour lattice** of `ι × X'` matrices over `𝔸ᶠ[E]`: the image of `Ô^{ι × X'}` under
columnwise multiplication by `γ · diag(κ)`. -/
def neighborLattice (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (π : 𝔸ᶠ[E]ˣ)
    (η : 𝔸ᶠ[E]) (κ : ι → 𝔸ᶠ[E]) (X' : Type*) : AddSubgroup (ι × X' → 𝔸ᶠ[E]) :=
  (piIntegralAdeles (𝓞 E) E (ι × X')).map (neighborLatticeMap e e'' P π η κ X')

/-- Membership in `neighborLattice` means being the image of an integral matrix under
`neighborLatticeMap`. -/
theorem mem_neighborLattice_iff {e e'' : ι} {P : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E]ˣ}
    {η : 𝔸ᶠ[E]} {κ : ι → 𝔸ᶠ[E]} {x : ι × X' → 𝔸ᶠ[E]} :
    x ∈ neighborLattice e e'' P π η κ X' ↔
      ∃ z ∈ piIntegralAdeles (𝓞 E) E (ι × X'),
        ∀ i j, x (i, j) =
          (neighborMatrix e e'' (indicatorOne (K := E) P) η π *ᵥ fun l ↦ κ l * z (l, j)) i := by
  rw [neighborLattice, AddSubgroup.mem_map]
  refine exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro rfl i j
    rfl
  · intro h
    exact funext fun ⟨i, j⟩ ↦ (h i j).symm

/-- The elements of `neighborLattice` that vanish on `conjClosure P` are exactly the away-from-level
row-scaled lattice `awayRowLattice (conjClosure P) κ X'`. -/
theorem mem_awayRowLattice_iff_mem_neighborLattice {e e'' : ι}
    {P : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E]ˣ} {η : 𝔸ᶠ[E]} {κ : ι → 𝔸ᶠ[E]}
    {x : ι × X' → 𝔸ᶠ[E]} :
    x ∈ awayRowLattice (conjClosure P) κ X' ↔
      (∀ ij, ∀ v ∈ conjClosure P, x ij v = 0) ∧ x ∈ neighborLattice e e'' P π η κ X' := by
  rw [mem_neighborLattice_iff]
  exact mem_awayRowLattice_iff_exists_mulVec (R := 𝓞 E) (K := E)
    (neighborMatrix e e'' (indicatorOne (K := E) P) η π)
    (fun v hv ↦ neighborMatrix_map_eval_eq_one_of_notMem e e'' P π η hv)

/-- Every element of `awayRowLattice (conjClosure P) κ X'` belongs to `neighborLattice`. -/
theorem awayRowLattice_le_neighborLattice (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E)))
    (π : 𝔸ᶠ[E]ˣ) (η : 𝔸ᶠ[E]) (κ : ι → 𝔸ᶠ[E]) (X' : Type*) :
    awayRowLattice (conjClosure P) κ X' ≤ neighborLattice e e'' P π η κ X' :=
  fun _ hx ↦ (mem_awayRowLattice_iff_mem_neighborLattice.1 hx).2

end Definitions

section Translation

variable [DecidableEq ι]

/-- The **neighbour translation** `T_y` attached to residues `y : X' → P → ZMod N`: the `ι × X'`
matrix over `𝔸ᶠ[E]` with row `η · star (y / N)` at `e`, row `-star (y / N)` at `e''`, and `0`
elsewhere. It is supported at the places conjugate to `P`. -/
def neighborTranslation (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E])
    (y : X' → P → ZMod N) (ij : ι × X') : 𝔸ᶠ[E] :=
  Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e (η * star (residueOverN P N (y ij.2))) ij.1 +
    Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e'' (-star (residueOverN P N (y ij.2))) ij.1

/-- Unfolding lemma for `neighborTranslation`. -/
theorem neighborTranslation_def (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ)
    (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (ij : ι × X') :
    neighborTranslation e e'' P N η y ij =
      Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e (η * star (residueOverN P N (y ij.2))) ij.1 +
        Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e'' (-star (residueOverN P N (y ij.2))) ij.1 :=
  (rfl)

/-- The `e`-row of `neighborTranslation` is `η · star (y / N)`. -/
@[simp]
theorem neighborTranslation_apply_left {e e'' : ι} (hne : e ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (e, j) = η * star (residueOverN P N (y j)) := by
  simp [neighborTranslation_def, hne]

/-- The `e''`-row of `neighborTranslation` is `-star (y / N)`. -/
@[simp]
theorem neighborTranslation_apply_right {e e'' : ι} (hne : e ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (e'', j) = -star (residueOverN P N (y j)) := by
  simp [neighborTranslation_def, hne.symm]

/-- Rows of `neighborTranslation` away from `e` and `e''` vanish. -/
@[simp]
theorem neighborTranslation_apply_of_ne {e e'' i : ι} (hi : i ≠ e) (hi'' : i ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (i, j) = 0 := by
  simp [neighborTranslation_def, hi, hi'']

/-- The entries of `neighborTranslation` vanish at every place whose conjugate is not in `P`. -/
@[simp]
theorem neighborTranslation_apply_of_notMem (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E)))
    (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)}
    (hv : v.conjPlace ∉ P) : neighborTranslation e e'' P N η y ij v = 0 := by
  rw [neighborTranslation_def, FiniteAdeleRing.add_apply]
  have h1 : Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e (η * star (residueOverN P N (y ij.2))) ij.1 v = 0 := by
    by_cases h : ij.1 = e
    · simp [h, star_residueOverN_apply_of_notMem _ hv]
    · simp [h]
  have h2 : Pi.single (M := fun _ ↦ 𝔸ᶠ[E]) e'' (-star (residueOverN P N (y ij.2))) ij.1 v = 0 := by
    by_cases h : ij.1 = e''
    · simp [h, star_residueOverN_apply_of_notMem _ hv]
    · simp [h]
  rw [h1, h2, add_zero]

/-- Multiplication by `star (indicatorOne P)` fixes `neighborTranslation`. -/
theorem star_indicatorOne_smul_neighborTranslation (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) •
        neighborTranslation e e'' P N η y =
      neighborTranslation e e'' P N η y := by
  refine funext fun ij ↦ FiniteAdeleRing.ext E fun v ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, star_indicatorOne]
  by_cases hv : v.conjPlace ∈ P
  · have hv' : v ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) := hv
    simp [indicatorOne_apply_of_mem hv']
  · simp [neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ hv]

end Translation

section Cosets

variable [Fintype ι] [DecidableEq ι]
variable {e e'' : ι} {P : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E]ˣ} {N : ℕ}
variable {η : (integralAdeles (𝓞 E) E)ˣ} {κ : ι → 𝔸ᶠ[E]}

omit [IsCMField E] [DecidableEq ι] in
private lemma mulVec_eval_apply (M : Matrix ι ι 𝔸ᶠ[E]) (z : ι → 𝔸ᶠ[E])
    (v : HeightOneSpectrum (𝓞 E)) (i : ι) :
    (M *ᵥ z) i v = (M.map (fun a ↦ a v) *ᵥ fun k ↦ z k v) i := by
  let ev : 𝔸ᶠ[E] →+* v.adicCompletion E :=
    RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (𝓞 E) ↦ w.adicCompletion E) v
  exact ev.map_mulVec M z i

/-- On `P`, `neighborLatticeMap` preserves local integrality when `κ = 1` on `P`. -/
private lemma neighborLatticeMap_apply_mem_of_mem_P (hπ : IsSplitSquarefree P π)
    (hκ_P : ∀ i, ∀ v ∈ conjClosure P, κ i v = 1) {z : ι × X' → 𝔸ᶠ[E]}
    (hz : z ∈ piIntegralAdeles (𝓞 E) E (ι × X')) {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ P)
    (ij : ι × X') :
    neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z ij v ∈ v.adicCompletionIntegers E := by
  have hvc : v.conjPlace ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := hπ.conjPlace_notMem v hv
  have hvP : v ∈ (P : Set (HeightOneSpectrum (𝓞 E))) := hv
  have hscale : neighborScale (indicatorOne (K := E) P) π v = (π : 𝔸ᶠ[E]) v - 1 := by
    simp [neighborScale_def, star_indicatorOne, hvP, hvc]
  have hπv : (π : 𝔸ᶠ[E]) v ∈ v.adicCompletionIntegers E :=
    FiniteAdeleRing.mem_integralAdeles.1 hπ.mem_integralAdeles v
  have hηv : ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v ∈ v.adicCompletionIntegers E :=
    FiniteAdeleRing.mem_integralAdeles.1 (η : integralAdeles (𝓞 E) E).property v
  have haxis (i : ι) :
      neighborAxis e e'' (indicatorOne (K := E) P) (η : 𝔸ᶠ[E]) i v ∈
        v.adicCompletionIntegers E := by
    rw [neighborAxis_def, Pi.add_apply, FiniteAdeleRing.add_apply]
    refine add_mem ?_ ?_
    · by_cases hi : i = e <;> simp [hi, zero_mem, one_mem]
    · by_cases hi : i = e''
      · simp [hi, star_mul', star_indicatorOne, hvc, zero_mem]
      · simp [hi, zero_mem]
  have hκv (l : ι) : κ l v = 1 := hκ_P l v (Or.inl hv)
  have hzv (l : ι) : z (l, ij.2) v ∈ v.adicCompletionIntegers E :=
    FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (l, ij.2)) v
  rw [neighborLatticeMap_apply, neighborMatrix_mulVec]
  simp only [FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hκv, one_mul,
    indicatorOne_apply_of_mem hvP, mul_one, hscale]
  exact add_mem (hzv ij.1) (mul_mem (mul_mem (sub_mem hπv (one_mem _))
    (add_mem (hzv e) (mul_mem hηv (hzv e'')))) (haxis ij.1))

/-- The local unit `c = (π v)⁻¹` of `v.adicCompletionIntegers E` at a place `v = w.conjPlace`
with `w ∈ P`. -/
private def localPiInvUnit (hπ : IsSplitSquarefree P π) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ P) : (w.conjPlace.adicCompletionIntegers E)ˣ :=
  let v := w.conjPlace
  have hvP : v ∉ P := hπ.conjPlace_notMem w hw
  have hval : Valued.v ((π : 𝔸ᶠ[E]) v) = 1 := hπ.valued_of_notMem v hvP
  have hmem : (π : 𝔸ᶠ[E]) v ∈ v.adicCompletionIntegers E := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
  let a : v.adicCompletionIntegers E := ⟨(π : 𝔸ᶠ[E]) v, hmem⟩
  ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (a := a)).2 hval).unit⁻¹

private lemma coe_localPiInvUnit (hπ : IsSplitSquarefree P π) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ P) :
    (((localPiInvUnit hπ hw : w.conjPlace.adicCompletionIntegers E) :
      w.conjPlace.adicCompletion E)) = ((π : 𝔸ᶠ[E]) w.conjPlace)⁻¹ := by
  have hmul : (π : 𝔸ᶠ[E]) w.conjPlace *
      (((localPiInvUnit hπ hw : w.conjPlace.adicCompletionIntegers E) :
        w.conjPlace.adicCompletion E)) = 1 := by
    have hvP : w.conjPlace ∉ P := hπ.conjPlace_notMem w hw
    have hval : Valued.v ((π : 𝔸ᶠ[E]) w.conjPlace) = 1 := hπ.valued_of_notMem _ hvP
    have hmem : (π : 𝔸ᶠ[E]) w.conjPlace ∈ w.conjPlace.adicCompletionIntegers E := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, hval]
    let a : w.conjPlace.adicCompletionIntegers E := ⟨(π : 𝔸ᶠ[E]) w.conjPlace, hmem⟩
    have ha : IsUnit a :=
      (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one (a := a)).2 hval
    have h2 : a * ↑ha.unit⁻¹ = 1 := by
      have hmul' := ha.unit.mul_inv
      rwa [ha.unit_spec] at hmul'
    have h1 : (a : w.conjPlace.adicCompletion E) *
        (((ha.unit⁻¹ : (w.conjPlace.adicCompletionIntegers E)ˣ) :
          w.conjPlace.adicCompletionIntegers E) : w.conjPlace.adicCompletion E) = 1 := by
      rw [← Subring.coe_mul, h2, OneMemClass.coe_one]
    exact h1
  exact eq_inv_of_mul_eq_one_right hmul

/-- The local unit `η_v` of `v.adicCompletionIntegers E` obtained by projecting `η`. -/
private def localEtaUnit (η : (integralAdeles (𝓞 E) E)ˣ) (v : HeightOneSpectrum (𝓞 E)) :
    (v.adicCompletionIntegers E)ˣ :=
  Units.map (integralProj E v).toMonoidHom η

omit [IsCMField E] in
private lemma coe_localEtaUnit (η : (integralAdeles (𝓞 E) E)ˣ) (v : HeightOneSpectrum (𝓞 E)) :
    (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E)) =
      ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v :=
  coe_integralProj_apply v (η : integralAdeles (𝓞 E) E)

private lemma star_coe_eta_apply (hη : star η * η = -1) (v : HeightOneSpectrum (𝓞 E)) :
    star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v =
      -(((↑((localEtaUnit η v)⁻¹ : (v.adicCompletionIntegers E)ˣ) :
        v.adicCompletionIntegers E) : v.adicCompletion E)) := by
  have hη_coe : star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) *
      ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = -1 := by
    have h := congrArg (fun a : integralAdeles (𝓞 E) E ↦ (a : 𝔸ᶠ[E])) (congrArg Units.val hη)
    simpa [coe_star_integralAdeles] using h
  have hmul : star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v *
      (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E)) = -1 := by
    rw [coe_localEtaUnit, ← FiniteAdeleRing.mul_apply, hη_coe,
      FiniteAdeleRing.neg_apply, FiniteAdeleRing.one_apply]
  have hinv := map_units_inv (v.adicCompletionIntegers E).subtype (localEtaUnit η v)
  have hne : (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact one_ne_zero (neg_eq_zero.1 hmul.symm)
  rw [show (((↑((localEtaUnit η v)⁻¹ : (v.adicCompletionIntegers E)ˣ) :
      v.adicCompletionIntegers E) : v.adicCompletion E)) =
    (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E))⁻¹ from hinv]
  calc star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v
      = (star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v *
          (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E))) *
          (((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E))⁻¹ := by
        rw [mul_inv_cancel_right₀ hne]
    _ = -(((localEtaUnit η v : v.adicCompletionIntegers E) : v.adicCompletion E))⁻¹ := by
        rw [hmul, neg_one_mul]

/-- At `v = w.conjPlace` (`w ∈ P`), `star (π⁻¹) v = π v / N`. -/
private lemma star_inv_apply_conjPlace (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E])) {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ P) :
    star ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) w.conjPlace =
      ((π : 𝔸ᶠ[E]) w.conjPlace) / (N : w.conjPlace.adicCompletion E) := by
  have hvP : w.conjPlace ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := hπ.conjPlace_notMem w hw
  have hNv : (N : w.conjPlace.adicCompletion E) =
      (π : 𝔸ᶠ[E]) w.conjPlace * star (π : 𝔸ᶠ[E]) w.conjPlace := by
    have h := congrArg (proj E w.conjPlace) hN
    simpa [proj_apply] using h
  have hmul : star (π : 𝔸ᶠ[E]) w.conjPlace * star ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) w.conjPlace = 1 := by
    have h1 : (π : 𝔸ᶠ[E]) * ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) = 1 := π.mul_inv
    rw [← FiniteAdeleRing.mul_apply, ← star_mul', h1, star_one, FiniteAdeleRing.one_apply]
  have hinv : star ((π⁻¹ : 𝔸ᶠ[E]ˣ) : 𝔸ᶠ[E]) w.conjPlace = (star (π : 𝔸ᶠ[E]) w.conjPlace)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hπv_ne : (π : 𝔸ᶠ[E]) w.conjPlace ≠ 0 := by
    have hv1 := hπ.valued_of_notMem w.conjPlace hvP
    intro h0
    simp [h0] at hv1
  rw [hinv, hNv]
  field_simp

/-- At `v = w.conjPlace` (`w ∈ P`), the `(e, e'')` entries of `neighborLatticeMap` agree with
`neighborLevelColumn`. -/
private lemma neighborLatticeMap_eq_neighborLevelColumn (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ P) (z : ι × X' → 𝔸ᶠ[E])
    (hz : z ∈ piIntegralAdeles (𝓞 E) E (ι × X')) (j : X') :
    let v := w.conjPlace
    let u : v.adicCompletionIntegers E := ⟨z (e, j) v,
      FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (e, j)) v⟩
    let v' : v.adicCompletionIntegers E := ⟨z (e'', j) v,
      FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (e'', j)) v⟩
    (neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e, j) v,
      neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e'', j) v) =
      neighborLevelColumn (N : v.adicCompletionIntegers E) (localPiInvUnit hπ hw)
        (localEtaUnit η v) u v' := by
  intro v u v'
  have hvP : v ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := hπ.conjPlace_notMem w hw
  have hvc : v.conjPlace ∈ (P : Set (HeightOneSpectrum (𝓞 E))) := by simpa [v] using hw
  have hκv (l : ι) : κ l v = 1 := hκ_conj l w hw
  have hscale : neighborScale (indicatorOne (K := E) P) π v =
      ((π : 𝔸ᶠ[E]) v) / (N : v.adicCompletion E) - 1 := by
    simp only [neighborScale_def, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, indicatorOne_apply_of_notMem hvP,
      zero_mul, zero_add, star_indicatorOne,
      indicatorOne_apply_of_mem
        (show v ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) from hvc),
      one_mul]
    rw [star_inv_apply_conjPlace hπ hN hw]
  have hc_inv : (((↑((localPiInvUnit hπ hw)⁻¹ : (v.adicCompletionIntegers E)ˣ) :
      v.adicCompletionIntegers E) : v.adicCompletion E)) = (π : 𝔸ᶠ[E]) v := by
    have h : (((↑((localPiInvUnit hπ hw)⁻¹ : (v.adicCompletionIntegers E)ˣ) :
        v.adicCompletionIntegers E) : v.adicCompletion E)) =
      (((localPiInvUnit hπ hw : v.adicCompletionIntegers E) : v.adicCompletion E))⁻¹ :=
      map_units_inv (v.adicCompletionIntegers E).subtype (localPiInvUnit hπ hw)
    rw [h, coe_localPiInvUnit, inv_inv]
  have hN_coe : ((N : v.adicCompletionIntegers E) : v.adicCompletion E) =
      (N : v.adicCompletion E) := rfl
  refine Prod.ext ?_ ?_
  · simp only [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_left hne,
      FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.one_apply, hκv,
      one_mul, indicatorOne_apply_of_notMem hvP, mul_zero, zero_mul, add_zero, hscale,
      neighborLevelColumn_fst, hc_inv, hN_coe, Subring.coe_mul, u]
    ring
  · have hvc' : v ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) := hvc
    simp only [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_right hne,
      star_mul', FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hκv, one_mul,
      indicatorOne_apply_of_notMem hvP, mul_zero, zero_mul, add_zero, hscale,
      star_indicatorOne, indicatorOne_apply_of_mem hvc',
      star_coe_eta_apply hη v, neighborLevelColumn_snd, hc_inv, hN_coe, Subring.coe_mul, u, v']
    ring

omit [Fintype ι] in
/-- At `v = w.conjPlace` (`w ∈ P`), the `(e, e'')` entries of `neighborTranslation` agree with
`neighborLevelTranslation`. -/
private lemma neighborTranslation_eq_neighborLevelTranslation (hne : e ≠ e'')
    (w : P) (y : X' → P → ZMod N) (j : X') :
    let v := (w : HeightOneSpectrum (𝓞 E)).conjPlace
    (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e, j) v,
      neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e'', j) v) =
      neighborLevelTranslation (N : v.adicCompletionIntegers E) (localEtaUnit η v)
        ((y j w).val : v.adicCompletionIntegers E) := by
  intro v
  have hrat : star (residueOverN P N (y j)) v =
      (((y j w).val : v.adicCompletion E) / (N : v.adicCompletion E)) := by
    rw [star_residueOverN_apply_conjPlace]
    simp
  have hN_coe : ((N : v.adicCompletionIntegers E) : v.adicCompletion E) =
      (N : v.adicCompletion E) := rfl
  have hy_coe : (((y j w).val : v.adicCompletionIntegers E) : v.adicCompletion E) =
      ((y j w).val : v.adicCompletion E) := rfl
  refine Prod.ext ?_ ?_
  · simp only [neighborTranslation_apply_left hne, FiniteAdeleRing.mul_apply, hrat,
      neighborLevelTranslation_fst, coe_localEtaUnit, Subring.coe_mul, hN_coe, hy_coe]
    ring
  · simp only [neighborTranslation_apply_right hne, FiniteAdeleRing.neg_apply, hrat,
      neighborLevelTranslation_snd, hN_coe, hy_coe]
    ring

/-- At `v = w.conjPlace` (`w ∈ P`), `neighborLatticeMap` leaves rows `i ≠ e, e''` unchanged when
`κ i w.conjPlace = 1`. -/
private lemma neighborLatticeMap_apply_of_ne_at_conjPlace {i : ι} (hi : i ≠ e) (hi'' : i ≠ e'')
    (hκ_conj : ∀ l, ∀ w ∈ P, κ l w.conjPlace = 1)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ P) (z : ι × X' → 𝔸ᶠ[E]) (j : X') :
    neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (i, j) w.conjPlace = z (i, j) w.conjPlace := by
  have hκv : κ i w.conjPlace = 1 := hκ_conj i w hw
  simp [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_of_ne hi hi'', hκv]

/-- Assemble an integral adelic matrix supported on `conj P` from local pairs `(u, v')` at the
marked rows `e, e''`. -/
private def conjPlacePreimage (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E)))
    (uv : (w : P) → X' →
      w.val.conjPlace.adicCompletionIntegers E × w.val.conjPlace.adicCompletionIntegers E)
    (ij : ι × X') : 𝔸ᶠ[E] :=
  ∑ w : P, single E w.val.conjPlace
    (if ij.1 = e then ((uv w ij.2).1 : w.val.conjPlace.adicCompletion E)
     else if ij.1 = e'' then ((uv w ij.2).2 : w.val.conjPlace.adicCompletion E)
     else 0)

omit [Fintype ι] in
private lemma conjPlacePreimage_apply_conjPlace (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E)))
    (uv : (w : P) → X' →
      w.val.conjPlace.adicCompletionIntegers E × w.val.conjPlace.adicCompletionIntegers E)
    (w : P) (ij : ι × X') :
    conjPlacePreimage e e'' P uv ij w.val.conjPlace =
      if ij.1 = e then ((uv w ij.2).1 : w.val.conjPlace.adicCompletion E)
      else if ij.1 = e'' then ((uv w ij.2).2 : w.val.conjPlace.adicCompletion E)
      else 0 := by
  rw [conjPlacePreimage, ← proj_apply, map_sum]
  simp only [proj_apply]
  rw [Finset.sum_eq_single w
    (fun w' _ hw' ↦ single_apply_of_ne
      (fun h ↦ hw' (Subtype.ext ((Function.Involutive.injective conjPlace_conjPlace) h.symm))) _)
    (fun h ↦ (h (Finset.mem_univ w)).elim), single_apply_self]

omit [Fintype ι] in
private lemma conjPlacePreimage_apply_of_notMem (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E)))
    (uv : (w : P) → X' →
      w.val.conjPlace.adicCompletionIntegers E × w.val.conjPlace.adicCompletionIntegers E)
    (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)} (hv : v.conjPlace ∉ P) :
    conjPlacePreimage e e'' P uv ij v = 0 := by
  rw [conjPlacePreimage, ← proj_apply, map_sum]
  simp only [proj_apply]
  exact Finset.sum_eq_zero fun w _ ↦ single_apply_of_ne
    (fun h ↦ hv (by rw [h, conjPlace_conjPlace]; exact w.property)) _

omit [Fintype ι] in
private lemma conjPlacePreimage_mem_piIntegralAdeles (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E)))
    (uv : (w : P) → X' →
      w.val.conjPlace.adicCompletionIntegers E × w.val.conjPlace.adicCompletionIntegers E) :
    conjPlacePreimage e e'' P uv ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  refine mem_piIntegralAdeles.2 fun ij ↦ FiniteAdeleRing.mem_integralAdeles.2 fun v ↦ ?_
  by_cases hv : v.conjPlace ∈ P
  · set w : P := ⟨v.conjPlace, hv⟩
    rw [← conjPlace_conjPlace v, conjPlacePreimage_apply_conjPlace e e'' P uv w ij]
    split_ifs
    · exact (uv w ij.2).1.property
    · exact (uv w ij.2).2.property
    · exact zero_mem _
  · rw [conjPlacePreimage_apply_of_notMem e e'' P uv ij hv]
    exact zero_mem _

/-- Every residue translation `neighborTranslation e e'' P N η y` belongs to `neighborLattice`. -/
theorem neighborTranslation_mem_neighborLattice (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    (y : X' → P → ZMod N) :
    neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y ∈
      neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X' := by
  have hex (w : P) (j : X') :
      ∃ uv : w.val.conjPlace.adicCompletionIntegers E × w.val.conjPlace.adicCompletionIntegers E,
        neighborLevelColumn (N : w.val.conjPlace.adicCompletionIntegers E)
          (localPiInvUnit hπ w.property) (localEtaUnit η w.val.conjPlace) uv.1 uv.2 =
        neighborLevelTranslation (N : w.val.conjPlace.adicCompletionIntegers E)
          (localEtaUnit η w.val.conjPlace) ((y j w).val : _) :=
    neighborLevelTranslation_mem_range _ _ _ _
  choose uv huv using hex
  let z := conjPlacePreimage e e'' P uv
  have hz_int : z ∈ piIntegralAdeles (𝓞 E) E (ι × X') :=
    conjPlacePreimage_mem_piIntegralAdeles e e'' P uv
  refine ⟨z, hz_int, funext fun ⟨i, j⟩ ↦ FiniteAdeleRing.ext E fun v ↦ ?_⟩
  by_cases hv : v.conjPlace ∈ P
  · set w : P := ⟨v.conjPlace, hv⟩
    rw [← conjPlace_conjPlace v]
    have hcol :=
      neighborLatticeMap_eq_neighborLevelColumn hne hπ hN hη hκ_conj w.property z hz_int j
    have htr := neighborTranslation_eq_neighborLevelTranslation (η := η) hne w y j
    have hz_e : (⟨z (e, j) w.val.conjPlace,
        FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz_int (e, j)) _⟩ :
        w.val.conjPlace.adicCompletionIntegers E) = (uv w j).1 :=
      Subtype.ext (by simp [z, conjPlacePreimage_apply_conjPlace])
    have hz_e'' : (⟨z (e'', j) w.val.conjPlace,
        FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz_int (e'', j)) _⟩ :
        w.val.conjPlace.adicCompletionIntegers E) = (uv w j).2 :=
      Subtype.ext (by simp [z, conjPlacePreimage_apply_conjPlace, hne.symm])
    dsimp only at hcol htr
    rw [hz_e, hz_e'', huv w j, ← htr] at hcol
    rcases eq_or_ne i e with rfl | hi
    · exact congrArg Prod.fst hcol
    rcases eq_or_ne i e'' with rfl | hi''
    · exact congrArg Prod.snd hcol
    · rw [neighborLatticeMap_apply_of_ne_at_conjPlace hi hi'' hκ_conj w.property z j,
        neighborTranslation_apply_of_ne hi hi'', conjPlacePreimage_apply_conjPlace,
        ite_eq_right hi, ite_eq_right hi'', FiniteAdeleRing.zero_apply]
  · rw [neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ hv, neighborLatticeMap_apply,
      mulVec_eval_apply]
    have hz0 : (fun k ↦ (κ k * z (k, j)) v) = 0 := funext fun k ↦ by
      rw [Pi.zero_apply, FiniteAdeleRing.mul_apply, conjPlacePreimage_apply_of_notMem _ _ _ _ _ hv,
        mul_zero]
    rw [hz0, mulVec_zero, Pi.zero_apply]

/-- `N ≠ 0` in `w.conjPlace.adicCompletionIntegers E` when `π * star π = N` and `w ∈ P`. -/
private lemma natCast_ne_zero_at_conjPlace (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E])) (w : P) :
    (N : w.val.conjPlace.adicCompletionIntegers E) ≠ 0 := by
  intro h0
  have h0' : (N : w.val.conjPlace.adicCompletion E) = 0 := by
    have := congrArg (fun a : w.val.conjPlace.adicCompletionIntegers E ↦
      (a : w.val.conjPlace.adicCompletion E)) h0
    simpa using this
  have hNv : (N : w.val.conjPlace.adicCompletion E) =
      (π : 𝔸ᶠ[E]) w.val.conjPlace * star (π : 𝔸ᶠ[E]) w.val.conjPlace := by
    have h := congrArg (proj E w.val.conjPlace) hN
    simpa [proj_apply] using h
  rw [h0'] at hNv
  have hval := congrArg Valued.v hNv
  rw [map_zero, map_mul, valued_star_apply, conjPlace_conjPlace,
    hπ.valued_of_notMem _ (hπ.conjPlace_notMem w.val w.property),
    hπ.valued_of_mem w.val w.property, one_mul] at hval
  exact WithZero.exp_ne_zero hval.symm

/-- Local uniqueness of the residue column at `w.conjPlace` (`w ∈ P`). -/
private lemma existsUnique_local_residue_at_conjPlace (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    {w : P} (hres : Function.Bijective (fun r : ZMod N ↦
      Ideal.Quotient.mk (Ideal.span {(N : w.val.conjPlace.adicCompletionIntegers E)})
        (r.val : w.val.conjPlace.adicCompletionIntegers E)))
    {z : ι × X' → 𝔸ᶠ[E]} (hz : z ∈ piIntegralAdeles (𝓞 E) E (ι × X')) :
    ∃! yw : X' → ZMod N, ∀ j : X',
      (neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e, j) w.val.conjPlace -
          neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) (fun j' _ ↦ yw j') (e, j) w.val.conjPlace,
        neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e'', j) w.val.conjPlace -
          neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) (fun j' _ ↦ yw j') (e'', j) w.val.conjPlace) ∈
        (w.val.conjPlace.adicCompletionIntegers E).toSubring.prod
          (w.val.conjPlace.adicCompletionIntegers E).toSubring := by
  let eqv : ZMod N ≃ w.val.conjPlace.adicCompletionIntegers E ⧸
      Ideal.span {(N : w.val.conjPlace.adicCompletionIntegers E)} := Equiv.ofBijective _ hres
  let lift (q : w.val.conjPlace.adicCompletionIntegers E ⧸
      Ideal.span {(N : w.val.conjPlace.adicCompletionIntegers E)}) :
      w.val.conjPlace.adicCompletionIntegers E :=
    ((eqv.symm q).val : w.val.conjPlace.adicCompletionIntegers E)
  let u (j : X') : w.val.conjPlace.adicCompletionIntegers E :=
    ⟨z (e, j) w.val.conjPlace,
      FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (e, j)) _⟩
  let v' (j : X') : w.val.conjPlace.adicCompletionIntegers E :=
    ⟨z (e'', j) w.val.conjPlace,
      FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (e'', j)) _⟩
  obtain ⟨q₀, hq₀, hq₀_uniq⟩ :=
    existsUnique_forall_neighborLevelColumn_sub_neighborLevelTranslation_mem
      (natCast_ne_zero_at_conjPlace hπ hN w) (localPiInvUnit hπ w.property)
      (localEtaUnit η w.val.conjPlace) u v' lift (fun q ↦ eqv.apply_symm_apply q)
  refine ⟨fun j ↦ eqv.symm (q₀ j), fun j ↦ ?_, fun yw hyw ↦ ?_⟩
  · have hcol := neighborLatticeMap_eq_neighborLevelColumn hne hπ hN hη hκ_conj w.property z hz j
    have htr := neighborTranslation_eq_neighborLevelTranslation (η := η) hne w
      (fun j' _ ↦ eqv.symm (q₀ j')) j
    have hsub := hq₀ j
    rw [← hcol, ← htr, Prod.mk_sub_mk] at hsub
    exact hsub
  · ext j
    have hq : (fun j ↦ eqv (yw j)) = q₀ := hq₀_uniq (fun j ↦ eqv (yw j)) fun j ↦ by
      have hcol := neighborLatticeMap_eq_neighborLevelColumn hne hπ hN hη hκ_conj w.property z hz j
      have htr := neighborTranslation_eq_neighborLevelTranslation (η := η) hne w
        (fun j' _ ↦ yw j') j
      have hj := hyw j
      dsimp only [lift]
      rw [Equiv.symm_apply_apply, ← hcol, ← htr, Prod.mk_sub_mk]
      exact hj
    exact (eqv.symm_apply_apply (yw j)).symm.trans (congrArg eqv.symm (congrFun hq j))

omit [Fintype ι] in
/-- At `w.conjPlace` (`w ∈ P`), `neighborTranslation` depends only on the `w`-component of `y`. -/
private lemma neighborTranslation_apply_conjPlace_eq (hne : e ≠ e'') (w : P)
    (y : X' → P → ZMod N) (i : ι) (j : X') :
    neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (i, j) w.val.conjPlace =
      neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) (fun j' _ ↦ y j' w) (i, j) w.val.conjPlace := by
  rcases eq_or_ne i e with rfl | hi
  · simp [neighborTranslation_apply_left hne, star_residueOverN_apply_conjPlace]
  rcases eq_or_ne i e'' with rfl | hi''
  · simp [neighborTranslation_apply_right hne, star_residueOverN_apply_conjPlace]
  · simp [neighborTranslation_apply_of_ne hi hi'']

/-- Every element of `neighborLattice` differs by a matrix integral on `conjClosure P` from
`neighborTranslation e e'' P N η y` for a unique residue family `y : X' → P → ZMod N`. -/
theorem existsUnique_sub_neighborTranslation_mem_conjClosure (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_P : ∀ i, ∀ v ∈ conjClosure P, κ i v = 1)
    (hres : ∀ w : P, Function.Bijective (fun r : ZMod N ↦
      Ideal.Quotient.mk (Ideal.span {(N : w.val.conjPlace.adicCompletionIntegers E)})
        (r.val : w.val.conjPlace.adicCompletionIntegers E)))
    {x : ι × X' → 𝔸ᶠ[E]} (hx : x ∈ neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X') :
    ∃! y : X' → P → ZMod N, ∀ ij, ∀ v ∈ conjClosure P,
      (x - neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y) ij v ∈ v.adicCompletionIntegers E := by
  have hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1 :=
    fun i w hw ↦ hκ_P i w.conjPlace (Or.inr (by simpa using hw))
  obtain ⟨z, hz, rfl⟩ := hx
  choose y₀ hy₀ hy₀_uniq using fun w : P ↦
    existsUnique_local_residue_at_conjPlace hne hπ hN hη hκ_conj (hres w) hz
  refine ⟨fun j w ↦ y₀ w j, ?_, ?_⟩
  · rintro ⟨i, j⟩ v (hv | hv)
    · rw [Pi.sub_apply, FiniteAdeleRing.sub_apply,
        neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ (hπ.conjPlace_notMem v hv), sub_zero]
      exact neighborLatticeMap_apply_mem_of_mem_P hπ hκ_P hz hv (i, j)
    · set w : P := ⟨v.conjPlace, hv⟩
      rw [← conjPlace_conjPlace v, Pi.sub_apply, FiniteAdeleRing.sub_apply,
        neighborTranslation_apply_conjPlace_eq hne w]
      rcases eq_or_ne i e with rfl | hi
      · exact (Subring.mem_prod.1 (hy₀ w j)).1
      rcases eq_or_ne i e'' with rfl | hi''
      · exact (Subring.mem_prod.1 (hy₀ w j)).2
      · rw [neighborLatticeMap_apply_of_ne_at_conjPlace hi hi'' hκ_conj w.property z j,
          neighborTranslation_apply_of_ne hi hi'', FiniteAdeleRing.zero_apply, sub_zero]
        exact FiniteAdeleRing.mem_integralAdeles.1 (mem_piIntegralAdeles.1 hz (i, j)) _
  · intro y hy
    ext j w
    have hw_mem : w.val.conjPlace ∈ conjClosure P := Or.inr (by simp)
    have h_eq : (fun j' ↦ y j' w) = y₀ w := hy₀_uniq w (fun j' ↦ y j' w) fun j' ↦
      Subring.mem_prod.2 ⟨by
        have := hy (e, j') w.val.conjPlace hw_mem
        rw [Pi.sub_apply, FiniteAdeleRing.sub_apply,
          neighborTranslation_apply_conjPlace_eq hne w] at this
        exact this, by
        have := hy (e'', j') w.val.conjPlace hw_mem
        rw [Pi.sub_apply, FiniteAdeleRing.sub_apply,
          neighborTranslation_apply_conjPlace_eq hne w] at this
        exact this⟩
    exact congrFun h_eq j

/-- Cutting an element of `neighborLattice` off `conjClosure P` lands in `awayRowLattice`. -/
private lemma indicatorOne_compl_smul_mem_awayRowLattice
    {x : ι × X' → 𝔸ᶠ[E]} (hx : x ∈ neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X') :
    indicatorOne (K := E) (conjClosure P)ᶜ • x ∈ awayRowLattice (conjClosure P) κ X' := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine mem_awayRowLattice_iff.2 ⟨z, hz, fun ⟨i, j⟩ ↦ FiniteAdeleRing.ext E fun v ↦ ?_⟩
  by_cases hv : v ∈ conjClosure P
  · have h0 : indicatorOne (K := E) (conjClosure P)ᶜ v = 0 :=
      indicatorOne_apply_of_notMem (Set.notMem_compl_iff.2 hv)
    simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h0, zero_mul]
  · have hγ := neighborMatrix_map_eval_eq_one_of_notMem e e'' P π (η : 𝔸ᶠ[E]) hv
    have h1 : indicatorOne (K := E) (conjClosure P)ᶜ v = 1 :=
      indicatorOne_apply_of_mem (Set.mem_compl hv)
    simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h1, one_mul,
      neighborLatticeMap_apply, mulVec_eval_apply, hγ, Matrix.one_mulVec]

omit [Fintype ι] in
/-- Splitting integrality of `x - (T_y + r)` into `conjClosure P` and its complement. -/
private lemma sub_add_mem_piIntegralAdeles_iff (x : ι × X' → 𝔸ᶠ[E])
    (y : X' → P → ZMod N) (r : awayRowLattice (conjClosure P) κ X') :
    x - (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y + r.val) ∈
        piIntegralAdeles (𝓞 E) E (ι × X') ↔
      (∀ ij, ∀ v ∈ conjClosure P,
        (x - neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y) ij v ∈ v.adicCompletionIntegers E) ∧
      indicatorOne (K := E) (conjClosure P)ᶜ • x - r.val ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  have hr_zero (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ conjClosure P) :
      r.val ij v = 0 := by
    obtain ⟨z', -, hz'⟩ := mem_awayRowLattice_iff.1 r.property
    rw [hz' ij, FiniteAdeleRing.mul_apply, FiniteAdeleRing.mul_apply,
      indicatorOne_apply_of_notMem (Set.notMem_compl_iff.2 hv), zero_mul, zero_mul]
  have hT_zero (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ conjClosure P) :
      neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y ij v = 0 :=
    neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ fun h ↦ hv (Or.inr h)
  rw [mem_piIntegralAdeles, mem_piIntegralAdeles]
  simp only [FiniteAdeleRing.mem_integralAdeles, Pi.sub_apply, Pi.add_apply,
    FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply]
  refine ⟨fun h ↦ ⟨fun ij v hv ↦ by simpa [hr_zero ij hv] using h ij v, fun ij v ↦ ?_⟩,
    fun ⟨h1, h2⟩ ij v ↦ ?_⟩
  · by_cases hv : v ∈ conjClosure P
    · have h0 : indicatorOne (K := E) (conjClosure P)ᶜ v = 0 :=
        indicatorOne_apply_of_notMem (Set.notMem_compl_iff.2 hv)
      simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h0, zero_mul,
        hr_zero ij hv, sub_zero, zero_mem]
    · have h1 : indicatorOne (K := E) (conjClosure P)ᶜ v = 1 :=
        indicatorOne_apply_of_mem (Set.mem_compl hv)
      have h' := h ij v
      rw [hT_zero ij hv, zero_add] at h'
      simpa only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h1, one_mul] using h'
  · by_cases hv : v ∈ conjClosure P
    · simpa [hr_zero ij hv] using h1 ij v hv
    · have h1 : indicatorOne (K := E) (conjClosure P)ᶜ v = 1 :=
        indicatorOne_apply_of_mem (Set.mem_compl hv)
      have h2' := h2 ij v
      simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h1, one_mul] at h2'
      simpa only [hT_zero ij hv, zero_add] using h2'

/-- **Coset representatives of the neighbour lattice.** Assume `β ∈ Ô` is a finite idele that
clears every row factor `κ i` off `conjClosure P`. Then there is a finite set `t` of elements of
`awayRowLattice (conjClosure P) κ X'` whose cardinality divides `Nat.card (ι × X' → Ô / (β))`
such that every `T_y + r` (`r ∈ t`) lies in `neighborLattice`, and every element of
`neighborLattice` differs by an integral matrix from `T_y + r` for a unique pair `(y, r)` with
`y : X' → P → ZMod N` and `r ∈ t`. -/
theorem exists_finset_neighborLattice_representatives [Finite X'] (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_P : ∀ i, ∀ v ∈ conjClosure P, κ i v = 1)
    (hres : ∀ w : P, Function.Bijective (fun r : ZMod N ↦
      Ideal.Quotient.mk (Ideal.span {(N : w.val.conjPlace.adicCompletionIntegers E)})
        (r.val : w.val.conjPlace.adicCompletionIntegers E)))
    (β : integralAdeles (𝓞 E) E) (hβ : IsUnit (β : 𝔸ᶠ[E]))
    (hκ_β : ∀ i, ∀ v ∉ conjClosure P, ((β : 𝔸ᶠ[E]) * κ i) v ∈ v.adicCompletionIntegers E) :
    ∃ t : Finset (awayRowLattice (conjClosure P) κ X'),
      t.card ∣ Nat.card (ι × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) ∧
        (∀ (y : X' → P → ZMod N) (r : awayRowLattice (conjClosure P) κ X'),
          r ∈ t → neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y + r.val ∈
            neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X') ∧
        ∀ x ∈ neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X',
          ∃! yr : (X' → P → ZMod N) × awayRowLattice (conjClosure P) κ X',
            yr.2 ∈ t ∧ x - (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) yr.1 + yr.2.val) ∈
              piIntegralAdeles (𝓞 E) E (ι × X') := by
  have hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1 :=
    fun i w hw ↦ hκ_P i w.conjPlace (Or.inr (by simpa using hw))
  obtain ⟨t, ht_dvd, ht_rep⟩ :=
    exists_finset_awayRowLattice_representatives (R := 𝓞 E) (K := E) (c := X')
      (conjClosure P) κ β hβ hκ_β
  refine ⟨t, ht_dvd, fun y r _ ↦ add_mem
    (neighborTranslation_mem_neighborLattice hne hπ hN hη hκ_conj y)
    (awayRowLattice_le_neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X' r.property), fun x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ :=
    existsUnique_sub_neighborTranslation_mem_conjClosure hne hπ hN hη hκ_P hres hx
  obtain ⟨r₀, ⟨hr₀_mem, hr₀_sub⟩, hr₀_uniq⟩ :=
    ht_rep ⟨_, indicatorOne_compl_smul_mem_awayRowLattice hx⟩
  refine ⟨(y₀, r₀), ⟨hr₀_mem, (sub_add_mem_piIntegralAdeles_iff x y₀ r₀).2 ⟨hy₀, hr₀_sub⟩⟩,
    fun ⟨y, r⟩ ⟨hr_mem, hsub⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (sub_add_mem_piIntegralAdeles_iff x y r).1 hsub
  exact Prod.ext (hy₀_uniq y h1) (hr₀_uniq r ⟨hr_mem, h2⟩)

end Cosets

end TauCeti.ThetaLift
