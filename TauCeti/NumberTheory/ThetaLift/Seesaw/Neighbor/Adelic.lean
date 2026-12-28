/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Residue.OverN
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
public import TauCeti.NumberTheory.NumberField.CMField.CompletionsAt
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.DoubleLiftGluing
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Lattice
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.LevelCosets
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ScaledRows
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Units
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegers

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

Combining the local coset theorem
(`TauCeti.ThetaLift.existsUnique_forall_neighborLevelColumn_sub_neighborLevelTranslation_mem`) on
`conj P` with the away-from-level representative count
(`IsDedekindDomain.FiniteAdeleRing.exists_finset_awayRowLattice_representatives`) off `S` yields
a finite set of away-lattice representatives `t` whose cardinality divides
`Nat.card (ι × X' → Ô / (β))` such that every element of `neighborLattice` differs by an integral
matrix from `T_y + r` for a unique pair `(y, r)` with `y : X' → P → ZMod N` and `r ∈ t`.

## Main definitions

* `TauCeti.ThetaLift.neighborLatticeMap`: columnwise multiplication of `ι × X'` matrices over
  `𝔸ᶠ[E]` by `γ · diag(κ)`.
* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{ι × X'}` under `neighborLatticeMap`.
* `TauCeti.ThetaLift.neighborTranslation`: the residue translation matrix `T_y = poleRow e'' y -
  η • poleRow e y`, which for `e ≠ e''` has row `η · star (y / N)` at `e`, `-star (y / N)` at
  `e''`, and `0` elsewhere.

## Main results

* `TauCeti.ThetaLift.mem_awayRowLattice_iff_forall_apply_eq_zero_and_mem_neighborLattice`: the
  elements of `neighborLattice` vanishing on `conjClosure P` are exactly
  `awayRowLattice (conjClosure P) κ X'`.
* `TauCeti.ThetaLift.neighborTranslation_mem_neighborLattice`: every `T_y` lies in
  `neighborLattice`.
* `TauCeti.ThetaLift.existsUnique_sub_neighborTranslation_apply_mem_adicCompletionIntegers`: every
  element of `neighborLattice` differs by a matrix integral on `conjClosure P` from `T_y` for a
  unique `y`.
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
    exact neighborLatticeMap_apply e e'' P π η κ z (i, j)
  · intro h
    exact funext fun ⟨i, j⟩ ↦ (neighborLatticeMap_apply e e'' P π η κ z (i, j)).trans (h i j).symm

/-- The elements of `neighborLattice` that vanish on `conjClosure P` are exactly the away-from-level
row-scaled lattice `awayRowLattice (conjClosure P) κ X'`. -/
theorem mem_awayRowLattice_iff_forall_apply_eq_zero_and_mem_neighborLattice {e e'' : ι}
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
  fun _ hx ↦ (mem_awayRowLattice_iff_forall_apply_eq_zero_and_mem_neighborLattice.1 hx).2

end Definitions

section Translation

variable [DecidableEq ι]

/-- The **neighbour translation** `T_y` attached to residues `y : X' → P → ZMod N`, defined as
`WeilData.poleRow P N e'' y - η • WeilData.poleRow P N e y`. When `e ≠ e''`, this is the `ι × X'`
matrix over `𝔸ᶠ[E]` with row `η · star (y / N)` at `e`, row `-star (y / N)` at `e''`, and `0`
elsewhere. It is supported at the places conjugate to `P`. -/
def neighborTranslation (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E])
    (y : X' → P → ZMod N) : ι × X' → 𝔸ᶠ[E] :=
  WeilData.poleRow P N e'' y - η • WeilData.poleRow P N e y

/-- Unfolding lemma for `neighborTranslation`. -/
theorem neighborTranslation_def (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ)
    (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    neighborTranslation e e'' P N η y =
      WeilData.poleRow P N e'' y - η • WeilData.poleRow P N e y :=
  (rfl)

/-- The `e`-row of `neighborTranslation` is `η · star (y / N)`. -/
@[simp]
theorem neighborTranslation_apply_left {e e'' : ι} (hne : e ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (e, j) = η * star (residueOverN P N (y j)) := by
  simp [neighborTranslation_def, WeilData.poleRow_apply_of_ne _ _ hne]

/-- The `e''`-row of `neighborTranslation` is `-star (y / N)`. -/
@[simp]
theorem neighborTranslation_apply_right {e e'' : ι} (hne : e ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (e'', j) = -star (residueOverN P N (y j)) := by
  simp [neighborTranslation_def, WeilData.poleRow_apply_of_ne _ _ hne.symm]

/-- Rows of `neighborTranslation` away from `e` and `e''` vanish. -/
@[simp]
theorem neighborTranslation_apply_of_ne {e e'' i : ι} (hi : i ≠ e) (hi'' : i ≠ e'')
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X') :
    neighborTranslation e e'' P N η y (i, j) = 0 := by
  simp [neighborTranslation_def, WeilData.poleRow_apply_of_ne _ _ hi,
    WeilData.poleRow_apply_of_ne _ _ hi'']

/-- The entries of `neighborTranslation` vanish at every place whose conjugate is not in `P`. -/
@[simp]
theorem neighborTranslation_apply_of_notMem (e e'' : ι) (P : Finset (HeightOneSpectrum (𝓞 E)))
    (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)}
    (hv : v.conjPlace ∉ P) : neighborTranslation e e'' P N η y ij v = 0 := by
  simp [neighborTranslation_def, hv]

/-- Multiplication by `star (indicatorOne P)` fixes `neighborTranslation`. -/
theorem star_indicatorOne_smul_neighborTranslation (e e'' : ι)
    (P : Finset (HeightOneSpectrum (𝓞 E))) (N : ℕ) (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) •
        neighborTranslation e e'' P N η y =
      neighborTranslation e e'' P N η y := by
  refine funext fun ij ↦ FiniteAdeleRing.ext E fun v ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, star_indicatorOne]
  by_cases hv : v.conjPlace ∈ P
  · have hv' : v ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) := Set.mem_preimage.2 hv
    simp [indicatorOne_apply_of_mem hv']
  · simp [neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ hv]

end Translation

section Cosets

variable [Fintype ι] [DecidableEq ι]
variable {e e'' : ι} {P : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E]ˣ} {N : ℕ}
variable {η : (integralAdeles (𝓞 E) E)ˣ} {κ : ι → 𝔸ᶠ[E]}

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

private lemma star_coe_eta_apply (hη : star η * η = -1) (v : HeightOneSpectrum (𝓞 E)) :
    star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v =
      -(((↑((Units.map (integralProj E v).toMonoidHom η)⁻¹ : (v.adicCompletionIntegers E)ˣ) :
        v.adicCompletionIntegers E) : v.adicCompletion E)) := by
  have hη_coe : star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) *
      ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = -1 := by
    have h := congrArg (fun a : integralAdeles (𝓞 E) E ↦ (a : 𝔸ᶠ[E])) (congrArg Units.val hη)
    simpa [coe_star_integralAdeles] using h
  have hmul : -star ((η : integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) v *
      (((Units.map (integralProj E v).toMonoidHom η : v.adicCompletionIntegers E) :
        v.adicCompletion E)) = 1 := by
    simp [coe_integralProj_apply, ← FiniteAdeleRing.mul_apply, hη_coe]
  have hinv := map_units_inv (v.adicCompletionIntegers E).subtype
    (Units.map (integralProj E v).toMonoidHom η)
  rw [← ValuationSubring.coe_subtype, hinv, ValuationSubring.coe_subtype,
    ← eq_inv_of_mul_eq_one_left hmul, neg_neg]

/-- At `v = w.conjPlace` (`w ∈ P`), the `(e, e'')` entries of `neighborLatticeMap` agree with
`neighborLevelColumn`. -/
private lemma neighborLatticeMap_eq_neighborLevelColumn (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ P) (z : ι × X' → 𝔸ᶠ[E]) (j : X')
    (u v' : w.conjPlace.adicCompletionIntegers E)
    (hu : z (e, j) w.conjPlace = u) (hv' : z (e'', j) w.conjPlace = v') :
    (neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e, j) w.conjPlace,
      neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e'', j) w.conjPlace) =
      neighborLevelColumn (N : w.conjPlace.adicCompletionIntegers E)
        (hπ.isUnit_integralProj (p := ⟨π, hπ.mem_integralAdeles⟩) rfl
          (hπ.conjPlace_notMem w hw)).unit⁻¹
        (Units.map (integralProj E w.conjPlace).toMonoidHom η) u v' := by
  have hvP : w.conjPlace ∉ (P : Set (HeightOneSpectrum (𝓞 E))) := hπ.conjPlace_notMem w hw
  have hvc : w.conjPlace.conjPlace ∈ (P : Set (HeightOneSpectrum (𝓞 E))) := by simpa using hw
  have hvc' : w.conjPlace ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) :=
    Set.mem_preimage.2 hvc
  have hκv (l : ι) : κ l w.conjPlace = 1 := hκ_conj l w hw
  have hscale : neighborScale (indicatorOne (K := E) P) π w.conjPlace =
      ((π : 𝔸ᶠ[E]) w.conjPlace) / (N : w.conjPlace.adicCompletion E) - 1 := by
    simp only [neighborScale_def, FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply,
      FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply, indicatorOne_apply_of_notMem hvP,
      zero_mul, zero_add, star_indicatorOne, indicatorOne_apply_of_mem hvc', one_mul]
    rw [star_coe_inv_apply_eq_div hN w.conjPlace, ← proj_apply w.conjPlace (N : 𝔸ᶠ[E]), map_natCast]
  have hc_inv : (((↑(((hπ.isUnit_integralProj (p := ⟨π, hπ.mem_integralAdeles⟩) rfl
      (hπ.conjPlace_notMem w hw)).unit⁻¹)⁻¹ : (w.conjPlace.adicCompletionIntegers E)ˣ) :
      w.conjPlace.adicCompletionIntegers E) : w.conjPlace.adicCompletion E)) =
      (π : 𝔸ᶠ[E]) w.conjPlace := by
    rw [inv_inv, IsUnit.unit_spec, coe_integralProj_apply]
  refine Prod.ext ?_ ?_
  · simp only [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_left hne,
      FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, FiniteAdeleRing.one_apply, hκv,
      one_mul, indicatorOne_apply_of_notMem hvP, mul_zero, zero_mul, add_zero, hscale,
      neighborLevelColumn_fst, hc_inv, SubringClass.coe_natCast, Subring.coe_mul, hu]
    ring
  · simp only [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_right hne,
      star_mul', FiniteAdeleRing.add_apply, FiniteAdeleRing.mul_apply, hκv, one_mul,
      indicatorOne_apply_of_notMem hvP, mul_zero, zero_mul, add_zero, hscale,
      star_indicatorOne, indicatorOne_apply_of_mem hvc',
      star_coe_eta_apply hη w.conjPlace, neighborLevelColumn_snd, hc_inv, SubringClass.coe_natCast,
      Subring.coe_mul, hu, hv']
    ring

omit [Fintype ι] in
/-- At `v = w.conjPlace` (`w ∈ P`), the `(e, e'')` entries of `neighborTranslation` agree with
`neighborLevelTranslation`. -/
private lemma neighborTranslation_eq_neighborLevelTranslation (hne : e ≠ e'')
    (w : P) (y : X' → P → ZMod N) (j : X') :
    (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e, j) w.val.conjPlace,
      neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e'', j) w.val.conjPlace) =
      neighborLevelTranslation (N : w.val.conjPlace.adicCompletionIntegers E)
        (Units.map (integralProj E w.val.conjPlace).toMonoidHom η)
        ((y j w).val : w.val.conjPlace.adicCompletionIntegers E) := by
  have hrat : star (residueOverN P N (y j)) w.val.conjPlace =
      (((y j w).val : w.val.conjPlace.adicCompletion E) /
        (N : w.val.conjPlace.adicCompletion E)) := by
    rw [star_residueOverN_apply_conjPlace]
    simp
  refine Prod.ext ?_ ?_
  · simp only [neighborTranslation_apply_left hne, FiniteAdeleRing.mul_apply, hrat,
      neighborLevelTranslation_fst, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, coe_integralProj_apply, Subring.coe_mul, SubringClass.coe_natCast]
    ring
  · simp only [neighborTranslation_apply_right hne, FiniteAdeleRing.neg_apply, hrat,
      neighborLevelTranslation_snd, SubringClass.coe_natCast]
    ring

/-- At `w.conjPlace` (`w ∈ P`), the `(e, e'')` difference between `neighborLatticeMap` and
`neighborTranslation` equals `neighborLevelColumn - neighborLevelTranslation`. -/
private lemma neighborLatticeMap_sub_neighborTranslation_eq (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    (w : P) (z : ι × X' → 𝔸ᶠ[E]) (y : X' → P → ZMod N) (j : X')
    (u v' : w.val.conjPlace.adicCompletionIntegers E)
    (hu : z (e, j) w.val.conjPlace = u) (hv' : z (e'', j) w.val.conjPlace = v') :
    (neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e, j) w.val.conjPlace -
        neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e, j) w.val.conjPlace,
      neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e'', j) w.val.conjPlace -
        neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e'', j) w.val.conjPlace) =
      neighborLevelColumn (N : w.val.conjPlace.adicCompletionIntegers E)
        (hπ.isUnit_integralProj (p := ⟨π, hπ.mem_integralAdeles⟩) rfl
          (hπ.conjPlace_notMem w.val w.property)).unit⁻¹
        (Units.map (integralProj E w.val.conjPlace).toMonoidHom η) u v' -
      neighborLevelTranslation (N : w.val.conjPlace.adicCompletionIntegers E)
        (Units.map (integralProj E w.val.conjPlace).toMonoidHom η)
        ((y j w).val : w.val.conjPlace.adicCompletionIntegers E) := by
  rw [← Prod.mk_sub_mk,
    neighborLatticeMap_eq_neighborLevelColumn hne hπ hN hη hκ_conj w.property z j u v' hu hv',
    neighborTranslation_eq_neighborLevelTranslation hne w y j]

/-- At `v = w.conjPlace` (`w ∈ P`), `neighborLatticeMap` leaves rows `i ≠ e, e''` unchanged when
`κ i w.conjPlace = 1`. -/
private lemma neighborLatticeMap_apply_of_ne_at_conjPlace {i : ι} (hi : i ≠ e) (hi'' : i ≠ e'')
    (hκ_conj : ∀ l, ∀ w ∈ P, κ l w.conjPlace = 1)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ P) (z : ι × X' → 𝔸ᶠ[E]) (j : X') :
    neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (i, j) w.conjPlace = z (i, j) w.conjPlace := by
  have hκv : κ i w.conjPlace = 1 := hκ_conj i w hw
  simp [neighborLatticeMap_apply, neighborMatrix_mulVec, neighborAxis_apply_of_ne hi hi'', hκv]

omit [IsCMField E] [Fintype ι] [DecidableEq ι] in
/-- Assemble a family of local integer pairs on `S` into an integral `ι × X'` matrix supported on
`S`, placing the pair components in rows `e` and `e''` and `0` elsewhere. -/
private lemma exists_piIntegralAdeles_extendByZero (hne : e ≠ e'')
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (uv : (v : S) → X' → v.val.adicCompletionIntegers E × v.val.adicCompletionIntegers E) :
    ∃ z ∈ piIntegralAdeles (𝓞 E) E (ι × X'),
      (∀ (v : S) (j : X'),
        z (e, j) v.val = ((uv v j).1 : v.val.adicCompletion E) ∧
        z (e'', j) v.val = ((uv v j).2 : v.val.adicCompletion E) ∧
        ∀ i, i ≠ e → i ≠ e'' → z (i, j) v.val = 0) ∧
      (∀ ij, ∀ v ∉ S, z ij v = 0) := by
  classical
  let z_int (ij : ι × X') : integralAdeles (𝓞 E) E :=
    piIntegersExtendByZero E S ⟨fun v ↦
      if ij.1 = e then ((uv v ij.2).1 : v.val.adicCompletion E)
      else if ij.1 = e'' then ((uv v ij.2).2 : v.val.adicCompletion E) else 0,
      mem_piIntegers.2 fun v ↦ by split_ifs <;> simp [zero_mem]⟩
  have hmem (ij : ι × X') (v : S) :
      (z_int ij : 𝔸ᶠ[E]) v.val = if ij.1 = e then ((uv v ij.2).1 : v.val.adicCompletion E)
        else if ij.1 = e'' then ((uv v ij.2).2 : v.val.adicCompletion E) else 0 := by
    rw [← coe_integralProj_apply, integralProj_piIntegersExtendByZero_of_mem _ v.property,
      coe_piIntegersEval_apply]
  refine ⟨fun ij ↦ (z_int ij : 𝔸ᶠ[E]), mem_piIntegralAdeles.2 fun ij ↦ (z_int ij).property,
    fun v j ↦ ⟨by simp [hmem (e, j) v], by simp [hmem (e'', j) v, hne.symm],
      fun i hi hi'' ↦ by simp [hmem (i, j) v, hi, hi'']⟩,
    fun ij v hv ↦ by
      rw [← coe_integralProj_apply, integralProj_piIntegersExtendByZero_of_notMem _ hv,
        ZeroMemClass.coe_zero]⟩

/-- Every residue translation `neighborTranslation e e'' P N η y` belongs to `neighborLattice`. -/
theorem neighborTranslation_mem_neighborLattice (hne : e ≠ e'')
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (hη : star η * η = -1) (hκ_conj : ∀ i, ∀ w ∈ P, κ i w.conjPlace = 1)
    (y : X' → P → ZMod N) :
    neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y ∈
      neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X' := by
  -- Choose local preimages at each place of `S = conj P` and extend them by `0` off `S`.
  let S : Set (HeightOneSpectrum (𝓞 E)) := conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))
  have hnotP (v : S) : v.val ∉ P := by simpa using hπ.conjPlace_notMem v.val.conjPlace v.property
  choose uv huv using fun (v : S) (j : X') ↦ neighborLevelTranslation_mem_range
    (N : v.val.adicCompletionIntegers E)
    (hπ.isUnit_integralProj (p := ⟨π, hπ.mem_integralAdeles⟩) rfl (hnotP v)).unit⁻¹
    (Units.map (integralProj E v.val).toMonoidHom η)
    ((y j ⟨v.val.conjPlace, v.property⟩).val : _)
  obtain ⟨z, hz_int, hz_on, hz_off⟩ := exists_piIntegralAdeles_extendByZero hne S uv
  refine ⟨z, hz_int, funext fun ⟨i, j⟩ ↦ FiniteAdeleRing.ext E fun v ↦ ?_⟩
  by_cases hv : v.conjPlace ∈ P
  · -- On `conj P`, match the `(e, e'')` entries via `neighborLevelColumn` and check other rows.
    set w : P := ⟨v.conjPlace, hv⟩
    let vs : S := ⟨w.val.conjPlace, by simp [S]⟩
    have hmatch :
        (neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e, j) vs.val,
          neighborLatticeMap e e'' P π (η : 𝔸ᶠ[E]) κ X' z (e'', j) vs.val) =
        (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e, j) vs.val,
          neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y (e'', j) vs.val) := by
      have hw_eq : (⟨vs.val.conjPlace, vs.property⟩ : P) = w := Subtype.ext (conjPlace_conjPlace _)
      have hsub := neighborLatticeMap_sub_neighborTranslation_eq hne hπ hN hη hκ_conj w z y j
        (uv vs j).1 (uv vs j).2 (hz_on vs j).1 (hz_on vs j).2.1
      have huv_eq := (huv vs j).trans (by rw [hw_eq])
      rw [← Prod.mk_sub_mk] at hsub
      exact sub_eq_zero.1 (hsub.trans (sub_eq_zero.2 huv_eq))
    rw [← conjPlace_conjPlace v]
    rcases eq_or_ne i e with rfl | hi
    · exact congrArg Prod.fst hmatch
    rcases eq_or_ne i e'' with rfl | hi''
    · exact congrArg Prod.snd hmatch
    · rw [neighborLatticeMap_apply_of_ne_at_conjPlace hi hi'' hκ_conj w.property z j,
        neighborTranslation_apply_of_ne hi hi'', (hz_on vs j).2.2 i hi hi'',
        FiniteAdeleRing.zero_apply]
  · -- Off `conj P`, both `z` and `T_y` vanish.
    rw [neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ hv, neighborLatticeMap_apply,
      mulVec_apply_apply]
    have hz0 : (fun k ↦ (κ k * z (k, j)) v) = 0 := funext fun k ↦ by
      rw [Pi.zero_apply, FiniteAdeleRing.mul_apply, hz_off (k, j) v hv, mul_zero]
    rw [hz0, mulVec_zero, Pi.zero_apply]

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
      (natCast_adicCompletionIntegers_ne_zero_of_eq_mul_star hN w.val.conjPlace)
      (hπ.isUnit_integralProj (p := ⟨π, hπ.mem_integralAdeles⟩) rfl
        (hπ.conjPlace_notMem w.val w.property)).unit⁻¹
      (Units.map (integralProj E w.val.conjPlace).toMonoidHom η) u v' lift
      (fun q ↦ eqv.apply_symm_apply q)
  refine ⟨fun j ↦ eqv.symm (q₀ j), fun j ↦ ?_, fun yw hyw ↦ ?_⟩
  · rw [neighborLatticeMap_sub_neighborTranslation_eq hne hπ hN hη hκ_conj w z _ j (u j) (v' j)
      rfl rfl]
    exact hq₀ j
  · ext j
    have hq : (fun j ↦ eqv (yw j)) = q₀ := hq₀_uniq (fun j ↦ eqv (yw j)) fun j ↦ by
      have hj := hyw j
      rw [neighborLatticeMap_sub_neighborTranslation_eq hne hπ hN hη hκ_conj w z _ j (u j) (v' j)
        rfl rfl] at hj
      simpa [lift] using hj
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
theorem existsUnique_sub_neighborTranslation_apply_mem_adicCompletionIntegers (hne : e ≠ e'')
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
    have key (i : ι) (j' : X') := by
      have := hy (i, j') w.val.conjPlace hw_mem
      rwa [Pi.sub_apply, FiniteAdeleRing.sub_apply,
        neighborTranslation_apply_conjPlace_eq hne w] at this
    have h_eq : (fun j' ↦ y j' w) = y₀ w := hy₀_uniq w (fun j' ↦ y j' w) fun j' ↦
      Subring.mem_prod.2 ⟨key e j', key e'' j'⟩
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
  · have hγ : (neighborMatrix e e'' (indicatorOne (K := E) P) (η : 𝔸ᶠ[E]) π).map (proj E v) =
        1 := by
      rw [show (⇑(proj E v)) = fun a ↦ a v from funext (proj_apply v)]
      exact neighborMatrix_map_eval_eq_one_of_notMem e e'' P π (η : 𝔸ᶠ[E]) hv
    have h1 : indicatorOne (K := E) (conjClosure P)ᶜ v = 1 :=
      indicatorOne_apply_of_mem (Set.mem_compl hv)
    simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h1, one_mul,
      neighborLatticeMap_apply, mulVec_apply_apply, hγ, Matrix.one_mulVec]

omit [Fintype ι] in
/-- Splitting integrality of `x - (T_y + r)` into `conjClosure P` and its complement. -/
private lemma sub_add_mem_piIntegralAdeles_iff (x : ι × X' → 𝔸ᶠ[E])
    (y : X' → P → ZMod N) {r : ι × X' → 𝔸ᶠ[E]}
    (hr_zero : ∀ ij, ∀ v ∈ conjClosure P, r ij v = 0) :
    x - (neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y + r) ∈
        piIntegralAdeles (𝓞 E) E (ι × X') ↔
      (∀ ij, ∀ v ∈ conjClosure P,
        (x - neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y) ij v ∈ v.adicCompletionIntegers E) ∧
      indicatorOne (K := E) (conjClosure P)ᶜ • x - r ∈ piIntegralAdeles (𝓞 E) E (ι × X') := by
  have hT_zero (ij : ι × X') {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ conjClosure P) :
      neighborTranslation e e'' P N (η : 𝔸ᶠ[E]) y ij v = 0 :=
    neighborTranslation_apply_of_notMem _ _ _ _ _ _ _ fun h ↦ hv (Or.inr h)
  rw [mem_piIntegralAdeles, mem_piIntegralAdeles]
  simp only [FiniteAdeleRing.mem_integralAdeles, Pi.sub_apply, Pi.add_apply,
    FiniteAdeleRing.sub_apply, FiniteAdeleRing.add_apply]
  refine ⟨fun h ↦ ⟨fun ij v hv ↦ by simpa [hr_zero ij v hv] using h ij v, fun ij v ↦ ?_⟩,
    fun ⟨h1, h2⟩ ij v ↦ ?_⟩
  · by_cases hv : v ∈ conjClosure P
    · have h0 : indicatorOne (K := E) (conjClosure P)ᶜ v = 0 :=
        indicatorOne_apply_of_notMem (Set.notMem_compl_iff.2 hv)
      simp only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h0, zero_mul,
        hr_zero ij v hv, sub_zero, zero_mem]
    · have h1 : indicatorOne (K := E) (conjClosure P)ᶜ v = 1 :=
        indicatorOne_apply_of_mem (Set.mem_compl hv)
      have h' := h ij v
      rw [hT_zero ij hv, zero_add] at h'
      simpa only [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply, h1, one_mul] using h'
  · by_cases hv : v ∈ conjClosure P
    · simpa [hr_zero ij v hv] using h1 ij v hv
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
  have hzero (r : awayRowLattice (conjClosure P) κ X') :
      ∀ ij, ∀ v ∈ conjClosure P, r.val ij v = 0 :=
    fun ij _ hv ↦ apply_eq_zero_of_mem_awayRowLattice r.property ij hv
  refine ⟨t, ht_dvd, fun y r _ ↦ add_mem
    (neighborTranslation_mem_neighborLattice hne hπ hN hη hκ_conj y)
    (awayRowLattice_le_neighborLattice e e'' P π (η : 𝔸ᶠ[E]) κ X' r.property), fun x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ :=
    existsUnique_sub_neighborTranslation_apply_mem_adicCompletionIntegers hne hπ hN hη hκ_P hres hx
  obtain ⟨r₀, ⟨hr₀_mem, hr₀_sub⟩, hr₀_uniq⟩ :=
    ht_rep ⟨_, indicatorOne_compl_smul_mem_awayRowLattice hx⟩
  refine ⟨(y₀, r₀), ⟨hr₀_mem,
    (sub_add_mem_piIntegralAdeles_iff x y₀ (hzero r₀)).2 ⟨hy₀, hr₀_sub⟩⟩,
    fun ⟨y, r⟩ ⟨hr_mem, hsub⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := (sub_add_mem_piIntegralAdeles_iff x y (hzero r)).1 hsub
  exact Prod.ext (hy₀_uniq y h1) (hr₀_uniq r ⟨hr_mem, h2⟩)

end Cosets

end TauCeti.ThetaLift
