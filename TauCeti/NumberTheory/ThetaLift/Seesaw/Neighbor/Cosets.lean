/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Coeff
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Translation
import Mathlib.Tactic.LinearCombination

/-!
# The neighbour lattice and its coset representatives

Let `E` be a CM field, `N` a rational prime, `P` a finite set of finite places of `E` holding one
place of each conjugate pair above `N` (with absolute norm `N` and `N = π * conj π` for a split
squarefree witness `π` along `P`), `η ∈ Ô` a unit of norm `-1`, and `κ` a family of norm-one
finite adeles indexing row scalings on `PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)`.

Left multiplication by `(γ · diag κ) ⊗ 1` (`TauCeti.ThetaLift.neighborLatticeUnitary`), where `γ`
is the neighbour matrix `TauCeti.ThetaLift.neighborMatrix` with idempotent `indicatorOne P`,
carries the standard integral lattice `Ô^{I_• × X'}` to the **neighbour lattice**
`TauCeti.ThetaLift.neighborLattice`. Away from `P ∪ conj P` this lattice simply scales each row
`b` by `κ b`; its elements vanishing at `P ∪ conj P` (`TauCeti.ThetaLift.awayLattice`) form a
finite quotient modulo integral matrices (`TauCeti.ThetaLift.AwayLatticeQuotient`), whose
cardinality divides the number of `I_• × X'` matrices over `Ô / (β)` whenever `conj β · κ_b ∈ Ô`
(`TauCeti.ThetaLift.card_awayLatticeQuotient_dvd`). Above `N`, the residue translations
`TauCeti.ThetaLift.neighborTranslation` represent the lattice modulo integral matrices, so every
element of `neighborLattice` differs by an integral matrix from a unique representative
`T_y + t` (`TauCeti.ThetaLift.existsUnique_sub_neighborCosetRep_mem`).

We also define the gluing condition `TauCeti.ThetaLift.IsNeighborVector` for a pair `(c, x)` on
`PairIndex X X''` and show that every column of `neighborMatrix` paired with its isotropic
coefficient `neighborCoeff` satisfies it (`TauCeti.ThetaLift.isNeighborVector_col_neighborMatrix`).

## Main definitions

* `TauCeti.ThetaLift.IsNeighborVector`: the neighbour-vector congruences for `(c, x)`.
* `TauCeti.ThetaLift.neighborLatticeUnitary`: the unitary `(γ · diag κ) ⊗ 1` in
  `finiteAdelicUnitaryGroup E (PairIndex X X'' × X')`.
* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{I_• × X'}` under `neighborLatticeUnitary`.
* `TauCeti.ThetaLift.awayLattice`: elements of `neighborLattice` vanishing at `P ∪ conj P`.
* `TauCeti.ThetaLift.AwayLatticeQuotient`: `awayLattice` modulo its integral matrices.
* `TauCeti.ThetaLift.neighborCosetRep`: the coset representative `T_y + t`.

## Main results

* `TauCeti.ThetaLift.isNeighborVector_col_neighborMatrix`: each column of `neighborMatrix` with
  `neighborCoeff` is a neighbour vector.
* `TauCeti.ThetaLift.card_awayLatticeQuotient_dvd`: the order of `AwayLatticeQuotient` divides
  the cardinality of `I_• × X' → Ô / (β)`.
* `TauCeti.ThetaLift.existsUnique_sub_neighborCosetRep_mem`: every element of `neighborLattice`
  differs by an integral matrix from a unique `neighborCosetRep (y, q)`.

## Provenance

Adapted from `grh/src/New/UpperBound/Seesaw/NeighbourLattice.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), declarations `New.Seesaw.IsNeighbourVector`,
`New.Seesaw.isNeighbourVector_col_neighbourMatrix`, `New.Seesaw.latticeUnitary`,
`New.Seesaw.neighbourLattice`, `New.Seesaw.awayLattice`, `New.Seesaw.AwayLatticeQuotient`,
`New.Seesaw.card_awayLatticeQuotient_dvd`, `New.Seesaw.neighbourCosetRep`, and
`New.Seesaw.existsUnique_sub_neighbourCosetRep_mem`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum Matrix
  NumberField NumberField.IsCMField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-! ### Private helpers -/

section Helpers

variable {P : Finset (HeightOneSpectrum (𝓞 E))} {π : (𝔸ᶠ[E])ˣ}

omit [IsCMField E] in
private theorem mul_indicatorOne_eq_of_forall {a : 𝔸ᶠ[E]} (ha : ∀ w ∈ P, a w = 1) :
    a * indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) =
      indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) :=
  FiniteAdeleRing.ext E fun w ↦ by
    rw [FiniteAdeleRing.mul_apply]
    by_cases hw : w ∈ P
    · rw [indicatorOne_apply_of_mem (show w ∈ (P : Set _) from hw), ha w hw, one_mul]
    · rw [indicatorOne_apply_of_notMem (show w ∉ (P : Set _) from hw), mul_zero]

private theorem mul_star_indicatorOne_eq_of_forall {a : 𝔸ᶠ[E]}
    (ha : ∀ w ∈ P, a w.conjPlace = 1) :
    a * star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) =
      star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) :=
  FiniteAdeleRing.ext E fun w ↦ by
    rw [FiniteAdeleRing.mul_apply, star_indicatorOne]
    by_cases hw : w.conjPlace ∈ P
    · have hmem : w ∈ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))) := hw
      have hcw : w = w.conjPlace.conjPlace := (conjPlace_conjPlace w).symm
      rw [indicatorOne_apply_of_mem hmem, mul_one, hcw, ha _ hw]
    · rw [indicatorOne_apply_of_notMem (show w ∉ conjPlace ⁻¹' (P : Set _) from hw), mul_zero]

private theorem neighborAxis_mem_integralAdeles {X X'' : Type*} [DecidableEq X] [DecidableEq X'']
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (i : PairIndex X X'') :
    neighborAxis PairIndex.lastSource PairIndex.lastTarget
        (indicatorOne (K := E) (P : Set _)) η i ∈ integralAdeles (𝓞 E) E := by
  by_cases h1 : i = PairIndex.lastSource
  · rw [h1, neighborAxis_apply_left PairIndex.lastSource_ne_lastTarget]; exact one_mem _
  · by_cases h2 : i = PairIndex.lastTarget
    · rw [h2, neighborAxis_apply_right PairIndex.lastSource_ne_lastTarget]
      exact star_mem_integralAdeles_iff.2 (mul_mem hη_mem (indicatorOne_mem_integralAdeles _))
    · rw [neighborAxis_apply_of_ne h1 h2]; exact zero_mem _

private theorem one_sub_indicatorOne_mul_inv_mem (hπ : IsSplitSquarefree P π) :
    (1 - indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) * (↑π⁻¹ : 𝔸ᶠ[E]) ∈
      integralAdeles (𝓞 E) E := by
  rw [one_sub_indicatorOne, indicatorOne_mul_mem_integralAdeles_iff]
  intro w hw
  rw [mem_adicCompletionIntegers]
  have hmul : (π : 𝔸ᶠ[E]) w * (↑π⁻¹ : 𝔸ᶠ[E]) w = 1 := by
    rw [← FiniteAdeleRing.mul_apply, π.mul_inv, FiniteAdeleRing.one_apply]
  have hval := congrArg Valued.v hmul
  rw [map_mul, map_one, hπ.valued_of_notMem w hw, one_mul] at hval
  exact le_of_eq hval

private theorem star_mul_neighborScale_mem (hπ : IsSplitSquarefree P π) :
    star (π : 𝔸ᶠ[E]) * neighborScale (indicatorOne (K := E) (P : Set _)) π ∈
      integralAdeles (𝓞 E) E := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hπstar : star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul', π.mul_inv, star_one]
  have h_eq : star (π : 𝔸ᶠ[E]) * neighborScale j π =
      star (π : 𝔸ᶠ[E]) * (j * (π : 𝔸ᶠ[E]) - j - star j) + star j := by
    rw [neighborScale_def]
    linear_combination star j * hπstar
  have hj : j ∈ integralAdeles (𝓞 E) E := indicatorOne_mem_integralAdeles _
  rw [h_eq]
  exact add_mem (mul_mem (star_mem_integralAdeles_iff.2 hπ.mem_integralAdeles)
    (sub_mem (sub_mem (mul_mem hj hπ.mem_integralAdeles) hj) (star_mem_integralAdeles_iff.2 hj)))
    (star_mem_integralAdeles_iff.2 hj)

end Helpers

variable {X X' X'' : Type*}

/-! ### Neighbour vectors -/

/-- The gluing conditions on a scalar `c` and a vector `x` on `PairIndex X X''`: `c` is fixed by
`δ`, `x` is integral away from `lastSource` and `lastTarget`, `conj π * x` is integral everywhere,
and `c - π⁻¹ x_{lastSource}` and `conj η * c - π⁻¹ x_{lastTarget}` are integral. -/
structure IsNeighborVector (π : (𝔸ᶠ[E])ˣ) (δ η c : 𝔸ᶠ[E]) (x : PairIndex X X'' → 𝔸ᶠ[E]) :
    Prop where
  /-- The coefficient `c` is unchanged by `δ`. -/
  mul_coeff : δ * c = c
  /-- The entries other than those at `lastSource` and `lastTarget` are integral. -/
  mem_of_ne (i : PairIndex X X'') (h_source : i ≠ PairIndex.lastSource)
      (h_target : i ≠ PairIndex.lastTarget) : x i ∈ integralAdeles (𝓞 E) E
  /-- All entries have denominator at most `conj π`. -/
  star_mul_mem (i : PairIndex X X'') : star (π : 𝔸ᶠ[E]) * x i ∈ integralAdeles (𝓞 E) E
  /-- The entry at `lastSource`, divided by `π`, differs from `c` by an integral adele. -/
  sub_source_mem : c - (↑π⁻¹ : 𝔸ᶠ[E]) * x PairIndex.lastSource ∈ integralAdeles (𝓞 E) E
  /-- The entry at `lastTarget`, divided by `π`, differs from `conj η * c` by an integral adele. -/
  sub_target_mem :
    star η * c - (↑π⁻¹ : 𝔸ᶠ[E]) * x PairIndex.lastTarget ∈ integralAdeles (𝓞 E) E

/-- Each column `m` of `neighborMatrix` paired with its isotropic coefficient `neighborCoeff`
satisfies `IsNeighborVector`, provided `π` is split squarefree along `P`, `η ∈ Ô` has norm `-1`,
and `δ` is `1` at `P` and its conjugates. -/
theorem isNeighborVector_col_neighborMatrix [DecidableEq X] [DecidableEq X'']
    {P : Finset (HeightOneSpectrum (𝓞 E))} {π : (𝔸ᶠ[E])ˣ} (hπ : IsSplitSquarefree P π)
    {δ η : 𝔸ᶠ[E]} (hδ : ∀ w ∈ P, δ w = 1 ∧ δ w.conjPlace = 1)
    (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    (m : PairIndex X X'') :
    IsNeighborVector π δ η
      (neighborCoeff PairIndex.lastSource PairIndex.lastTarget
        (indicatorOne (K := E) (P : Set _)) η π m)
      ((neighborMatrix PairIndex.lastSource PairIndex.lastTarget
        (indicatorOne (K := E) (P : Set _)) η π).col m) := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hj_idem : IsIdempotentElem j := isIdempotentElem_indicatorOne _
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have hδA : δ * neighborScale j π = neighborScale j π := by
    rw [neighborScale_def]
    linear_combination ((π : 𝔸ᶠ[E]) - 1) * mul_indicatorOne_eq_of_forall (fun w hw ↦ (hδ w hw).1) +
      (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * mul_star_indicatorOne_eq_of_forall (fun w hw ↦ (hδ w hw).2)
  have h_one (i : PairIndex X X'') : (if i = m then (1 : 𝔸ᶠ[E]) else 0) ∈
      integralAdeles (𝓞 E) E := by split_ifs <;> simp
  have hϖ : -(j + (1 - j) * (↑π⁻¹ : 𝔸ᶠ[E])) ∈ integralAdeles (𝓞 E) E :=
    neg_mem (add_mem (indicatorOne_mem_integralAdeles _) (one_sub_indicatorOne_mul_inv_mem hπ))
  refine ⟨?_, fun i h1 h2 ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · by_cases hm1 : m = PairIndex.lastSource
    · rw [hm1, neighborCoeff_apply_left PairIndex.lastSource_ne_lastTarget, ← mul_assoc,
        ← mul_assoc, hδA]
    · by_cases hm2 : m = PairIndex.lastTarget
      · rw [hm2, neighborCoeff_apply_right PairIndex.lastSource_ne_lastTarget]
        linear_combination (↑π⁻¹ : 𝔸ᶠ[E]) * (η * j) * hδA
      · rw [neighborCoeff_apply_of_ne hm1 hm2, mul_zero]
  · rw [Matrix.col_apply, neighborMatrix_apply, neighborAxis_apply_of_ne h1 h2, zero_mul, mul_zero,
      add_zero]
    exact h_one i
  · rw [Matrix.col_apply, neighborMatrix_apply, mul_add, ← mul_assoc]
    exact add_mem (mul_mem (star_mem_integralAdeles_iff.2 hπ.mem_integralAdeles) (h_one i))
      (mul_mem (star_mul_neighborScale_mem hπ)
        (mul_mem (neighborAxis_mem_integralAdeles hη_mem i)
          (star_mem_integralAdeles_iff.2 (neighborAxis_mem_integralAdeles hη_mem m))))
  · rw [Matrix.col_apply, neighborCoeff_sub_inv_mul_neighborMatrix_left
      PairIndex.lastSource_ne_lastTarget hj_idem hjj]
    exact mul_mem hϖ (h_one PairIndex.lastSource)
  · rw [Matrix.col_apply, star_mul_neighborCoeff_sub_inv_mul_neighborMatrix_right
      PairIndex.lastSource_ne_lastTarget hj_idem hjj hη]
    exact mul_mem hϖ (h_one PairIndex.lastTarget)

/-! ### The neighbour lattice and the away-from-`N` quotient -/

section Lattice

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']
variable {P : Finset (HeightOneSpectrum (𝓞 E))} {π : (𝔸ᶠ[E])ˣ}

/-- Embed an element of `unitaryGroup ι 𝔸ᶠ[E]` into `finiteAdelicUnitaryGroup E ι`. -/
private def unitaryGroupToFiniteAdelic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitaryGroup ι 𝔸ᶠ[E]) : finiteAdelicUnitaryGroup E ι :=
  ⟨Unitary.toUnits u, mem_unitarySubgroup_GL_iff_mem_unitaryGroup.2 u.property⟩

private theorem coe_unitaryGroupToFiniteAdelic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : unitaryGroup ι 𝔸ᶠ[E]) :
    ((unitaryGroupToFiniteAdelic u : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) = u.val :=
  rfl

/-- The diagonal unitary matrix of row scaling factors `κ : PairIndex X X'' → unitary 𝔸ᶠ[E]`. -/
private def scalingUnitary (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    finiteAdelicUnitaryGroup E (PairIndex X X'') :=
  unitaryGroupToFiniteAdelic ⟨diagonal (fun i ↦ (κ i : 𝔸ᶠ[E])), by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]⟩

/-- The Kronecker product `g ↦ g ⊗ 1` on `finiteAdelicUnitaryGroup`. -/
private def kroneckerOne (X' : Type*) [Fintype X'] [DecidableEq X'] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (g : finiteAdelicUnitaryGroup E ι) : finiteAdelicUnitaryGroup E (ι × X') :=
  ⟨GeneralLinearGroup.kroneckerHom (g.val, 1), by
    rw [mem_unitarySubgroup_GL_iff_mem_unitaryGroup, mem_unitaryGroup_iff', star_eq_conjTranspose,
      GeneralLinearGroup.coe_kroneckerHom, Units.val_one, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_one, mul_one, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 g.property),
      one_kronecker_one]⟩

/-- The action of `kroneckerOne X' g` multiplies each column by `g`. -/
private theorem kroneckerOne_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : finiteAdelicUnitaryGroup E ι) (x : ι × X' → 𝔸ᶠ[E]) (i : ι × X') :
    (kroneckerOne X' g • x) i =
      (((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) *ᵥ fun l : ι ↦ x (l, i.2)) i.1 := by
  rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  change ((GeneralLinearGroup.kroneckerHom (g.val, (1 : GL X' 𝔸ᶠ[E])) :
    Matrix (ι × X') (ι × X') 𝔸ᶠ[E]) *ᵥ x) i = _
  simp [GeneralLinearGroup.coe_kroneckerHom, mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]

variable (X') in
/-- The unitary `(γ · diag κ) ⊗ 1` carrying the standard lattice `Ô^{I_• × X'}` to the neighbour
lattice. -/
def neighborLatticeUnitary (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    finiteAdelicUnitaryGroup E (PairIndex X X'' × X') :=
  kroneckerOne X'
    (unitaryGroupToFiniteAdelic (neighborUnitary PairIndex.lastSource_ne_lastTarget
      (isIdempotentElem_indicatorOne (P : Set _))
      (indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem) η π) * scalingUnitary κ)

/-- Acting by `neighborLatticeUnitary` scales each row `b` by `κ b`, then applies `γ` to each
column. -/
theorem neighborLatticeUnitary_smul (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (x : PairIndex X X'' × X' → 𝔸ᶠ[E])
    (i : PairIndex X X'' × X') :
    (neighborLatticeUnitary X' hπ η κ • x) i =
      (neighborMatrix PairIndex.lastSource PairIndex.lastTarget
          (indicatorOne (K := E) (P : Set _)) η π *ᵥ
        fun l : PairIndex X X'' ↦ (κ l : 𝔸ᶠ[E]) * x (l, i.2)) i.1 := by
  rw [neighborLatticeUnitary, kroneckerOne_smul, Subgroup.coe_mul, Units.val_mul,
    ← Matrix.mulVec_mulVec, coe_unitaryGroupToFiniteAdelic, scalingUnitary,
    coe_unitaryGroupToFiniteAdelic, coe_neighborUnitary]
  congr 1
  funext l
  exact Matrix.mulVec_diagonal (fun b ↦ (κ b : 𝔸ᶠ[E])) (fun b ↦ x (b, i.2)) l

variable (X') in
/-- The **neighbour lattice**: the image of the standard integral lattice `Ô^{I_• × X'}` under
left multiplication by `neighborLatticeUnitary`. -/
def neighborLattice (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸ᶠ[E]) :=
  (piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X')).map
    (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸ᶠ[E])
      (neighborLatticeUnitary X' hπ η κ))

/-- Unfolding lemma for `neighborLattice`. -/
theorem neighborLattice_def (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    neighborLattice X' hπ η κ =
      (piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X')).map
        (DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸ᶠ[E])
          (neighborLatticeUnitary X' hπ η κ)) :=
  (rfl)

/-- Membership in `neighborLattice` is being the image of an integral matrix under
`neighborLatticeUnitary`. -/
theorem mem_neighborLattice_iff (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (x : PairIndex X X'' × X' → 𝔸ᶠ[E]) :
    x ∈ neighborLattice X' hπ η κ ↔
      ∃ x₀ ∈ piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X'),
        neighborLatticeUnitary X' hπ η κ • x₀ = x :=
  Iff.rfl

/-- The elements of `neighborLattice` that vanish at `P ∪ conj P` (above `N`). -/
def awayLattice (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    AddSubgroup (PairIndex X X'' × X' → 𝔸ᶠ[E]) :=
  neighborLattice X' hπ η κ ⊓
    ((indicatorOne (K := E) ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))))) •
        AddMonoidHom.id (PairIndex X X'' × X' → 𝔸ᶠ[E])).ker

/-- `awayLattice` is contained in `neighborLattice`. -/
theorem awayLattice_le_neighborLattice (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    awayLattice (X' := X') hπ η κ ≤ neighborLattice X' hπ η κ :=
  inf_le_left

/-- Membership in `awayLattice`: lying in `neighborLattice` and vanishing at `P ∪ conj P`. -/
theorem mem_awayLattice_iff (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (x : PairIndex X X'' × X' → 𝔸ᶠ[E]) :
    x ∈ awayLattice (X' := X') hπ η κ ↔
      x ∈ neighborLattice X' hπ η κ ∧
        projectPlaces ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
          conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) x = 0 := by
  rw [awayLattice, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, projectPlaces_eq_smul]
  rfl

/-- The quotient of `awayLattice` by its integral matrices. -/
abbrev AwayLatticeQuotient (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) : Type _ :=
  awayLattice (X' := X') hπ η κ ⧸
    (piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X')).addSubgroupOf
      (awayLattice (X' := X') hπ η κ)

/-- The integral matrices have finite index in `neighborLattice`, hence in `awayLattice`. -/
instance instFintypeAwayLatticeQuotient (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) : Fintype (AwayLatticeQuotient (X' := X') hπ η κ) := by
  set g := neighborLatticeUnitary X' hπ η κ
  set L := piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X')
  set f := DistribSMul.toAddMonoidHom (PairIndex X X'' × X' → 𝔸ᶠ[E]) g
  have hcomap : L.comap f =
      L.comap (((g : GL (PairIndex X X'' × X') 𝔸ᶠ[E]) :
        Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') 𝔸ᶠ[E]).mulVecLin.toAddMonoidHom) := by
    ext x; simp [f, Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec]
  have hrel : L.relIndex (neighborLattice X' hπ η κ) ≠ 0 := by
    rw [neighborLattice_def, ← AddSubgroup.relIndex_comap (f := f), hcomap,
      ← finiteAdelicUnitaryGroup.relIndexLattice_def g]
    exact finiteAdelicUnitaryGroup.relIndexLattice_ne_zero g
  exact AddSubgroup.fintypeOfIndexNeZero fun h0 ↦
    hrel (AddSubgroup.relIndex_eq_zero_of_le_right (awayLattice_le_neighborLattice hπ η κ) h0)

/-- On a matrix `x` vanishing at `P ∪ conj P`, `neighborLatticeUnitary` simply scales row `b` by
`κ b`. -/
theorem neighborLatticeUnitary_smul_of_projectPlaces_eq_zero (hπ : IsSplitSquarefree P π)
    (η : 𝔸ᶠ[E]) (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) {x : PairIndex X X'' × X' → 𝔸ᶠ[E]}
    (hx : projectPlaces ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) x = 0) :
    neighborLatticeUnitary X' hπ η κ • x = fun i ↦ (κ i.1 : 𝔸ᶠ[E]) * x i := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have hj2 : j * j = j := (isIdempotentElem_indicatorOne _).eq
  have hj'2 : star j * star j = star j := by rw [← star_mul', hj2]
  have h_zero (i : PairIndex X X'' × X') : (j + star j) * x i = 0 := by
    have hi := congrFun hx i
    rwa [projectPlaces_union_preimage_conjPlace_of_mul_star_eq_zero hjj, Pi.smul_apply,
      smul_eq_mul] at hi
  have h_scale (i : PairIndex X X'' × X') : neighborScale j π * x i = 0 := by
    rw [neighborScale_def]
    linear_combination ((π : 𝔸ᶠ[E]) - 1) * (j * h_zero i - x i * hjj - x i * hj2) +
      (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * (star j * h_zero i - x i * hjj - x i * hj'2)
  ext i
  rw [neighborLatticeUnitary_smul, neighborMatrix_mulVec]
  have h1 : neighborScale j π * ((κ PairIndex.lastSource : 𝔸ᶠ[E]) * x (PairIndex.lastSource, i.2) +
      η * j * ((κ PairIndex.lastTarget : 𝔸ᶠ[E]) * x (PairIndex.lastTarget, i.2))) = 0 := by
    rw [mul_add, mul_left_comm (neighborScale j π), h_scale, mul_zero, zero_add,
      mul_comm (η * j), ← mul_assoc, mul_left_comm (neighborScale j π), h_scale, mul_zero, zero_mul]
  rw [h1, zero_mul, add_zero]

/-- A matrix `x` vanishing at `P ∪ conj P` lies in `neighborLattice` if and only if
`conj (κ i.1) * x i` is integral for every entry `i`. -/
theorem mem_neighborLattice_iff_of_projectPlaces_eq_zero (hπ : IsSplitSquarefree P π)
    (η : 𝔸ᶠ[E]) (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) {x : PairIndex X X'' × X' → 𝔸ᶠ[E]}
    (hx : projectPlaces ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) x = 0) :
    x ∈ neighborLattice X' hπ η κ ↔
      ∀ i : PairIndex X X'' × X', star (κ i.1 : 𝔸ᶠ[E]) * x i ∈ integralAdeles (𝓞 E) E := by
  have h_vanish : projectPlaces ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))))
        (fun i ↦ star (κ i.1 : 𝔸ᶠ[E]) * x i) = 0 := by
    ext i
    have hi := congrFun hx i
    simp only [projectPlaces_eq_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    rw [mul_left_comm, hi, mul_zero]
  have h_img : neighborLatticeUnitary X' hπ η κ • (fun i ↦ star (κ i.1 : 𝔸ᶠ[E]) * x i) = x := by
    rw [neighborLatticeUnitary_smul_of_projectPlaces_eq_zero hπ η κ h_vanish]
    ext i
    rw [← mul_assoc, mul_comm (κ i.1 : 𝔸ᶠ[E]), Unitary.coe_star_mul_self, one_mul]
  refine ⟨fun ⟨x₀, hx₀, heq⟩ i ↦ ?_, fun h ↦ ⟨_, mem_piIntegralAdeles.2 h, h_img⟩⟩
  have hx₀_eq : x₀ = fun i ↦ star (κ i.1 : 𝔸ᶠ[E]) * x i :=
    MulAction.injective (neighborLatticeUnitary X' hπ η κ) (heq.trans h_img.symm)
  have hi := mem_piIntegralAdeles.1 hx₀ i
  rwa [hx₀_eq] at hi

/-- The order of `AwayLatticeQuotient` divides the number of `I_• × X'` matrices over `Ô / (β)`,
provided `conj β · κ b ∈ Ô` for every row `b`. -/
theorem card_awayLatticeQuotient_dvd (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (β : integralAdeles (𝓞 E) E)
    (hβ : ∀ b : PairIndex X X'', star (β : 𝔸ᶠ[E]) * (κ b : 𝔸ᶠ[E]) ∈ integralAdeles (𝓞 E) E) :
    Fintype.card (AwayLatticeQuotient (X' := X') hπ η κ) ∣
      Nat.card (PairIndex X X'' × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  have h_int (x : awayLattice (X' := X') hπ η κ) (i : PairIndex X X'' × X') :
      star (κ i.1 : 𝔸ᶠ[E]) * x.val i ∈ integralAdeles (𝓞 E) E :=
    (mem_neighborLattice_iff_of_projectPlaces_eq_zero hπ η κ
      ((mem_awayLattice_iff hπ η κ x.val).1 x.property).2).1 x.property.1 i
  let reduction : awayLattice (X' := X') hπ η κ →+
      (PairIndex X X'' × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) :=
    AddMonoidHom.mk' (fun x i ↦ Ideal.Quotient.mk _ (star ⟨_, h_int x i⟩)) fun x y ↦ by
      ext i
      exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (by simp [mul_add]))
  have h_ker : reduction.ker ≤
      (piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X')).addSubgroupOf
        (awayLattice (X' := X') hπ η κ) := by
    intro x hx
    rw [AddSubgroup.mem_addSubgroupOf, mem_piIntegralAdeles]
    intro i
    obtain ⟨z, hz⟩ : ∃ z : integralAdeles (𝓞 E) E, star ⟨_, h_int x i⟩ = β * z :=
      (Ideal.Quotient.eq_zero_iff_dvd β _).1 (congrFun hx i)
    have hz_coe : star (star (κ i.1 : 𝔸ᶠ[E]) * x.val i) = (β : 𝔸ᶠ[E]) * z := congrArg Subtype.val hz
    have hx_eq : x.val i = star (β : 𝔸ᶠ[E]) * (κ i.1 : 𝔸ᶠ[E]) * star (z : 𝔸ᶠ[E]) := by
      rw [mul_comm _ (κ i.1 : 𝔸ᶠ[E]), mul_assoc, ← star_mul', ← hz_coe, star_star, ← mul_assoc,
        mul_comm (κ i.1 : 𝔸ᶠ[E]), Unitary.coe_star_mul_self, one_mul]
    rw [hx_eq]
    exact mul_mem (hβ i.1) (star_mem_integralAdeles_iff.2 z.property)
  rw [← Nat.card_eq_fintype_card]
  exact (AddSubgroup.dvd_index_map _ h_ker).trans (AddSubgroup.index_dvd_card _)

end Lattice

/-! ### Coset representatives of the neighbour lattice -/

section CosetReps

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']
variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ} {π : (𝔸ᶠ[E])ˣ}

private theorem star_indicatorOne_mul_star_residueOverN (y : P → ZMod N) :
    star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) * star (residueOverN P N y) =
      star (residueOverN P N y) := by
  refine FiniteAdeleRing.ext E fun w ↦ ?_
  rw [FiniteAdeleRing.mul_apply, star_indicatorOne]
  by_cases hw : w.conjPlace ∈ P
  · rw [indicatorOne_apply_of_mem (show w ∈ conjPlace ⁻¹' (P : Set _) from hw), one_mul]
  · rw [indicatorOne_apply_of_notMem (show w ∉ conjPlace ⁻¹' (P : Set _) from hw), zero_mul,
      star_residueOverN_apply_of_notMem y hw]

private theorem mul_residueOverN_mem_integralAdeles (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E])) (y : P → ZMod N) :
    (π : 𝔸ᶠ[E]) * residueOverN P N y ∈ integralAdeles (𝓞 E) E := by
  rw [mem_integralAdeles]
  intro w
  rw [FiniteAdeleRing.mul_apply]
  by_cases hw : w ∈ P
  · rw [residueOverN_apply_of_mem y ⟨w, hw⟩, mem_adicCompletionIntegers]
    have hwN : ((N : 𝔸ᶠ[E]) w : w.adicCompletion E) = N := by
      simpa only [proj_apply] using map_natCast (proj E w) N
    have hvalN : Valued.v (N : w.adicCompletion E) = Valued.v ((π : 𝔸ᶠ[E]) w) := by
      rw [← hwN, hN, FiniteAdeleRing.mul_apply, map_mul, valued_star_apply,
        hπ.valued_of_notMem _ (hπ.conjPlace_notMem w hw), mul_one]
    have hNne : Valued.v (N : w.adicCompletion E) ≠ 0 := by
      rw [hvalN, hπ.valued_of_mem w hw]; exact WithZero.coe_ne_zero
    rw [map_mul, map_div₀, map_natCast, map_natCast, map_div₀, hvalN, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hvalN ▸ hNne)]
    exact natCast_mem (w.adicCompletionIntegers E) (y ⟨w, hw⟩).val
  · rw [residueOverN_apply_of_notMem y hw, mul_zero]; exact zero_mem _

omit [Fintype X'] [DecidableEq X'] in
private theorem neighborMatrix_mulVec_star_smul_neighborTranslation (hπ : IsSplitSquarefree P π)
    {η : 𝔸ᶠ[E]} (hη : star η * η = -1) (y : X' → P → ZMod N) (a : X') (b : PairIndex X X'') :
    (neighborMatrix PairIndex.lastSource PairIndex.lastTarget
        (indicatorOne (K := E) (P : Set _)) η π *ᵥ
      fun l ↦ star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y (l, a)) b =
      neighborTranslation X X'' η y (b, a) := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  rw [neighborMatrix_mulVec, neighborTranslation_apply_lastSource,
    neighborTranslation_apply_lastTarget]
  have hj_res : j * star (residueOverN P N (y a)) = 0 := by
    rw [← star_indicatorOne_mul_star_residueOverN, ← mul_assoc, hjj, zero_mul]
  have h_scale_res : neighborScale j π * (star (π : 𝔸ᶠ[E]) * star (residueOverN P N (y a))) =
      (1 - star (π : 𝔸ᶠ[E])) * star (residueOverN P N (y a)) := by
    have hπstar : star (↑π⁻¹ : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]) = 1 := by
      rw [← star_mul', π.inv_mul, star_one]
    rw [neighborScale_def]
    linear_combination ((π : 𝔸ᶠ[E]) - 1) * star (π : 𝔸ᶠ[E]) * hj_res +
      (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * star (π : 𝔸ᶠ[E]) *
        star_indicatorOne_mul_star_residueOverN (y a) +
      star (residueOverN P N (y a)) * hπstar
  have h_dot : neighborScale j π * (star (π : 𝔸ᶠ[E]) * (η * star (residueOverN P N (y a))) +
      η * j * (star (π : 𝔸ᶠ[E]) * -star (residueOverN P N (y a)))) =
      (1 - star (π : 𝔸ᶠ[E])) * (η * star (residueOverN P N (y a))) := by
    linear_combination -neighborScale j π * η * star (π : 𝔸ᶠ[E]) * hj_res + η * h_scale_res
  rw [h_dot]
  by_cases h1 : b = PairIndex.lastSource
  · subst h1
    simp only [neighborTranslation_apply_lastSource,
      neighborAxis_apply_left PairIndex.lastSource_ne_lastTarget]
    ring
  · by_cases h2 : b = PairIndex.lastTarget
    · subst h2
      simp only [neighborTranslation_apply_lastTarget,
        neighborAxis_apply_right PairIndex.lastSource_ne_lastTarget, star_mul']
      linear_combination (1 - star (π : 𝔸ᶠ[E])) * star η * η *
          star_indicatorOne_mul_star_residueOverN (y a) +
        (1 - star (π : 𝔸ᶠ[E])) * star (residueOverN P N (y a)) * hη
    · rw [neighborAxis_apply_of_ne h1 h2, mul_zero, add_zero]
      rcases b with (b | ⟨⟩) | (b | ⟨⟩)
      · simp
      · exact (h1 rfl).elim
      · simp
      · exact (h2 rfl).elim

omit [Fintype X'] [DecidableEq X'] in
private theorem star_indicatorOne_mul_neighbor_add_translation (hπ : IsSplitSquarefree P π)
    {η : 𝔸ᶠ[E]} (hη : star η * η = -1) (x : PairIndex X X'' × X' → 𝔸ᶠ[E])
    (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    star (indicatorOne (K := E) (P : Set _)) *
        ((neighborMatrix PairIndex.lastSource PairIndex.lastTarget
            (indicatorOne (K := E) (P : Set _)) η π *ᵥ fun l ↦ x (l, i.2)) i.1 +
          neighborTranslation X X'' η y i) =
      star (indicatorOne (K := E) (P : Set _)) * x i +
        neighborAxis PairIndex.lastSource PairIndex.lastTarget
            (indicatorOne (K := E) (P : Set _)) η i.1 *
          (star (indicatorOne (K := E) (P : Set _)) *
            (star (↑π⁻¹ : 𝔸ᶠ[E]) * x (PairIndex.lastSource, i.2) +
              η * star (residueOverN P N (y i.2))) -
            star (indicatorOne (K := E) (P : Set _)) * x (PairIndex.lastSource, i.2)) := by
  obtain ⟨b, a⟩ := i
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hj'2 : star j * star j = star j := by rw [← star_mul', (isIdempotentElem_indicatorOne _).eq]
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  rw [neighborMatrix_mulVec, neighborScale_def]
  rcases b with (b | ⟨⟩) | (b | ⟨⟩)
  · simp only [neighborTranslation_apply_inl_inl,
      neighborAxis_apply_of_ne (show Sum.inl (Sum.inl b) ≠ PairIndex.lastSource by simp)
        (show Sum.inl (Sum.inl b) ≠ PairIndex.lastTarget by simp)]
    ring
  · change star j * (x (PairIndex.lastSource, a) +
      (j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)) *
        (x (PairIndex.lastSource, a) + η * j * x (PairIndex.lastTarget, a)) *
        neighborAxis PairIndex.lastSource PairIndex.lastTarget j η PairIndex.lastSource +
      neighborTranslation X X'' η y (PairIndex.lastSource, a)) = _
    simp only [neighborTranslation_apply_lastSource,
      neighborAxis_apply_left PairIndex.lastSource_ne_lastTarget]
    linear_combination ((π : 𝔸ᶠ[E]) - 1) * x (PairIndex.lastSource, a) * hjj +
      (η * j * ((π : 𝔸ᶠ[E]) - 1) * x (PairIndex.lastTarget, a) +
        η * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * x (PairIndex.lastTarget, a) * star j) * hjj +
      (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * x (PairIndex.lastSource, a) * hj'2
  · simp only [neighborTranslation_apply_inr_inl,
      neighborAxis_apply_of_ne (show Sum.inr (Sum.inl b) ≠ PairIndex.lastSource by simp)
        (show Sum.inr (Sum.inl b) ≠ PairIndex.lastTarget by simp)]
    ring
  · change star j * (x (PairIndex.lastTarget, a) +
      (j * ((π : 𝔸ᶠ[E]) - 1) + star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1)) *
        (x (PairIndex.lastSource, a) + η * j * x (PairIndex.lastTarget, a)) *
        neighborAxis PairIndex.lastSource PairIndex.lastTarget j η PairIndex.lastTarget +
      neighborTranslation X X'' η y (PairIndex.lastTarget, a)) = _
    simp only [neighborTranslation_apply_lastTarget,
      neighborAxis_apply_right PairIndex.lastSource_ne_lastTarget, star_mul']
    linear_combination
      (star η * star j * ((π : 𝔸ᶠ[E]) - 1) * (x (PairIndex.lastSource, a) +
        η * j * x (PairIndex.lastTarget, a)) +
        star η * star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * η * x (PairIndex.lastTarget, a) * star j) *
        hjj +
      star η * (star (↑π⁻¹ : 𝔸ᶠ[E]) - 1) * x (PairIndex.lastSource, a) * (star j * hj'2) -
      star (residueOverN P N (y a)) * star j * hη -
      star η * η * star (residueOverN P N (y a)) * hj'2

private theorem exists_class_star_indicatorOne_mul_mem_iff
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (habs : ∀ w ∈ P, w.asIdeal.absNorm = N)
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1) (t : 𝔸ᶠ[E]) :
    ∃ y₀ : P → ZMod N, ∀ y : P → ZMod N,
      star (indicatorOne (K := E) (P : Set _)) *
          (star (↑π⁻¹ : 𝔸ᶠ[E]) * t + η * star (residueOverN P N y)) ∈ integralAdeles (𝓞 E) E ↔
        star (indicatorOne (K := E) (P : Set _)) * t ∈ integralAdeles (𝓞 E) E ∧ y₀ = y := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hval (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ P) :
      Valued.v (N : w.adicCompletion E) = WithZero.exp (-1 : ℤ) := by
    have hwN : ((N : 𝔸ᶠ[E]) w : w.adicCompletion E) = N := by
      simpa only [proj_apply] using map_natCast (proj E w) N
    rw [← hwN, hN, FiniteAdeleRing.mul_apply, map_mul, valued_star_apply,
      hπ.valued_of_mem w hw, hπ.valued_of_notMem _ (hπ.conjPlace_notMem w hw), mul_one]
  have h_twist (w : 𝔸ᶠ[E]) : η * star w ∈ integralAdeles (𝓞 E) E ↔ w ∈ integralAdeles (𝓞 E) E := by
    refine ⟨fun h ↦ ?_, fun h ↦ mul_mem hη_mem (star_mem_integralAdeles_iff.2 h)⟩
    have h_inv : η * star (η * star w) = -w := by
      rw [star_mul', star_star, ← mul_assoc, mul_comm η, hη, neg_one_mul]
    simpa only [h_inv, neg_mem_iff] using mul_mem hη_mem (star_mem_integralAdeles_iff.2 h)
  set z : 𝔸ᶠ[E] := η * (↑π⁻¹ : 𝔸ᶠ[E]) * star t
  obtain ⟨y₀, hy₀⟩ := exists_sub_residueOverN_mem_iff habs hval z
  refine ⟨y₀, fun y ↦ ?_⟩
  have h_sub : η * star (star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) * t + η * star (residueOverN P N y))) =
      j * (z - residueOverN P N y) := by
    simp only [z, star_mul', star_add, star_star]
    linear_combination j * residueOverN P N y * hη
  have hπmul : (π : 𝔸ᶠ[E]) * (↑π⁻¹ : 𝔸ᶠ[E]) = 1 := π.mul_inv
  have h_mul : j * ((N : 𝔸ᶠ[E]) * z) = star (π : 𝔸ᶠ[E]) * (η * star (star j * t)) := by
    simp only [z, hN, star_mul', star_star]
    linear_combination j * star (π : 𝔸ᶠ[E]) * η * star t * hπmul
  have h_div : η * star (star j * t) =
      star ((1 - j) * (↑π⁻¹ : 𝔸ᶠ[E])) * (j * ((N : 𝔸ᶠ[E]) * z)) := by
    have hπstar : star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) = 1 := by
      rw [← star_mul', hπmul, star_one]
    simp only [h_mul, star_sub, star_one, star_mul', star_star]
    linear_combination η * star t * star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) *
        (indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem) -
      η * j * star t * hπstar
  rw [← h_twist, h_sub, hy₀, ← h_twist (star j * t)]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h_div]
    exact mul_mem (star_mem_integralAdeles_iff.2 (one_sub_indicatorOne_mul_inv_mem hπ)) h
  · rw [h_mul]
    exact mul_mem (star_mem_integralAdeles_iff.2 hπ.mem_integralAdeles) h

omit [Fintype X'] [DecidableEq X'] in
private theorem exists_add_neighborTranslation_mem_iff
    (hπ : IsSplitSquarefree P π) (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (habs : ∀ w ∈ P, w.asIdeal.absNorm = N)
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    (x : PairIndex X X'' × X' → 𝔸ᶠ[E]) :
    ∃ y₀ : X' → P → ZMod N, ∀ y : X' → P → ZMod N,
      (∀ i, star (indicatorOne (K := E) (P : Set _)) *
        ((neighborMatrix PairIndex.lastSource PairIndex.lastTarget
            (indicatorOne (K := E) (P : Set _)) η π *ᵥ fun l ↦ x (l, i.2)) i.1 +
          neighborTranslation X X'' η y i) ∈ integralAdeles (𝓞 E) E) ↔
        (∀ i, star (indicatorOne (K := E) (P : Set _)) * x i ∈ integralAdeles (𝓞 E) E) ∧
          y₀ = y := by
  choose y₀ hy₀ using fun a : X' ↦
    exists_class_star_indicatorOne_mul_mem_iff hπ hN habs hη_mem hη (x (PairIndex.lastSource, a))
  refine ⟨y₀, fun y ↦ ?_⟩
  simp_rw [star_indicatorOne_mul_neighbor_add_translation hπ hη]
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ i ↦ ?_⟩
  · have h_row (a : X') : star j * (star (↑π⁻¹ : 𝔸ᶠ[E]) * x (PairIndex.lastSource, a) +
        η * star (residueOverN P N (y a))) ∈ integralAdeles (𝓞 E) E := by
      have ha := h (PairIndex.lastSource, a)
      dsimp only at ha
      rwa [neighborAxis_apply_left PairIndex.lastSource_ne_lastTarget, one_mul,
        add_sub_cancel] at ha
    have h_res (a : X') : star j * x (PairIndex.lastSource, a) ∈ integralAdeles (𝓞 E) E ∧
        y₀ a = y a := (hy₀ a (y a)).1 (h_row a)
    refine ⟨fun i ↦ ?_, funext fun a ↦ (h_res a).2⟩
    exact (add_mem_cancel_right (mul_mem (neighborAxis_mem_integralAdeles hη_mem i.1)
      (sub_mem (h_row i.2) (h_res i.2).1))).1 (h i)
  · exact add_mem (hx i) (mul_mem (neighborAxis_mem_integralAdeles hη_mem i.1)
      (sub_mem ((hy₀ i.2 (y i.2)).2 ⟨hx (PairIndex.lastSource, i.2), congrFun hy i.2⟩)
        (hx (PairIndex.lastSource, i.2))))

omit [Fintype X'] [DecidableEq X'] in
private theorem indicatorOne_mul_neighbor_add_translation_mem (hπ : IsSplitSquarefree P π)
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E)
    {z : PairIndex X X'' × X' → 𝔸ᶠ[E]}
    (hz : ∀ i, indicatorOne (K := E) (P : Set _) * z i ∈ integralAdeles (𝓞 E) E)
    (y : X' → P → ZMod N) (i : PairIndex X X'' × X') :
    indicatorOne (K := E) (P : Set _) *
      ((neighborMatrix PairIndex.lastSource PairIndex.lastTarget
          (indicatorOne (K := E) (P : Set _)) η π *ᵥ fun l ↦ z (l, i.2)) i.1 +
        neighborTranslation X X'' η y i) ∈ integralAdeles (𝓞 E) E := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have h_tr : j * neighborTranslation X X'' η y i = 0 :=
    FiniteAdeleRing.ext E fun w ↦ by
      rw [FiniteAdeleRing.mul_apply, FiniteAdeleRing.zero_apply]
      by_cases hw : w ∈ P
      · rw [neighborTranslation_apply_eq_zero_of_conjPlace_notMem _ _ _ (hπ.conjPlace_notMem w hw),
          mul_zero]
      · rw [indicatorOne_apply_of_notMem (show w ∉ (P : Set _) from hw), zero_mul]
  have hj2 : j * j = j := by
    simpa only [Set.inter_self] using
      indicatorOne_mul_indicatorOne (R := 𝓞 E) (K := E) (P : Set _) (P : Set _)
  have h1 : j * neighborScale j π = j * ((π : 𝔸ᶠ[E]) - 1) := by
    rw [neighborScale_def, mul_add, ← mul_assoc, hj2, ← mul_assoc, hjj, zero_mul, add_zero]
  have h_entry : j * (neighborMatrix PairIndex.lastSource PairIndex.lastTarget j η π *ᵥ
      fun l ↦ z (l, i.2)) i.1 =
      j * z i + ((π : 𝔸ᶠ[E]) - 1) *
        (j * z (PairIndex.lastSource, i.2) + η * (j * z (PairIndex.lastTarget, i.2))) *
        neighborAxis PairIndex.lastSource PairIndex.lastTarget j η i.1 := by
    rw [neighborMatrix_mulVec, mul_add]
    congr 1
    rw [← mul_assoc, ← mul_assoc, h1]
    linear_combination ((π : 𝔸ᶠ[E]) - 1) * η * z (PairIndex.lastTarget, i.2) *
      neighborAxis PairIndex.lastSource PairIndex.lastTarget j η i.1 * hj2
  have hc : j * z (PairIndex.lastSource, i.2) + η * (j * z (PairIndex.lastTarget, i.2)) ∈
      integralAdeles (𝓞 E) E :=
    add_mem (hz (PairIndex.lastSource, i.2)) (mul_mem hη_mem (hz (PairIndex.lastTarget, i.2)))
  rw [mul_add, h_tr, add_zero, h_entry]
  exact add_mem (hz i) (mul_mem (mul_mem (sub_mem hπ.mem_integralAdeles (one_mem _)) hc)
    (neighborAxis_mem_integralAdeles hη_mem i.1))

/-- Every residue translation `neighborTranslation X X'' η y` lies in `neighborLattice`, provided
`κ` is integral at `P`. -/
theorem neighborTranslation_mem_neighborLattice (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (hκ : ∀ b, ∀ w ∈ P, (κ b : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E)
    (y : X' → P → ZMod N) :
    neighborTranslation X X'' η y ∈ neighborLattice X' hπ η κ := by
  have h_tr_int (i : PairIndex X X'' × X') :
      star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y i ∈ integralAdeles (𝓞 E) E := by
    rcases i with ⟨(b | ⟨⟩) | (b | ⟨⟩), a⟩
    · simp
    · rw [neighborTranslation_apply_lastSource, mul_left_comm _ η, ← star_mul']
      exact mul_mem hη_mem (star_mem_integralAdeles_iff.2
        (mul_residueOverN_mem_integralAdeles hπ hN (y a)))
    · simp
    · rw [neighborTranslation_apply_lastTarget, mul_neg, ← star_mul']
      exact neg_mem (star_mem_integralAdeles_iff.2
        (mul_residueOverN_mem_integralAdeles hπ hN (y a)))
  refine (mem_neighborLattice_iff hπ η κ _).2
    ⟨fun i ↦ star (κ i.1 : 𝔸ᶠ[E]) * (star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y i),
      mem_piIntegralAdeles.2 fun i ↦ mem_integralAdeles.2 fun w ↦ ?_, ?_⟩
  · rw [FiniteAdeleRing.mul_apply]
    by_cases hw : w.conjPlace ∈ P
    · refine mul_mem ?_ (mem_integralAdeles.1 (h_tr_int i) w)
      rw [mem_adicCompletionIntegers, valued_star_apply]
      exact hκ i.1 _ hw
    · rw [FiniteAdeleRing.mul_apply,
        neighborTranslation_apply_eq_zero_of_conjPlace_notMem _ _ _ hw, mul_zero, mul_zero]
      exact zero_mem _
  · funext ⟨b, a⟩
    rw [neighborLatticeUnitary_smul]
    have h_cancel : (fun l ↦ (κ l : 𝔸ᶠ[E]) *
        (star (κ l : 𝔸ᶠ[E]) * (star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y (l, a)))) =
        fun l ↦ star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y (l, a) := by
      funext l
      rw [← mul_assoc, mul_comm (κ l : 𝔸ᶠ[E]), Unitary.coe_star_mul_self, one_mul]
    rw [h_cancel]
    exact neighborMatrix_mulVec_star_smul_neighborTranslation hπ hη y a b

/-- Above `N`, the residue translations represent `neighborLattice` modulo integral matrices:
for each `x ∈ neighborLattice`, there is a unique `y : X' → P → ZMod N` such that
`x + neighborTranslation X X'' η y` is integral at `P ∪ conj P`. -/
theorem existsUnique_add_neighborTranslation_mem (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (habs : ∀ w ∈ P, w.asIdeal.absNorm = N)
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (hκ : ∀ b, ∀ w ∈ P,
      (κ b : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E ∧
        (κ b : 𝔸ᶠ[E]) w.conjPlace ∈ w.conjPlace.adicCompletionIntegers E)
    {x : PairIndex X X'' × X' → 𝔸ᶠ[E]} (hx : x ∈ neighborLattice X' hπ η κ) :
    ∃! y : X' → P → ZMod N,
      x + neighborTranslation X X'' η y ∈
        integralBox ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
          conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) := by
  have hjj : indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E))) *
      star (indicatorOne (K := E) (P : Set (HeightOneSpectrum (𝓞 E)))) = 0 :=
    indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  obtain ⟨x₀, hx₀, hx_eq⟩ := (mem_neighborLattice_iff hπ η κ x).1 hx
  subst hx_eq
  set z : PairIndex X X'' × X' → 𝔸ᶠ[E] := fun i ↦ (κ i.1 : 𝔸ᶠ[E]) * x₀ i
  have hz_j (i : PairIndex X X'' × X') :
      indicatorOne (K := E) (P : Set _) * z i ∈ integralAdeles (𝓞 E) E := by
    rw [indicatorOne_mul_mem_integralAdeles_iff]
    intro w hw
    rw [FiniteAdeleRing.mul_apply]
    exact mul_mem (hκ i.1 w hw).1 (mem_integralAdeles.1 (mem_piIntegralAdeles.1 hx₀ i) w)
  have hz_j' (i : PairIndex X X'' × X') :
      star (indicatorOne (K := E) (P : Set _)) * z i ∈ integralAdeles (𝓞 E) E := by
    rw [star_indicatorOne, indicatorOne_mul_mem_integralAdeles_iff]
    intro w hw
    have hw' : w = w.conjPlace.conjPlace := (conjPlace_conjPlace w).symm
    rw [FiniteAdeleRing.mul_apply]
    exact mul_mem (by rw [hw']; exact (hκ i.1 _ hw).2)
      (mem_integralAdeles.1 (mem_piIntegralAdeles.1 hx₀ i) w)
  obtain ⟨y₀, hy₀⟩ := exists_add_neighborTranslation_mem_iff hπ hN habs hη_mem hη z
  have h_iff (y : X' → P → ZMod N) :
      neighborLatticeUnitary X' hπ η κ • x₀ + neighborTranslation X X'' η y ∈
        integralBox ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
          conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) ↔ y₀ = y := by
    rw [mem_integralBox_union_preimage_conjPlace_iff_of_mul_star_eq_zero
      (S := (P : Set (HeightOneSpectrum (𝓞 E)))) hjj]
    have h_conj : (∀ i, star (indicatorOne (K := E) (P : Set _)) *
        ((neighborMatrix PairIndex.lastSource PairIndex.lastTarget
            (indicatorOne (K := E) (P : Set _)) η π *ᵥ
          fun l ↦ z (l, i.2)) i.1 + neighborTranslation X X'' η y i) ∈ integralAdeles (𝓞 E) E) ↔
        y₀ = y := (hy₀ y).trans (and_iff_right hz_j')
    rw [← h_conj]
    refine forall_congr' fun i ↦ ?_
    rw [Pi.add_apply, neighborLatticeUnitary_smul, add_mul]
    exact add_mem_cancel_left (indicatorOne_mul_neighbor_add_translation_mem hπ hη_mem hz_j y i)
  exact ⟨y₀, (h_iff y₀).2 rfl, fun y hy ↦ ((h_iff y).1 hy).symm⟩

/-- The coset representative `T_y + t`, where `T_y = neighborTranslation X X'' η y` and `t` is
the chosen representative of a class in `AwayLatticeQuotient`. -/
def neighborCosetRep {hπ : IsSplitSquarefree P π} {η : 𝔸ᶠ[E]}
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (a : (X' → P → ZMod N) × AwayLatticeQuotient (X' := X') hπ η κ) :
    PairIndex X X'' × X' → 𝔸ᶠ[E] :=
  neighborTranslation X X'' η a.1 + a.2.out.val

/-- Unfolding lemma for `neighborCosetRep`. -/
theorem neighborCosetRep_def {hπ : IsSplitSquarefree P π} {η : 𝔸ᶠ[E]}
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (a : (X' → P → ZMod N) × AwayLatticeQuotient (X' := X') hπ η κ) :
    neighborCosetRep a = neighborTranslation X X'' η a.1 + a.2.out.val :=
  (rfl)

/-- Every coset representative `neighborCosetRep a` lies in `neighborLattice`, provided `κ` is
integral at `P`. -/
theorem neighborCosetRep_mem_neighborLattice (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (hκ : ∀ b, ∀ w ∈ P, (κ b : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E)
    (a : (X' → P → ZMod N) × AwayLatticeQuotient (X' := X') hπ η κ) :
    neighborCosetRep a ∈ neighborLattice X' hπ η κ :=
  add_mem (neighborTranslation_mem_neighborLattice hπ hN hη_mem hη hκ a.1)
    a.2.out.property.1

omit [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X''] in
private lemma indicatorOne_smul_neighborTranslation (P : Finset (HeightOneSpectrum (𝓞 E)))
    {N : ℕ} (η : 𝔸ᶠ[E]) (y : X' → P → ZMod N) :
    indicatorOne (K := E) ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) • neighborTranslation X X'' η y =
      neighborTranslation X X'' η y := by
  funext i
  refine FiniteAdeleRing.ext E fun w ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, FiniteAdeleRing.mul_apply]
  by_cases hw : w ∈ (P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))
  · rw [indicatorOne_apply_of_mem hw, one_mul]
  · rw [indicatorOne_apply_of_notMem hw, zero_mul,
      neighborTranslation_apply_eq_zero_of_conjPlace_notMem _ _ _ fun h ↦ hw (Or.inr h)]

/-- Every element `z` of `neighborLattice` differs by an integral matrix from a unique coset
representative `neighborCosetRep (y, q)`. -/
theorem existsUnique_sub_neighborCosetRep_mem (hπ : IsSplitSquarefree P π)
    (hN : (N : 𝔸ᶠ[E]) = (π : 𝔸ᶠ[E]) * star (π : 𝔸ᶠ[E]))
    (habs : ∀ w ∈ P, w.asIdeal.absNorm = N)
    {η : 𝔸ᶠ[E]} (hη_mem : η ∈ integralAdeles (𝓞 E) E) (hη : star η * η = -1)
    {κ : PairIndex X X'' → unitary 𝔸ᶠ[E]}
    (hκ : ∀ b, ∀ w ∈ P,
      (κ b : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E ∧
        (κ b : 𝔸ᶠ[E]) w.conjPlace ∈ w.conjPlace.adicCompletionIntegers E)
    {z : PairIndex X X'' × X' → 𝔸ᶠ[E]} (hz : z ∈ neighborLattice X' hπ η κ) :
    ∃! a : (X' → P → ZMod N) × AwayLatticeQuotient (X' := X') hπ η κ,
      z - neighborCosetRep a ∈ piIntegralAdeles (𝓞 E) E (PairIndex X X'' × X') := by
  set S : Set (HeightOneSpectrum (𝓞 E)) := (P : Set _) ∪ conjPlace ⁻¹' (P : Set _)
  set e : 𝔸ᶠ[E] := indicatorOne S
  have h_above : e • z ∈ neighborLattice X' hπ η κ := by
    obtain ⟨x, hx, rfl⟩ := (mem_neighborLattice_iff hπ η κ z).1 hz
    refine (mem_neighborLattice_iff hπ η κ _).2 ⟨e • x, mem_piIntegralAdeles.2 fun i ↦
      mul_mem (indicatorOne_mem_integralAdeles S) (mem_piIntegralAdeles.1 hx i), ?_⟩
    simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]
  have he2 : e * e = e := by
    simpa only [Set.inter_self] using indicatorOne_mul_indicatorOne (R := 𝓞 E) (K := E) S S
  let z' : awayLattice (X' := X') hπ η κ := ⟨z - e • z,
    (mem_awayLattice_iff hπ η κ _).2 ⟨sub_mem hz h_above, by
      rw [projectPlaces_eq_smul, smul_sub, smul_smul, he2, sub_self]⟩⟩
  obtain ⟨y₀, hy₀, hy₀_uniq⟩ :=
    existsUnique_add_neighborTranslation_mem hπ hN habs hη_mem hη hκ (neg_mem hz)
  have h_iff (y : X' → P → ZMod N) (q : AwayLatticeQuotient (X' := X') hπ η κ) :
      z - neighborCosetRep (y, q) ∈ piIntegralAdeles (𝓞 E) E _ ↔
        -z + neighborTranslation X X'' η y ∈ integralBox S ∧ q = QuotientAddGroup.mk z' := by
    have hq_e : e • q.out.val = 0 := by
      have h := ((mem_awayLattice_iff hπ η κ q.out.val).1 q.out.property).2
      rwa [projectPlaces_eq_smul] at h
    have h_part : e • (z - neighborCosetRep (y, q)) =
        -(e • (-z + neighborTranslation X X'' η y)) := by
      rw [neighborCosetRep, smul_sub, smul_add, hq_e, add_zero, smul_add, smul_neg]
      abel
    have h_split : z - neighborCosetRep (y, q) =
        -(e • (-z + neighborTranslation X X'' η y)) + (-q.out.val + (z - e • z)) := by
      rw [neighborCosetRep, smul_add, smul_neg, indicatorOne_smul_neighborTranslation]
      abel
    have h_class : q = QuotientAddGroup.mk z' ↔
        -q.out.val + (z - e • z) ∈ piIntegralAdeles (𝓞 E) E _ := by
      conv_lhs => rw [← q.out_eq']
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
        NegMemClass.coe_neg]
    rw [h_class, mem_integralBox_iff_projectPlaces_mem_piIntegralAdeles, projectPlaces_eq_smul]
    refine ⟨fun h ↦ ?_, fun ⟨h_int, h_away⟩ ↦ ?_⟩
    · have h_neg : -(e • (-z + neighborTranslation X X'' η y)) ∈ piIntegralAdeles (𝓞 E) E _ := by
        rw [← h_part]
        exact mem_piIntegralAdeles.2 fun i ↦
          mul_mem (indicatorOne_mem_integralAdeles S) (mem_piIntegralAdeles.1 h i)
      rw [h_split, add_mem_cancel_left h_neg] at h
      exact ⟨neg_mem_iff.1 h_neg, h⟩
    · rw [h_split]
      exact add_mem (neg_mem h_int) h_away
  refine ⟨(y₀, QuotientAddGroup.mk z'), (h_iff _ _).2 ⟨hy₀, rfl⟩, fun ⟨y, q⟩ h ↦ ?_⟩
  obtain ⟨hy, hq⟩ := (h_iff y q).1 h
  exact Prod.ext (hy₀_uniq y hy) hq

end CosetReps

end TauCeti.ThetaLift
