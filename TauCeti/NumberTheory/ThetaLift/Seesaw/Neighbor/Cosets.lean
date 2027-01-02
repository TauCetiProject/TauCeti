/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.TensorProduct
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ProjectPlaces
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.SplitSquarefree
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Neighbor.Index
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Coeff
public import TauCeti.NumberTheory.ThetaLift.Seesaw.Neighbor.Translation
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ScaledRows
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# The neighbour lattice and its coset representatives

In the seesaw identity for a double theta lift `X → X' → X''`, gluing two definite spaces along an
isotropic line `I` passes to the quotient `I^⊥ / I`; coset representatives of the neighbour
lattice modulo integral matrices index the lattice sums that appear in the glued seesaw inner
product.

Let `E` be a CM field, `N` a rational prime, `P` a finite set of finite places of `E` holding one
place of each conjugate pair above `N` (with absolute norm `N` and `N = π * conj π` for a split
squarefree witness `π` along `P`), `η ∈ Ô` a unit of norm `-1`, and `κ` a family of norm-one
finite adeles indexing row scalings on `PairIndex X X'' = (X ⊕ Unit) ⊕ (X'' ⊕ Unit)`.

Left multiplication by `(γ · diag κ) ⊗ 1` (`TauCeti.ThetaLift.neighborLatticeUnitary`), where `γ`
is the neighbour matrix `TauCeti.ThetaLift.neighborMatrix` with idempotent `indicatorOne P`,
carries the standard integral lattice `Ô^{PairIndex X X'' × X'}` to the **neighbour lattice**
`TauCeti.ThetaLift.neighborLattice` (when neighbour vectors lift to the ambient lattice, this is
the image in `I^⊥ / I` of that lattice; this identification is not proved here). Away from
`P ∪ conj P` this lattice simply scales each row `b` by `κ b`; its elements vanishing at
`P ∪ conj P` (`TauCeti.ThetaLift.awayLattice`) form a finite quotient modulo integral matrices
(`TauCeti.ThetaLift.AwayLatticeQuotient`), whose cardinality divides the `Nat.card` of the set of
`PairIndex X X'' × X'` matrices over `Ô / (β)` whenever `conj β · κ_b` is integral off
`P ∪ conj P` (`TauCeti.ThetaLift.card_awayLatticeQuotient_dvd`; the right-hand side is `0`,
making the divisibility trivial, when the matrix set is infinite, for example when `β` vanishes at
a place and the index type is nonempty). Above `N`, the residue translations
`TauCeti.ThetaLift.neighborTranslation` represent the lattice modulo integral matrices, so every
element of `neighborLattice` differs by an integral matrix from a unique representative `T_y + t`
(`TauCeti.ThetaLift.existsUnique_sub_neighborCosetRep_mem`), provided each `κ b` is integral at
the places of `P` and their conjugates.

We also define the gluing condition `TauCeti.ThetaLift.IsNeighborVector` for a pair `(c, x)` on
`PairIndex X X''`, where `c` determines, up to a fixed scalar, the isotropic coordinate used when
lifting `x` from `I^⊥ / I` to `I^⊥`, and show that every column of `neighborMatrix` paired with
its isotropic coefficient `neighborCoeff` satisfies it
(`TauCeti.ThetaLift.isNeighborVector_col_neighborMatrix`).

## Main definitions

* `TauCeti.ThetaLift.IsNeighborVector`: the neighbour-vector congruences for `(c, x)`.
* `TauCeti.ThetaLift.neighborLatticeUnitary`: the unitary `(γ · diag κ) ⊗ 1` in
  `finiteAdelicUnitaryGroup E (PairIndex X X'' × X')`.
* `TauCeti.ThetaLift.neighborLattice`: the image of `Ô^{PairIndex X X'' × X'}` under
  `neighborLatticeUnitary`.
* `TauCeti.ThetaLift.awayLattice`: elements of `neighborLattice` vanishing at `P ∪ conj P`.
* `TauCeti.ThetaLift.AwayLatticeQuotient`: `awayLattice` modulo its integral matrices.
* `TauCeti.ThetaLift.neighborCosetRep`: the coset representative `T_y + t`.

## Main results

* `TauCeti.ThetaLift.isNeighborVector_col_neighborMatrix`: each column of `neighborMatrix` with
  `neighborCoeff` is a neighbour vector.
* `TauCeti.ThetaLift.card_awayLatticeQuotient_dvd`: the order of `AwayLatticeQuotient` divides
  the `Nat.card` of `PairIndex X X'' × X' → Ô / (β)` (trivial when that set is infinite).
* `TauCeti.ThetaLift.existsUnique_sub_neighborCosetRep_mem`: every element of `neighborLattice`
  differs by an integral matrix from a unique `neighborCosetRep (y, q)`, provided each `κ b` is
  integral at the places of `P` and their conjugates.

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

/-- The gluing conditions on a scalar `c` and a vector `x` on `PairIndex X X''`: `c` determines,
up to a fixed scalar, the isotropic coordinate used when lifting `x` from `I^⊥ / I` to `I^⊥`. It
is fixed by `δ`, `x` is integral away from `lastSource` and `lastTarget`, `conj π * x` is integral
everywhere, and `c - π⁻¹ x_{lastSource}` and `conj η * c - π⁻¹ x_{lastTarget}` are integral.

Not to be confused with `IsDedekindDomain.HeightOneSpectrum.IsNeighborVector`, which is the
single-place neighbour-vector predicate on a finite-adelic vector. -/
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
    neg_mem (add_mem (indicatorOne_mem_integralAdeles _) hπ.one_sub_indicatorOne_mul_inv_mem)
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

variable (X') in
/-- The unitary `(γ · diag κ) ⊗ 1` carrying the standard lattice `Ô^{PairIndex X X'' × X'}` to the
neighbour lattice. -/
def neighborLatticeUnitary (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    finiteAdelicUnitaryGroup E (PairIndex X X'' × X') :=
  unitarySubgroupUnitsEquiv.symm
    (Unitary.map
      (StarMonoidHom.ofClass
        (Matrix.kroneckerOneStarAlgHom 𝔸ᶠ[E] X' (α := 𝔸ᶠ[E]) (m := PairIndex X X'')))
      (neighborUnitary PairIndex.lastSource_ne_lastTarget
        (isIdempotentElem_indicatorOne (P : Set _))
        (indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem) η π *
        ⟨diagonal (fun i ↦ (κ i : 𝔸ᶠ[E])),
          Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ (κ i).property)⟩))

/-- The underlying matrix of `neighborLatticeUnitary` is `(γ · diag κ) ⊗ 1`. -/
@[simp]
theorem coe_neighborLatticeUnitary (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    ((neighborLatticeUnitary X' hπ η κ : GL (PairIndex X X'' × X') 𝔸ᶠ[E]) :
      Matrix (PairIndex X X'' × X') (PairIndex X X'' × X') 𝔸ᶠ[E]) =
      (neighborMatrix PairIndex.lastSource PairIndex.lastTarget
          (indicatorOne (K := E) (P : Set _)) η π *
        diagonal fun b ↦ (κ b : 𝔸ᶠ[E])) ⊗ₖ 1 := by
  simp only [neighborLatticeUnitary, val_unitarySubgroupUnitsEquiv_symm_apply_coe, Unitary.coe_map,
    StarMonoidHom.ofClass_coe, Matrix.kroneckerOneStarAlgHom_apply, Submonoid.coe_mul,
    coe_neighborUnitary]

/-- Acting by `neighborLatticeUnitary` scales each row `b` by `κ b`, then applies `γ` to each
column. -/
theorem neighborLatticeUnitary_smul (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (x : PairIndex X X'' × X' → 𝔸ᶠ[E])
    (i : PairIndex X X'' × X') :
    (neighborLatticeUnitary X' hπ η κ • x) i =
      (neighborMatrix PairIndex.lastSource PairIndex.lastTarget
          (indicatorOne (K := E) (P : Set _)) η π *ᵥ
        fun l : PairIndex X X'' ↦ (κ l : 𝔸ᶠ[E]) * x (l, i.2)) i.1 := by
  rw [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, coe_neighborLatticeUnitary,
    Matrix.kronecker_mulVec_apply]
  simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  congr 1
  funext l
  exact Matrix.mulVec_diagonal (fun b ↦ (κ b : 𝔸ᶠ[E])) (fun b ↦ x (b, i.2)) l

variable (X') in
/-- The **neighbour lattice**: the image of the standard integral lattice
`Ô^{PairIndex X X'' × X'}` under left multiplication by `neighborLatticeUnitary`. -/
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
        neighborLatticeUnitary X' hπ η κ • x₀ = x := by
  rw [neighborLattice_def, AddSubgroup.mem_map]
  simp only [DistribSMul.toAddMonoidHom_apply]

/-- `neighborLattice` is closed under scalar multiplication by integral finite adeles. -/
theorem smul_mem_neighborLattice (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) {a : 𝔸ᶠ[E]} (ha : a ∈ integralAdeles (𝓞 E) E)
    {x : PairIndex X X'' × X' → 𝔸ᶠ[E]} (hx : x ∈ neighborLattice X' hπ η κ) :
    a • x ∈ neighborLattice X' hπ η κ := by
  obtain ⟨x₀, hx₀, rfl⟩ := (mem_neighborLattice_iff hπ η κ x).1 hx
  refine (mem_neighborLattice_iff hπ η κ _).2 ⟨a • x₀, mem_piIntegralAdeles.2 fun i ↦
    mul_mem ha (mem_piIntegralAdeles.1 hx₀ i), ?_⟩
  simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]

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
  rw [awayLattice, AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.smul_apply,
    AddMonoidHom.id_apply, projectPlaces_eq_smul]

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

omit [Fintype X] [Fintype X'] [DecidableEq X'] [Fintype X''] in
private theorem neighborMatrix_map_apply_eq_one_of_notMem (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    {v : HeightOneSpectrum (𝓞 E)}
    (hv : v ∉ (P : Set (HeightOneSpectrum (𝓞 E))) ∪
      conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E)))) :
    (neighborMatrix (ι := PairIndex X X'') PairIndex.lastSource PairIndex.lastTarget
      (indicatorOne (K := E) (P : Set _)) η π).map (fun a ↦ a v) = 1 := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have h_off : (1 - j - star j) * neighborScale j π = 0 := by
    linear_combination one_sub_sub_mul_one_add_neighborScale (isIdempotentElem_indicatorOne _) hjj π
  have hv1 : (1 - j - star j) v = 1 := by
    rw [FiniteAdeleRing.sub_apply, FiniteAdeleRing.sub_apply, FiniteAdeleRing.one_apply,
      indicatorOne_apply_of_notMem (fun h ↦ hv (.inl h)), star_indicatorOne,
      indicatorOne_apply_of_notMem (fun h ↦ hv (.inr h)), sub_zero, sub_zero]
  have hsc : neighborScale j π v = 0 := by
    have h0 := congrArg (fun a : 𝔸ᶠ[E] ↦ a v) h_off
    rwa [FiniteAdeleRing.mul_apply, FiniteAdeleRing.zero_apply, hv1, one_mul] at h0
  ext i m
  simp only [Matrix.map_apply, neighborMatrix_apply, FiniteAdeleRing.add_apply,
    FiniteAdeleRing.mul_apply, hsc, zero_mul, add_zero, Matrix.one_apply]
  split_ifs <;> simp

omit [IsCMField E] in
private theorem projectPlaces_eq_zero_iff {ι : Type*} (S : Set (HeightOneSpectrum (𝓞 E)))
    (x : ι → 𝔸ᶠ[E]) :
    projectPlaces S x = 0 ↔ ∀ i, ∀ v ∈ S, x i v = 0 := by
  classical
  simp only [funext_iff, Pi.zero_apply, FiniteAdeleRing.ext_iff (K := E),
    FiniteAdeleRing.zero_apply, projectPlaces_apply]
  refine forall_congr' fun i ↦ ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  split_ifs with hv
  · exact h v hv
  · rfl

/-- `awayLattice` agrees with `FiniteAdeleRing.awayRowLattice` for the row scalings `κ` away from
`P ∪ conj P`. -/
theorem awayLattice_eq_awayRowLattice (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) :
    awayLattice (X' := X') hπ η κ =
      awayRowLattice ((P : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))))
        (fun b ↦ (κ b : 𝔸ᶠ[E])) X' := by
  ext x
  rw [mem_awayLattice_iff,
    mem_awayRowLattice_iff_exists_mulVec _
      (fun v hv ↦ neighborMatrix_map_apply_eq_one_of_notMem hπ η hv),
    and_comm, mem_neighborLattice_iff, projectPlaces_eq_zero_iff]
  refine and_congr_right fun _ ↦ exists_congr fun z ↦ and_congr_right fun _ ↦ ?_
  refine eq_comm.trans (funext_iff.trans (Prod.forall.trans ?_))
  simp only [neighborLatticeUnitary_smul]

/-- The order of `AwayLatticeQuotient` divides the `Nat.card` of the set of
`PairIndex X X'' × X'` matrices over `Ô / (β)`, provided `conj β · κ b` is integral away from
`P ∪ conj P` for every row `b`. The right-hand side is `Nat.card`, which is `0` (so the
divisibility is trivial) when the matrix set is infinite, for example when `β` vanishes at a place
and `PairIndex X X'' × X'` is nonempty. -/
theorem card_awayLatticeQuotient_dvd (hπ : IsSplitSquarefree P π) (η : 𝔸ᶠ[E])
    (κ : PairIndex X X'' → unitary 𝔸ᶠ[E]) (β : integralAdeles (𝓞 E) E)
    (hβ : ∀ b : PairIndex X X'',
      ∀ v ∉ (P : Set (HeightOneSpectrum (𝓞 E))) ∪
        conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))),
        (star (β : 𝔸ᶠ[E]) * (κ b : 𝔸ᶠ[E])) v ∈ v.adicCompletionIntegers E) :
    Fintype.card (AwayLatticeQuotient (X' := X') hπ η κ) ∣
      Nat.card (PairIndex X X'' × X' → integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) := by
  have hdvd := relIndex_awayRowLattice_dvd_card
    ((P : Set (HeightOneSpectrum (𝓞 E))) ∪ conjPlace ⁻¹' (P : Set (HeightOneSpectrum (𝓞 E))))
    (fun b ↦ (κ b : 𝔸ᶠ[E])) X' (star β) fun i v hv ↦ by
      simpa only [coe_star_integralAdeles] using hβ i v hv
  rw [← awayLattice_eq_awayRowLattice hπ η κ, AddSubgroup.relIndex, AddSubgroup.index_eq_card,
    Nat.card_eq_fintype_card] at hdvd
  have hstar_ideal :
      Ideal.span {β} =
        Ideal.map (starRingAut : integralAdeles (𝓞 E) E ≃+* integralAdeles (𝓞 E) E)
          (Ideal.span {star β}) := by
    simp [Ideal.map_span, starRingEnd_apply]
  have hquot : (integralAdeles (𝓞 E) E ⧸ Ideal.span {star β}) ≃+*
      (integralAdeles (𝓞 E) E ⧸ Ideal.span {β}) :=
    Ideal.quotientEquiv (Ideal.span {star β}) (Ideal.span {β}) starRingAut hstar_ideal
  rwa [Nat.card_congr (Equiv.piCongrRight fun _ ↦ hquot.toEquiv)] at hdvd

end Lattice

/-! ### Coset representatives of the neighbour lattice -/

section CosetReps

variable [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype X''] [DecidableEq X'']
variable {P : Finset (HeightOneSpectrum (𝓞 E))} {N : ℕ} {π : (𝔸ᶠ[E])ˣ}

omit [Fintype X'] [DecidableEq X'] in
private theorem neighborMatrix_mulVec_star_smul_neighborTranslation (hπ : IsSplitSquarefree P π)
    {η : 𝔸ᶠ[E]} (hη : star η * η = -1) (y : X' → P → ZMod N) (a : X') (b : PairIndex X X'') :
    (neighborMatrix PairIndex.lastSource PairIndex.lastTarget
        (indicatorOne (K := E) (P : Set _)) η π *ᵥ
      fun l ↦ star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y (l, a)) b =
      neighborTranslation X X'' η y (b, a) := by
  set j : 𝔸ᶠ[E] := indicatorOne (P : Set (HeightOneSpectrum (𝓞 E)))
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have h_col : (fun l ↦ star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y (l, a)) =
      (star (π : 𝔸ᶠ[E]) * (η * star (residueOverN P N (y a)))) •
        neighborAxis PairIndex.lastSource PairIndex.lastTarget j η := by
    rw [← smul_smul, ← neighborTranslation_eq_smul_neighborAxis hη y a]
    funext l
    rw [Pi.smul_apply, smul_eq_mul]
  have h_axis := neighborMatrix_mulVec_neighborAxis (R := 𝔸ᶠ[E]) (ι := PairIndex X X'')
    PairIndex.lastSource_ne_lastTarget hjj η π
  have hπstar : star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) = 1 := by
    rw [← star_mul', π.mul_inv, star_one]
  have h_scalar : star (π : 𝔸ᶠ[E]) * (η * star (residueOverN P N (y a))) *
      (1 + neighborScale j π) = η * star (residueOverN P N (y a)) := by
    have h_res := star_indicatorOne_mul_star_residueOverN (y a)
    have h_sc := star_mul_one_add_neighborScale (isIdempotentElem_indicatorOne (P : Set _)) hjj π
    linear_combination -star (π : 𝔸ᶠ[E]) * η * (1 + neighborScale j π) * h_res +
      star (π : 𝔸ᶠ[E]) * η * star (residueOverN P N (y a)) * h_sc +
      η * star (π : 𝔸ᶠ[E]) * star (↑π⁻¹ : 𝔸ᶠ[E]) * h_res +
      η * star (residueOverN P N (y a)) * hπstar
  rw [h_col, Matrix.mulVec_smul, h_axis, smul_smul, h_scalar]
  exact congrFun (neighborTranslation_eq_smul_neighborAxis hη y a).symm b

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
  have hjj : j * star j = 0 := indicatorOne_mul_star_eq_zero_iff.2 hπ.conjPlace_notMem
  have h_sc := star_mul_one_add_neighborScale (isIdempotentElem_indicatorOne (P : Set _)) hjj π
  have h_tr := congrFun (neighborTranslation_eq_smul_neighborAxis hη y a) b
  dsimp only [Pi.smul_apply, smul_eq_mul] at h_tr
  rw [neighborMatrix_mulVec, h_tr]
  linear_combination x (PairIndex.lastSource, a) *
      neighborAxis PairIndex.lastSource PairIndex.lastTarget j η b * h_sc +
    neighborScale j π * η * x (PairIndex.lastTarget, a) *
      neighborAxis PairIndex.lastSource PairIndex.lastTarget j η b * hjj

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
    rw [← FiniteAdeleRing.natCast_apply (R := 𝓞 E), hN]
    exact hπ.valued_mul_star_of_mem hw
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
    exact mul_mem (star_mem_integralAdeles_iff.2 hπ.one_sub_indicatorOne_mul_inv_mem) h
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
  have hj2 : j * j = j := (isIdempotentElem_indicatorOne _).eq
  have h1 : j * neighborScale j π = j * ((π : 𝔸ᶠ[E]) - 1) := by
    linear_combination mul_one_add_neighborScale (isIdempotentElem_indicatorOne _) hjj π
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
  have h_mul_res (y : P → ZMod N) :
      (π : 𝔸ᶠ[E]) * residueOverN P N y ∈ integralAdeles (𝓞 E) E :=
    mul_residueOverN_mem_integralAdeles (fun w hw ↦ le_of_eq (by
      rw [← FiniteAdeleRing.natCast_apply (R := 𝓞 E), hN, hπ.valued_mul_star_of_mem hw,
        hπ.valued_of_mem w hw])) y
  have h_tr_int (i : PairIndex X X'' × X') :
      star (π : 𝔸ᶠ[E]) * neighborTranslation X X'' η y i ∈ integralAdeles (𝓞 E) E := by
    rcases i with ⟨(b | ⟨⟩) | (b | ⟨⟩), a⟩
    · simp
    · rw [neighborTranslation_apply_lastSource, mul_left_comm _ η, ← star_mul']
      exact mul_mem hη_mem (star_mem_integralAdeles_iff.2 (h_mul_res (y a)))
    · simp
    · rw [neighborTranslation_apply_lastTarget, mul_neg, ← star_mul']
      exact neg_mem (star_mem_integralAdeles_iff.2 (h_mul_res (y a)))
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
`x + neighborTranslation X X'' η y` is integral at `P ∪ conj P`, provided each `κ b` is integral at
the places of `P` and their conjugates. -/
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
    (awayLattice_le_neighborLattice hπ η κ a.2.out.property)

/-- Every element `z` of `neighborLattice` differs by an integral matrix from a unique coset
representative `neighborCosetRep (y, q)`, provided each `κ b` is integral at the places of `P` and
their conjugates. -/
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
  have h_above : e • z ∈ neighborLattice X' hπ η κ :=
    smul_mem_neighborLattice hπ η κ (indicatorOne_mem_integralAdeles S) hz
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
      rw [neighborCosetRep, smul_add, smul_neg,
        indicatorOne_smul_neighborTranslation Set.subset_union_right]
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
