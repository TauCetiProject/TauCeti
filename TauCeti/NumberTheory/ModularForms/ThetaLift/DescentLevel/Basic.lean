/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic

/-!
# The level of a descent pair and its character

For a set `P` of basis indices of the definite unitary group over `ι`, chosen places `C` and
twist places `Q`, the descent level `ThetaLift.descentLevel C Q P` is the integral level whose
reductions fix the standard basis vectors indexed by `P` at the chosen places, and preserve the
span of the other basis vectors at the twist places. At a twist place the second condition is
block upper triangularity for the indicator of `P` (`ThetaLift.descentBlock P`), with the block
of `P` last. Given residue characters at the twist places, the descent character
`ThetaLift.descentLevelChar` evaluates them on the determinants of the diagonal blocks indexed
by `P`.

Every last level for the indicator of `P` lies in the descent level
(`ThetaLift.lastLevel_le_descentLevel`), and there the descent character is the last-level
character of the block of `P` (`ThetaLift.descentLevelChar_inclusion`). The descent level is a
level (`ThetaLift.isUnitaryLevel_descentLevel`), and the descent character is trivial on any
principal level divisible by the twist primes
(`ThetaLift.descentLevelChar_eq_one_of_mem_principalUnitaryLevel`).

The level and character follow `New.descentResidueLevel`, `New.DescentPair.levelGroup`,
`New.DescentPair.residueLevelChar` and `New.DescentPair.levelChar` in
`grh/src/New/UpperBound/Objects/AuxiliaryPair.lean` of [lsernau/grh-lean][short-proof], with the
image of the embedding of a smaller space generalized to any set `P` of basis indices.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/AuxiliaryPair.lean
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open TauCeti.integralAdelicUnitaryGroup (residuePi residuePi_apply residueProj)

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*}

/-- The indicator of a set `P` of basis indices, as a block labelling with the block of `P`
last. -/
def descentBlock (P : Set ι) [DecidablePred (· ∈ P)] (i : ι) : Bool := decide (i ∈ P)

@[simp] theorem descentBlock_eq_true_iff {P : Set ι} [DecidablePred (· ∈ P)] {i : ι} :
    descentBlock P i = true ↔ i ∈ P := decide_eq_true_iff

variable [Fintype ι] [DecidableEq ι]

/-- The descent level. Its points are integral, their reductions fix the standard basis vectors
indexed by `P` at the chosen places `C`, and preserve the span of the other standard basis
vectors at the twist places `Q`. -/
def descentLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι) [DecidablePred (· ∈ P)] :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  residueLevel E ι (Sum.elim (fun w : C ↦ w.val) (fun w : Q ↦ w.val))
    (Subgroup.pi Set.univ fun
      | .inl w => columnRowFixingSubgroup
          (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) P ∅
      | .inr w => blockTriangularGroup
          (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (descentBlock P))

variable {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} [DecidablePred (· ∈ P)]

/-- For an integral point, membership in the descent level is a condition on the columns of `P`
of its reductions at the chosen places and on its reductions at the twist places. -/
@[simp] theorem coe_mem_descentLevel_iff {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ descentLevel C Q P ↔
      (∀ w ∈ C, ∀ j ∈ P, ∀ i, (residueProj E ι w g).val i j = (1 : Matrix ι ι _) i j) ∧
      ∀ w ∈ Q, (residueProj E ι w g).val.BlockTriangular (descentBlock P) := by
  rw [descentLevel, coe_mem_residueLevel_iff, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall, residuePi_apply]
  -- Reduce each place and its dependent subgroup together so the membership simp lemmas match.
  change ((∀ w : C, residueProj E ι w.val g ∈ columnRowFixingSubgroup _ P ∅) ∧
    ∀ w : Q, residueProj E ι w.val g ∈ blockTriangularGroup _ (descentBlock P)) ↔ _
  simp only [mem_columnRowFixingSubgroup_iff, Set.mem_empty_iff_false, false_implies,
    implies_true, and_true, mem_blockTriangularGroup_iff, Subtype.forall]

/-- Membership in the descent level is equivalent to the two conditions on the reductions of an
integral lift. -/
theorem mem_descentLevel_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ descentLevel C Q P ↔ ∃ h : integralAdelicUnitaryGroup E ι,
      (h : finiteAdelicUnitaryGroup E ι) = g ∧
      (∀ w ∈ C, ∀ j ∈ P, ∀ i, (residueProj E ι w h).val i j = (1 : Matrix ι ι _) i j) ∧
      ∀ w ∈ Q, (residueProj E ι w h).val.BlockTriangular (descentBlock P) := by
  constructor
  · intro hg
    obtain ⟨hg₀, _⟩ := mem_residueLevel_iff.mp (by simpa only [descentLevel] using hg)
    exact ⟨⟨g, hg₀⟩, rfl, coe_mem_descentLevel_iff.mp hg⟩
  · rintro ⟨h, rfl, hC, hQ⟩
    exact coe_mem_descentLevel_iff.mpr ⟨hC, hQ⟩

/-- Any principal level divisible by each chosen and twist prime lies in the descent level. -/
theorem principalUnitaryLevel_le_descentLevel {N : Ideal (𝓞 E)} (hC : ∀ w ∈ C, N ≤ w.asIdeal)
    (hQ : ∀ w ∈ Q, N ≤ w.asIdeal) : principalUnitaryLevel E ι N ≤ descentLevel C Q P := by
  rw [descentLevel]
  exact principalUnitaryLevel_le_residueLevel fun
    | .inl w => hC w.val w.property
    | .inr w => hQ w.val w.property

/-- The descent level is an open subgroup of the integral adelic unitary group. -/
theorem isUnitaryLevel_descentLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι)
    [DecidablePred (· ∈ P)] : IsUnitaryLevel (descentLevel C Q P) := by
  rw [descentLevel]
  exact isUnitaryLevel_residueLevel (Set.finite_range _)

/-- The last level for the indicator of `P` lies in the descent level: identity reduction fixes
the basis vectors of `P`. -/
theorem lastLevel_le_descentLevel : lastLevel C Q (descentBlock P) ≤ descentLevel C Q P := by
  intro g hg
  obtain ⟨h, rfl, hC, hQ⟩ := mem_lastLevel_iff.mp hg
  refine coe_mem_descentLevel_iff.mpr ⟨fun w hw j _ i ↦ ?_, hQ⟩
  rw [hC w hw, Units.val_one]

/-- At a twist place, the reduction of a point of the descent level is block upper triangular
for the indicator of `P`. -/
def descentLevelResidue (w : Q) :
    descentLevel C Q P →* blockTriangularGroup (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E)) (descentBlock P) :=
  ((residueProj E ι w.val).comp (Subgroup.inclusion
    (isUnitaryLevel_descentLevel C Q P).le_integralAdelicUnitaryGroup)).codRestrict _ fun g ↦
      mem_blockTriangularGroup_iff.mpr
        ((coe_mem_descentLevel_iff.mp g.property).2 w.val w.property)

/-- The underlying general linear matrix is the ordinary residue matrix at the twist place. -/
@[simp] theorem coe_descentLevelResidue_apply (w : Q) (g : descentLevel C Q P) :
    (descentLevelResidue w g : GL ι _) =
      residueProj E ι w.val
        (Subgroup.inclusion (isUnitaryLevel_descentLevel C Q P).le_integralAdelicUnitaryGroup g) :=
  (rfl)

/-- The descent character: the product over the twist places of the given residue characters
evaluated on the determinant of the diagonal block indexed by `P`. -/
def descentLevelChar {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    descentLevel C Q P →* A :=
  ∏ w : Q, (χ w).comp (GeneralLinearGroup.det.comp
    ((BlockTriangularGroup.diagBlock (descentBlock P) true).comp (descentLevelResidue w)))

/-- The value of the descent character is a product over the twist places. -/
@[simp] theorem descentLevelChar_apply {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : descentLevel C Q P) :
    descentLevelChar χ g = ∏ w : Q, χ w (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentBlock P) true (descentLevelResidue w g))) := by
  simp only [descentLevelChar, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]

/-- On the last level for the indicator of `P`, the descent character is the last-level
character of the block of `P`. -/
theorem descentLevelChar_inclusion {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : lastLevel C Q (descentBlock P)) :
    descentLevelChar χ (Subgroup.inclusion lastLevel_le_descentLevel g) =
      lastLevelChar {true} (fun w _ ↦ χ w) g := by
  simp only [descentLevelChar_apply, lastLevelChar_apply, Finset.univ_unique,
    Finset.prod_singleton]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have h : descentLevelResidue w (Subgroup.inclusion lastLevel_le_descentLevel g) =
      lastLevelResidue w g := by
    apply Subtype.ext
    rw [coe_descentLevelResidue_apply, coe_lastLevelResidue_apply]
    -- both are the reduction of the same integral point
    congr 1
  rw [h]
  -- the element of the singleton `{true}` is `true`
  rfl

/-- A point of the descent level that is principal at every twist prime has descent character
value one. -/
theorem descentLevelChar_eq_one_of_mem_principalUnitaryLevel {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    {N : Ideal (𝓞 E)} (hN : ∀ w ∈ Q, N ≤ w.asIdeal) (g : descentLevel C Q P)
    (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ principalUnitaryLevel E ι N) :
    descentLevelChar χ g = 1 := by
  have hgQ : (g : finiteAdelicUnitaryGroup E ι) ∈ residueLevel E ι (fun w : Q ↦ w.val) ⊥ :=
    principalUnitaryLevel_le_residueLevel (w := fun w : Q ↦ w.val)
      (fun w ↦ hN w.val w.property) hg
  have hred : residuePi E ι (fun w : Q ↦ w.val)
      (Subgroup.inclusion (isUnitaryLevel_descentLevel C Q P).le_integralAdelicUnitaryGroup g) ∈
        (⊥ : Subgroup _) :=
    coe_mem_residueLevel_iff.mp (by simpa only [Subgroup.coe_inclusion] using hgQ)
  have hw (w : Q) : descentLevelResidue w g = 1 := by
    apply Subtype.ext
    rw [coe_descentLevelResidue_apply, OneMemClass.coe_one]
    simpa only [residuePi_apply, Pi.one_apply] using congrFun (Subgroup.mem_bot.mp hred) w
  simp [hw]

end TauCeti.ThetaLift
