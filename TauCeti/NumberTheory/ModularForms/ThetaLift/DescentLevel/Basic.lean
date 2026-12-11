/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# The level of a descent pair and its character

For a set `P` of basis indices of the definite unitary group over `ι`, chosen places `C` and
twist places `Q`, the descent level `ThetaLift.descentLevel C Q P` is the integral level whose
reductions fix the standard basis vectors indexed by `P` at the chosen places, and preserve the
span of the other basis vectors at the twist places. At a twist place the second condition is
block upper triangularity for the indicator of `P` (`ThetaLift.descentLabel P`), with the block
of `P` last. As for the last levels, a place in both `C` and `Q` carries both conditions. Given
residue characters at the twist places, the descent character `ThetaLift.descentLevelChar`
evaluates them on the determinants of the diagonal blocks indexed by `P`; taking the inverses of
the tame characters `ψ_w` gives the character `∏ ψ_w⁻¹(det j_{w,00})` of a descent pair.

For `P` the whole basis the descent level is the last level (`ThetaLift.descentLevel_univ`).

Every last level for the indicator of `P` lies in the descent level
(`ThetaLift.lastLevel_le_descentLevel`), and there the descent character is the last-level
character of the block of `P` (`ThetaLift.descentLevelChar_inclusion_lastLevel`). The descent
level is a level (`ThetaLift.isUnitaryLevel_descentLevel`), and the descent character is trivial
on any principal level divisible by the twist primes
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

/-- The indicator of a set `P` of basis indices, as a labelling of blocks with the block of `P`
last. -/
def descentLabel (P : Set ι) [DecidablePred (· ∈ P)] (i : ι) : Bool := decide (i ∈ P)

@[simp] theorem descentLabel_eq_true_iff {P : Set ι} [DecidablePred (· ∈ P)] {i : ι} :
    descentLabel P i = true ↔ i ∈ P := decide_eq_true_iff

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
          (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) (descentLabel P))

variable {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} [DecidablePred (· ∈ P)]

/-- For an integral point, membership in the descent level is a condition on the columns of `P`
of its reductions at the chosen places and on its reductions at the twist places. -/
@[simp] theorem coe_mem_descentLevel_iff {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ descentLevel C Q P ↔
      (∀ w ∈ C, ∀ j ∈ P, ∀ i, (residueProj E ι w g).val i j = (1 : Matrix ι ι _) i j) ∧
      ∀ w ∈ Q, (residueProj E ι w g).val.BlockTriangular (descentLabel P) := by
  rw [descentLevel, coe_mem_residueLevel_iff, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall, residuePi_apply]
  -- Reduce each place and its dependent subgroup together so the membership simp lemmas match.
  change ((∀ w : C, residueProj E ι w.val g ∈ columnRowFixingSubgroup _ P ∅) ∧
    ∀ w : Q, residueProj E ι w.val g ∈ blockTriangularGroup _ (descentLabel P)) ↔ _
  simp only [mem_columnRowFixingSubgroup_iff, Set.mem_empty_iff_false, false_implies,
    implies_true, and_true, mem_blockTriangularGroup_iff, Subtype.forall]

/-- Membership in the descent level is equivalent to the two conditions on the reductions of an
integral lift. -/
theorem mem_descentLevel_iff {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ descentLevel C Q P ↔ ∃ h : integralAdelicUnitaryGroup E ι,
      (h : finiteAdelicUnitaryGroup E ι) = g ∧
      (∀ w ∈ C, ∀ j ∈ P, ∀ i, (residueProj E ι w h).val i j = (1 : Matrix ι ι _) i j) ∧
      ∀ w ∈ Q, (residueProj E ι w h).val.BlockTriangular (descentLabel P) := by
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
theorem lastLevel_le_descentLevel : lastLevel C Q (descentLabel P) ≤ descentLevel C Q P := by
  intro g hg
  obtain ⟨h, rfl, hC, hQ⟩ := mem_lastLevel_iff.mp hg
  refine coe_mem_descentLevel_iff.mpr ⟨fun w hw j _ i ↦ ?_, hQ⟩
  rw [hC w hw, Units.val_one]

/-- For `P` the whole basis, the descent level is the last level: fixing every basis vector is
identity reduction. -/
theorem descentLevel_univ :
    descentLevel C Q (Set.univ : Set ι) = lastLevel C Q (descentLabel (Set.univ : Set ι)) := by
  ext g
  rw [mem_descentLevel_iff, mem_lastLevel_iff]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall₂_congr fun w _ ↦ ⟨fun hw ↦ Units.ext (Matrix.ext fun i j ↦ ?_), fun hw j _ i ↦ ?_⟩
  · rw [Units.val_one]
    exact hw j trivial i
  · rw [hw, Units.val_one]

/-- At a twist place, the reduction of a point of the descent level is block upper triangular
for the indicator of `P`. -/
def descentLevelResidue (w : Q) :
    descentLevel C Q P →* blockTriangularGroup (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E)) (descentLabel P) :=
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
evaluated on the determinant of the diagonal block indexed by `P`. Taking `χ w` to be the inverse
of the tame character `ψ_w` gives the character `∏ ψ_w⁻¹(det j_{w,00})` of a descent pair. -/
def descentLevelChar {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    descentLevel C Q P →* A :=
  ∏ w : Q, (BlockTriangularGroup.detProdCharOn (descentLabel P) {true} fun _ ↦ χ w).comp
    (descentLevelResidue w)

/-- The value of the descent character is a product over the twist places. -/
@[simp] theorem descentLevelChar_apply {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : descentLevel C Q P) :
    descentLevelChar χ g = ∏ w : Q, χ w (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock (descentLabel P) true (descentLevelResidue w g))) := by
  simp only [descentLevelChar, MonoidHom.finsetProd_apply, MonoidHom.comp_apply,
    BlockTriangularGroup.detProdCharOn_apply, Finset.univ_unique, Finset.prod_singleton]
  -- the element of the singleton `{true}` is `true`
  rfl

/-- On the last level for the indicator of `P`, the descent character is the last-level
character of the block of `P`. -/
theorem descentLevelChar_inclusion_lastLevel {A : Type*} [CommMonoid A]
    (χ : ∀ w : Q, (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : lastLevel C Q (descentLabel P)) :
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
    rfl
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
