/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ColumnRowFixing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ResidueLevel.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character

/-!
# The last level and its character for a theta-lift chain

On the final definite unitary group, impose identity reduction at the chosen places and
block upper triangular reduction at the twist places. The character is the product of the
residue characters of the diagonal block determinants. Only the newly added blocks enter
this product: supply them as a finite set, omitting the initial block. The character is
trivial on the principal level of the product of all the chosen and twist primes.
At a chosen place the last level lies in the residue level of that place with trivial residue
(`TauCeti.ThetaLift.lastLevel_le_residueLevel_of_mem`).

Both are stated for a more general level, `ThetaLift.columnFixingLevel C Q P b`: at the chosen
places the reductions need only fix the standard basis vectors indexed by a set `P`. The last
level is the case where `P` is the whole basis, and the level of a descent pair is the case
where `b` is the indicator of `P`.

The level and character follow `New.Data.lastLevel` and `New.Data.lastLevelChar` in
`grh/src/New/UpperBound/Objects/RowChain.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/UpperBound/Objects/RowChain.lean
-/

public noncomputable section

open IsDedekindDomain Matrix NumberField
open TauCeti.integralAdelicUnitaryGroup (residuePi residuePi_apply residueProj)

namespace TauCeti.ThetaLift

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι β : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β]

/-! ### Fixing columns at the chosen places -/

/-- The places of `columnFixingLevel C Q P b`: the chosen places `C` and the twist places `Q`,
as a family indexed by `C ⊕ Q`. -/
@[expose] def columnFixingPlaces (C Q : Finset (HeightOneSpectrum (𝓞 E))) :
    C ⊕ Q → HeightOneSpectrum (𝓞 E) :=
  Sum.elim (fun w : C ↦ w.val) (fun w : Q ↦ w.val)

omit [NumberField E] [IsCMField E] in
@[simp] theorem columnFixingPlaces_inl {C Q : Finset (HeightOneSpectrum (𝓞 E))} (w : C) :
    columnFixingPlaces C Q (.inl w) = w.val :=
  (rfl)

omit [NumberField E] [IsCMField E] in
@[simp] theorem columnFixingPlaces_inr {C Q : Finset (HeightOneSpectrum (𝓞 E))} (w : Q) :
    columnFixingPlaces C Q (.inr w) = w.val :=
  (rfl)

omit [NumberField E] [IsCMField E] in
/-- For disjoint chosen and twist places, the places of `columnFixingLevel` are pairwise
distinct. -/
theorem columnFixingPlaces_injective {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    (h : Disjoint C Q) : Function.Injective (columnFixingPlaces C Q) :=
  Subtype.val_injective.sumElim Subtype.val_injective fun a b hab ↦
    Finset.disjoint_left.mp h a.property (hab ▸ b.property)

/-- The subgroup of the residue groups at `columnFixingPlaces C Q` of the families that fix the
standard basis vectors indexed by `P` at the chosen places and are block upper triangular for `b`
at the twist places. -/
def columnFixingResidueSubgroup (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι)
    (b : ι → β) : Subgroup (∀ i, GL ι (IsLocalRing.ResidueField
      ((columnFixingPlaces C Q i).adicCompletionIntegers E))) :=
  Subgroup.pi Set.univ fun
    | .inl w => columnRowFixingSubgroup
        (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) P ∅
    | .inr w =>
      blockTriangularGroup (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)) b

omit [IsCMField E] in
/-- Membership in `columnFixingResidueSubgroup`, place by place. -/
@[simp] theorem mem_columnFixingResidueSubgroup_iff {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    {P : Set ι} {b : ι → β} {h : ∀ i, GL ι (IsLocalRing.ResidueField
      ((columnFixingPlaces C Q i).adicCompletionIntegers E))} :
    h ∈ columnFixingResidueSubgroup C Q P b ↔
      (∀ w : C, h (.inl w) ∈ columnRowFixingSubgroup _ P ∅) ∧
        ∀ w : Q, h (.inr w) ∈ blockTriangularGroup _ b := by
  rw [columnFixingResidueSubgroup, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall]
  -- The places `columnFixingPlaces C Q (.inl w)` and `w.val` agree by definition.
  exact Iff.rfl

/-- The level of integral points whose reductions fix the standard basis vectors indexed by `P`
at the chosen places `C` and are block upper triangular for `b` at the twist places `Q`. -/
def columnFixingLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι) (b : ι → β) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  residueLevel E ι (columnFixingPlaces C Q) (columnFixingResidueSubgroup C Q P b)

/-- `columnFixingLevel C Q P b` is the residue level of `columnFixingResidueSubgroup C Q P b` at
the places `columnFixingPlaces C Q`. -/
theorem columnFixingLevel_eq_residueLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι)
    (b : ι → β) : columnFixingLevel C Q P b =
      residueLevel E ι (columnFixingPlaces C Q) (columnFixingResidueSubgroup C Q P b) :=
  (rfl)

/-- For an integral point, no choice of a lift to integral coordinates is needed to test
membership in the level. -/
@[simp] theorem coe_mem_columnFixingLevel_iff {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    {P : Set ι} {b : ι → β} {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ columnFixingLevel C Q P b ↔
      (∀ w ∈ C, residueProj E ι w g ∈ columnRowFixingSubgroup _ P ∅) ∧
      ∀ w ∈ Q, (residueProj E ι w g).val.BlockTriangular b := by
  rw [columnFixingLevel, coe_mem_residueLevel_iff, columnFixingResidueSubgroup, Subgroup.mem_pi]
  simp only [Set.mem_univ, true_implies, Sum.forall, residuePi_apply]
  -- Reduce each place and its dependent subgroup together so the membership simp lemmas match.
  change ((∀ w : C, residueProj E ι w.val g ∈ columnRowFixingSubgroup _ P ∅) ∧
    ∀ w : Q, residueProj E ι w.val g ∈ blockTriangularGroup _ b) ↔ _
  simp only [mem_blockTriangularGroup_iff, Subtype.forall]

/-- Membership in the level is equivalent to the two conditions on the reductions of an
integral lift. -/
theorem mem_columnFixingLevel_iff {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι}
    {b : ι → β} {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ columnFixingLevel C Q P b ↔ ∃ h : integralAdelicUnitaryGroup E ι,
      (h : finiteAdelicUnitaryGroup E ι) = g ∧
      (∀ w ∈ C, residueProj E ι w h ∈ columnRowFixingSubgroup _ P ∅) ∧
      ∀ w ∈ Q, (residueProj E ι w h).val.BlockTriangular b := by
  constructor
  · intro hg
    obtain ⟨hg₀, _⟩ := mem_residueLevel_iff.mp (by simpa only [columnFixingLevel] using hg)
    exact ⟨⟨g, hg₀⟩, rfl, coe_mem_columnFixingLevel_iff.mp hg⟩
  · rintro ⟨h, rfl, hC, hQ⟩
    exact coe_mem_columnFixingLevel_iff.mpr ⟨hC, hQ⟩

/-- Fixing more columns at the chosen places gives a smaller level. -/
theorem columnFixingLevel_anti {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P P' : Set ι}
    (b : ι → β) (hP : P ⊆ P') : columnFixingLevel C Q P' b ≤ columnFixingLevel C Q P b := by
  apply residueLevel_mono
  intro x hx
  rw [columnFixingResidueSubgroup, Subgroup.mem_pi] at hx ⊢
  rintro (w | w) hw
  · exact columnRowFixingSubgroup_le hP le_rfl (hx (.inl w) hw)
  · exact hx (.inr w) hw

/-- Any principal level divisible by each chosen and twist prime is contained in the level. -/
theorem principalUnitaryLevel_le_columnFixingLevel {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    (P : Set ι) (b : ι → β) {N : Ideal (𝓞 E)} (hC : ∀ w ∈ C, N ≤ w.asIdeal)
    (hQ : ∀ w ∈ Q, N ≤ w.asIdeal) : principalUnitaryLevel E ι N ≤ columnFixingLevel C Q P b := by
  rw [columnFixingLevel]
  exact principalUnitaryLevel_le_residueLevel fun
    | .inl w => hC w.val w.property
    | .inr w => hQ w.val w.property

/-- The level is an open subgroup of the integral adelic unitary group. -/
theorem isUnitaryLevel_columnFixingLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (P : Set ι)
    (b : ι → β) : IsUnitaryLevel (columnFixingLevel C Q P b) := by
  rw [columnFixingLevel]
  exact isUnitaryLevel_residueLevel (Set.finite_range _)

/-- At a twist place, reduction of a point of the level lands in the block upper triangular
subgroup. -/
def columnFixingLevelResidue {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} {b : ι → β}
    (w : Q) : columnFixingLevel C Q P b →* blockTriangularGroup (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E)) b :=
  ((residueProj E ι w.val).comp (Subgroup.inclusion
    (isUnitaryLevel_columnFixingLevel C Q P b).le_integralAdelicUnitaryGroup)).codRestrict _
      fun g ↦ mem_blockTriangularGroup_iff.mpr
        ((coe_mem_columnFixingLevel_iff.mp g.property).2 w.val w.property)

/-- The underlying general linear matrix is the ordinary residue matrix at the twist place. -/
@[simp] theorem coe_columnFixingLevelResidue_apply {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    {P : Set ι} {b : ι → β} (w : Q) (g : columnFixingLevel C Q P b) :
    (columnFixingLevelResidue w g : GL ι _) = residueProj E ι w.val
      (Subgroup.inclusion (isUnitaryLevel_columnFixingLevel C Q P b).le_integralAdelicUnitaryGroup
        g) :=
  (rfl)

/-- The character of the level evaluates the supplied residue characters on the diagonal block
unit determinants at the twist places. Only blocks in `s` are used. -/
def columnFixingLevelChar {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    columnFixingLevel C Q P b →* A :=
  ∏ w : Q, (BlockTriangularGroup.detProdCharOn b s (χ w)).comp (columnFixingLevelResidue w)

/-- The value of the character is a product over the twist places and selected blocks. -/
@[simp] theorem columnFixingLevelChar_apply {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : columnFixingLevel C Q P b) :
    columnFixingLevelChar s χ g = ∏ w : Q, ∏ a : s, χ w a (GeneralLinearGroup.det
      (BlockTriangularGroup.diagBlock b a.val (columnFixingLevelResidue w g))) := by
  simp only [columnFixingLevelChar, prod_apply, MonoidHom.comp_apply,
    BlockTriangularGroup.detProdCharOn_apply]

/-- A point of the level that is principal at every twist prime has character value one. -/
theorem columnFixingLevelChar_eq_one_of_mem_principalUnitaryLevel {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    {N : Ideal (𝓞 E)} (hN : ∀ w ∈ Q, N ≤ w.asIdeal) (g : columnFixingLevel C Q P b)
    (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ principalUnitaryLevel E ι N) :
    columnFixingLevelChar s χ g = 1 := by
  have hgQ : (g : finiteAdelicUnitaryGroup E ι) ∈
      residueLevel E ι (fun w : Q ↦ w.val) ⊥ :=
    principalUnitaryLevel_le_residueLevel (w := fun w : Q ↦ w.val)
      (fun w ↦ hN w.val w.property) hg
  have hred : residuePi E ι (fun w : Q ↦ w.val) (Subgroup.inclusion
      (isUnitaryLevel_columnFixingLevel C Q P b).le_integralAdelicUnitaryGroup g) ∈
        (⊥ : Subgroup _) :=
    coe_mem_residueLevel_iff.mp (by simpa only [Subgroup.coe_inclusion] using hgQ)
  have hw (w : Q) : columnFixingLevelResidue w g = 1 := by
    apply Subtype.ext
    rw [coe_columnFixingLevelResidue_apply, OneMemClass.coe_one]
    simpa only [residuePi_apply, Pi.one_apply] using congrFun (Subgroup.mem_bot.mp hred) w
  simp [hw]

/-! ### The last level -/

/-- The last level in a theta-lift chain. Its points are integral, with identity reduction
at the chosen places `C` and block upper triangular reduction for `b` at the twist places `Q`:
the level fixing every standard basis vector at the chosen places. -/
def lastLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (b : ι → β) :
    Subgroup (finiteAdelicUnitaryGroup E ι) :=
  columnFixingLevel C Q Set.univ b

/-- The last level is the column-fixing level for the whole basis. -/
theorem lastLevel_eq_columnFixingLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (b : ι → β) :
    lastLevel C Q b = columnFixingLevel C Q Set.univ b := by
  rw [lastLevel]

/-- For an integral point, no choice of a lift to integral coordinates is needed to test
membership in the last level. -/
@[simp] theorem coe_mem_lastLevel_iff {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β}
    {g : integralAdelicUnitaryGroup E ι} :
    (g : finiteAdelicUnitaryGroup E ι) ∈ lastLevel C Q b ↔
      (∀ w ∈ C, residueProj E ι w g = 1) ∧
      ∀ w ∈ Q, (residueProj E ι w g).val.BlockTriangular b := by
  simp only [lastLevel, coe_mem_columnFixingLevel_iff, columnRowFixingSubgroup_univ_left,
    Subgroup.mem_bot]

/-- Membership in the last level is equivalent to the two conditions on the reductions of the
integral point. -/
theorem mem_lastLevel_iff {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β}
    {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ lastLevel C Q b ↔ ∃ h : integralAdelicUnitaryGroup E ι,
      (h : finiteAdelicUnitaryGroup E ι) = g ∧ (∀ w ∈ C, residueProj E ι w h = 1) ∧
      ∀ w ∈ Q, (residueProj E ι w h).val.BlockTriangular b := by
  simp only [lastLevel, mem_columnFixingLevel_iff, columnRowFixingSubgroup_univ_left,
    Subgroup.mem_bot]

/-- At a chosen place `w ∈ C`, the last level lies in the residue level of `w` with trivial
residue: its points reduce to `1` at `w`. -/
theorem lastLevel_le_residueLevel_of_mem {C Q : Finset (HeightOneSpectrum (𝓞 E))} (b : ι → β)
    {w : HeightOneSpectrum (𝓞 E)} (hw : w ∈ C) :
    lastLevel C Q b ≤ residueLevel E ι (fun _ : Unit ↦ w) ⊥ := fun g hg ↦ by
  obtain ⟨h, rfl, hC, -⟩ := mem_lastLevel_iff.1 hg
  refine coe_mem_residueLevel_iff.2 (Subgroup.mem_bot.2 (funext fun _ ↦ ?_))
  rw [integralAdelicUnitaryGroup.residuePi_apply, Pi.one_apply]
  exact hC w hw

/-- Any principal level divisible by each chosen and twist prime is contained in the last level. -/
theorem principalUnitaryLevel_le_lastLevel {C Q : Finset (HeightOneSpectrum (𝓞 E))}
    (b : ι → β) {N : Ideal (𝓞 E)} (hC : ∀ w ∈ C, N ≤ w.asIdeal)
    (hQ : ∀ w ∈ Q, N ≤ w.asIdeal) : principalUnitaryLevel E ι N ≤ lastLevel C Q b :=
  principalUnitaryLevel_le_columnFixingLevel _ b hC hQ

/-- The last level is an open subgroup of the integral adelic unitary group. -/
theorem isUnitaryLevel_lastLevel (C Q : Finset (HeightOneSpectrum (𝓞 E))) (b : ι → β) :
    IsUnitaryLevel (lastLevel C Q b) :=
  isUnitaryLevel_columnFixingLevel C Q _ b

/-- Every column-fixing level contains the last level. -/
theorem lastLevel_le_columnFixingLevel {C Q : Finset (HeightOneSpectrum (𝓞 E))} (P : Set ι)
    (b : ι → β) : lastLevel C Q b ≤ columnFixingLevel C Q P b :=
  columnFixingLevel_anti b (Set.subset_univ P)

/-- At a twist place, reduction of a last-level point lands in the block upper triangular
subgroup. -/
def lastLevelResidue {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} (w : Q) :
    lastLevel C Q b →* blockTriangularGroup (IsLocalRing.ResidueField
      (w.val.adicCompletionIntegers E)) b :=
  columnFixingLevelResidue w

/-- The underlying general linear matrix is the ordinary residue matrix at the twist place. -/
@[simp] theorem coe_lastLevelResidue_apply {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β}
    (w : Q) (g : lastLevel C Q b) : (lastLevelResidue w g : GL ι _) =
      residueProj E ι w.val
        (Subgroup.inclusion (isUnitaryLevel_lastLevel C Q b).le_integralAdelicUnitaryGroup g) :=
  (rfl)

/-- The last-level character evaluates the supplied residue characters on the diagonal block
unit determinants. Only blocks in `s` are used. Chosen places can be omitted from the product
because their reductions are the identity. -/
def lastLevelChar {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    lastLevel C Q b →* A :=
  columnFixingLevelChar s χ

/-- The value of the last-level character is a product over the twist places and selected blocks. -/
@[simp] theorem lastLevelChar_apply {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : lastLevel C Q b) :
    lastLevelChar s χ g = ∏ w : Q, ∏ a : s, χ w a
      (GeneralLinearGroup.det (BlockTriangularGroup.diagBlock b a.val (lastLevelResidue w g))) :=
  columnFixingLevelChar_apply s χ g

/-- On the last level, the character of a column-fixing level is the last-level character. -/
theorem columnFixingLevelChar_inclusion_lastLevel {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {P : Set ι} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (g : lastLevel C Q b) :
    columnFixingLevelChar s χ (Subgroup.inclusion (lastLevel_le_columnFixingLevel P b) g) =
      lastLevelChar s χ g := by
  simp only [columnFixingLevelChar_apply, lastLevelChar_apply]
  -- both residues are the reduction of the same integral point
  rfl

/-- With no twist places, the last-level character is trivial. -/
@[simp] theorem lastLevelChar_empty_twist {A : Type*} [CommMonoid A]
    {C : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} (s : Finset β)
    (χ : ∀ w : (∅ : Finset (HeightOneSpectrum (𝓞 E))),
      s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A) :
    lastLevelChar (C := C) (b := b) s χ = 1 := by
  ext g
  simp

/-- A last-level point that is principal at every twist prime has character value one. -/
theorem lastLevelChar_eq_one_of_mem_principalUnitaryLevel {A : Type*} [CommMonoid A]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} {b : ι → β} (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    {N : Ideal (𝓞 E)} (hN : ∀ w ∈ Q, N ≤ w.asIdeal) (g : lastLevel C Q b)
    (hg : (g : finiteAdelicUnitaryGroup E ι) ∈ principalUnitaryLevel E ι N) :
    lastLevelChar s χ g = 1 :=
  columnFixingLevelChar_eq_one_of_mem_principalUnitaryLevel s χ hN g hg

private theorem reindexEquiv_mem_lastLevel {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} (e : ι ≃ κ) (b : κ → β)
    {k : finiteAdelicUnitaryGroup E ι} (hk : k ∈ lastLevel C Q (b ∘ e)) :
    finiteAdelicUnitaryGroup.reindexEquiv E e k ∈ lastLevel C Q b := by
  obtain ⟨h, hh, hC, hQ⟩ := mem_lastLevel_iff.1 hk
  have hmem : finiteAdelicUnitaryGroup.reindexEquiv E e h.val ∈
      integralAdelicUnitaryGroup E κ :=
    (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e).2 h.prop
  refine mem_lastLevel_iff.2 ⟨⟨_, hmem⟩, by simp [hh], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [integralAdelicUnitaryGroup.residueProj_reindexEquiv, hC w hw, map_one]
  · rw [integralAdelicUnitaryGroup.residueProj_reindexEquiv]
    have hsub : ((residueProj E ι w h).val.submatrix e.symm e.symm).BlockTriangular
        ((b ∘ e) ∘ e.symm) := (hQ w hw).submatrix
    simpa [Equiv.coe_reindexGL, Function.comp_assoc] using hsub

/-- Reindexing along `e.symm` identifies the last level for `b` with that for `b ∘ e.symm`. -/
@[simp] theorem reindexEquiv_symm_mem_lastLevel_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} (e : ι ≃ κ) (b : ι → β)
    {k : finiteAdelicUnitaryGroup E κ} :
    (finiteAdelicUnitaryGroup.reindexEquiv E e).symm k ∈ lastLevel C Q b ↔
      k ∈ lastLevel C Q (b ∘ e.symm) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hcomp : (b ∘ e.symm) ∘ e = b := by ext i; simp
    have h := reindexEquiv_mem_lastLevel e (b ∘ e.symm) (hcomp.symm ▸ hk)
    simpa using h
  · rw [finiteAdelicUnitaryGroup.reindexEquiv_symm]
    exact reindexEquiv_mem_lastLevel e.symm b hk

private theorem coe_lastLevelResidue_reindexEquiv_symm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {C Q : Finset (HeightOneSpectrum (𝓞 E))} (e : ι ≃ κ) (b : ι → β) (w : Q)
    (k : lastLevel C Q (b ∘ e.symm)) :
    ((lastLevelResidue w ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k.val,
        (reindexEquiv_symm_mem_lastLevel_iff e b).2 k.prop⟩).val.val : Matrix ι ι _) =
      ((lastLevelResidue w k).val.val : Matrix κ κ _).submatrix e e := by
  set h : integralAdelicUnitaryGroup E κ :=
    Subgroup.inclusion (isUnitaryLevel_lastLevel C Q (b ∘ e.symm)).le_integralAdelicUnitaryGroup k
  have hmem : finiteAdelicUnitaryGroup.reindexEquiv E e.symm h.val ∈
      integralAdelicUnitaryGroup E ι :=
    (finiteAdelicUnitaryGroup.reindexEquiv_mem_integralAdelicUnitaryGroup_iff e.symm).2 h.prop
  have h1 : (lastLevelResidue w ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k.val,
        (reindexEquiv_symm_mem_lastLevel_iff e b).2 k.prop⟩ : GL ι _) =
      residueProj E ι w.val ⟨finiteAdelicUnitaryGroup.reindexEquiv E e.symm h.val, hmem⟩ := by
    rw [coe_lastLevelResidue_apply]
    congr 1
    apply Subtype.ext
    simp [h, finiteAdelicUnitaryGroup.reindexEquiv_symm]
  have h12 := congrArg Units.val
    (h1.trans (integralAdelicUnitaryGroup.residueProj_reindexEquiv e.symm w.val h))
  simpa [h, coe_lastLevelResidue_apply, Equiv.coe_reindexGL] using h12

/-- Reindexing along `e.symm` preserves the last-level character. -/
theorem lastLevelChar_reindexEquiv_symm {A : Type*} [CommMonoid A] {κ : Type*} [Fintype κ]
    [DecidableEq κ] {C Q : Finset (HeightOneSpectrum (𝓞 E))} (e : ι ≃ κ) (b : ι → β)
    (s : Finset β)
    (χ : ∀ w : Q, s → (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))ˣ →* A)
    (k : lastLevel C Q (b ∘ e.symm)) :
    lastLevelChar s χ ⟨(finiteAdelicUnitaryGroup.reindexEquiv E e).symm k.val,
        (reindexEquiv_symm_mem_lastLevel_iff e b).2 k.prop⟩ =
      lastLevelChar s χ k := by
  simp only [lastLevelChar_apply]
  refine Finset.prod_congr rfl fun w _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  congr 1
  apply Units.ext
  simp only [GeneralLinearGroup.val_det_apply, BlockTriangularGroup.coe_diagBlock,
    coe_lastLevelResidue_reindexEquiv_symm]
  have hdet := Matrix.det_reindex_self
    (Equiv.subtypeEquivOfSubtype' (p := fun i ↦ b i = a.val) e).symm
    (((lastLevelResidue w k).val.val : Matrix κ κ _).toSquareBlock (b ∘ e.symm) a.val)
  rw [Matrix.reindex_apply] at hdet
  exact hdet

end TauCeti.ThetaLift
