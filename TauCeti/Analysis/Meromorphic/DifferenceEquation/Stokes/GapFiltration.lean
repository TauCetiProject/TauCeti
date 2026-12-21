/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.Algebra.Category.Grp.Limits

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockEquation
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Horizontal
public import TauCeti.CategoryTheory.Sites.AbelianSheafToGrpSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Connecting
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ExactSequence
public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
import Mathlib.CategoryTheory.Sites.LocallyInjective
import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Gram

/-!
# The gap filtration of the integral-slope q-Stokes sheaf

For an integral slope labelling `μ : ι → ℤ` and a model `B : ℂ → Matrix ι ι ℂ`, the group
`StokesSection μ B U` carries a descending finite central filtration by normal subgroups
`StokesSection.gapSubgroup μ B U d` of sections agreeing with `1` below slope gap `d`.

* Commutators add positive gap bounds (`StokesSection.commutator_mem_gapSubgroup`), and the
  filtration is trivial for `d > 2 * ∑ i, |μ i|` (`StokesSection.gapSubgroup_eq_bot_of_lt`).
* For `d > 0` and `B` block diagonal for `μ` on `ℂˣ`, `stokesFiltrationSheaf q μ B d` maps
  onto `stokesGapSheaf q μ B d` with kernel `stokesFiltrationSheaf q μ B (d + 1)`
  (`isGroupExtension_stokesFiltrationIncl_stokesFiltrationToGap`). Over an open on which `B` is
  block diagonal,
  `StokesGapSection.blockEquiv` identifies the section space with a product of Hom-block spaces
  by a complex-linear equivalence.
  The isomorphism `stokesGapSheafIsoBlocks` assembles these splittings over all opens.
  Global sections of each positive gap lift by adding the identity, so passage from the next
  step detects trivial torsors (`nonabelianH1_map_stokesFiltrationIncl_eq_one_iff`).
* For `B(z) = scaleRowsBySlopeEval μ C.val z` with `C ∈ leviSubgroup μ ℂ` and `‖q‖ ≤ 1`,
  positive-gap global sections vanish (`subsingleton_stokesGapSection_top`), hence so do global
  sections of every filtration step (`subsingleton_gapSubgroup_top`) and of the full Stokes
  sheaf (`subsingleton_stokesSection_top`).

Here `Λ` denotes `stokesSheaf q μ B`, `Λ_d` denotes `stokesFiltrationSheaf q μ B d`, and
`𝒢_d` denotes `stokesGapSheaf q μ B d`. The first filtration step `Λ_1` identifies with `Λ`.

## References

* J.-P. Ramis, J. Sauloy, C. Zhang, *Local analytic classification of q-difference equations*,
  Astérisque **355** (2013), §4.4 and §§6.2–6.3.
* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679, §3.2.2.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Matrix
open TopologicalSpace.Opens (stokesDomain isOpen_stokesDomain)
open scoped commutatorElement

namespace TauCeti

open Units

variable {ι : Type*} [Fintype ι] {q : ℂˣ} {U V : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

/-! ### Section 1: Gap filtration subgroups and subsheaves -/

section Filtration

variable [DecidableEq ι]

namespace StokesSection

variable (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)

/-- The subgroup of Stokes sections whose entries agree with the identity below slope gap `d`. -/
def gapSubgroup (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ) : Subgroup (StokesSection μ B U) where
  carrier := {S | ∀ z ∈ stokesDomain U, (S.val z - 1).RaisesDegree (fun i ↦ -μ i) d}
  one_mem' _ _ := by simp [Matrix.raisesDegree_zero]
  mul_mem' {S T} hS hT z hz := by
    simpa only [val_mul, max_self] using (hS z hz).mul_sub_one (hT z hz) (Int.natCast_nonneg d)
  inv_mem' hS z hz := by
    rw [val_inv]
    exact (hS z hz).inv_sub_one (Int.natCast_nonneg d)

variable {μ B}

@[simp] theorem mem_gapSubgroup_iff {d : ℕ} {S : StokesSection μ B U} :
    S ∈ gapSubgroup μ B U d ↔
      ∀ z ∈ stokesDomain U, (S.val z - 1).RaisesDegree (fun i ↦ -μ i) d := Iff.rfl

@[simp] theorem gapSubgroup_one_eq_top : gapSubgroup μ B U 1 = ⊤ :=
  eq_top_iff.mpr fun S _ z hz ↦ blockUnitriangular_iff_raisesDegree_sub_one.mp (S.triangular z hz)

theorem gapSubgroup_anti {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    gapSubgroup μ B U d₂ ≤ gapSubgroup μ B U d₁ :=
  fun _ hS z hz ↦ (hS z hz).mono (by exact_mod_cast h)

@[simp] theorem gapSubgroup_zero_eq_top : gapSubgroup μ B U 0 = ⊤ := by
  apply top_le_iff.mp
  rw [← gapSubgroup_one_eq_top (μ := μ) (B := B) (U := U)]
  exact gapSubgroup_anti zero_le_one

/-- Beyond `2 * ∑ i, |μ i|`, the gap filtration subgroup is trivial. -/
theorem gapSubgroup_eq_bot_of_lt {d : ℕ} (hd : 2 * ∑ i, |μ i| < (d : ℤ)) :
    gapSubgroup μ B U d = ⊥ :=
  eq_bot_iff.mpr fun _ hS ↦ StokesGaugeSection.ext fun z hz ↦ by
    rw [val_one]
    exact sub_eq_zero.mp ((hS z hz).eq_zero_of_lt (by simpa only [abs_neg] using hd))

/-- A member of the gap filtration raises degree by at least one after subtracting one. -/
theorem raisesDegree_max_one_of_mem_gapSubgroup {d : ℕ} {S : StokesSection μ B U}
    (hS : S ∈ gapSubgroup μ B U d) (hz : z ∈ stokesDomain U) :
    (S.val z - 1).RaisesDegree (fun i ↦ -μ i) (max (d : ℤ) 1) :=
  raisesDegree_max_iff.mpr ⟨hS z hz,
    blockUnitriangular_iff_raisesDegree_sub_one.mp (S.triangular z hz)⟩

/-- Group commutators add positive gap bounds. -/
theorem commutator_mem_gapSubgroup {d₁ d₂ : ℕ} {S T : StokesSection μ B U}
    (hS : S ∈ gapSubgroup μ B U d₁) (hT : T ∈ gapSubgroup μ B U d₂) :
    ⁅S, T⁆ ∈ gapSubgroup μ B U (max d₁ 1 + max d₂ 1) := fun z hz ↦ by
  simpa only [commutatorElement_def, val_mul, val_inv, Nat.cast_add, Nat.cast_max,
    Nat.cast_one] using
    (raisesDegree_max_one_of_mem_gapSubgroup hS hz).commutator_sub_one (by positivity)
      (raisesDegree_max_one_of_mem_gapSubgroup hT hz) (by positivity)

/-- For positive gaps, commutators lie in the sum gap subgroup. -/
theorem commutator_mem_gapSubgroup_add {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    {S T : StokesSection μ B U} (hS : S ∈ gapSubgroup μ B U d₁) (hT : T ∈ gapSubgroup μ B U d₂) :
    ⁅S, T⁆ ∈ gapSubgroup μ B U (d₁ + d₂) := by
  simpa only [Nat.max_eq_left h₁, Nat.max_eq_left h₂] using commutator_mem_gapSubgroup hS hT

/-- The gap filtration is central: `[Λ, Λ_d] ⊆ Λ_{d+1}` for all `d`. -/
theorem commutator_top_gapSubgroup_le (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ) :
    ⁅(⊤ : Subgroup (StokesSection μ B U)), gapSubgroup μ B U d⁆ ≤ gapSubgroup μ B U (d + 1) :=
  Subgroup.commutator_le.mpr fun S _ T hT ↦
    gapSubgroup_anti (show d + 1 ≤ max 1 1 + max d 1 by omega) <|
      commutator_mem_gapSubgroup (S := S)
        (by rw [gapSubgroup_one_eq_top]; exact Subgroup.mem_top _) hT

/-- Every step of the gap filtration is a normal subgroup. -/
instance gapSubgroup_normal (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ) : (gapSubgroup μ B U d).Normal :=
  Subgroup.commutator_top_left_le_iff.mp
    ((commutator_top_gapSubgroup_le μ B U d).trans (gapSubgroup_anti (Nat.le_succ d)))

theorem restrict_mem_gapSubgroup (h : V ≤ U) {d : ℕ} {S : StokesSection μ B U}
    (hS : S ∈ gapSubgroup μ B U d) : restrict h S ∈ gapSubgroup μ B V d :=
  fun z hz ↦ by
    rw [restrict_apply, StokesGaugeSection.val_restrict h S hz]
    exact hS z (stokesDomain_mono h hz)

/-- Restrict a section in `gapSubgroup d` to a smaller open. -/
def restrictGap (h : V ≤ U) (d : ℕ) : gapSubgroup μ B U d →* gapSubgroup μ B V d :=
  ((restrict h).domRestrict (gapSubgroup μ B U d)).codRestrict (gapSubgroup μ B V d)
    fun S ↦ restrict_mem_gapSubgroup h S.property

@[simp] theorem coe_restrictGap (h : V ≤ U) (d : ℕ) (S : gapSubgroup μ B U d) :
    (restrictGap h d S).val = restrict h S.val := (rfl)

@[simp] theorem restrictGap_rfl (d : ℕ) (S : gapSubgroup μ B U d) :
    restrictGap le_rfl d S = S := by
  apply Subtype.ext
  rw [coe_restrictGap, restrict_apply, StokesGaugeSection.restrict_rfl]

@[simp]
theorem restrictGap_restrictGap {W : Opens (ℂˣ ⧸ Subgroup.zpowers q)}
    (h : V ≤ U) (h' : W ≤ V) (d : ℕ) (S : gapSubgroup μ B U d) :
    restrictGap h' d (restrictGap h d S) = restrictGap (h'.trans h) d S := by
  apply Subtype.ext
  simp only [coe_restrictGap, restrict_apply, StokesGaugeSection.restrict_restrict]

end StokesSection

/-- Presheaf of gap-`d` Stokes sections. -/
@[expose] def _root_.Units.stokesFiltrationPresheaf
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Presheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := GrpCat.of (StokesSection.gapSubgroup μ B U.unop d)
  map h := GrpCat.ofHom (StokesSection.restrictGap h.unop.le d)
  map_id _ := GrpCat.ext fun S ↦ StokesSection.restrictGap_rfl d S
  map_comp f g := GrpCat.ext fun S ↦
    (StokesSection.restrictGap_restrictGap f.unop.le g.unop.le d S).symm

@[simp] theorem _root_.Units.stokesFiltrationPresheaf_obj
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U) : (stokesFiltrationPresheaf q μ B d).obj U =
      GrpCat.of (StokesSection.gapSubgroup μ B U.unop d) := rfl

@[simp] theorem _root_.Units.stokesFiltrationPresheaf_map
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesFiltrationPresheaf q μ B d).map h =
      GrpCat.ofHom (StokesSection.restrictGap h.unop.le d) := rfl

theorem _root_.Units.stokesFiltrationPresheaf_map_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ}
    (h : U ⟶ V) (S : StokesSection.gapSubgroup μ B U.unop d) :
    (stokesFiltrationPresheaf q μ B d).map h S = StokesSection.restrictGap h.unop.le d S := by
  rw [stokesFiltrationPresheaf_map]
  exact GrpCat.ofHom_apply _ _

/-- The gap-`d` Stokes presheaf is a sheaf. -/
theorem _root_.Units.stokesFiltrationPresheaf_isSheaf
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    (stokesFiltrationPresheaf q μ B d).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ O sf hc ↦ by
    have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1 (stokesPresheaf_isSheaf q μ B)
    let F : ∀ i, StokesSection.gapSubgroup μ B (O i) d := sf
    obtain ⟨S, hS, hSuniq⟩ := hsh O (fun i ↦ (F i).val) fun i j ↦ by
      rw [stokesPresheaf_map_apply, stokesPresheaf_map_apply]
      have he := (stokesFiltrationPresheaf_map_apply q μ B d ((O i).infLELeft (O j)).op
        (F i)).symm.trans <|
          (hc i j).trans
            (stokesFiltrationPresheaf_map_apply q μ B d ((O i).infLERight (O j)).op (F j))
      have e := congrArg Subtype.val he
      simp only [StokesSection.coe_restrictGap, StokesSection.restrict_apply] at e
      exact e
    have hSgap : S ∈ StokesSection.gapSubgroup μ B (iSup O) d := by
      intro z hz
      obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz
      have hs := (stokesPresheaf_map_apply q μ B (Opens.leISup O i).op S).symm.trans (hS i)
      have he : (StokesGaugeSection.restrict (le_iSup O i) S).val z = (F i).val.val z :=
        congrArg (fun T : StokesSection μ B (O i) ↦ T.val z) hs
      rw [StokesGaugeSection.val_restrict (le_iSup O i) S hi] at he
      exact he ▸ (F i).property z hi
    let T : StokesSection.gapSubgroup μ B (iSup O) d := ⟨S, hSgap⟩
    refine ⟨T, ?_, ?_⟩
    · intro i
      refine (stokesFiltrationPresheaf_map_apply q μ B d (Opens.leISup O i).op T).trans
        (Subtype.ext ?_)
      rw [StokesSection.coe_restrictGap, StokesSection.restrict_apply]
      exact (stokesPresheaf_map_apply q μ B (Opens.leISup O i).op S).symm.trans (hS i)
    · intro Y hY
      apply Subtype.ext
      refine hSuniq Y.val fun i ↦ ?_
      rw [stokesPresheaf_map_apply]
      have he := (stokesFiltrationPresheaf_map_apply q μ B d (Opens.leISup O i).op Y).symm.trans
        (hY i)
      have hval : (StokesSection.restrictGap (le_iSup O i) d Y).val = (F i).val :=
        congrArg Subtype.val he
      rw [StokesSection.coe_restrictGap (le_iSup O i) d Y, StokesSection.restrict_apply] at hval
      exact hval

/-- The gap-`d` filtration subsheaf of `stokesSheaf q μ B`. -/
def _root_.Units.stokesFiltrationSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Sheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesFiltrationPresheaf q μ B d, stokesFiltrationPresheaf_isSheaf q μ B d⟩

@[simp] theorem _root_.Units.stokesFiltrationSheaf_obj (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    (stokesFiltrationSheaf q μ B d).obj = stokesFiltrationPresheaf q μ B d := (rfl)

/-- Sections of the bundled filtration sheaf are sections in the corresponding gap subgroup. -/
def _root_.Units.stokesFiltrationSheafObjEquiv (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesFiltrationSheaf q μ B d).obj.obj U ≃* StokesSection.gapSubgroup μ B U.unop d :=
  MulEquiv.refl _

/-- Restriction in the filtration sheaf agrees with restriction in gap subgroup coordinates. -/
@[simp] theorem _root_.Units.stokesFiltrationSheafObjEquiv_map (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    stokesFiltrationSheafObjEquiv q μ B d V ((stokesFiltrationSheaf q μ B d).obj.map f S) =
      StokesSection.restrictGap f.unop.le d (stokesFiltrationSheafObjEquiv q μ B d U S) := (rfl)

private def stokesFiltrationInclPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationPresheaf q μ B d₂ ⟶ stokesFiltrationPresheaf q μ B d₁ where
  app _ := GrpCat.ofHom (Subgroup.inclusion (StokesSection.gapSubgroup_anti h))
  naturality _ _ _ := GrpCat.ext fun _ ↦ rfl

/-- The inclusion between steps of the gap filtration. -/
def _root_.Units.stokesFiltrationIncl
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationSheaf q μ B d₂ ⟶ stokesFiltrationSheaf q μ B d₁ :=
  ObjectProperty.homMk (stokesFiltrationInclPresheaf q μ B h)

/-- In subgroup coordinates, the inclusion sends a section to the same section at a lower gap. -/
@[simp] theorem _root_.Units.stokesFiltrationIncl_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d₂).obj.obj U) :
    stokesFiltrationSheafObjEquiv q μ B d₁ U ((stokesFiltrationIncl q μ B h).hom.app U S) =
      Subgroup.inclusion (StokesSection.gapSubgroup_anti h)
        (stokesFiltrationSheafObjEquiv q μ B d₂ U S) := (rfl)

/-- The filtration inclusion is injective on sections over each open. -/
theorem _root_.Units.stokesFiltrationIncl_hom_app_injective (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Function.Injective ((stokesFiltrationIncl q μ B h).hom.app U) := fun _ _ hST ↦
  (stokesFiltrationSheafObjEquiv q μ B d₂ U).injective <|
    Subgroup.inclusion_injective (StokesSection.gapSubgroup_anti h) <| by
      simpa only [stokesFiltrationIncl_hom_app_apply] using
        congrArg (stokesFiltrationSheafObjEquiv q μ B d₁ U) hST

instance (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    Mono (stokesFiltrationIncl q μ B h) :=
  Sheaf.mono_of_injective _ (stokesFiltrationIncl_hom_app_injective q μ B h)

/-- The filtration inclusion at equal gaps is the identity. -/
@[simp, reassoc] theorem _root_.Units.stokesFiltrationIncl_refl (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    stokesFiltrationIncl q μ B (le_rfl : d ≤ d) = 𝟙 (stokesFiltrationSheaf q μ B d) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl))

/-- Composing filtration inclusions gives the inclusion for the transitive gap inequality. -/
@[simp, reassoc] theorem _root_.Units.stokesFiltrationIncl_comp (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    stokesFiltrationIncl q μ B h₂₃ ≫ stokesFiltrationIncl q μ B h₁₂ =
      stokesFiltrationIncl q μ B (h₁₂.trans h₂₃) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl))

/-- The inclusion of the gap filtration into the Stokes sheaf. -/
def _root_.Units.stokesFiltrationToStokes (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    stokesFiltrationSheaf q μ B d ⟶ stokesSheaf q μ B :=
  ObjectProperty.homMk
    { app U := GrpCat.ofHom <| (stokesSheafObjMulEquiv q μ B U).symm.toMonoidHom.comp
        (StokesSection.gapSubgroup μ B U.unop d).subtype
      naturality := by
        intro U V f
        refine GrpCat.ext fun S ↦ (stokesSheafObjMulEquiv q μ B V).injective ?_
        -- Unfold the bundled inclusions to compare restrictions in coordinate sections.
        change stokesSheafObjMulEquiv q μ B V ((stokesSheafObjMulEquiv q μ B V).symm _) =
          stokesSheafObjMulEquiv q μ B V ((stokesSheaf q μ B).obj.map f
            ((stokesSheafObjMulEquiv q μ B U).symm _))
        rw [stokesSheafObjMulEquiv_map, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
        exact StokesSection.restrict_apply f.unop.le
          (stokesFiltrationSheafObjEquiv q μ B d U S).val }

/-- The inclusion into the full Stokes sheaf is compatible with the filtration inclusions. -/
@[simp, reassoc] theorem _root_.Units.stokesFiltrationIncl_comp_stokesFiltrationToStokes
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationIncl q μ B h ≫ stokesFiltrationToStokes q μ B d₁ =
      stokesFiltrationToStokes q μ B d₂ := by
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl))

@[simp] theorem _root_.Units.stokesFiltrationToStokes_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    stokesSheafObjMulEquiv q μ B U ((stokesFiltrationToStokes q μ B d).hom.app U S) =
      (stokesFiltrationSheafObjEquiv q μ B d U S).val :=
  (stokesSheafObjMulEquiv q μ B U).apply_symm_apply _

/-- The filtration inclusion into the Stokes sheaf is injective on sections over each open. -/
theorem _root_.Units.stokesFiltrationToStokes_hom_app_injective
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Function.Injective ((stokesFiltrationToStokes q μ B d).hom.app U) := fun _ _ hST ↦
    (stokesFiltrationSheafObjEquiv q μ B d U).injective <| Subtype.val_injective <| by
      simpa only [stokesFiltrationToStokes_hom_app_apply] using
        congrArg (stokesSheafObjMulEquiv q μ B U) hST

instance (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    Mono (stokesFiltrationToStokes q μ B d) :=
  Sheaf.mono_of_injective _ (stokesFiltrationToStokes_hom_app_injective q μ B d)

/-- The first positive gap filtration step is the Stokes sheaf. -/
def _root_.Units.stokesFiltrationOneIsoStokes (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) :
    stokesFiltrationSheaf q μ B 1 ≅ stokesSheaf q μ B := by
  let f := stokesFiltrationToStokes q μ B 1
  haveI : ∀ U, IsIso (f.hom.app U) := fun U ↦ (ConcreteCategory.isIso_iff_bijective _).mpr ⟨
    stokesFiltrationToStokes_hom_app_injective q μ B 1 U,
    fun S ↦ by
      let e := stokesSheafObjMulEquiv q μ B U
      have hS : e S ∈ StokesSection.gapSubgroup μ B U.unop 1 := by
        rw [StokesSection.gapSubgroup_one_eq_top]
        exact Subgroup.mem_top _
      refine ⟨(stokesFiltrationSheafObjEquiv q μ B 1 U).symm ⟨e S, hS⟩, e.injective ?_⟩
      simp only [f, e, stokesFiltrationToStokes_hom_app_apply, MulEquiv.apply_symm_apply]⟩
  haveI : IsIso ((sheafToPresheaf _ _).map f) := by
    rw [ObjectProperty.ι_map]
    exact NatIso.isIso_of_isIso_app _
  letI : IsIso f := isIso_of_reflects_iso f (sheafToPresheaf _ _)
  exact asIso f

@[simp] theorem _root_.Units.stokesFiltrationOneIsoStokes_hom_eq_stokesFiltrationToStokes
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) :
    (stokesFiltrationOneIsoStokes q μ B).hom = stokesFiltrationToStokes q μ B 1 := (rfl)

end Filtration

/-! ### Section 2: Additive gap sheaves and Hom-block splitting -/

/-- Holomorphic horizontal matrices supported on slope gap `μ j - μ i = d`. -/
abbrev StokesGapSection (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℤ) :=
  StokesHorizontalSection B B (fun i j ↦ μ j - μ i ≠ d) U

namespace StokesGapSection

open StokesHorizontalSection

variable {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}

/-- Lift a positive-gap additive section `X` to `1 + X` in `gapSubgroup d`. -/
def oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (X : StokesGapSection μ B U n) :
    StokesSection.gapSubgroup μ B U n :=
  let S : StokesSection μ B U := StokesGaugeSection.ofLocal (fun z ↦ 1 + X.val z)
    (fun z hz ↦ Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mpr <| by
      rw [add_sub_cancel_left]
      exact (Matrix.raisesDegree_neg_of_apply_eq_zero (d := (n : ℤ))
        fun i j h ↦ X.support z hz i j h.ne).mono (by omega))
    (fun i j _ hz ↦ analyticAt_const.add (X.analytic i j _ hz))
    (fun z hz ↦ by simp [X.horizontal z hz, add_mul, mul_add])
  ⟨S, fun z hz ↦ by
    have hv : S.val z = 1 + X.val z := StokesGaugeSection.val_ofLocal _ _ _ _ hz
    rw [hv, add_sub_cancel_left]
    exact Matrix.raisesDegree_neg_of_apply_eq_zero fun i j h ↦ X.support z hz i j h.ne⟩

@[simp] theorem val_oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (X : StokesGapSection μ B U n)
    (hz : z ∈ stokesDomain U) : (oneAdd hn X).val.val z = 1 + X.val z :=
  StokesGaugeSection.val_ofLocal _ _ _ _ hz

/-- The section lift by adding the identity commutes with restriction. -/
@[simp] theorem restrictGap_oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (h : V ≤ U)
    (X : StokesGapSection μ B U n) :
    StokesSection.restrictGap h n (oneAdd hn X) = oneAdd hn (restrict h X) :=
  Subtype.ext <| StokesGaugeSection.ext fun z hz ↦ by
    rw [StokesSection.coe_restrictGap, StokesSection.restrict_apply,
      StokesGaugeSection.val_restrict h _ hz,
      val_oneAdd hn _ (stokesDomain_mono h hz), val_oneAdd hn _ hz, val_restrict h _ hz]

end StokesGapSection

/-- The abelian sheaf of gap-`d` horizontal blocks on `ℂˣ ⧸ ⟨q⟩`. -/
abbrev _root_.Units.stokesGapSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :=
  stokesHorizontalSheaf q B B (fun i j ↦ μ j - μ i ≠ d)

/-- Holomorphic horizontal Hom-block sections between slope blocks `a` and `b`. -/
abbrev StokesBlockSection (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (a b : ℤ) :=
  StokesHorizontalSection (fun z ↦ (B z).toSquareBlock μ a)
    (fun z ↦ (B z).toSquareBlock μ b) (fun _ _ ↦ False) U

private lemma ofGradeBlocks_horizontal {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) (hz : z ∈ stokesDomain U) :
    Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val ((q : ℂ) * z)) * B z =
      B z * Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val z) := by
  ext i j
  by_cases h : μ j - μ i = d
  · have hbt : (B z).BlockTriangular μ := fun _ _ h ↦ hB z hz _ _ (ne_of_gt h)
    have heq : (Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val ((q : ℂ) * z)) * B z).toBlock
        (fun k ↦ μ k = μ i) (fun k ↦ μ k = μ i + d) =
        (B z * Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val z)).toBlock
          (fun k ↦ μ k = μ i) (fun k ↦ μ k = μ i + d) := by
      rw [hbt.toBlock_mul_of_left_support (μ i) (μ i + d)
          (fun _ _ _ ↦ Matrix.ofGradeBlocks_apply_of_ne μ μ d _ (by omega)),
        hbt.toBlock_mul_of_right_support (μ i) (μ i + d)
          (fun _ _ _ ↦ Matrix.ofGradeBlocks_apply_of_ne μ μ d _ (by omega)),
        Matrix.ofGradeBlocks_toBlock, Matrix.ofGradeBlocks_toBlock, (Y (μ i)).horizontal z hz]
    exact congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) heq
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_zero fun k _ ↦ if hkj : μ k = μ j then by
        rw [ofGradeBlocks_apply_of_ne μ μ d _ (by omega), zero_mul] else by
        rw [hB z hz k j hkj, mul_zero],
      Finset.sum_eq_zero fun k _ ↦ if hik : μ i = μ k then by
        rw [ofGradeBlocks_apply_of_ne μ μ d _ (by omega), mul_zero] else by
        rw [hB z hz i k hik, zero_mul]]

namespace StokesGapSection

variable {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}

private def toBlock (X : StokesGapSection μ B U d) (a : ℤ) :
    StokesBlockSection μ B U a (a + d) :=
  StokesHorizontalSection.ofLocal
    (fun z ↦ (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d))
    (fun _ _ _ _ h ↦ h.elim) (fun i j ↦ X.analytic i.val j.val) fun z hz ↦ by
      have hleft := toBlock_mul_of_mul_eq_zero (X.val ((q : ℂ) * z)) (B z)
        (fun i ↦ μ i = a) (fun j ↦ μ j = a + d) (fun j ↦ μ j = a + d)
        (fun i k _ hi hk _ ↦ by rw [X.support _ (mul_mem_stokesDomain hz) i k (by omega), zero_mul])
      have hright := toBlock_mul_of_mul_eq_zero (B z) (X.val z)
        (fun i ↦ μ i = a) (fun i ↦ μ i = a) (fun j ↦ μ j = a + d)
        (fun _ k j _ hk hj ↦ by rw [X.support z hz k j (by omega), mul_zero])
      rw [← hleft, ← hright, X.horizontal z hz]

private theorem toBlock_val (X : StokesGapSection μ B U d) (a : ℤ) (hz : z ∈ stokesDomain U) :
    (toBlock X a).val z = (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d) :=
  StokesHorizontalSection.val_ofLocal _ _ _ _ hz

/-- A gap section determines a horizontal block for each source and target slope pair. -/
def toBlocks :
    StokesGapSection μ B U d →ₗ[ℂ] ∀ a : ℤ, StokesBlockSection μ B U a (a + d) where
  toFun := toBlock
  map_add' X Y := funext fun a ↦ StokesHorizontalSection.ext fun z hz ↦ by
    simp only [Pi.add_apply, StokesHorizontalSection.val_add, toBlock_val _ a hz,
      Matrix.toBlock_def, Matrix.submatrix_add]
  map_smul' c X := funext fun a ↦ StokesHorizontalSection.ext fun z hz ↦ by
    simp only [RingHom.id_apply, Pi.smul_apply, StokesHorizontalSection.val_smul,
      toBlock_val _ a hz, Matrix.toBlock_def, Matrix.submatrix_smul]

@[simp] theorem toBlocks_val (X : StokesGapSection μ B U d) (a : ℤ) (hz : z ∈ stokesDomain U) :
    (toBlocks X a).val z = (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d) :=
  toBlock_val X a hz

/-- A gap section is determined by its slope blocks. -/
theorem toBlocks_injective :
    Function.Injective (toBlocks (μ := μ) (B := B) (U := U) (d := d)) := by
  intro X Y hXY
  refine StokesHorizontalSection.ext fun z hz ↦ Matrix.ext fun i j ↦ ?_
  by_cases h : μ j - μ i = d
  · have hb := congrArg (fun Z : StokesBlockSection μ B U (μ i) (μ i + d) ↦ Z.val z)
      (congrFun hXY (μ i))
    rw [toBlocks_val X _ hz, toBlocks_val Y _ hz] at hb
    exact congrArg (fun M ↦ M ⟨i, rfl⟩ ⟨j, by omega⟩) hb
  · rw [X.support z hz i j h, Y.support z hz i j h]

open StokesHorizontalSection in
/-- Passing to a single slope block commutes with restriction. -/
@[simp] theorem toBlocks_restrict (h : V ≤ U) (X : StokesGapSection μ B U d) (a : ℤ) :
    toBlocks (restrict h X) a = restrict h (toBlocks X a) :=
  StokesHorizontalSection.ext fun z hz ↦ by
    rw [toBlocks_val _ a hz, val_restrict h _ hz, val_restrict h _ hz,
      toBlocks_val X a (stokesDomain_mono h hz)]

end StokesGapSection

private def ofBlocks {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) : StokesGapSection μ B U d :=
  StokesHorizontalSection.ofLocal (fun z ↦ ofGradeBlocks μ μ d fun a ↦ (Y a).val z)
    (fun _ _ _ _ hne ↦ ofGradeBlocks_apply_of_ne μ μ d _ hne)
    (fun i j z hz ↦
      if h : μ j - μ i = d then ((Y (μ i)).analytic ⟨i, rfl⟩ ⟨j, by omega⟩ z hz).congr
        (Filter.Eventually.of_forall fun w ↦ (ofGradeBlocks_apply_of_eq μ μ d
          (fun a ↦ (Y a).val w) h).symm)
      else (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall fun w ↦
        (ofGradeBlocks_apply_of_ne μ μ d (fun a ↦ (Y a).val w) h).symm))
    (fun _ hz ↦ ofGradeBlocks_horizontal hB Y hz)

private lemma ofBlocks_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) (hz : z ∈ stokesDomain U) :
    (ofBlocks hB Y).val z = Matrix.ofGradeBlocks μ μ d fun a ↦ (Y a).val z :=
  StokesHorizontalSection.val_ofLocal
    (fun z ↦ Matrix.ofGradeBlocks μ μ d fun a ↦ (Y a).val z) _ _ _ hz

/-- For a block-diagonal model `B`, a gap-`d` section splits into its Hom blocks by a
complex-linear equivalence. -/
def StokesGapSection.blockEquiv {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) :
    StokesGapSection μ B U d ≃ₗ[ℂ] ∀ a : ℤ, StokesBlockSection μ B U a (a + d) := by
  have hr : Function.RightInverse (ofBlocks (d := d) hB) StokesGapSection.toBlocks := fun Y ↦
    funext fun a ↦ StokesHorizontalSection.ext fun z hz ↦ by
      rw [StokesGapSection.toBlocks_val _ a hz, ofBlocks_val hB Y hz, Matrix.ofGradeBlocks_toBlock]
  exact
    { toFun := StokesGapSection.toBlocks
      invFun := ofBlocks hB
      map_add' := StokesGapSection.toBlocks.map_add
      map_smul' := StokesGapSection.toBlocks.map_smul
      left_inv := hr.leftInverse_of_injective StokesGapSection.toBlocks_injective
      right_inv := hr }

/-- The forward map of the block decomposition is the block projection. -/
theorem StokesGapSection.blockEquiv_apply {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (X : StokesGapSection μ B U d) :
    blockEquiv hB X = toBlocks X :=
  (rfl)

/-- Projecting the block decomposition of a reassembled family recovers that family. -/
@[simp] theorem StokesGapSection.toBlocks_blockEquiv_symm_apply
    {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) :
    toBlocks ((blockEquiv hB).symm Y) = Y :=
  (blockEquiv hB).apply_symm_apply Y

@[simp] theorem StokesGapSection.blockEquiv_apply_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (X : StokesGapSection μ B U d) (a : ℤ) (hz : z ∈ stokesDomain U) :
    (blockEquiv hB X a).val z = (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d) :=
  StokesGapSection.toBlocks_val X a hz

@[simp] theorem StokesGapSection.blockEquiv_symm_apply_val
    {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) (hz : z ∈ stokesDomain U) :
    ((blockEquiv hB).symm Y).val z = Matrix.ofGradeBlocks μ μ d fun a ↦ (Y a).val z :=
  ofBlocks_val hB Y hz

section BlockSheaves

open CategoryTheory.Limits StokesHorizontalSection

variable {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}

/-- Passing to a single slope block of the product decomposition commutes with restriction. -/
theorem StokesGapSection.blockEquiv_restrict (h : V ≤ U)
    (hU : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (X : StokesGapSection μ B U d) (a : ℤ) :
    blockEquiv (fun z hz ↦ hU z (stokesDomain_mono h hz)) (restrict h X) a =
      restrict h (blockEquiv hU X a) :=
  toBlocks_restrict h X a

/-- Reassembling the slope blocks commutes with restriction. -/
theorem StokesGapSection.blockEquiv_symm_restrict (h : V ≤ U)
    (hU : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) :
    (blockEquiv (fun z hz ↦ hU z (stokesDomain_mono h hz))).symm (fun a ↦ restrict h (Y a)) =
      restrict h ((blockEquiv hU).symm Y) := by
  apply (blockEquiv (fun z hz ↦ hU z (stokesDomain_mono h hz))).injective
  funext a
  rw [LinearEquiv.apply_symm_apply, blockEquiv_restrict h hU, LinearEquiv.apply_symm_apply]

/-- The horizontal sheaf of maps from the slope-`b` block to the slope-`a` block. -/
abbrev _root_.Units.stokesBlockSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (a b : ℤ) :=
  stokesHorizontalSheaf q (fun z ↦ (B z).toSquareBlock μ a)
    (fun z ↦ (B z).toSquareBlock μ b) (fun _ _ ↦ False)

variable (q μ B) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d)

private def gapBlocks (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    StokesGapSection μ B U d ≃ₗ[ℂ] ∀ a : ℤ, StokesBlockSection μ B U a (a + d) :=
  StokesGapSection.blockEquiv (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))

private abbrev blockSheafObjEquiv (a : ℤ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :=
  stokesHorizontalSheafObjEquiv q (fun z ↦ (B z).toSquareBlock μ a)
    (fun z ↦ (B z).toSquareBlock μ (a + d)) (fun _ _ ↦ False) U

/-- The projection of the gap sheaf to one of its Hom blocks. -/
def _root_.Units.stokesGapProjection (a : ℤ) :
    stokesGapSheaf q μ B d ⟶ stokesBlockSheaf q μ B a (a + d) :=
  ObjectProperty.homMk
    { app U := AddCommGrpCat.ofHom <|
        (blockSheafObjEquiv q μ B d a U).symm.toAddMonoidHom.comp
          ((Pi.evalAddMonoidHom _ a).comp (StokesGapSection.toBlocks.toAddMonoidHom.comp
            (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U).toAddMonoidHom))
      naturality U V f := AddCommGrpCat.ext fun X ↦
        (blockSheafObjEquiv q μ B d a V).injective <| by
          -- Apply the projection in horizontal section coordinates.
          let F := stokesGapSheaf q μ B d
          let G := stokesBlockSheaf q μ B a (a + d)
          let eU := stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U
          let eV := stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) V
          let pU := blockSheafObjEquiv q μ B d a U
          let pV := blockSheafObjEquiv q μ B d a V
          change pV (pV.symm (StokesGapSection.toBlocks (eV (F.obj.map f X)) a)) =
            pV (G.obj.map f (pU.symm (StokesGapSection.toBlocks (eU X) a)))
          rw [pV.apply_symm_apply]
          dsimp only [pV, pU, G, eV, eU, F]
          rw [stokesHorizontalSheafObjEquiv_map, stokesHorizontalSheafObjEquiv_map,
            AddEquiv.apply_symm_apply]
          exact StokesGapSection.toBlocks_restrict f.unop.le _ a }

/-- On sections, a gap projection takes the indicated block of the block decomposition. -/
@[simp] theorem _root_.Units.stokesGapProjection_hom_app_apply (a : ℤ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (X : (stokesGapSheaf q μ B d).obj.obj U) :
    (stokesGapProjection q μ B d a).hom.app U X =
      (stokesHorizontalSheafObjEquiv q (fun z ↦ (B z).toSquareBlock μ a)
        (fun z ↦ (B z).toSquareBlock μ (a + d)) (fun _ _ ↦ False) U).symm
        (StokesGapSection.toBlocks
          (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U X) a) := (rfl)

/-- The gap sheaf is the product of its Hom blocks, with the displayed projections. -/
def _root_.Units.stokesGapIsLimit :
    IsLimit (Fan.mk (stokesGapSheaf q μ B d) (stokesGapProjection q μ B d)) := by
  apply isLimitOfReflects (sheafToPresheaf _ _)
  refine (isLimitMapConeFanMkEquiv _ _ _).symm ?_
  apply evaluationJointlyReflectsLimits
  intro U
  refine (isLimitMapConeFanMkEquiv _ _ _).symm ?_
  let e := (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U).trans
    ((gapBlocks q μ B d hB U.unop).toAddEquiv.trans
      (AddEquiv.piCongrRight fun a ↦ (blockSheafObjEquiv q μ B d a U).symm))
  exact IsLimit.ofIsoLimit (AddCommGrpCat.HasLimit.productLimitCone
    (fun a : ℤ ↦ (stokesBlockSheaf q μ B a (a + d)).obj.obj U)).isLimit
    (Fan.ext e.toAddCommGrpIso (fun _ ↦ rfl)).symm

/-- The canonical decomposition of the gap sheaf into slope blocks. -/
def _root_.Units.stokesGapSheafIsoBlocks :
    stokesGapSheaf q μ B d ≅ ∏ᶜ fun a : ℤ ↦ stokesBlockSheaf q μ B a (a + d) :=
  (stokesGapIsLimit q μ B d hB).conePointUniqueUpToIso (limit.isLimit _)

/-- The canonical decomposition followed by a product projection is the gap projection. -/
@[simp, reassoc] theorem _root_.Units.stokesGapSheafIsoBlocks_hom_comp_π (a : ℤ) :
    (stokesGapSheafIsoBlocks q μ B d hB).hom ≫ Pi.π _ a = stokesGapProjection q μ B d a :=
  IsLimit.conePointUniqueUpToIso_hom_comp (stokesGapIsLimit q μ B d hB) (limit.isLimit _)
    (Discrete.mk a)

end BlockSheaves

/-! ### Section 3: Exact sequence `1 → Λ_{d+1} → Λ_d → 𝒢_d → 1` -/

section ExactSequence

variable [DecidableEq ι]

private def degCompSection {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) : StokesGapSection μ B U d :=
  StokesHorizontalSection.ofLocal (fun z ↦ (S.val.val z - 1).degreeComponent (fun i ↦ -μ i)
      (fun i ↦ -μ i) d)
    (fun _ _ _ _ hne ↦ by simp only [degreeComponent_apply]; split_ifs <;> [omega; rfl])
    (fun i j z hz ↦ by
      simp only [degreeComponent_apply]; split_ifs
      · exact (S.val.analytic i j z hz).sub analyticAt_const
      · exact analyticAt_const)
    (fun z hz ↦ by
      have hB0 r s (h : -μ r ≠ -μ s) : B z r s = 0 :=
        hB z hz r s (by omega)
      have hBd : (B z).degreeComponent (fun i ↦ -μ i) (fun i ↦ -μ i) 0 = B z :=
        degreeComponent_eq_iff.mpr ⟨fun _ _ _ ↦ rfl, fun r s h ↦ hB0 r s (by omega)⟩
      have h1 := degreeComponent_mul (d := d) (d' := 0) (src := fun i ↦ -μ i)
        (mid := fun i ↦ -μ i) (dst := fun i ↦ -μ i) (M := S.val.val ((q : ℂ) * z) - 1) (N := B z)
        (fun _ _ h ↦ (S.property _ (mul_mem_stokesDomain hz)).apply_eq_zero h)
        (fun l j h ↦ hB0 l j (by omega))
      have h2 := degreeComponent_mul (d := 0) (d' := d) (src := fun i ↦ -μ i)
        (mid := fun i ↦ -μ i) (dst := fun i ↦ -μ i) (M := B z) (N := S.val.val z - 1)
        (fun i l h ↦ hB0 i l (by omega)) (fun _ _ h ↦ (S.property z hz).apply_eq_zero h)
      rw [add_zero, hBd] at h1; rw [zero_add, hBd] at h2
      rw [← h1, ← h2, sub_mul, mul_sub, one_mul, mul_one, S.val.horizontal z hz])

private lemma degCompSection_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) (hz : z ∈ stokesDomain U) :
    (degCompSection hB S).val z =
      (S.val.val z - 1).degreeComponent (fun i ↦ -μ i) (fun i ↦ -μ i) d :=
  StokesHorizontalSection.val_ofLocal _ _ _ _ hz

/-- The degree-`d` leading component of a gap-`d` section as a group homomorphism. -/
def stokesFiltrationToGapHom {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} :
    StokesSection.gapSubgroup μ B U d →* Multiplicative (StokesGapSection μ B U d) :=
  MonoidHom.mk' (fun S ↦ Multiplicative.ofAdd (degCompSection hB S)) fun S T ↦
    Multiplicative.toAdd.injective <| StokesHorizontalSection.ext fun z hz ↦ by
      have hb (R : StokesSection.gapSubgroup μ B U d) :=
        StokesSection.raisesDegree_max_one_of_mem_gapSubgroup R.property hz
      simp only [toAdd_mul, toAdd_ofAdd, StokesHorizontalSection.val_add,
        degCompSection_val hB _ hz,
        Subgroup.coe_mul, StokesSection.val_mul]
      ext i j; simp only [Matrix.degreeComponent_apply, Matrix.add_apply]
      split_ifs with h <;> [exact sub_eq_zero.mp (by
        simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] using
          ((hb S).mul_sub_add_sub_one (hb T)).apply_eq_zero (r := i) (s := j) (by omega)); simp]

@[simp] theorem stokesFiltrationToGapHom_apply_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) (hz : z ∈ stokesDomain U) :
    (Multiplicative.toAdd (stokesFiltrationToGapHom hB S)).val z =
      (S.val.val z - 1).degreeComponent (fun i ↦ -μ i) (fun i ↦ -μ i) d :=
  degCompSection_val hB S hz

/-- A section lies in the next gap subgroup exactly when its leading component is trivial. -/
theorem StokesSection.mem_gapSubgroup_succ_iff {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : gapSubgroup μ B U d) :
    S.val ∈ gapSubgroup μ B U (d + 1) ↔ stokesFiltrationToGapHom hB S = 1 := by
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    refine StokesHorizontalSection.ext fun z hz ↦ ?_
    rw [toAdd_one, stokesFiltrationToGapHom_apply_val hB _ hz, StokesHorizontalSection.val_zero]
    ext i j
    simp only [Matrix.degreeComponent_apply, Matrix.zero_apply]
    split_ifs
    · exact (h z hz).apply_eq_zero (by push_cast; omega)
    · rfl
  · intro h z hz
    have hzero := congrArg (fun X : Multiplicative (StokesGapSection μ B U d) ↦ X.toAdd.val z) h
    rw [stokesFiltrationToGapHom_apply_val hB _ hz, toAdd_one,
      StokesHorizontalSection.val_zero] at hzero
    have hs := (S.property z hz).sub_degreeComponent
    rw [hzero, sub_zero] at hs
    simpa using hs

@[simp] theorem stokesFiltrationToGapHom_oneAdd {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} (hd : 0 < d)
    (X : StokesGapSection μ B U d) :
    stokesFiltrationToGapHom hB (StokesGapSection.oneAdd hd X) = Multiplicative.ofAdd X :=
  Multiplicative.toAdd.injective <| StokesHorizontalSection.ext fun z hz ↦ by
    rw [stokesFiltrationToGapHom_apply_val hB _ hz, StokesGapSection.val_oneAdd hd _ hz,
      add_sub_cancel_left, toAdd_ofAdd]
    ext i j; simp only [Matrix.degreeComponent_apply]
    split_ifs <;> [rfl; exact (X.support z hz i j (by omega)).symm]

/-- Extracting the leading gap commutes with restriction. -/
theorem stokesFiltrationToGapHom_restrictGap {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    {V : Opens (ℂˣ ⧸ Subgroup.zpowers q)} (h : V ≤ U)
    (hU : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0)
    {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) :
    (stokesFiltrationToGapHom (fun z hz ↦ hU z (stokesDomain_mono h hz))
      (StokesSection.restrictGap h d S)).toAdd =
      StokesHorizontalSection.restrict h (stokesFiltrationToGapHom hU S).toAdd := by
  refine StokesHorizontalSection.ext fun z hz ↦ ?_
  rw [stokesFiltrationToGapHom_apply_val _ _ hz,
    StokesHorizontalSection.val_restrict h _ hz,
    stokesFiltrationToGapHom_apply_val hU _ (stokesDomain_mono h hz),
    StokesSection.coe_restrictGap, StokesSection.restrict_apply,
      StokesGaugeSection.val_restrict h _ hz]

private def stokesGapGroupObjEquiv (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Multiplicative (StokesGapSection μ B U.unop d) ≃*
      ((abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d)).obj.obj U :=
  (AddEquiv.toMultiplicative
    (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U).symm).trans
    (abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U)

omit [DecidableEq ι] in
private theorem stokesGapGroupObjEquiv_map (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (X : Multiplicative (StokesGapSection μ B U.unop d)) :
    ((abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d)).obj.map f
      (stokesGapGroupObjEquiv q μ B d U X) =
    stokesGapGroupObjEquiv q μ B d V
      (.ofAdd (StokesHorizontalSection.restrict f.unop.le X.toAdd)) := by
  simp only [stokesGapGroupObjEquiv, MulEquiv.trans_apply,
    abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
  congr 1
  apply Multiplicative.toAdd.injective
  apply (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) V).injective
  simp [AddEquiv.toMultiplicative, stokesHorizontalSheafObjEquiv_map]

/-- Sheaf morphism extracting the gap-`d` component from `stokesFiltrationSheaf q μ B d`. -/
def _root_.Units.stokesFiltrationToGap (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) :
    stokesFiltrationSheaf q μ B d ⟶ (abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d) :=
  ObjectProperty.homMk
    { app U := GrpCat.ofHom <|
        (stokesGapGroupObjEquiv q μ B d U).toMonoidHom.comp
          ((stokesFiltrationToGapHom fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz)).comp
            (stokesFiltrationSheafObjEquiv q μ B d U).toMonoidHom)
      naturality U V f := GrpCat.ext fun S ↦ by
        let eV := stokesGapGroupObjEquiv q μ B d V
        let hU (z : ℂ) (hz : z ∈ stokesDomain U.unop) := hB z (ne_zero_of_mem_stokesDomain hz)
        let hV (z : ℂ) (hz : z ∈ stokesDomain V.unop) := hB z (ne_zero_of_mem_stokesDomain hz)
        let S' := stokesFiltrationSheafObjEquiv q μ B d U S
        -- Unfold the bundled homomorphisms to apply the two restriction identities.
        change eV (stokesFiltrationToGapHom hV
          (stokesFiltrationSheafObjEquiv q μ B d V ((stokesFiltrationSheaf q μ B d).obj.map f S))) =
          ((abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d)).obj.map f
            (stokesGapGroupObjEquiv q μ B d U (stokesFiltrationToGapHom hU S'))
        rw [stokesFiltrationSheafObjEquiv_map, stokesGapGroupObjEquiv_map]
        exact congrArg eV <| Multiplicative.toAdd.injective <|
          stokesFiltrationToGapHom_restrictGap f.unop.le hU S' }

/-- The gap morphism in subgroup coordinates is the degree-component homomorphism. -/
@[simp] theorem _root_.Units.stokesFiltrationToGap_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    (stokesFiltrationToGap q μ B hB d).hom.app U S =
      abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U
        (AddEquiv.toMultiplicative
          (stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U).symm
          (stokesFiltrationToGapHom (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
            (stokesFiltrationSheafObjEquiv q μ B d U S))) := (rfl)

private theorem stokesFiltrationToGap_hom_app_eq_groupObjEquiv
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    (stokesFiltrationToGap q μ B hB d).hom.app U S =
      stokesGapGroupObjEquiv q μ B d U
        (stokesFiltrationToGapHom (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
          (stokesFiltrationSheafObjEquiv q μ B d U S)) := by
  rw [stokesFiltrationToGap_hom_app_apply, stokesGapGroupObjEquiv, MulEquiv.trans_apply]

/-- On each open, every section of the positive gap quotient lifts to the Stokes filtration. -/
theorem _root_.Units.stokesFiltrationToGap_hom_app_surjective
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Function.Surjective ((stokesFiltrationToGap q μ B hB d).hom.app U) := by
  intro X
  let e := stokesGapGroupObjEquiv q μ B d U
  let eD := stokesFiltrationSheafObjEquiv q μ B d U
  let S := StokesGapSection.oneAdd hd (e.symm X).toAdd
  refine ⟨eD.symm S, ?_⟩
  rw [stokesFiltrationToGap_hom_app_eq_groupObjEquiv, eD.apply_symm_apply]
  dsimp only [S]
  rw [stokesFiltrationToGapHom_oneAdd, ofAdd_toAdd]
  simpa only [e] using e.apply_symm_apply X

/-- For `d > 0` and a model `B` block diagonal for `μ` on `ℂˣ`, the sheaves of groups
form an exact sequence `1 → Λ_{d+1} → Λ_d → 𝒢_d → 1`. -/
theorem _root_.Units.isGroupExtension_stokesFiltrationIncl_stokesFiltrationToGap
    (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d) :
    CategoryTheory.Sheaf.IsGroupExtension (stokesFiltrationIncl q μ B (Nat.le_succ d))
      (stokesFiltrationToGap q μ B hB d) where
  injective := stokesFiltrationIncl_hom_app_injective q μ B (Nat.le_succ d)
  range_eq_ker U := by
    let e := stokesGapGroupObjEquiv q μ B d U
    let eD := stokesFiltrationSheafObjEquiv q μ B d U
    let eNext := stokesFiltrationSheafObjEquiv q μ B (d + 1) U
    let hBU (z : ℂ) (hz : z ∈ stokesDomain U.unop) := hB z (ne_zero_of_mem_stokesDomain hz)
    ext S
    rw [MonoidHom.mem_range, MonoidHom.mem_ker]
    have hπ : (stokesFiltrationToGap q μ B hB d).hom.app U S =
        e (stokesFiltrationToGapHom hBU (eD S)) :=
      stokesFiltrationToGap_hom_app_eq_groupObjEquiv q μ B hB d U S
    -- Read the applications of the underlying group homomorphisms as GrpCat morphisms.
    change (∃ T, (stokesFiltrationIncl q μ B (Nat.le_succ d)).hom.app U T = S) ↔
      (stokesFiltrationToGap q μ B hB d).hom.app U S = 1
    rw [hπ, ← map_one e, e.injective.eq_iff, ← StokesSection.mem_gapSubgroup_succ_iff hBU]
    constructor
    · rintro ⟨T, rfl⟩
      dsimp only [eD]
      rw [stokesFiltrationIncl_hom_app_apply]
      exact (eNext T).property
    · intro h
      refine ⟨eNext.symm ⟨(eD S).val, h⟩, eD.injective ?_⟩
      dsimp only [eD]
      rw [stokesFiltrationIncl_hom_app_apply, eNext.apply_symm_apply]
      rfl
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _
    (stokesFiltrationToGap_hom_app_surjective q μ B hB d hd)

/-! ### Section 4: Global-section vanishing for the integral-slope model -/

/-- For `‖q‖ ≤ 1` and `a < b`, the Hom block from slope `b` to slope `a` of the model
`scaleRowsBySlopeEval μ C` has no nonzero global sections if `C.toSquareBlock μ a` is invertible. -/
theorem _root_.Units.subsingleton_stokesBlockSection_top_of_lt
    (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : Matrix ι ι ℂ} {a b : ℤ} (hC : IsUnit (C.toSquareBlock μ a)) (hab : a < b) :
    Subsingleton (StokesBlockSection μ (scaleRowsBySlopeEval μ C)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) a b) := by
  refine ⟨fun X Y ↦ StokesHorizontalSection.ext fun z hz ↦ ?_⟩
  let Z := X - Y
  have hZ_diff : ∀ i j, DifferentiableOn ℂ (fun w ↦ Z.val w i j) {0}ᶜ := fun i j w hw ↦
    (Z.analytic i j w ((stokesDomain_top q).symm ▸ hw)).differentiableAt.differentiableWithinAt
  have hZ_eq : ∀ w ≠ 0,
      Z.val ((q : ℂ) * w) * C.toSquareBlock μ b =
        w ^ (b - a).toNat • (C.toSquareBlock μ a * Z.val w) := by
    intro w hw; have hh := Z.horizontal w ((stokesDomain_top q).symm ▸ hw)
    have hsq (c : ℤ) : (scaleRowsBySlopeEval μ C w).toSquareBlock μ c =
        w ^ (-c) • C.toSquareBlock μ c := by
      ext i j; simp [i.property, mul_comm]
    rw [hsq a, hsq b, Matrix.mul_smul, Matrix.smul_mul] at hh
    have hc := congrArg (fun M ↦ w ^ b • M) hh
    simp only [smul_smul, ← zpow_add₀ hw, add_neg_cancel, zpow_zero, one_smul] at hc
    rwa [show b + -a = ((b - a).toNat : ℤ) by omega, zpow_natCast] at hc
  have h0 := eqOn_zero_of_differentiableOn_rescale_mul_eq_pow_smul hq
    hC (C.toSquareBlock μ b)
    (by omega : 0 < (b - a).toNat) hZ_diff hZ_eq
  exact eq_of_sub_eq_zero <| by
    simpa only [Z, StokesHorizontalSection.val_sub, Pi.zero_apply]
      using h0 ((stokesDomain_top q) ▸ hz)

/-- For `‖q‖ ≤ 1`, the positive gaps of the integral-slope model `scaleRowsBySlopeEval μ C`
have no nonzero global sections when the target blocks are invertible. -/
theorem _root_.Units.subsingleton_stokesGapSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : Matrix ι ι ℂ} {d : ℕ}
    (hC : ∀ a : ℤ, (∃ j, μ j = a + d) → IsUnit (C.toSquareBlock μ a)) (hd : 0 < d) :
    Subsingleton (StokesGapSection μ (scaleRowsBySlopeEval μ C)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) :=
  letI (a : ℤ) : Subsingleton (StokesBlockSection μ (scaleRowsBySlopeEval μ C)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) a (a + d)) := by
      by_cases h : ∃ j, μ j = a + d
      · exact subsingleton_stokesBlockSection_top_of_lt q hq (hC a h) (by omega)
      refine ⟨fun X Y ↦ StokesHorizontalSection.ext fun _ _ ↦ Matrix.ext fun _ j ↦ ?_⟩
      exact (h ⟨j.val, j.property⟩).elim
  StokesGapSection.toBlocks_injective.subsingleton

/-- Vanishing of sections at realized positive gaps from step `d` onward over an open `U`
implies vanishing at step `d` of the finite filtration over `U`. -/
theorem _root_.Units.subsingleton_gapSubgroup_of_subsingleton_stokesGapSection (q : ℂˣ)
    {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q))
    (hB : ∀ z ∈ stokesDomain U, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (hgap : ∀ m : ℕ, max d 1 ≤ m → (∃ i j, μ j - μ i = m) →
      Subsingleton (StokesGapSection μ B U m)) :
    Subsingleton (StokesSection.gapSubgroup μ B U d) := by
  let N : ℕ := (2 * ∑ i, |μ i|).toNat + 1
  have hpos (k m : ℕ) (hm : N ≤ m + k) (hdm : max d 1 ≤ m) :
      Subsingleton (StokesSection.gapSubgroup μ B U m) := by
    induction k generalizing m with
    | zero =>
      rw [StokesSection.gapSubgroup_eq_bot_of_lt (by dsimp [N] at hm; omega)]
      infer_instance
    | succ k ih =>
      have hsub := ih (m + 1) (by omega) (by omega)
      have : Subsingleton (StokesGapSection μ B U m) := by
        by_cases h : ∃ i j, μ j - μ i = m
        · exact hgap m hdm h
        refine ⟨fun X Y ↦ StokesHorizontalSection.ext fun z hz ↦ Matrix.ext fun i j ↦ ?_⟩
        have hne : μ j - μ i ≠ m := fun e ↦ h ⟨i, j, e⟩
        rw [X.support z hz i j hne, Y.support z hz i j hne]
      exact Function.Surjective.subsingleton
        (f := Subgroup.inclusion (StokesSection.gapSubgroup_anti (Nat.le_succ m)
          (μ := μ) (B := B) (U := U))) fun S ↦
        ⟨⟨S.val, (StokesSection.mem_gapSubgroup_succ_iff hB S).2 (Subsingleton.elim _ _)⟩,
          Subtype.ext rfl⟩
  by_cases hd : d = 0
  · subst hd; have h1 := hpos N 1 (by omega) (by decide)
    rw [StokesSection.gapSubgroup_zero_eq_top]
    rwa [StokesSection.gapSubgroup_one_eq_top] at h1
  · exact hpos N d (by omega) (by omega)

/-- For `‖q‖ ≤ 1`, every step of the gap filtration for the integral-slope Levi model has
trivial global sections. -/
theorem _root_.Units.subsingleton_gapSubgroup_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) (d : ℕ) :
    Subsingleton (StokesSection.gapSubgroup μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) := by
  have hB z (_ : z ∈ stokesDomain (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q))) i j
      (hij : μ i ≠ μ j) : scaleRowsBySlopeEval μ C.val z i j = 0 := by
    simp [scaleRowsBySlopeEval_apply, (mem_leviSubgroup μ).mp hC i j hij]
  refine subsingleton_gapSubgroup_of_subsingleton_stokesGapSection q ⊤ hB d fun _ hm _ ↦
    subsingleton_stokesGapSection_top q hq (fun a _ ↦ ?_) (by omega)
  rw [← BlockTriangularGroup.coe_leviDiagBlock hC a]
  exact (BlockTriangularGroup.leviDiagBlock hC a).isUnit

/-- For `‖q‖ ≤ 1`, the Stokes sheaf for `B = scaleRowsBySlopeEval μ C.val` has no nontrivial
global sections when `C ∈ leviSubgroup μ ℂ`. -/
theorem _root_.Units.subsingleton_stokesSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) :
    Subsingleton (StokesSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q))) := by
  have h1 := subsingleton_gapSubgroup_top q hq hC 1
  rw [StokesSection.gapSubgroup_one_eq_top] at h1
  exact Subgroup.topEquiv.symm.injective.subsingleton

end ExactSequence

section NonabelianH1

universe u

variable {ι₀ : Type u} [Fintype ι₀] [DecidableEq ι₀]

/-- For any block-diagonal system and positive gap, passage to the preceding filtration
step detects the trivial torsor. -/
theorem _root_.Units.nonabelianH1_map_stokesFiltrationIncl_eq_one_iff
    (q : ℂˣ)
    [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q))) (Type u)]
    [(Opens.grothendieckTopology (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q))).WEqualsLocallyBijective
      (Type u)]
    {μ : ι₀ → ℤ} {B : ℂ → Matrix ι₀ ι₀ ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} (hd : 0 < d)
    (x : CategoryTheory.Sheaf.NonabelianH1 (stokesFiltrationSheaf q μ B (d + 1))) :
    CategoryTheory.Sheaf.NonabelianH1.map (stokesFiltrationIncl q μ B (Nat.le_succ d)) x = 1 ↔
      x = 1 := by
  apply CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_of_surjective_sections
    (isGroupExtension_stokesFiltrationIncl_stokesFiltrationToGap q μ B hB d hd)
  intro s
  have hi := Limits.initialOpOfTerminal
    (Limits.isTerminalTop (α := Opens (ℂˣ ⧸ Subgroup.zpowers q)))
  obtain ⟨b, hb⟩ := stokesFiltrationToGap_hom_app_surjective q μ B hB d hd (op ⊤) (s.val (op ⊤))
  refine ⟨(GrpCat.sectionsMulEquivOfIsInitial hi).symm b, ?_⟩
  apply (GrpCat.sectionsMulEquivOfIsInitial hi).injective
  rw [GrpCat.sectionsMulEquivOfIsInitial_apply, GrpCat.sectionsMap_apply,
    ← GrpCat.sectionsMulEquivOfIsInitial_apply hi, MulEquiv.apply_symm_apply]
  exact hb.trans (GrpCat.sectionsMulEquivOfIsInitial_apply hi s).symm

end NonabelianH1

end TauCeti
