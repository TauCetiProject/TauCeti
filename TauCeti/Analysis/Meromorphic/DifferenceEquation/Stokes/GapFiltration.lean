/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
import TauCeti.Algebra.Category.Grp.Limits
import TauCeti.Data.Set.Function

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BlockEquation
public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Sheaf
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
  (`isGroupExtension_stokesFiltration_toGap`). Over an open on which `B` is block diagonal,
  `StokesGapSection.blockEquiv` identifies the section space with a product of Hom-block spaces
  by a complex-linear equivalence.
  The isomorphism `stokesGapSheafIsoBlocks` assembles these splittings over all opens.
  Global sections of each positive gap lift by adding the identity, so passage from the next
  step detects trivial torsors (`stokesFiltrationIncl_nonabelianH1_map_eq_one_iff`).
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
  inv_mem' hS z hz := (hS z hz).inv_sub_one (Int.natCast_nonneg d)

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
  eq_bot_iff.mpr fun _ hS ↦ ext fun z hz ↦
    sub_eq_zero.mp ((hS z hz).eq_zero_of_lt (by simpa only [abs_neg] using hd))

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
  fun z hz ↦ by rw [val_restrict h S hz]; exact hS z (stokesDomain_mono h hz)

/-- Restrict a section in `gapSubgroup d` to a smaller open. -/
def restrictGap (h : V ≤ U) (d : ℕ) : gapSubgroup μ B U d →* gapSubgroup μ B V d :=
  ((restrict h).domRestrict (gapSubgroup μ B U d)).codRestrict (gapSubgroup μ B V d)
    fun S ↦ restrict_mem_gapSubgroup h S.property

@[simp] theorem coe_restrictGap (h : V ≤ U) (d : ℕ) (S : gapSubgroup μ B U d) :
    (restrictGap h d S).val = restrict h S.val := (rfl)

@[simp] theorem restrictGap_rfl (d : ℕ) (S : gapSubgroup μ B U d) :
    restrictGap le_rfl d S = S := Subtype.ext (StokesSection.restrict_rfl S.val)

@[simp]
theorem restrictGap_restrictGap {W : Opens (ℂˣ ⧸ Subgroup.zpowers q)}
    (h : V ≤ U) (h' : W ≤ V) (d : ℕ) (S : gapSubgroup μ B U d) :
    restrictGap h' d (restrictGap h d S) = restrictGap (h'.trans h) d S :=
  Subtype.ext (StokesSection.restrict_restrict h h' S.val)

end StokesSection

/-- Presheaf of gap-`d` Stokes sections. -/
@[expose] def stokesFiltrationPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Presheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := GrpCat.of (StokesSection.gapSubgroup μ B U.unop d)
  map h := GrpCat.ofHom (StokesSection.restrictGap h.unop.le d)
  map_id _ := GrpCat.ext fun S ↦ StokesSection.restrictGap_rfl d S
  map_comp f g := GrpCat.ext fun S ↦
    (StokesSection.restrictGap_restrictGap f.unop.le g.unop.le d S).symm

@[simp] theorem stokesFiltrationPresheaf_obj (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U) : (stokesFiltrationPresheaf q μ B d).obj U =
      GrpCat.of (StokesSection.gapSubgroup μ B U.unop d) := rfl

@[simp] theorem stokesFiltrationPresheaf_map (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesFiltrationPresheaf q μ B d).map h =
      GrpCat.ofHom (StokesSection.restrictGap h.unop.le d) := rfl

theorem stokesFiltrationPresheaf_map_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ}
    (h : U ⟶ V) (S : StokesSection.gapSubgroup μ B U.unop d) :
    (stokesFiltrationPresheaf q μ B d).map h S = StokesSection.restrictGap h.unop.le d S := by
  rw [stokesFiltrationPresheaf_map]
  exact GrpCat.ofHom_apply _ _

/-- The gap-`d` Stokes presheaf is a sheaf. -/
theorem stokesFiltrationPresheaf_isSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    (stokesFiltrationPresheaf q μ B d).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ O sf hc ↦ by
    have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1 (stokesPresheaf_isSheaf q μ B)
    let F : ∀ i, StokesSection.gapSubgroup μ B (O i) d := sf
    obtain ⟨S, hS, hSuniq⟩ := hsh O (fun i ↦ (F i).val) fun i j ↦ by
      rw [stokesPresheaf_map_apply, stokesPresheaf_map_apply]; exact congrArg Subtype.val (hc i j)
    refine ⟨⟨S, fun z hz ↦ ?_⟩, fun i ↦ Subtype.ext (hS i),
      fun T hT ↦ Subtype.ext <| hSuniq T.val fun i ↦ congrArg Subtype.val (hT i)⟩
    obtain ⟨i, hi⟩ := mem_stokesDomain_iSup.mp hz
    have he : (StokesSection.restrict (le_iSup O i) S).val z = (F i).val.val z :=
      congrArg (fun T : StokesSection μ B (O i) ↦ T.val z) (hS i)
    rw [StokesSection.val_restrict (le_iSup O i) S hi] at he; exact he ▸ (F i).property z hi

/-- The gap-`d` filtration subsheaf of `stokesSheaf q μ B`. -/
def stokesFiltrationSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Sheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesFiltrationPresheaf q μ B d, stokesFiltrationPresheaf_isSheaf q μ B d⟩

@[simp] theorem stokesFiltrationSheaf_obj (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    (stokesFiltrationSheaf q μ B d).obj = stokesFiltrationPresheaf q μ B d := (rfl)

/-- Sections of the bundled filtration sheaf are sections in the corresponding gap subgroup. -/
def stokesFiltrationSheafObjEquiv (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesFiltrationSheaf q μ B d).obj.obj U ≃* StokesSection.gapSubgroup μ B U.unop d :=
  MulEquiv.refl _

/-- Restriction in the filtration sheaf agrees with restriction in gap subgroup coordinates. -/
@[simp] theorem stokesFiltrationSheafObjEquiv_map (q : ℂˣ) (μ : ι → ℤ)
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
def stokesFiltrationIncl (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationSheaf q μ B d₂ ⟶ stokesFiltrationSheaf q μ B d₁ :=
  ObjectProperty.homMk (stokesFiltrationInclPresheaf q μ B h)

/-- In subgroup coordinates, the inclusion sends a section to the same section at a lower gap. -/
@[simp] theorem stokesFiltrationIncl_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d₂).obj.obj U) :
    stokesFiltrationSheafObjEquiv q μ B d₁ U ((stokesFiltrationIncl q μ B h).hom.app U S) =
      Subgroup.inclusion (StokesSection.gapSubgroup_anti h)
        (stokesFiltrationSheafObjEquiv q μ B d₂ U S) := (rfl)

/-- The filtration inclusion is injective on sections over each open. -/
theorem stokesFiltrationIncl_hom_app_injective (q : ℂˣ) (μ : ι → ℤ)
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
@[simp, reassoc] theorem stokesFiltrationIncl_refl (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    stokesFiltrationIncl q μ B (le_rfl : d ≤ d) = 𝟙 (stokesFiltrationSheaf q μ B d) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl))

/-- Composing filtration inclusions gives the inclusion for the transitive gap inequality. -/
@[simp, reassoc] theorem stokesFiltrationIncl_comp (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃) :
    stokesFiltrationIncl q μ B h₂₃ ≫ stokesFiltrationIncl q μ B h₁₂ =
      stokesFiltrationIncl q μ B (h₁₂.trans h₂₃) :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl))

/-- The forgetful inclusion from a filtration step into the full Stokes presheaf. -/
def stokesFiltrationToPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    stokesFiltrationPresheaf q μ B d ⟶ stokesPresheaf q μ B where
  app U := GrpCat.ofHom (StokesSection.gapSubgroup μ B U.unop d).subtype
  naturality _ _ _ := GrpCat.ext fun _ ↦ rfl

/-- The forgetful inclusion acts by forgetting the gap condition. -/
@[simp] theorem stokesFiltrationToPresheaf_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : StokesSection.gapSubgroup μ B U.unop d) :
    -- The source is definitionally the subgroup by `stokesFiltrationPresheaf_obj`.
    -- Writing that object explicitly keeps the typed application in simp normal form.
    (show GrpCat.of (StokesSection.gapSubgroup μ B U.unop d) ⟶
        (stokesPresheaf q μ B).obj U from (stokesFiltrationToPresheaf q μ B d).app U) S =
      S.val := (rfl)

/-- The inclusion of the gap filtration into the Stokes sheaf. -/
def stokesFiltrationToStokes (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    stokesFiltrationSheaf q μ B d ⟶ stokesSheaf q μ B := ObjectProperty.homMk
  (stokesFiltrationToPresheaf q μ B d ≫ eqToHom (stokesSheaf_obj q μ B).symm)

theorem stokesFiltrationToStokes_hom (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    (stokesFiltrationToStokes q μ B d).hom =
      eqToHom (stokesFiltrationSheaf_obj q μ B d) ≫
        stokesFiltrationToPresheaf q μ B d ≫ eqToHom (stokesSheaf_obj q μ B).symm := by
  -- The source transport makes the statement well-typed without exposing the sheaf definition.
  -- Here the underlying presheaf is definitionally the filtration presheaf, so the cast is the
  -- identity.
  change _ = eqToHom (rfl : stokesFiltrationPresheaf q μ B d = _) ≫ _
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- The inclusion into the full Stokes sheaf is compatible with the filtration inclusions. -/
@[simp, reassoc] theorem stokesFiltrationIncl_comp_toStokes (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationIncl q μ B h ≫ stokesFiltrationToStokes q μ B d₁ =
      stokesFiltrationToStokes q μ B d₂ := by
  have hcomp : stokesFiltrationInclPresheaf q μ B h ≫ stokesFiltrationToPresheaf q μ B d₁ =
      stokesFiltrationToPresheaf q μ B d₂ :=
    NatTrans.ext (funext fun _ ↦ GrpCat.ext fun _ ↦ rfl)
  apply ObjectProperty.hom_ext
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ eqToHom (stokesSheaf_obj q μ B).symm) hcomp)

@[simp] theorem stokesFiltrationToStokes_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (d : ℕ) (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    eqToHom (congrArg (fun P ↦ P.obj U) (stokesSheaf_obj q μ B))
      ((stokesFiltrationToStokes q μ B d).hom.app U S) =
      (stokesFiltrationSheafObjEquiv q μ B d U S).val := by
  have h : (stokesFiltrationToStokes q μ B d).hom ≫ eqToHom (stokesSheaf_obj q μ B) =
      stokesFiltrationToPresheaf q μ B d := by
    calc
      _ = (stokesFiltrationToPresheaf q μ B d ≫ eqToHom (stokesSheaf_obj q μ B).symm) ≫
          eqToHom (stokesSheaf_obj q μ B) :=
        rfl
      _ = stokesFiltrationToPresheaf q μ B d ≫
          (eqToHom (stokesSheaf_obj q μ B).symm ≫ eqToHom (stokesSheaf_obj q μ B)) :=
        Category.assoc _ _ _
      _ = stokesFiltrationToPresheaf q μ B d := by
        rw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [← eqToHom_app]
  exact DFunLike.congr_fun (congrArg (fun f ↦ (f.app U).hom) h) S

instance (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    Mono (stokesFiltrationToStokes q μ B d) :=
  Sheaf.mono_of_injective _ fun U _ _ hST ↦
    (stokesFiltrationSheafObjEquiv q μ B d U).injective <| Subtype.val_injective <| by
      have he := congrArg
        (fun T ↦ eqToHom (congrArg (fun P ↦ P.obj U) (stokesSheaf_obj q μ B)) T) hST
      rw [stokesFiltrationToStokes_hom_app_apply, stokesFiltrationToStokes_hom_app_apply] at he
      exact he

private def stokesFiltrationOneIsoPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) :
    stokesFiltrationPresheaf q μ B 1 ≅ stokesPresheaf q μ B :=
  NatIso.ofComponents
    (fun U ↦ ((MulEquiv.subgroupCongr (StokesSection.gapSubgroup_one_eq_top (U := U.unop))).trans
      Subgroup.topEquiv).toGrpIso) (fun _ ↦ GrpCat.ext fun _ ↦ rfl)

/-- The first positive gap filtration step is the Stokes sheaf. -/
def stokesFiltrationOneIsoStokes (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) :
    stokesFiltrationSheaf q μ B 1 ≅ stokesSheaf q μ B :=
  ObjectProperty.isoMk _
    (stokesFiltrationOneIsoPresheaf q μ B ≪≫ eqToIso (stokesSheaf_obj q μ B).symm)

@[simp] theorem stokesFiltrationOneIsoStokes_hom_eq_toStokes (q : ℂˣ)
    (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) :
    (stokesFiltrationOneIsoStokes q μ B).hom = stokesFiltrationToStokes q μ B 1 := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply GrpCat.ext
  intro S
  -- The equivalence with the top subgroup and the forgetful inclusion both send `S` to `S.val`
  -- before applying the same transport to the Stokes sheaf on `U`.
  rfl

end Filtration

/-! ### Section 2: Additive gap sheaves and Hom-block splitting -/

section Horizontal

variable {r s : Type*} [Fintype r] [Fintype s]

/-- Holomorphic horizontal maps from the model `B₂` to `B₁` vanishing at all entries
specified by `P`. They form a complex vector space under pointwise operations. The false
predicate allows all entries of a rectangular block. -/
structure StokesHorizontalSection (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) where
  /-- Matrix on the punctured plane, extended by zero outside the lift. -/
  val : ℂ → Matrix r s ℂ
  outside : ∀ z ∉ stokesDomain U, val z = 0
  support : ∀ z ∈ stokesDomain U, ∀ i j, P i j → val z i j = 0
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ val z i j) (stokesDomain U)
  horizontal : ∀ z ∈ stokesDomain U, val ((q : ℂ) * z) * B₂ z = B₁ z * val z

namespace StokesHorizontalSection

variable {B₁ : ℂ → Matrix r r ℂ} {B₂ : ℂ → Matrix s s ℂ} {P : r → s → Prop}

@[ext] theorem ext {X Y : StokesHorizontalSection B₁ B₂ P U}
    (h : ∀ z ∈ stokesDomain U, X.val z = Y.val z) : X = Y := by
  have := Set.EqOn.eq_of_notMem (f := X.val) (g := Y.val) (fun z hz ↦ h z hz)
    X.outside Y.outside
  cases X; cases Y; congr

theorem val_injective :
    Function.Injective (val : StokesHorizontalSection B₁ B₂ P U → ℂ → Matrix r s ℂ) :=
  fun _ _ h ↦ ext fun z _ ↦ congrFun h z

instance : Zero (StokesHorizontalSection B₁ B₂ P U) :=
  ⟨⟨0, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ analyticAt_const, by simp⟩⟩

instance : Add (StokesHorizontalSection B₁ B₂ P U) := ⟨fun X Y ↦ ⟨X.val + Y.val,
  fun z hz ↦ by simp [X.outside z hz, Y.outside z hz],
  fun z hz i j h ↦ by simp [X.support z hz i j h, Y.support z hz i j h],
  fun i j z hz ↦ (X.analytic i j z hz).add (Y.analytic i j z hz),
  fun z hz ↦ by simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, X.horizontal z hz,
    Y.horizontal z hz]⟩⟩

instance : Neg (StokesHorizontalSection B₁ B₂ P U) :=
  ⟨fun X ↦ ⟨-X.val, fun z hz ↦ by simp [X.outside z hz],
    fun z hz i j h ↦ by simp [X.support z hz i j h], fun i j z hz ↦ (X.analytic i j z hz).neg,
    fun z hz ↦ by simp [X.horizontal z hz]⟩⟩

instance : Sub (StokesHorizontalSection B₁ B₂ P U) :=
  ⟨fun X Y ↦ X + -Y⟩

instance : SMul ℂ (StokesHorizontalSection B₁ B₂ P U) where
  smul c X :=
    { val := c • X.val
      outside z hz := by simp [X.outside z hz]
      support z hz i j h := by simp [X.support z hz i j h]
      analytic i j z hz := by
        exact (X.analytic i j z hz).const_smul (c := c)
      horizontal z hz := by
        simp only [Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, X.horizontal z hz] }

instance : AddCommGroup (StokesHorizontalSection B₁ B₂ P U) :=
  let _ : SMul ℕ (StokesHorizontalSection B₁ B₂ P U) := ⟨fun n X ↦ (n : ℂ) • X⟩
  let _ : SMul ℤ (StokesHorizontalSection B₁ B₂ P U) := ⟨fun n X ↦ (n : ℂ) • X⟩
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun X Y ↦ (sub_eq_add_neg X.val Y.val).symm)
    (fun X n ↦ Nat.cast_smul_eq_nsmul ℂ n X.val) (fun X n ↦ Int.cast_smul_eq_zsmul ℂ n X.val)

instance : Module ℂ (StokesHorizontalSection B₁ B₂ P U) :=
  Function.Injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ ↦ rfl⟩ val_injective (fun _ _ ↦ rfl)

@[simp] theorem val_zero (z : ℂ) : (0 : StokesHorizontalSection B₁ B₂ P U).val z = 0 := (rfl)
@[simp] theorem val_add (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X + Y).val z = X.val z + Y.val z := (rfl)
@[simp] theorem val_neg (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (-X).val z = -X.val z := (rfl)
@[simp] theorem val_sub (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X - Y).val z = X.val z - Y.val z := by rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_smul (c : ℂ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (c • X).val z = c • X.val z := (rfl)

@[simp] theorem val_nsmul (n : ℕ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).val z = n • X.val z := Nat.cast_smul_eq_nsmul ℂ n (X.val z)

@[simp] theorem val_zsmul (n : ℤ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).val z = n • X.val z := Int.cast_smul_eq_zsmul ℂ n (X.val z)

/-- Extend a local horizontal section by zero off the lift. -/
def ofLocal (X : ℂ → Matrix r s ℂ)
    (hs : ∀ z ∈ stokesDomain U, ∀ i j, P i j → X z i j = 0)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ X z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U, X ((q : ℂ) * z) * B₂ z = B₁ z * X z) :
    StokesHorizontalSection B₁ B₂ P U where
  val := open scoped Classical in (stokesDomain U).indicator X
  outside _ hz := by classical exact Set.indicator_of_notMem hz X
  support z hz i j h := by classical rw [Set.indicator_of_mem hz]; exact hs z hz i j h
  analytic i j := (ha i j).congr (isOpen_stokesDomain U) fun _ hz ↦ by
    classical exact congrArg (fun M ↦ M i j) (Set.indicator_of_mem hz X).symm
  horizontal z hz := by
    classical rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mul_mem_stokesDomain hz), hh z hz]

@[simp] theorem val_ofLocal (X : ℂ → Matrix r s ℂ) (hs ha hh) (hz : z ∈ stokesDomain U) :
    (ofLocal (B₁ := B₁) (B₂ := B₂) (U := U) (P := P) X hs ha hh).val z = X z := by
  classical exact Set.indicator_of_mem hz X

/-- Restriction to a smaller open as a complex-linear map. -/
def restrict (h : V ≤ U) :
    StokesHorizontalSection B₁ B₂ P U →ₗ[ℂ] StokesHorizontalSection B₁ B₂ P V where
  toFun X := ofLocal X.val (fun z hz ↦ X.support z (stokesDomain_mono h hz))
    (fun i j ↦ (X.analytic i j).mono (stokesDomain_mono h))
    (fun z hz ↦ X.horizontal z (stokesDomain_mono h hz))
  map_add' X Y := ext fun _ hz ↦ by
    simp only [val_ofLocal _ _ _ _ hz, val_add]
  map_smul' c X := ext fun _ hz ↦ by
    simp only [RingHom.id_apply, val_ofLocal _ _ _ _ hz, val_smul]

@[simp] theorem val_restrict (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U)
    (hz : z ∈ stokesDomain V) :
    (restrict h X).val z = X.val z := by classical exact Set.indicator_of_mem hz X.val

@[simp] theorem restrict_rfl (X : StokesHorizontalSection B₁ B₂ P U) : restrict le_rfl X = X :=
  StokesHorizontalSection.ext fun _ hz ↦ val_restrict le_rfl X hz

@[simp]
theorem restrict_restrict
    {W : Opens (ℂˣ ⧸ Subgroup.zpowers q)} (h : V ≤ U) (h' : W ≤ V)
    (X : StokesHorizontalSection B₁ B₂ P U) :
    restrict h' (restrict h X) =
      restrict (h'.trans h) X :=
  StokesHorizontalSection.ext fun _ hz ↦ by
    rw [val_restrict h' _ hz, val_restrict h _
      (stokesDomain_mono h' hz), val_restrict (h'.trans h) _ hz]

end StokesHorizontalSection

/-- Presheaf of horizontal matrices with prescribed support. -/
@[expose] def stokesHorizontalPresheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U :=
      AddCommGrpCat.of (StokesHorizontalSection B₁ B₂ P U.unop)
  map h :=
      AddCommGrpCat.ofHom (StokesHorizontalSection.restrict h.unop.le).toAddMonoidHom
  map_id _ := AddCommGrpCat.ext fun X ↦ StokesHorizontalSection.restrict_rfl X
  map_comp f g := AddCommGrpCat.ext fun X ↦
    (StokesHorizontalSection.restrict_restrict f.unop.le g.unop.le X).symm

@[simp] theorem stokesHorizontalPresheaf_obj
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesHorizontalPresheaf q B₁ B₂ P).obj U =
      AddCommGrpCat.of (StokesHorizontalSection B₁ B₂ P U.unop) := (rfl)

@[simp] theorem stokesHorizontalPresheaf_map
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesHorizontalPresheaf q B₁ B₂ P).map h =
      AddCommGrpCat.ofHom (StokesHorizontalSection.restrict h.unop.le).toAddMonoidHom :=
  (rfl)

theorem stokesHorizontalPresheaf_map_apply
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V)
    (X : StokesHorizontalSection B₁ B₂ P U.unop) :
    (stokesHorizontalPresheaf q B₁ B₂ P).map h X =
      StokesHorizontalSection.restrict h.unop.le X := by
  rw [stokesHorizontalPresheaf_map]
  exact AddCommGrpCat.ofHom_apply _ _

/-- The horizontal presheaf is a sheaf. -/
theorem stokesHorizontalPresheaf_isSheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    (stokesHorizontalPresheaf q B₁ B₂ P).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ O sf hc ↦ by
    let X : ∀ k, StokesHorizontalSection B₁ B₂ P (O k) := sf
    obtain ⟨G, hG, _⟩ := exists_gluing_stokesDomain (q := q) (W := O)
      (fun k ↦ (X k).val) (fun _ ↦ 0)
      fun k l z hk hl ↦ by
        exact val_eq_val_of_restrict_eq_of_mem_stokesDomain (F := StokesHorizontalSection B₁ B₂ P)
          StokesHorizontalSection.val (fun h x ↦ StokesHorizontalSection.restrict h x)
          StokesHorizontalSection.val_restrict (x := X k) (y := X l) (hc k l) hk hl
    let S : StokesHorizontalSection B₁ B₂ P (iSup O) := StokesHorizontalSection.ofLocal G
      (fun z hz i j hne ↦ by obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz; rw [hG k z hk]
                             exact (X k).support z hk i j hne)
      (analyticOnNhd_stokesDomain_iSup_of_eqOn hG fun k ↦ (X k).analytic)
      (horizontal_stokesDomain_iSup_of_eqOn hG fun k ↦ (X k).horizontal)
    have hSval (z) (hz : z ∈ stokesDomain (iSup O)) : S.val z = G z :=
      StokesHorizontalSection.val_ofLocal G _ _ _ hz
    refine ⟨S, fun k ↦ StokesHorizontalSection.ext fun z hz ↦ ?_,
      fun T hT ↦ StokesHorizontalSection.ext fun z hz ↦ ?_⟩
    · rw [stokesHorizontalPresheaf_map_apply, StokesHorizontalSection.val_restrict _ _ hz,
        hSval z (stokesDomain_mono (le_iSup O k) hz), hG k z hz]
    · exact (val_eq_of_restrict_eq_of_mem_stokesDomain_iSup (F := StokesHorizontalSection B₁ B₂ P)
        StokesHorizontalSection.val (fun h x ↦ StokesHorizontalSection.restrict h x)
        StokesHorizontalSection.val_restrict (x := T) (y := X) hT hG hz).trans (hSval z hz).symm

/-- The abelian sheaf of horizontal matrices on `ℂˣ ⧸ ⟨q⟩`. -/
def stokesHorizontalSheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesHorizontalPresheaf q B₁ B₂ P, stokesHorizontalPresheaf_isSheaf q B₁ B₂ P⟩

@[simp] theorem stokesHorizontalSheaf_obj
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj = stokesHorizontalPresheaf q B₁ B₂ P := (rfl)

/-- Sections of the bundled horizontal sheaf in horizontal matrix coordinates. -/
def stokesHorizontalSheafObjEquiv (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U ≃+ StokesHorizontalSection B₁ B₂ P U.unop :=
  AddEquiv.refl _

/-- Restriction in the horizontal sheaf agrees with restriction in section coordinates. -/
@[simp] theorem stokesHorizontalSheafObjEquiv_map (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ)
    (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (X : (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U) :
    stokesHorizontalSheafObjEquiv q B₁ B₂ P V ((stokesHorizontalSheaf q B₁ B₂ P).obj.map f X) =
      StokesHorizontalSection.restrict f.unop.le (stokesHorizontalSheafObjEquiv q B₁ B₂ P U X) :=
  (rfl)

end Horizontal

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
  let S : StokesSection μ B U := StokesSection.ofLocal (fun z ↦ 1 + X.val z)
    (fun z hz ↦ Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mpr <| by
      rw [add_sub_cancel_left]
      exact (Matrix.raisesDegree_neg_of_apply_eq_zero (d := (n : ℤ))
        fun i j h ↦ X.support z hz i j h.ne).mono (by omega))
    (fun i j _ hz ↦ analyticAt_const.add (X.analytic i j _ hz))
    (fun z hz ↦ by simp [X.horizontal z hz, add_mul, mul_add])
  ⟨S, fun z hz ↦ by
    have hv : S.val z = 1 + X.val z := StokesSection.val_ofLocal _ _ _ _ hz
    rw [hv, add_sub_cancel_left]
    exact Matrix.raisesDegree_neg_of_apply_eq_zero fun i j h ↦ X.support z hz i j h.ne⟩

@[simp] theorem val_oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (X : StokesGapSection μ B U n)
    (hz : z ∈ stokesDomain U) : (oneAdd hn X).val.val z = 1 + X.val z :=
  StokesSection.val_ofLocal _ _ _ _ hz

/-- The section lift by adding the identity commutes with restriction. -/
@[simp] theorem restrictGap_oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (h : V ≤ U)
    (X : StokesGapSection μ B U n) :
    StokesSection.restrictGap h n (oneAdd hn X) = oneAdd hn (restrict h X) :=
  Subtype.ext <| StokesSection.ext fun z hz ↦ by
    rw [StokesSection.coe_restrictGap, StokesSection.val_restrict h _ hz,
      val_oneAdd hn _ (stokesDomain_mono h hz), val_oneAdd hn _ hz, val_restrict h _ hz]

end StokesGapSection

/-- The gap presheaf imposes vanishing away from the single slope difference `d`. -/
abbrev stokesGapPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :=
  stokesHorizontalPresheaf q B B (fun i j ↦ μ j - μ i ≠ d)

/-- The abelian sheaf of gap-`d` horizontal blocks on `ℂˣ ⧸ ⟨q⟩`. -/
abbrev stokesGapSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :=
  stokesHorizontalSheaf q B B (fun i j ↦ μ j - μ i ≠ d)

/-- The underlying presheaf of the gap sheaf is the gap presheaf. -/
theorem stokesGapSheaf_obj (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :
    (stokesGapSheaf q μ B d).obj = stokesGapPresheaf q μ B d := (rfl)

/-- Sections of the gap sheaf in the coordinates of the corresponding horizontal blocks. -/
abbrev stokesGapSheafObjEquiv (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :=
  stokesHorizontalSheafObjEquiv q B B (fun i j ↦ μ j - μ i ≠ d) U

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
    StokesGapSection μ B U d ≃ₗ[ℂ] ∀ a : ℤ, StokesBlockSection μ B U a (a + d) where
  toFun X := StokesGapSection.toBlocks X
  invFun := ofBlocks hB
  map_add' := StokesGapSection.toBlocks.map_add
  map_smul' := StokesGapSection.toBlocks.map_smul
  left_inv X := StokesHorizontalSection.ext fun z hz ↦ by
    rw [ofBlocks_val hB _ hz]; ext i j
    by_cases h : μ j - μ i = d
    · rw [Matrix.ofGradeBlocks_apply_of_eq μ μ d _ h, StokesGapSection.toBlocks_val X (μ i) hz,
        Matrix.toBlock_apply]
    · rw [Matrix.ofGradeBlocks_apply_of_ne μ μ d _ h, X.support z hz i j h]
  right_inv Y := funext fun a ↦ StokesHorizontalSection.ext fun z hz ↦ by
    rw [StokesGapSection.toBlocks_val _ a hz, ofBlocks_val hB Y hz, Matrix.ofGradeBlocks_toBlock]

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
abbrev stokesBlockSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (a b : ℤ) :=
  stokesHorizontalSheaf q (fun z ↦ (B z).toSquareBlock μ a)
    (fun z ↦ (B z).toSquareBlock μ b) (fun _ _ ↦ False)

variable (q μ B) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d)

private def gapBlocks (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    StokesGapSection μ B U d ≃ₗ[ℂ] ∀ a : ℤ, StokesBlockSection μ B U a (a + d) :=
  StokesGapSection.blockEquiv (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))

/-- The projection of the gap sheaf to one of its Hom blocks. -/
def stokesGapProjection (a : ℤ) :
    stokesGapSheaf q μ B d ⟶ stokesBlockSheaf q μ B a (a + d) :=
  ObjectProperty.homMk
    { app _ := AddCommGrpCat.ofHom <|
        (Pi.evalAddMonoidHom _ a).comp StokesGapSection.toBlocks.toAddMonoidHom
      naturality _ _ f := AddCommGrpCat.ext fun X ↦
        StokesGapSection.toBlocks_restrict f.unop.le X a }

/-- On sections, a gap projection takes the indicated block of the block decomposition. -/
@[simp] theorem stokesGapProjection_hom_app_apply (a : ℤ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (X : (stokesGapSheaf q μ B d).obj.obj U) :
    stokesHorizontalSheafObjEquiv q (fun z ↦ (B z).toSquareBlock μ a)
      (fun z ↦ (B z).toSquareBlock μ (a + d)) (fun _ _ ↦ False) U
      ((stokesGapProjection q μ B d a).hom.app U X) =
      StokesGapSection.toBlocks (stokesGapSheafObjEquiv q μ B d U X) a := (rfl)

/-- The gap sheaf is the product of its Hom blocks, with the displayed projections. -/
def stokesGapIsLimit :
    IsLimit (Fan.mk (stokesGapSheaf q μ B d) (stokesGapProjection q μ B d)) := by
  refine Fan.IsLimit.mk _ (fun s ↦ ObjectProperty.homMk
    { app := fun U ↦ AddCommGrpCat.ofHom <|
        (gapBlocks q μ B d hB U.unop).symm.toAddMonoidHom.comp
          (AddMonoidHom.pi fun a ↦ ((s.proj a).hom.app U).hom)
      naturality := ?_ }) ?_ ?_
  · intro U V f
    apply AddCommGrpCat.ext
    intro X
    refine Eq.trans ?_ (StokesGapSection.blockEquiv_symm_restrict f.unop.le
      (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz)) (d := d) (fun a ↦ (s.proj a).hom.app U X))
    exact congrArg (gapBlocks q μ B d hB V.unop).symm (funext fun a ↦
      ConcreteCategory.congr_hom ((s.proj a).hom.naturality f) X)
  · intro s a
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun X ↦ ?_))
    exact congrFun ((gapBlocks q μ B d hB U.unop).apply_symm_apply
      (fun b ↦ (s.proj b).hom.app U X)) a
  · intro s m hm
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U ↦ AddCommGrpCat.ext fun X ↦ ?_))
    apply (gapBlocks q μ B d hB U.unop).injective
    refine Eq.trans ?_ ((gapBlocks q μ B d hB U.unop).apply_symm_apply
      (fun b ↦ (s.proj b).hom.app U X)).symm
    funext a
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) (hm a)) U) X

/-- The canonical decomposition of the gap sheaf into slope blocks. -/
def stokesGapSheafIsoBlocks :
    stokesGapSheaf q μ B d ≅ ∏ᶜ fun a : ℤ ↦ stokesBlockSheaf q μ B a (a + d) :=
  (stokesGapIsLimit q μ B d hB).conePointUniqueUpToIso (limit.isLimit _)

/-- The canonical decomposition followed by a product projection is the gap projection. -/
@[simp, reassoc] theorem stokesGapSheafIsoBlocks_hom_comp_π (a : ℤ) :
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
    StokesSection.gapSubgroup μ B U d →* Multiplicative (StokesGapSection μ B U d) where
  toFun S := Multiplicative.ofAdd (degCompSection hB S)
  map_one' := Multiplicative.toAdd.injective <| StokesHorizontalSection.ext fun z hz ↦ by
    simp only [toAdd_ofAdd, toAdd_one, degCompSection_val hB _ hz,
      StokesHorizontalSection.val_zero,
      Subgroup.coe_one, StokesSection.val_one, sub_self, Matrix.degreeComponent_zero]
  map_mul' S T := Multiplicative.toAdd.injective <| StokesHorizontalSection.ext fun z hz ↦ by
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
    StokesSection.coe_restrictGap, StokesSection.val_restrict h _ hz]

/-- Sheaf morphism extracting the gap-`d` component from `stokesFiltrationSheaf q μ B d`. -/
def stokesFiltrationToGap (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) :
    stokesFiltrationSheaf q μ B d ⟶ (abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d) :=
  ObjectProperty.homMk
    { app U := GrpCat.ofHom <|
        (abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U).toMonoidHom.comp
          (stokesFiltrationToGapHom fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
      naturality U V f := GrpCat.ext fun S ↦ by
        let eV := abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) V
        let hU (z : ℂ) (hz : z ∈ stokesDomain U.unop) := hB z (ne_zero_of_mem_stokesDomain hz)
        have h := stokesFiltrationToGapHom_restrictGap f.unop.le hU S
        exact (congrArg eV (Multiplicative.toAdd.injective h)).trans
          (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) f
            (stokesFiltrationToGapHom hU S)).symm }

/-- The gap morphism in subgroup coordinates is the degree-component homomorphism. -/
@[simp] theorem stokesFiltrationToGap_hom_app_apply (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    (stokesFiltrationToGap q μ B hB d).hom.app U S =
      abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U
        (.ofAdd ((stokesGapSheafObjEquiv q μ B d U).symm
          (stokesFiltrationToGapHom (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
            (stokesFiltrationSheafObjEquiv q μ B d U S)).toAdd)) := (rfl)

@[simp] theorem stokesFiltrationToGap_hom_app_symm_toAdd (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    stokesGapSheafObjEquiv q μ B d U
      ((abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U).symm
        ((stokesFiltrationToGap q μ B hB d).hom.app U S)).toAdd =
      (stokesFiltrationToGapHom (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
        (stokesFiltrationSheafObjEquiv q μ B d U S)).toAdd := by
  rw [stokesFiltrationToGap_hom_app_apply, MulEquiv.symm_apply_apply,
    toAdd_ofAdd, AddEquiv.apply_symm_apply]

private def stokesGapSheafGroupObjEquiv (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (d : ℕ) (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Multiplicative (StokesGapSection μ B U.unop d) ≃*
      ((abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d)).obj.obj U :=
  (stokesGapSheafObjEquiv q μ B d U).symm.toMultiplicative.trans
    (abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U)

private theorem stokesFiltrationToGap_hom_app_eq_groupObjEquiv (q : ℂˣ) (μ : ι → ℤ)
    (B : ℂ → Matrix ι ι ℂ) (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ)
    (S : (stokesFiltrationSheaf q μ B d).obj.obj U) :
    (stokesFiltrationToGap q μ B hB d).hom.app U S =
      stokesGapSheafGroupObjEquiv q μ B d U
        (stokesFiltrationToGapHom (fun z hz ↦ hB z (ne_zero_of_mem_stokesDomain hz))
          (stokesFiltrationSheafObjEquiv q μ B d U S)) := by
  rw [stokesFiltrationToGap_hom_app_apply, stokesGapSheafGroupObjEquiv, MulEquiv.trans_apply,
    AddEquiv.toMultiplicative_apply_apply]

/-- On each open, every section of the positive gap quotient lifts to the Stokes filtration. -/
theorem stokesFiltrationToGap_surjective (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    Function.Surjective ((stokesFiltrationToGap q μ B hB d).hom.app U) := by
  intro X
  let e := stokesGapSheafGroupObjEquiv q μ B d U
  let eD := stokesFiltrationSheafObjEquiv q μ B d U
  let S := StokesGapSection.oneAdd hd (e.symm X).toAdd
  refine ⟨eD.symm S, ?_⟩
  rw [stokesFiltrationToGap_hom_app_eq_groupObjEquiv, eD.apply_symm_apply]
  dsimp only [S]
  rw [stokesFiltrationToGapHom_oneAdd, ofAdd_toAdd]
  exact e.apply_symm_apply X

/-- For `d > 0` and a model `B` block diagonal for `μ` on `ℂˣ`, the sheaves of groups
form an exact sequence `1 → Λ_{d+1} → Λ_d → 𝒢_d → 1`. -/
theorem isGroupExtension_stokesFiltration_toGap (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d) :
    CategoryTheory.Sheaf.IsGroupExtension (stokesFiltrationIncl q μ B (Nat.le_succ d))
      (stokesFiltrationToGap q μ B hB d) where
  injective := stokesFiltrationIncl_hom_app_injective q μ B (Nat.le_succ d)
  range_eq_ker U := by
    let e := stokesGapSheafGroupObjEquiv q μ B d U
    let eD := stokesFiltrationSheafObjEquiv q μ B d U
    let eNext := stokesFiltrationSheafObjEquiv q μ B (d + 1) U
    let hBU (z : ℂ) (hz : z ∈ stokesDomain U.unop) := hB z (ne_zero_of_mem_stokesDomain hz)
    ext S
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]
    have hπ : ((stokesFiltrationToGap q μ B hB d).hom.app U).hom S =
        e (stokesFiltrationToGapHom hBU (eD S)) :=
      stokesFiltrationToGap_hom_app_eq_groupObjEquiv q μ B hB d U S
    rw [hπ, e.map_eq_one_iff, ← StokesSection.mem_gapSubgroup_succ_iff hBU]
    constructor
    · rintro ⟨T, rfl⟩
      rw [stokesFiltrationIncl_hom_app_apply]
      exact (eNext T).property
    · intro h
      let T : StokesSection.gapSubgroup μ B U.unop (d + 1) := ⟨(eD S).val, h⟩
      have hinc : eD ((stokesFiltrationIncl q μ B (Nat.le_succ d)).hom.app U (eNext.symm T)) =
          eD S := by
        exact (stokesFiltrationIncl_hom_app_apply q μ B (Nat.le_succ d) U (eNext.symm T)).trans
          (congrArg (Subgroup.inclusion (StokesSection.gapSubgroup_anti (Nat.le_succ d)))
            (eNext.apply_symm_apply T))
      exact ⟨eNext.symm T, eD.injective hinc⟩
  isLocallySurjective := Presheaf.isLocallySurjective_of_surjective _ _
    (stokesFiltrationToGap_surjective q μ B hB d hd)

/-! ### Section 4: Global-section vanishing for the integral-slope model -/

/-- For `‖q‖ ≤ 1`, a strictly upper Hom block of the integral-slope model has no nonzero global
sections. -/
theorem subsingleton_stokesBlockSection_top_of_lt (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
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

/-- For `‖q‖ ≤ 1`, the positive gaps of a model with invertible slope blocks have no nonzero
global sections. -/
theorem subsingleton_stokesGapSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : Matrix ι ι ℂ} (hC : ∀ a : ℤ, IsUnit (C.toSquareBlock μ a)) {d : ℕ} (hd : 0 < d) :
    Subsingleton (StokesGapSection μ (scaleRowsBySlopeEval μ C)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) :=
  letI (a : ℤ) : Subsingleton (StokesBlockSection μ (scaleRowsBySlopeEval μ C)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) a (a + d)) :=
    subsingleton_stokesBlockSection_top_of_lt q hq (hC a) (by omega)
  StokesGapSection.toBlocks_injective.subsingleton

/-- Vanishing of sections of the positive graded pieces from step `d` onward over an open `U`
implies vanishing at step `d` of the finite filtration over `U`. -/
theorem subsingleton_gapSubgroup_of_subsingleton_stokesGapSection (q : ℂˣ)
    {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ)
    (hgap : ∀ m : ℕ, max d 1 ≤ m → Subsingleton (StokesGapSection μ B U m)) :
    Subsingleton (StokesSection.gapSubgroup μ B U d) := by
  let N : ℕ := (2 * ∑ i, |μ i|).toNat + 1
  have hpos (k m : ℕ) (hm : N ≤ m + k) (hdm : max d 1 ≤ m) :
      Subsingleton (StokesSection.gapSubgroup μ B U m) := by
    induction k generalizing m with
    | zero =>
      rw [StokesSection.gapSubgroup_eq_bot_of_lt (by dsimp [N] at hm; omega)]
      infer_instance
    | succ k ih =>
      have hE := isGroupExtension_stokesFiltration_toGap q μ B hB m (by omega)
      have hsub := ih (m + 1) (by omega) (by omega)
      let e := abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B m) (op U)
      let : Subsingleton (StokesGapSection μ B U m) := hgap m hdm
      exact hE.subsingleton_obj hsub ((stokesGapSheafObjEquiv q μ B m (op U)).injective.comp
        (Multiplicative.toAdd.injective.comp e.symm.injective)).subsingleton
  by_cases hd : d = 0
  · subst hd; have h1 := hpos N 1 (by omega) (by decide)
    rw [StokesSection.gapSubgroup_zero_eq_top]
    rwa [StokesSection.gapSubgroup_one_eq_top] at h1
  · exact hpos N d (by omega) (by omega)

/-- For `‖q‖ ≤ 1`, every step of the gap filtration for the integral-slope Levi model has
trivial global sections. -/
theorem subsingleton_gapSubgroup_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) (d : ℕ) :
    Subsingleton (StokesSection.gapSubgroup μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) := by
  let hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → scaleRowsBySlopeEval μ C.val z i j = 0 :=
    fun z _ i j hij ↦ by simp [scaleRowsBySlopeEval_apply, (mem_leviSubgroup μ).mp hC i j hij]
  refine subsingleton_gapSubgroup_of_subsingleton_stokesGapSection q hB ⊤ d fun _ hm ↦
    subsingleton_stokesGapSection_top q hq (fun a ↦ ?_) (by omega)
  rw [← BlockTriangularGroup.coe_leviDiagBlock hC a]
  exact (BlockTriangularGroup.leviDiagBlock hC a).isUnit

/-- For `‖q‖ ≤ 1`, the integral-slope Stokes sheaf has no nontrivial global sections. -/
theorem subsingleton_stokesSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) :
    Subsingleton (StokesSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q))) := by
  have h1 := subsingleton_gapSubgroup_top q hq hC 1
  rw [StokesSection.gapSubgroup_one_eq_top] at h1
  exact Subgroup.topEquiv.symm.injective.subsingleton

end ExactSequence

section NonabelianH1

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]

/-- For any block-diagonal system and positive gap, passage to the preceding filtration
step detects the trivial torsor. A global gap section lifts by adding the identity. -/
theorem stokesFiltrationIncl_nonabelianH1_map_eq_one_iff
    (q : ℂˣ) {μ : ι₀ → ℤ} {B : ℂ → Matrix ι₀ ι₀ ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} (hd : 0 < d)
    (x : CategoryTheory.Sheaf.NonabelianH1 (stokesFiltrationSheaf q μ B (d + 1))) :
    CategoryTheory.Sheaf.NonabelianH1.map (stokesFiltrationIncl q μ B (Nat.le_succ d)) x = 1 ↔
      x = 1 := by
  apply CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_of_surjective_sections
    (isGroupExtension_stokesFiltration_toGap q μ B hB d hd)
  intro s
  have hi := Limits.initialOpOfTerminal
    (Limits.isTerminalTop (α := Opens (ℂˣ ⧸ Subgroup.zpowers q)))
  obtain ⟨b, hb⟩ := stokesFiltrationToGap_surjective q μ B hB d hd (op ⊤) (s.val (op ⊤))
  refine ⟨(GrpCat.sectionsMulEquivOfIsInitial hi).symm b, ?_⟩
  apply (GrpCat.sectionsMulEquivOfIsInitial hi).injective
  rw [GrpCat.sectionsMulEquivOfIsInitial_apply, GrpCat.sectionsMap_apply,
    ← GrpCat.sectionsMulEquivOfIsInitial_apply hi, MulEquiv.apply_symm_apply]
  exact hb.trans (GrpCat.sectionsMulEquivOfIsInitial_apply hi s).symm

end NonabelianH1

end TauCeti
