/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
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
import Mathlib.Data.Set.UnionLift

/-!
# The gap filtration of the integral-slope q-Stokes sheaf

For an integral slope labelling `μ : ι → ℤ` and a model `B : ℂ → Matrix ι ι ℂ`, the group
`StokesSection μ B U` carries a descending finite central filtration by normal subgroups
`StokesSection.gapSubgroup μ B U d` of sections agreeing with `1` below slope gap `d`.

* Commutators add positive gap bounds (`StokesSection.commutator_mem_gapSubgroup`), and the
  filtration is trivial for `d > 2 * ∑ i, |μ i|` (`StokesSection.gapSubgroup_eq_bot_of_lt`).
* The subsheaves `stokesFiltrationSheaf q μ B d` map onto the additive gap sheaves
  `stokesGapSheaf q μ B d` with kernel `stokesFiltrationSheaf q μ B (d + 1)`
  (`isGroupExtension_stokesFiltration_toGap`). When `B` is block diagonal for `μ`, each gap sheaf
  splits into Hom blocks (`StokesGapSection.blockEquiv`).
* For `B(z) = scaleRowsBySlopeEval μ C.val z` with `C ∈ leviSubgroup μ ℂ` and `‖q‖ ≤ 1`,
  positive-gap global sections vanish (`subsingleton_stokesGapSection_top`), hence so do global
  sections of every filtration step (`subsingleton_stokesFiltration_top`) and of the full Stokes
  sheaf (`subsingleton_stokesSection_top`), giving `NonabelianH1` exactness consequences.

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

/-! ### Helpers -/

private lemma glue_matrix_on_stokesDomain {κ r s : Type*} {O : κ → Opens (ℂˣ ⧸ Subgroup.zpowers q)}
    (F : κ → ℂ → Matrix r s ℂ)
    (hagree : ∀ k l z, z ∈ stokesDomain (O k) → z ∈ stokesDomain (O l) → F k z = F l z) :
    ∃ G : ℂ → Matrix r s ℂ, ∀ k z, z ∈ stokesDomain (O k) → G z = F k z :=
  let G₀ := Set.iUnionLift (fun k ↦ stokesDomain (O k)) (fun k z ↦ F k z) hagree _ Set.Subset.rfl
  ⟨Function.extend Subtype.val G₀ fun _ ↦ 0, fun k z hz ↦
    (Subtype.val_injective.extend_apply G₀ (fun _ ↦ 0) ⟨z, Set.mem_iUnion.mpr ⟨k, hz⟩⟩).trans
      (Set.iUnionLift_of_mem ⟨z, Set.mem_iUnion.mpr ⟨k, hz⟩⟩ (i := k) hz)⟩

private lemma isLocallySurjective_of_app_surjective {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {F G : CategoryTheory.Sheaf J GrpCat} (f : F ⟶ G)
    (h : ∀ U : Cᵒᵖ, Function.Surjective (f.hom.app U)) :
    CategoryTheory.Sheaf.IsLocallySurjective f :=
  (CategoryTheory.Sheaf.isLocallySurjective_sheafToPresheaf_map_iff f).mpr
    (Presheaf.isLocallySurjective_of_surjective J f.hom h)

private lemma raisesDegree_of_support_eq {α : Type*} {μ : α → ℤ} {d : ℤ} {M : Matrix α α ℂ}
    (hs : ∀ i j, μ j - μ i ≠ d → M i j = 0) : M.RaisesDegree (fun i ↦ -μ i) d :=
  raisesDegree_iff.mpr fun i j hne ↦ by have := not_not.mp fun h ↦ hne (hs i j h); omega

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
  inv_mem' {S} hS z hz := if hd : d = 0 then hd ▸
    (Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mp (S⁻¹.triangular z hz)).mono (by omega)
    else (hS z hz).inv_sub_one (by omega)

variable {μ B}

@[simp] theorem mem_gapSubgroup_iff {d : ℕ} {S : StokesSection μ B U} :
    S ∈ gapSubgroup μ B U d ↔
      ∀ z ∈ stokesDomain U, (S.val z - 1).RaisesDegree (fun i ↦ -μ i) d := Iff.rfl

theorem gapSubgroup_one_eq_top : gapSubgroup μ B U 1 = ⊤ :=
  eq_top_iff.mpr fun S _ z hz ↦ blockUnitriangular_iff_raisesDegree_sub_one.mp (S.triangular z hz)

theorem gapSubgroup_zero_eq_top : gapSubgroup μ B U 0 = ⊤ :=
  eq_top_iff.mpr fun S _ z hz ↦
    (blockUnitriangular_iff_raisesDegree_sub_one.mp (S.triangular z hz)).mono (by omega)

theorem gapSubgroup_antitone {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    gapSubgroup μ B U d₂ ≤ gapSubgroup μ B U d₁ :=
  fun _ hS z hz ↦ (hS z hz).mono (by exact_mod_cast h)

/-- Beyond `2 * ∑ i, |μ i|`, the gap filtration subgroup is trivial. -/
theorem gapSubgroup_eq_bot_of_lt {d : ℕ} (hd : 2 * ∑ i, |μ i| < (d : ℤ)) :
    gapSubgroup μ B U d = ⊥ :=
  eq_bot_iff.mpr fun _ hS ↦ ext fun z hz ↦
    sub_eq_zero.mp ((hS z hz).eq_zero_of_lt (by simpa only [abs_neg] using hd))

/-- Group commutators add positive gap bounds. -/
theorem commutator_mem_gapSubgroup {d₁ d₂ : ℕ} {S T : StokesSection μ B U}
    (hS : S ∈ gapSubgroup μ B U d₁) (hT : T ∈ gapSubgroup μ B U d₂) :
    ⁅S, T⁆ ∈ gapSubgroup μ B U (max d₁ 1 + max d₂ 1) := fun z hz ↦ by
  have step {d : ℕ} {R : StokesSection μ B U} (hR : R ∈ gapSubgroup μ B U d) :
      (R.val z - 1).RaisesDegree (fun i ↦ -μ i) (max d 1 : ℕ) :=
    if h : d = 0 then h ▸ blockUnitriangular_iff_raisesDegree_sub_one.mp (R.triangular z hz)
    else by simpa [Nat.max_eq_left (Nat.pos_of_ne_zero h)] using hR z hz
  simpa only [commutatorElement_def, val_mul, val_inv, Nat.cast_add] using
    (step hS).commutator_sub_one (by positivity) (step hT) (by positivity)

/-- For positive gaps, commutators lie in the sum gap subgroup. -/
theorem commutator_mem_gapSubgroup_add {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂)
    {S T : StokesSection μ B U} (hS : S ∈ gapSubgroup μ B U d₁) (hT : T ∈ gapSubgroup μ B U d₂) :
    ⁅S, T⁆ ∈ gapSubgroup μ B U (d₁ + d₂) := by
  simpa only [Nat.max_eq_left h₁, Nat.max_eq_left h₂] using commutator_mem_gapSubgroup hS hT

/-- Every step of the gap filtration is a normal subgroup. -/
instance gapSubgroup_normal (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ) : (gapSubgroup μ B U d).Normal :=
  ⟨fun S hS T z hz ↦ by
    have hT0 : (T.val z).RaisesDegree (fun i ↦ -μ i) 0 :=
      ((Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mp (T.triangular z hz)).mono
        (by omega)).of_sub_one
    have heq : T.val z * S.val z * (T.val z)⁻¹ - 1 = T.val z * (S.val z - 1) * (T.val z)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
        Matrix.mul_nonsing_inv _ (T.triangular z hz).isUnit_det]
    simpa only [val_mul, val_inv, heq, zero_add, add_zero] using (hT0.mul (hS z hz)).mul hT0.inv⟩

/-- The gap filtration is central: `[Λ, Λ_d] ⊆ Λ_{d+1}` for all `d`. -/
theorem commutator_top_gapSubgroup_le (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℕ) :
    ⁅(⊤ : Subgroup (StokesSection μ B U)), gapSubgroup μ B U d⁆ ≤ gapSubgroup μ B U (d + 1) :=
  Subgroup.commutator_le.mpr fun S _ T hT ↦
    gapSubgroup_antitone (show d + 1 ≤ max 1 1 + max d 1 by omega) <|
      commutator_mem_gapSubgroup (mem_gapSubgroup_iff.mpr fun z hz ↦
        Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mp (S.triangular z hz)) hT

theorem restrict_mem_gapSubgroup (h : V ≤ U) {d : ℕ} {S : StokesSection μ B U}
    (hS : S ∈ gapSubgroup μ B U d) : restrict h S ∈ gapSubgroup μ B V d :=
  fun z hz ↦ by rw [val_restrict h S hz]; exact hS z (stokesDomain_mono h hz)

/-- Restrict a section in `gapSubgroup d` to a smaller open. -/
def restrictGap (h : V ≤ U) (d : ℕ) : gapSubgroup μ B U d →* gapSubgroup μ B V d where
  toFun S := ⟨restrict h S.val, restrict_mem_gapSubgroup h S.property⟩
  map_one' := Subtype.ext (map_one (restrict h))
  map_mul' S T := Subtype.ext (map_mul (restrict h) S.val T.val)

@[simp] theorem coe_restrictGap (h : V ≤ U) (d : ℕ) (S : gapSubgroup μ B U d) :
    (restrictGap h d S).val = restrict h S.val := (rfl)

end StokesSection

/-- Presheaf of gap-`d` Stokes sections. -/
@[expose] def stokesFiltrationPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Presheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := GrpCat.of (StokesSection.gapSubgroup μ B U.unop d)
  map h := GrpCat.ofHom (StokesSection.restrictGap h.unop.le d)
  map_id _ := GrpCat.ext fun S ↦ Subtype.ext <| by
    change (StokesSection.restrictGap le_rfl d S).val = S.val; exact StokesSection.restrict_rfl _
  map_comp f g := GrpCat.ext fun S ↦ Subtype.ext <| by
    change (StokesSection.restrictGap _ d S).val =
      (StokesSection.restrictGap g.unop.le d (StokesSection.restrictGap f.unop.le d S)).val
    exact (StokesSection.restrict_restrict f.unop.le g.unop.le S.val).symm

@[simp] theorem stokesFiltrationPresheaf_obj (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    (U) : (stokesFiltrationPresheaf q μ B d).obj U =
      GrpCat.of (StokesSection.gapSubgroup μ B U.unop d) := rfl

@[simp] theorem stokesFiltrationPresheaf_map (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesFiltrationPresheaf q μ B d).map h =
      GrpCat.ofHom (StokesSection.restrictGap h.unop.le d) := rfl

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
@[expose] def stokesFiltrationSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℕ) :
    TopCat.Sheaf GrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesFiltrationPresheaf q μ B d, stokesFiltrationPresheaf_isSheaf q μ B d⟩

/-- The inclusion between steps of the gap filtration. -/
def stokesFiltrationIncl (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    stokesFiltrationSheaf q μ B d₂ ⟶ stokesFiltrationSheaf q μ B d₁ := ObjectProperty.homMk
  { app _ := GrpCat.ofHom (Subgroup.inclusion (StokesSection.gapSubgroup_antitone h))
    naturality _ _ _ := GrpCat.ext fun _ ↦ rfl }

/-- For `d > 2 * ∑ i, |μ i|`, every section group of `stokesFiltrationSheaf q μ B d` is trivial. -/
theorem subsingleton_stokesFiltrationSheaf_obj_of_lt (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    {d : ℕ} (hd : 2 * ∑ i, |μ i| < (d : ℤ)) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    Subsingleton (StokesSection.gapSubgroup μ B U d) :=
  let hb := StokesSection.gapSubgroup_eq_bot_of_lt (B := B) (U := U) hd
  ⟨fun a b ↦ Subtype.ext <|
    (Subgroup.mem_bot.mp (hb ▸ a.property)).trans (Subgroup.mem_bot.mp (hb ▸ b.property)).symm⟩

end Filtration

/-! ### Section 2: Additive gap sheaves and Hom-block splitting -/

/-- Holomorphic `B`-horizontal matrices supported strictly on slope gap `μ j - μ i = d`. -/
structure StokesGapSection (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (d : ℤ) where
  /-- Matrix on the punctured plane, extended by zero outside the lift. -/
  val : ℂ → Matrix ι ι ℂ
  outside : ∀ z ∉ stokesDomain U, val z = 0
  support : ∀ z ∈ stokesDomain U, ∀ i j, μ j - μ i ≠ d → val z i j = 0
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ val z i j) (stokesDomain U)
  horizontal : ∀ z ∈ stokesDomain U, val ((q : ℂ) * z) * B z = B z * val z

namespace StokesGapSection

variable {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}

@[ext] theorem ext {X Y : StokesGapSection μ B U d}
    (h : ∀ z ∈ stokesDomain U, X.val z = Y.val z) : X = Y := by
  classical
  have : X.val = Y.val := funext fun z ↦
    if hz : z ∈ stokesDomain U then h z hz else (X.outside z hz).trans (Y.outside z hz).symm
  cases X; cases Y; congr

theorem val_injective : Function.Injective (val : StokesGapSection μ B U d → ℂ → Matrix ι ι ℂ) :=
  fun _ _ h ↦ ext fun z _ ↦ congrFun h z

instance : AddCommGroup (StokesGapSection μ B U d) :=
  let z : Zero (StokesGapSection μ B U d) :=
    ⟨⟨0, fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ analyticAt_const, by simp⟩⟩
  let a : Add (StokesGapSection μ B U d) := ⟨fun X Y ↦ ⟨X.val + Y.val,
    fun z hz ↦ by simp [X.outside z hz, Y.outside z hz],
    fun z hz i j h ↦ by simp [X.support z hz i j h, Y.support z hz i j h],
    fun i j z hz ↦ (X.analytic i j z hz).add (Y.analytic i j z hz),
    fun z hz ↦ by simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, X.horizontal z hz,
      Y.horizontal z hz]⟩⟩
  let ng : Neg (StokesGapSection μ B U d) := ⟨fun X ↦ ⟨-X.val, fun z hz ↦ by simp [X.outside z hz],
    fun z hz i j h ↦ by simp [X.support z hz i j h], fun i j z hz ↦ (X.analytic i j z hz).neg,
    fun z hz ↦ by simp [X.horizontal z hz]⟩⟩
  let ns := @nsmulRec _ z a
  { zero := z.zero, add := a.add, neg := ng.neg, sub := fun X Y ↦ a.add X (ng.neg Y), nsmul := ns,
    zsmul := @zsmulRec _ z a ng ns, nsmul_zero _ := rfl, nsmul_succ _ _ := rfl,
    zsmul_zero' _ := rfl, zsmul_succ' _ _ := rfl, zsmul_neg' _ _ := rfl,
    add_assoc _ _ _ := val_injective (add_assoc _ _ _), zero_add _ := val_injective (zero_add _),
    add_zero _ := val_injective (add_zero _), neg_add_cancel _ := val_injective (neg_add_cancel _),
    add_comm _ _ := val_injective (add_comm _ _), sub_eq_add_neg _ _ := rfl }

@[simp] theorem val_zero (z : ℂ) : (0 : StokesGapSection μ B U d).val z = 0 := (rfl)
@[simp] theorem val_add (X Y : StokesGapSection μ B U d) (z : ℂ) :
    (X + Y).val z = X.val z + Y.val z := (rfl)
@[simp] theorem val_neg (X : StokesGapSection μ B U d) (z : ℂ) : (-X).val z = -X.val z := (rfl)
@[simp] theorem val_sub (X Y : StokesGapSection μ B U d) (z : ℂ) :
    (X - Y).val z = X.val z - Y.val z := by rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

/-- Extend a local gap-`d` section by zero off the lift. -/
def ofLocal (X : ℂ → Matrix ι ι ℂ)
    (hs : ∀ z ∈ stokesDomain U, ∀ i j, μ j - μ i ≠ d → X z i j = 0)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ X z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U, X ((q : ℂ) * z) * B z = B z * X z) : StokesGapSection μ B U d where
  val := open scoped Classical in (stokesDomain U).indicator X
  outside _ hz := by classical exact Set.indicator_of_notMem hz X
  support z hz i j h := by classical rw [Set.indicator_of_mem hz]; exact hs z hz i j h
  analytic i j := (ha i j).congr (isOpen_stokesDomain U) fun _ hz ↦ by
    classical exact congrArg (fun M ↦ M i j) (Set.indicator_of_mem hz X).symm
  horizontal z hz := by
    classical rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mul_mem_stokesDomain hz), hh z hz]

@[simp] theorem val_ofLocal (X : ℂ → Matrix ι ι ℂ) (hs ha hh) (hz : z ∈ stokesDomain U) :
    (ofLocal (μ := μ) (B := B) (U := U) (d := d) X hs ha hh).val z = X z := by
  classical exact Set.indicator_of_mem hz X

/-- Restrict a gap-`d` section to a smaller open. -/
def restrict (h : V ≤ U) : StokesGapSection μ B U d →+ StokesGapSection μ B V d where
  toFun X := ofLocal X.val (fun z hz ↦ X.support z (stokesDomain_mono h hz))
    (fun i j ↦ (X.analytic i j).mono (stokesDomain_mono h))
    (fun z hz ↦ X.horizontal z (stokesDomain_mono h hz))
  map_zero' := ext fun _ hz ↦ by
    classical exact Set.indicator_of_mem hz (0 : StokesGapSection μ B U d).val
  map_add' X Y := ext fun _ hz ↦ by
    classical refine (Set.indicator_of_mem hz (X + Y).val).trans ?_
    rw [val_add, val_add]; exact congrArg₂ (· + ·) (Set.indicator_of_mem hz X.val).symm
      (Set.indicator_of_mem hz Y.val).symm

@[simp] theorem val_restrict (h : V ≤ U) (X : StokesGapSection μ B U d) (hz : z ∈ stokesDomain V) :
    (restrict h X).val z = X.val z := by classical exact Set.indicator_of_mem hz X.val

/-- Lift a positive-gap additive section `X` to `1 + X` in `gapSubgroup d`. -/
def oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (X : StokesGapSection μ B U n) :
    StokesSection.gapSubgroup μ B U n :=
  let S : StokesSection μ B U := StokesSection.ofLocal (fun z ↦ 1 + X.val z)
    (fun z hz ↦ Matrix.blockUnitriangular_iff_raisesDegree_sub_one.mpr <| by
      rw [add_sub_cancel_left]; exact (raisesDegree_of_support_eq (X.support z hz)).mono (by omega))
    (fun i j _ hz ↦ analyticAt_const.add (X.analytic i j _ hz))
    (fun z hz ↦ by simp [X.horizontal z hz, add_mul, mul_add])
  ⟨S, fun z hz ↦ by
    have hv : S.val z = 1 + X.val z := StokesSection.val_ofLocal _ _ _ _ hz
    rw [hv, add_sub_cancel_left]; exact raisesDegree_of_support_eq (X.support z hz)⟩

@[simp] theorem val_oneAdd [DecidableEq ι] {n : ℕ} (hn : 0 < n) (X : StokesGapSection μ B U n)
    (hz : z ∈ stokesDomain U) : (oneAdd hn X).val.val z = 1 + X.val z :=
  StokesSection.val_ofLocal _ _ _ _ hz

end StokesGapSection

/-- Presheaf of gap-`d` additive Stokes sections. -/
@[expose] def stokesGapPresheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U := AddCommGrpCat.of (StokesGapSection μ B U.unop d)
  map h := AddCommGrpCat.ofHom (StokesGapSection.restrict h.unop.le)
  map_id _ := AddCommGrpCat.ext fun X ↦
    StokesGapSection.ext fun _ hz ↦ StokesGapSection.val_restrict le_rfl X hz
  map_comp f g := AddCommGrpCat.ext fun X ↦ StokesGapSection.ext fun _ hz ↦ by
    change (StokesGapSection.restrict (g.unop.le.trans f.unop.le) X).val _ =
      (StokesGapSection.restrict g.unop.le (StokesGapSection.restrict f.unop.le X)).val _
    exact (StokesGapSection.val_restrict _ _ hz).trans ((StokesGapSection.val_restrict _ _ hz).trans
      (StokesGapSection.val_restrict _ _ (stokesDomain_mono g.unop.le hz))).symm

/-- The gap-`d` additive presheaf is a sheaf. -/
theorem stokesGapPresheaf_isSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :
    (stokesGapPresheaf q μ B d).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ O sf hc ↦ by
    let X : ∀ k, StokesGapSection μ B (O k) d := sf
    obtain ⟨G, hG⟩ := glue_matrix_on_stokesDomain (q := q) (O := O) (fun k ↦ (X k).val)
      fun k l z hk hl ↦ by
        have hz := mem_stokesDomain_inf.mpr ⟨hk, hl⟩
        have e : (StokesGapSection.restrict inf_le_left (X k)).val z =
            (StokesGapSection.restrict inf_le_right (X l)).val z :=
          congrArg (fun T : StokesGapSection μ B (O k ⊓ O l) d ↦ T.val z) (hc k l)
        exact (StokesGapSection.val_restrict inf_le_left (X k) hz).symm.trans <|
          e.trans (StokesGapSection.val_restrict inf_le_right (X l) hz)
    let S : StokesGapSection μ B (iSup O) d := StokesGapSection.ofLocal G
      (fun z hz i j hne ↦ by obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz; rw [hG k z hk]
                             exact (X k).support z hk i j hne)
      (fun i j z hz ↦ by obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
                         exact ((X k).analytic i j |>.congr (isOpen_stokesDomain _)
                           (g := fun w ↦ G w i j)
                           fun w hw ↦ congrArg (fun M ↦ M i j) (hG k w hw).symm) z hk)
      (fun z hz ↦ by obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
                     rw [hG k z hk, hG k _ (mul_mem_stokesDomain hk), (X k).horizontal z hk])
    have hSval (z) (hz : z ∈ stokesDomain (iSup O)) : S.val z = G z :=
      StokesGapSection.val_ofLocal G _ _ _ hz
    refine ⟨S, fun k ↦ StokesGapSection.ext fun z hz ↦ ?_,
      fun T hT ↦ StokesGapSection.ext fun z hz ↦ ?_⟩
    · change (StokesGapSection.restrict (le_iSup O k) S).val z = (X k).val z
      rw [StokesGapSection.val_restrict _ _ hz, hSval z (stokesDomain_mono (le_iSup O k) hz),
        hG k z hz]
    · obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
      let T' : StokesGapSection μ B (iSup O) d := T
      have e : (StokesGapSection.restrict (le_iSup O k) T').val z = (X k).val z :=
        congrArg (fun R : StokesGapSection μ B (O k) d ↦ R.val z) (hT k)
      rw [StokesGapSection.val_restrict _ _ hk] at e
      exact e.trans ((hSval z hz).trans (hG k z hk)).symm

/-- The abelian sheaf of gap-`d` horizontal blocks on `ℂˣ ⧸ ⟨q⟩`. -/
@[expose] def stokesGapSheaf (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ) (d : ℤ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesGapPresheaf q μ B d, stokesGapPresheaf_isSheaf q μ B d⟩

/-- Holomorphic horizontal Hom-block sections between slope blocks `a` and `b`. -/
structure StokesBlockSection (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) (a b : ℤ) where
  /-- Block matrix on the punctured plane, extended by zero outside the lift. -/
  val : ℂ → Matrix {i // μ i = a} {j // μ j = b} ℂ
  outside : ∀ z ∉ stokesDomain U, val z = 0
  analytic : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ val z i j) (stokesDomain U)
  horizontal : ∀ z ∈ stokesDomain U,
    val ((q : ℂ) * z) * (B z).toSquareBlock μ b = (B z).toSquareBlock μ a * val z

namespace StokesBlockSection

variable {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {a b : ℤ}

@[ext] theorem ext {X Y : StokesBlockSection μ B U a b}
    (h : ∀ z ∈ stokesDomain U, X.val z = Y.val z) : X = Y := by
  classical
  have : X.val = Y.val := funext fun z ↦
    if hz : z ∈ stokesDomain U then h z hz else (X.outside z hz).trans (Y.outside z hz).symm
  cases X; cases Y; congr

theorem val_injective : Function.Injective (val : StokesBlockSection μ B U a b → ℂ → _) :=
  fun _ _ h ↦ ext fun z _ ↦ congrFun h z

instance : AddCommGroup (StokesBlockSection μ B U a b) :=
  let z : Zero (StokesBlockSection μ B U a b) :=
    ⟨⟨0, fun _ _ ↦ rfl, fun _ _ _ _ ↦ analyticAt_const, by simp⟩⟩
  let add : Add (StokesBlockSection μ B U a b) := ⟨fun X Y ↦ ⟨X.val + Y.val,
    fun z hz ↦ by simp [X.outside z hz, Y.outside z hz],
    fun i j z hz ↦ (X.analytic i j z hz).add (Y.analytic i j z hz),
    fun z hz ↦ by simp only [Pi.add_apply, Matrix.add_mul, Matrix.mul_add, X.horizontal z hz,
      Y.horizontal z hz]⟩⟩
  let ng : Neg (StokesBlockSection μ B U a b) := ⟨fun X ↦ ⟨-X.val,
    fun z hz ↦ by simp [X.outside z hz], fun i j z hz ↦ (X.analytic i j z hz).neg,
    fun z hz ↦ by simp [X.horizontal z hz]⟩⟩
  let ns := @nsmulRec _ z add
  { zero := z.zero, add := add.add, neg := ng.neg, sub := fun X Y ↦ add.add X (ng.neg Y),
    nsmul := ns, zsmul := @zsmulRec _ z add ng ns, nsmul_zero _ := rfl, nsmul_succ _ _ := rfl,
    zsmul_zero' _ := rfl, zsmul_succ' _ _ := rfl, zsmul_neg' _ _ := rfl,
    add_assoc _ _ _ := val_injective (add_assoc _ _ _), zero_add _ := val_injective (zero_add _),
    add_zero _ := val_injective (add_zero _), neg_add_cancel _ := val_injective (neg_add_cancel _),
    add_comm _ _ := val_injective (add_comm _ _), sub_eq_add_neg _ _ := rfl }

@[simp] theorem val_zero (z : ℂ) : (0 : StokesBlockSection μ B U a b).val z = 0 := (rfl)
@[simp] theorem val_add (X Y : StokesBlockSection μ B U a b) (z : ℂ) :
    (X + Y).val z = X.val z + Y.val z := (rfl)
@[simp] theorem val_neg (X : StokesBlockSection μ B U a b) (z : ℂ) : (-X).val z = -X.val z := (rfl)
@[simp] theorem val_sub (X Y : StokesBlockSection μ B U a b) (z : ℂ) :
    (X - Y).val z = X.val z - Y.val z := by rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

/-- Extend a local Hom-block section by zero off the lift. -/
def ofLocal (X : ℂ → Matrix {i // μ i = a} {j // μ j = b} ℂ)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ X z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U,
      X ((q : ℂ) * z) * (B z).toSquareBlock μ b = (B z).toSquareBlock μ a * X z) :
    StokesBlockSection μ B U a b where
  val := open scoped Classical in (stokesDomain U).indicator X
  outside _ hz := by classical exact Set.indicator_of_notMem hz X
  analytic i j := (ha i j).congr (isOpen_stokesDomain U) fun _ hz ↦ by
    classical exact congrArg (fun M ↦ M i j) (Set.indicator_of_mem hz X).symm
  horizontal z hz := by
    classical rw [Set.indicator_of_mem hz, Set.indicator_of_mem (mul_mem_stokesDomain hz), hh z hz]

@[simp] theorem val_ofLocal (X : ℂ → Matrix {i // μ i = a} {j // μ j = b} ℂ) (ha hh)
    (hz : z ∈ stokesDomain U) :
    (ofLocal (μ := μ) (B := B) (U := U) (a := a) (b := b) X ha hh).val z = X z := by
  classical exact Set.indicator_of_mem hz X

end StokesBlockSection

private lemma ofGradeBlocks_horizontal {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) (hz : z ∈ stokesDomain U) :
    Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val ((q : ℂ) * z)) * B z =
      B z * Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val z) := by
  have hz0 := ne_zero_of_mem_stokesDomain hz
  ext i j; simp only [Matrix.mul_apply]
  by_cases h : μ j - μ i = d
  · have hL : ∑ k, Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val ((q : ℂ) * z)) i k * B z k j =
        ((Y (μ i)).val ((q : ℂ) * z) * (B z).toSquareBlock μ (μ i + d))
          ⟨i, rfl⟩ ⟨j, by omega⟩ := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := Finset.univ.filter fun k ↦ μ k = μ i + d)
        (Finset.subset_univ _) fun k _ hk ↦ by
          rw [Matrix.ofGradeBlocks_apply_of_ne μ μ d _ (by simp at hk; omega), zero_mul],
        Finset.sum_subtype _ (p := fun k ↦ μ k = μ i + d) (fun _ ↦ by simp)]
      exact Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ by simp [hk]
    have hR : ∑ k, B z i k * Matrix.ofGradeBlocks μ μ d (fun a ↦ (Y a).val z) k j =
        ((B z).toSquareBlock μ (μ i) * (Y (μ i)).val z) ⟨i, rfl⟩ ⟨j, by omega⟩ := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := Finset.univ.filter fun k ↦ μ k = μ i)
        (Finset.subset_univ _) fun k _ hk ↦ by
          rw [hB z hz0 i k (Ne.symm (by simpa using hk)), zero_mul],
        Finset.sum_subtype _ (p := fun k ↦ μ k = μ i) (fun _ ↦ by simp)]
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
      have cast_eq : ∀ {a b : ℤ} (hab : a = b) (hi : μ k = a) (hj : μ j = a + d),
          (Y a).val z ⟨k, hi⟩ ⟨j, hj⟩ = (Y b).val z ⟨k, hi.trans hab⟩ ⟨j, by omega⟩ := by
        rintro a _ rfl _ _; rfl
      rw [ofGradeBlocks_apply_of_eq μ μ d _ (by dsimp at hk ⊢; omega), cast_eq hk rfl (by omega)]
      rfl
    rw [hL, hR, (Y (μ i)).horizontal z hz]
  · rw [Finset.sum_eq_zero fun k _ ↦ if hkj : μ k = μ j then by
        rw [ofGradeBlocks_apply_of_ne μ μ d _ (by omega), zero_mul] else by
        rw [hB z hz0 k j hkj, mul_zero],
      Finset.sum_eq_zero fun k _ ↦ if hik : μ i = μ k then by
        rw [ofGradeBlocks_apply_of_ne μ μ d _ (by omega), mul_zero] else by
        rw [hB z hz0 i k hik, zero_mul]]

private def toBlocks {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (X : StokesGapSection μ B U d) (a : ℤ) : StokesBlockSection μ B U a (a + d) :=
  StokesBlockSection.ofLocal
    (fun z ↦ (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d))
    (fun i j ↦ X.analytic i.val j.val) fun z hz ↦ by
      have hbt : (B z).BlockTriangular μ :=
        fun _ _ h ↦ hB z (ne_zero_of_mem_stokesDomain hz) _ _ (ne_of_gt h)
      rw [← hbt.toBlock_mul_of_left_support a (a + d)
          (fun p t h ↦ X.support _ (mul_mem_stokesDomain hz) p t (by omega)),
        ← hbt.toBlock_mul_of_right_support a (a + d)
          (fun p t h ↦ X.support z hz p t (by omega)), X.horizontal z hz]

private lemma toBlocks_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (X : StokesGapSection μ B U d) (a : ℤ) (hz : z ∈ stokesDomain U) :
    (toBlocks hB X a).val z = (X.val z).toBlock (fun i ↦ μ i = a) (fun j ↦ μ j = a + d) :=
  StokesBlockSection.val_ofLocal _ _ _ hz

private def ofBlocks {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) : StokesGapSection μ B U d :=
  StokesGapSection.ofLocal (fun z ↦ ofGradeBlocks μ μ d fun a ↦ (Y a).val z)
    (fun _ _ _ _ hne ↦ ofGradeBlocks_apply_of_ne μ μ d _ hne)
    (fun i j z hz ↦
      if h : μ j - μ i = d then ((Y (μ i)).analytic ⟨i, rfl⟩ ⟨j, by omega⟩ z hz).congr
        (Filter.Eventually.of_forall fun w ↦ (ofGradeBlocks_apply_of_eq μ μ d
          (fun a ↦ (Y a).val w) h).symm)
      else (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall fun w ↦
        (ofGradeBlocks_apply_of_ne μ μ d (fun a ↦ (Y a).val w) h).symm))
    (fun _ hz ↦ ofGradeBlocks_horizontal hB Y hz)

private lemma ofBlocks_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0)
    (Y : ∀ a : ℤ, StokesBlockSection μ B U a (a + d)) (hz : z ∈ stokesDomain U) :
    (ofBlocks hB Y).val z = Matrix.ofGradeBlocks μ μ d fun a ↦ (Y a).val z :=
  StokesGapSection.val_ofLocal (fun z ↦ Matrix.ofGradeBlocks μ μ d fun a ↦ (Y a).val z) _ _ _ hz

/-- For a block-diagonal model `B`, a gap-`d` section splits canonically into its Hom blocks. -/
def StokesGapSection.blockEquiv {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ} {d : ℤ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) :
    StokesGapSection μ B U d ≃+ ∀ a : ℤ, StokesBlockSection μ B U a (a + d) where
  toFun := toBlocks hB
  invFun := ofBlocks hB
  left_inv X := StokesGapSection.ext fun z hz ↦ by
    rw [ofBlocks_val hB _ hz]; ext i j
    by_cases h : μ j - μ i = d
    · rw [Matrix.ofGradeBlocks_apply_of_eq μ μ d _ h, toBlocks_val hB X (μ i) hz]; rfl
    · rw [Matrix.ofGradeBlocks_apply_of_ne μ μ d _ h, X.support z hz i j h]
  right_inv Y := funext fun a ↦ StokesBlockSection.ext fun z hz ↦ by
    rw [toBlocks_val hB _ a hz]; ext ⟨i, hi⟩ ⟨j, hj⟩
    rw [Matrix.toBlock_apply, ofBlocks_val hB Y hz,
      Matrix.ofGradeBlocks_apply_of_eq μ μ d _ (by dsimp at hi hj ⊢; omega)]; subst a; rfl
  map_add' X Y := funext fun a ↦ StokesBlockSection.ext fun z hz ↦ by
    rw [Pi.add_apply, StokesBlockSection.val_add, toBlocks_val hB _ a hz, toBlocks_val hB X a hz,
      toBlocks_val hB Y a hz]; ext i j
    simp only [Matrix.add_apply, Matrix.toBlock_apply, StokesGapSection.val_add]

/-! ### Section 3: Exact sequence `1 → Λ_{d+1} → Λ_d → 𝒢_d → 1` -/

section ExactSequence

variable [DecidableEq ι]

private def degCompSection {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) : StokesGapSection μ B U d :=
  StokesGapSection.ofLocal (fun z ↦ (S.val.val z - 1).degreeComponent (fun i ↦ -μ i)
      (fun i ↦ -μ i) d)
    (fun _ _ _ _ hne ↦ by simp only [degreeComponent_apply]; split_ifs <;> [omega; rfl])
    (fun i j z hz ↦ by
      simp only [degreeComponent_apply]; split_ifs
      · exact (S.val.analytic i j z hz).sub analyticAt_const
      · exact analyticAt_const)
    (fun z hz ↦ by
      have hB0 r s (h : -μ r ≠ -μ s) : B z r s = 0 :=
        hB z (ne_zero_of_mem_stokesDomain hz) r s (by omega)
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
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ}
    (S : StokesSection.gapSubgroup μ B U d) (hz : z ∈ stokesDomain U) :
    (degCompSection hB S).val z =
      (S.val.val z - 1).degreeComponent (fun i ↦ -μ i) (fun i ↦ -μ i) d :=
  StokesGapSection.val_ofLocal _ _ _ _ hz

/-- The degree-`d` leading component of a gap-`d` section as a group homomorphism. -/
def stokesFiltrationToGapHom {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} (_hd : 0 < d) :
    StokesSection.gapSubgroup μ B U d →* Multiplicative (StokesGapSection μ B U d) where
  toFun S := Multiplicative.ofAdd (degCompSection hB S)
  map_one' := Multiplicative.toAdd.injective <| StokesGapSection.ext fun z hz ↦ by
    rw [toAdd_ofAdd, toAdd_one, degCompSection_val hB _ hz, StokesGapSection.val_zero,
      Subgroup.coe_one, StokesSection.val_one, sub_self, Matrix.degreeComponent_zero]
  map_mul' S T := Multiplicative.toAdd.injective <| StokesGapSection.ext fun z hz ↦ by
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, StokesGapSection.val_add,
      degCompSection_val hB _ hz, degCompSection_val hB S hz, degCompSection_val hB T hz,
      Subgroup.coe_mul, StokesSection.val_mul]
    ext i j; simp only [Matrix.degreeComponent_apply, Matrix.add_apply]
    split_ifs with h <;> [exact sub_eq_zero.mp (by
      simpa only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] using
        ((S.property z hz).mul_sub_add_sub_one (T.property z hz)).apply_eq_zero
          (r := i) (s := j) (by omega)); simp]

@[simp] theorem stokesFiltrationToGapHom_apply_val {μ : ι → ℤ} {B : ℂ → Matrix ι ι ℂ}
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) {d : ℕ} (hd : 0 < d)
    (S : StokesSection.gapSubgroup μ B U d) (hz : z ∈ stokesDomain U) :
    (Multiplicative.toAdd (stokesFiltrationToGapHom hB hd S)).val z =
      (S.val.val z - 1).degreeComponent (fun i ↦ -μ i) (fun i ↦ -μ i) d :=
  degCompSection_val hB S hz

/-- Sheaf morphism extracting the gap-`d` component from `stokesFiltrationSheaf q μ B d`. -/
def stokesFiltrationToGap (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d) :
    stokesFiltrationSheaf q μ B d ⟶ (abelianSheafToGrpSheaf _).obj (stokesGapSheaf q μ B d) :=
  ObjectProperty.homMk
    { app U := GrpCat.ofHom <| (abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) U
        ).toMonoidHom.comp (stokesFiltrationToGapHom hB hd)
      naturality U V f := GrpCat.ext fun S ↦
        (abelianSheafToGrpSheafObjEquiv (stokesGapSheaf q μ B d) V).symm.injective <|
          Multiplicative.toAdd.injective <| StokesGapSection.ext fun z hz ↦ by
            let S' : StokesSection.gapSubgroup μ B U.unop d := S
            change (Multiplicative.toAdd (stokesFiltrationToGapHom hB hd
              (StokesSection.restrictGap f.unop.le d S'))).val z =
              (StokesGapSection.restrict f.unop.le
                (Multiplicative.toAdd (stokesFiltrationToGapHom hB hd S'))).val z
            rw [stokesFiltrationToGapHom_apply_val hB hd _ hz,
              StokesGapSection.val_restrict f.unop.le _ hz,
              stokesFiltrationToGapHom_apply_val hB hd S' (stokesDomain_mono f.unop.le hz),
              StokesSection.coe_restrictGap, StokesSection.val_restrict f.unop.le S'.val hz] }

/-- For `d > 0`, `1 → Λ_{d+1} → Λ_d → 𝒢_d → 1` is an exact sequence of sheaves of groups. -/
theorem isGroupExtension_stokesFiltration_toGap (q : ℂˣ) (μ : ι → ℤ) (B : ℂ → Matrix ι ι ℂ)
    (hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → B z i j = 0) (d : ℕ) (hd : 0 < d) :
    CategoryTheory.Sheaf.IsGroupExtension (stokesFiltrationIncl q μ B (Nat.le_succ d))
      (stokesFiltrationToGap q μ B hB d hd) where
  injective _ _ _ h := Subtype.ext <|
    congrArg (Subtype.val : StokesSection.gapSubgroup μ B _ d → _) h
  range_eq_ker U := by
    ext S; let S' : StokesSection.gapSubgroup μ B U.unop d := S
    simp only [MonoidHom.mem_range, MonoidHom.mem_ker]; constructor
    · rintro ⟨T, hT⟩; let T' : StokesSection.gapSubgroup μ B U.unop (d + 1) := T
      rw [← hT]; exact Multiplicative.toAdd.injective <| StokesGapSection.ext fun z hz ↦ by
        change (Multiplicative.toAdd (stokesFiltrationToGapHom hB hd
          (Subgroup.inclusion (StokesSection.gapSubgroup_antitone (Nat.le_succ d)) T'))).val z =
          (0 : StokesGapSection μ B U.unop d).val z
        rw [stokesFiltrationToGapHom_apply_val hB hd _ hz, StokesGapSection.val_zero]
        ext i j; simp only [Matrix.degreeComponent_apply, Matrix.zero_apply]
        split_ifs <;> [exact (T'.property z hz).apply_eq_zero (by push_cast; omega); rfl]
    · intro hker
      refine ⟨⟨S'.val, fun z hz ↦ Matrix.raisesDegree_iff.mpr fun i j hne ↦ ?_⟩, rfl⟩
      have hge := Matrix.raisesDegree_iff.mp (S'.property z hz) i j hne
      by_cases heq : -μ i = -μ j + (d : ℤ)
      · have h0 : (Multiplicative.toAdd (stokesFiltrationToGapHom hB hd S')).val z i j = 0 :=
          congrArg (fun X : Multiplicative (StokesGapSection μ B U.unop d) ↦
            (Multiplicative.toAdd X).val z i j)
            (show stokesFiltrationToGapHom hB hd S' = 1 from hker)
        rw [stokesFiltrationToGapHom_apply_val hB hd S' hz, Matrix.degreeComponent_apply,
          ite_eq_left heq] at h0; exact (hne h0).elim
      · push_cast; omega
  isLocallySurjective := isLocallySurjective_of_app_surjective _ fun U X ↦
    let X' : StokesGapSection μ B U.unop d := Multiplicative.toAdd X
    ⟨StokesGapSection.oneAdd hd X', Multiplicative.toAdd.injective <|
      StokesGapSection.ext fun z hz ↦ by
        change (Multiplicative.toAdd
          (stokesFiltrationToGapHom hB hd (StokesGapSection.oneAdd hd X'))).val z = X'.val z
        rw [stokesFiltrationToGapHom_apply_val hB hd _ hz, StokesGapSection.val_oneAdd hd _ hz,
          add_sub_cancel_left]
        ext i j; simp only [Matrix.degreeComponent_apply]
        split_ifs <;> [rfl; exact (X'.support z hz i j (by omega)).symm]⟩

/-! ### Section 4: Global-section vanishing for the integral-slope model -/

@[simp] theorem stokesDomain_top (q : ℂˣ) :
    stokesDomain (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) = {0}ᶜ := by
  ext z; simp [mem_stokesDomain_iff]

/-- The integral-slope model `scaleRowsBySlopeEval μ C.val` is block diagonal for `μ`. -/
theorem isBlockDiagonal_scaleRowsBySlopeEval {μ : ι → ℤ} {C : GL ι ℂ}
    (hC : C ∈ leviSubgroup μ ℂ) (z : ℂ) {i j : ι} (hij : μ i ≠ μ j) :
    scaleRowsBySlopeEval μ C.val z i j = 0 := by
  simp [scaleRowsBySlopeEval_apply, (mem_leviSubgroup μ).mp hC i j hij]

/-- For `‖q‖ ≤ 1`, a strictly upper Hom block of the integral-slope model has no nonzero global
sections. -/
theorem subsingleton_stokesBlockSection_top_of_lt (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) {a b : ℤ} (hab : a < b) :
    Subsingleton (StokesBlockSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) a b) := by
  refine ⟨fun X Y ↦ StokesBlockSection.ext fun z hz ↦ ?_⟩
  let Z := X - Y
  have hZ_diff : ∀ i j, DifferentiableOn ℂ (fun w ↦ Z.val w i j) {0}ᶜ := fun i j w hw ↦
    (Z.analytic i j w ((stokesDomain_top q).symm ▸ hw)).differentiableAt.differentiableWithinAt
  have hZ_eq : ∀ w ≠ 0,
      Z.val ((q : ℂ) * w) * (BlockTriangularGroup.leviDiagBlock hC b).val =
        w ^ (b - a).toNat • ((BlockTriangularGroup.leviDiagBlock hC a).val * Z.val w) := by
    intro w hw; have hh := Z.horizontal w ((stokesDomain_top q).symm ▸ hw)
    have hsq (c : ℤ) : (scaleRowsBySlopeEval μ C.val w).toSquareBlock μ c =
        w ^ (-c) • (BlockTriangularGroup.leviDiagBlock hC c).val := by
      ext i j; simp [i.property, mul_comm]
    rw [hsq a, hsq b, Matrix.mul_smul, Matrix.smul_mul] at hh
    have hc := congrArg (fun M ↦ w ^ b • M) hh
    simp only [smul_smul, ← zpow_add₀ hw, add_neg_cancel, zpow_zero, one_smul] at hc
    rwa [show b + -a = ((b - a).toNat : ℤ) by omega, zpow_natCast] at hc
  have h0 := eqOn_zero_of_differentiableOn_rescale_mul_eq_zpow_smul hq
    (BlockTriangularGroup.leviDiagBlock hC a).isUnit (BlockTriangularGroup.leviDiagBlock hC b).val
    (by omega : 0 < (b - a).toNat) hZ_diff hZ_eq
  exact eq_of_sub_eq_zero <| by
    simpa only [Z, StokesBlockSection.val_sub, Pi.zero_apply] using h0 ((stokesDomain_top q) ▸ hz)

/-- For `‖q‖ ≤ 1`, every positive-gap additive sheaf has no nonzero global sections. -/
theorem subsingleton_stokesGapSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) {d : ℕ} (hd : 0 < d) :
    Subsingleton (StokesGapSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) :=
  letI (a : ℤ) : Subsingleton (StokesBlockSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) a (a + d)) :=
    subsingleton_stokesBlockSection_top_of_lt q hq hC (by omega)
  (StokesGapSection.blockEquiv (μ := μ) (B := scaleRowsBySlopeEval μ C.val) (U := ⊤) (d := d)
    (fun z _ _ _ hij ↦ isBlockDiagonal_scaleRowsBySlopeEval hC z hij)).toEquiv.subsingleton

/-- For `‖q‖ ≤ 1`, every step of the gap filtration has trivial global sections. -/
theorem subsingleton_stokesFiltration_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) (d : ℕ) :
    Subsingleton (StokesSection.gapSubgroup μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) d) := by
  let hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → scaleRowsBySlopeEval μ C.val z i j = 0 :=
    fun z _ _ _ hij ↦ isBlockDiagonal_scaleRowsBySlopeEval hC z hij
  let N : ℕ := (2 * ∑ i, |μ i|).toNat + 1
  have hpos (k m : ℕ) (hm : N ≤ m + k) (hm0 : 0 < m) :
      Subsingleton (StokesSection.gapSubgroup μ (scaleRowsBySlopeEval μ C.val)
        (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) m) := by
    induction k generalizing m with
    | zero => exact subsingleton_stokesFiltrationSheaf_obj_of_lt q μ _ (by dsimp [N] at hm; omega) ⊤
    | succ k ih =>
      have hG := subsingleton_stokesGapSection_top q hq hC hm0
      have hE := isGroupExtension_stokesFiltration_toGap q μ (scaleRowsBySlopeEval μ C.val) hB m hm0
      have hsub := ih (m + 1) (by omega) (Nat.succ_pos m)
      have h1 (S : StokesSection.gapSubgroup μ (scaleRowsBySlopeEval μ C.val)
          (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q)) m) : S = 1 := by
        obtain ⟨T, hT⟩ := hE.exists_app_eq (U := op ⊤) (b := S)
          (show (stokesFiltrationToGap q μ _ hB m hm0).hom.app (op ⊤) S = 1 from
            Multiplicative.toAdd.injective (hG.elim _ _))
        exact hT.symm.trans ((congrArg _ (hsub.elim T 1)).trans (map_one _))
      exact ⟨fun a b ↦ (h1 a).trans (h1 b).symm⟩
  by_cases hd : d = 0
  · subst hd; have h1 := hpos N 1 (by omega) Nat.one_pos
    exact ⟨fun a b ↦ Subtype.ext <| congrArg (Subtype.val : StokesSection.gapSubgroup μ _ _ 1 → _)
      (h1.elim ⟨a.val, by simp [StokesSection.gapSubgroup_one_eq_top]⟩
        ⟨b.val, by simp [StokesSection.gapSubgroup_one_eq_top]⟩)⟩
  · exact hpos N d (by omega) (Nat.pos_of_ne_zero hd)

/-- For `‖q‖ ≤ 1`, the integral-slope Stokes sheaf has no nontrivial global sections. -/
theorem subsingleton_stokesSection_top (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1) {μ : ι → ℤ}
    {C : GL ι ℂ} (hC : C ∈ leviSubgroup μ ℂ) :
    Subsingleton (StokesSection μ (scaleRowsBySlopeEval μ C.val)
      (⊤ : Opens (ℂˣ ⧸ Subgroup.zpowers q))) :=
  let h1 := subsingleton_stokesFiltration_top q hq hC 1
  ⟨fun S T ↦ congrArg (Subtype.val : StokesSection.gapSubgroup μ _ _ 1 → _)
    (h1.elim ⟨S, by simp [StokesSection.gapSubgroup_one_eq_top]⟩
      ⟨T, by simp [StokesSection.gapSubgroup_one_eq_top]⟩)⟩

end ExactSequence

section NonabelianH1

variable {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀]

/-- For the integral-slope model and `d > 0`, `H¹(Λ_{d+1}) → H¹(Λ_d)` has trivial kernel. -/
theorem stokesFiltrationIncl_nonabelianH1_map_eq_one_iff (q : ℂˣ) (hq : ‖(q : ℂ)‖ ≤ 1)
    {μ : ι₀ → ℤ} {C : GL ι₀ ℂ} (hC : C ∈ leviSubgroup μ ℂ) {d : ℕ} (hd : 0 < d)
    (x : CategoryTheory.Sheaf.NonabelianH1
      (stokesFiltrationSheaf q μ (scaleRowsBySlopeEval μ C.val) (d + 1))) :
    CategoryTheory.Sheaf.NonabelianH1.map
      (stokesFiltrationIncl q μ (scaleRowsBySlopeEval μ C.val) (Nat.le_succ d)) x = 1 ↔ x = 1 := by
  let hB : ∀ z ≠ 0, ∀ i j, μ i ≠ μ j → scaleRowsBySlopeEval μ C.val z i j = 0 :=
    fun z _ _ _ hij ↦ isBlockDiagonal_scaleRowsBySlopeEval hC z hij
  have hE := isGroupExtension_stokesFiltration_toGap q μ (scaleRowsBySlopeEval μ C.val) hB d hd
  rw [CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_mem_range_connecting hE]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun h ↦ h ▸ ⟨1, CategoryTheory.Sheaf.NonabelianH1.connecting_one hE⟩⟩
  have h1 : s = 1 := Subtype.ext <| funext fun U ↦
    (s.property (homOfLE (le_top : U.unop ≤ ⊤)).op).symm.trans <|
      (congrArg _ (Multiplicative.toAdd.injective
        ((subsingleton_stokesGapSection_top q hq hC hd).elim _ _) : s.val (op ⊤) = 1)).trans
        (map_one (((abelianSheafToGrpSheaf _).obj
          (stokesGapSheaf q μ (scaleRowsBySlopeEval μ C.val) d)).obj.map
            (homOfLE (le_top : U.unop ≤ ⊤)).op).hom)
  rw [← hs, h1, CategoryTheory.Sheaf.NonabelianH1.connecting_one]

/-- For the integral-slope model and `d > 0`, a torsor under `Λ_d` becomes trivial in `H¹(𝒢_d)`
iff it lifts to a torsor under `Λ_{d+1}`. -/
theorem stokesFiltrationToGap_nonabelianH1_map_eq_one_iff (q : ℂˣ) {μ : ι₀ → ℤ}
    {C : GL ι₀ ℂ} (hC : C ∈ leviSubgroup μ ℂ) {d : ℕ} (hd : 0 < d)
    (y : CategoryTheory.Sheaf.NonabelianH1
      (stokesFiltrationSheaf q μ (scaleRowsBySlopeEval μ C.val) d)) :
    CategoryTheory.Sheaf.NonabelianH1.map (stokesFiltrationToGap q μ (scaleRowsBySlopeEval μ C.val)
      (fun z _ _ _ hij ↦ isBlockDiagonal_scaleRowsBySlopeEval hC z hij) d hd) y = 1 ↔
      y ∈ Set.range (CategoryTheory.Sheaf.NonabelianH1.map
        (stokesFiltrationIncl q μ (scaleRowsBySlopeEval μ C.val) (Nat.le_succ d))) :=
  CategoryTheory.Sheaf.NonabelianH1.map_eq_one_iff_mem_range_map
    (isGroupExtension_stokesFiltration_toGap q μ _ _ d hd) y

end NonabelianH1

end TauCeti
