/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Sheaf
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

/-!
# Horizontal matrix sections on the Stokes quotient

Given models `B₁` and `B₂` on the punctured plane, a section over an open of
`ℂˣ ⧸ ⟨q⟩` is a holomorphic matrix satisfying `X(q * z) * B₂ z = B₁ z * X z` on
the lifted open, with prescribed zero entries. Pointwise operations form a complex vector
space on each open, and restriction is complex-linear. The additive groups of sections
form `stokesHorizontalSheaf`.
-/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology Matrix
open TopologicalSpace.Opens (stokesDomain isOpen_stokesDomain)

namespace TauCeti

open Units

variable {q : ℂˣ} {U V : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

variable {r s : Type*} [Fintype r] [Fintype s]

open scoped Manifold
open holomorphicStructureSheafModules

/-- The lift of an open on the Stokes quotient to the complex plane. -/
@[expose] def stokesDomainOpen (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) : Opens ℂ :=
  ⟨stokesDomain U, isOpen_stokesDomain U⟩

local notation "𝓞" => holomorphicStructureSheafModules 𝓘(ℂ) ℂ

private def evalMatrix (X : Matrix r s ((𝓞).obj.obj (op (stokesDomainOpen U))))
    (z : ℂ) (hz : z ∈ stokesDomain U) : Matrix r s ℂ :=
  Matrix.of fun i j ↦ X i j ⟨z, hz⟩

/-- Matrices of holomorphic sections satisfying the support and horizontal equations. -/
def stokesHorizontalSubmodule (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    Submodule ℂ (Matrix r s ((𝓞).obj.obj (op (stokesDomainOpen U)))) where
  carrier := {X | ∀ z (hz : z ∈ stokesDomain U),
    (∀ i j, P i j → evalMatrix X z hz i j = 0) ∧
    evalMatrix X _ (mul_mem_stokesDomain hz) * B₂ z = B₁ z * evalMatrix X z hz}
  zero_mem' z hz := by
    have he (w) (hw : w ∈ stokesDomain U) :
        evalMatrix (0 : Matrix r s _) w hw = 0 :=
      Matrix.ext fun _ _ ↦ holomorphicStructureSheafModules.zero_apply _
    rw [he, he, Matrix.zero_mul, Matrix.mul_zero]
    exact ⟨fun _ _ _ ↦ rfl, rfl⟩
  add_mem' {X Y} hX hY z hz := by
    have he (w) (hw : w ∈ stokesDomain U) :
        evalMatrix (X + Y) w hw = evalMatrix X w hw + evalMatrix Y w hw :=
      Matrix.ext fun _ _ ↦ holomorphicStructureSheafModules.add_apply _ _ _
    rw [he, he, Matrix.add_mul, Matrix.mul_add, (hX z hz).2, (hY z hz).2]
    exact ⟨fun i j h ↦ by rw [Matrix.add_apply, (hX z hz).1 i j h, (hY z hz).1 i j h, add_zero],
      rfl⟩
  smul_mem' c X hX z hz := by
    have he (w) (hw : w ∈ stokesDomain U) :
        evalMatrix (c • X) w hw = c • evalMatrix X w hw :=
      Matrix.ext fun _ _ ↦ holomorphicStructureSheafModules.smul_apply _ _ _
    rw [he, he, Matrix.smul_mul, Matrix.mul_smul, (hX z hz).2]
    exact ⟨fun i j h ↦ by rw [Matrix.smul_apply, (hX z hz).1 i j h, smul_zero], rfl⟩

/-- The space of holomorphic horizontal matrices from `B₂` to `B₁` vanishing on `P`. -/
def StokesHorizontalSection (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ↥(stokesHorizontalSubmodule B₁ B₂ P U)

namespace StokesHorizontalSection

variable {B₁ : ℂ → Matrix r r ℂ} {B₂ : ℂ → Matrix s s ℂ} {P : r → s → Prop}

instance : AddCommGroup (StokesHorizontalSection B₁ B₂ P U) :=
  inferInstanceAs (AddCommGroup ↥(stokesHorizontalSubmodule B₁ B₂ P U))

instance : Module ℂ (StokesHorizontalSection B₁ B₂ P U) :=
  inferInstanceAs (Module ℂ ↥(stokesHorizontalSubmodule B₁ B₂ P U))

/-- The underlying matrix of holomorphic sections. -/
def entries (X : StokesHorizontalSection B₁ B₂ P U) :
    Matrix r s ((𝓞).obj.obj (op (stokesDomainOpen U))) :=
  (show ↥(stokesHorizontalSubmodule B₁ B₂ P U) from X).val

/-- Evaluate a horizontal section, extending by zero outside the lifted open. -/
def val (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) : Matrix r s ℂ :=
  Matrix.of fun i j ↦ holomorphicStructureSheaf.extend (I := 𝓘(ℂ)) (U := stokesDomainOpen U)
    (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.entries i j)) z

theorem val_apply (X : StokesHorizontalSection B₁ B₂ P U) (hz : z ∈ stokesDomain U) (i j) :
    X.val z i j = X.entries i j ⟨z, hz⟩ :=
  (holomorphicStructureSheaf.extend_apply (I := 𝓘(ℂ)) (U := stokesDomainOpen U)
    (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.entries i j)) ⟨z, hz⟩).trans
      (sectionsLinearEquiv_apply _ _ _ _ _)

theorem outside (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∉ stokesDomain U) :
    X.val z = 0 :=
  Matrix.ext fun _ _ ↦ holomorphicStructureSheaf.extend_apply_of_notMem
    (I := 𝓘(ℂ)) (U := stokesDomainOpen U) _ hz

theorem analytic (X : StokesHorizontalSection B₁ B₂ P U) (i j) :
    AnalyticOnNhd ℂ (fun z ↦ X.val z i j) (stokesDomain U) :=
  holomorphicStructureSheaf.analyticOnNhd_extend (U := stokesDomainOpen U)
    (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.entries i j))

private theorem equations (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    (∀ i j, P i j → X.val z i j = 0) ∧ X.val ((q : ℂ) * z) * B₂ z = B₁ z * X.val z := by
  have he (w) (hw : w ∈ stokesDomain U) : X.val w = evalMatrix X.entries w hw :=
    Matrix.ext (X.val_apply hw)
  rw [he z hz, he _ (mul_mem_stokesDomain hz)]
  exact (show ↥(stokesHorizontalSubmodule B₁ B₂ P U) from X).property z hz

theorem support (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    ∀ i j, P i j → X.val z i j = 0 := (X.equations z hz).1

theorem horizontal (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    X.val ((q : ℂ) * z) * B₂ z = B₁ z * X.val z := (X.equations z hz).2

@[ext] theorem ext {X Y : StokesHorizontalSection B₁ B₂ P U}
    (h : ∀ z ∈ stokesDomain U, X.val z = Y.val z) : X = Y := by
  refine Subtype.ext (Matrix.ext fun i j ↦ holomorphicStructureSheafModules.ext fun z ↦ ?_)
  exact (X.val_apply z.property i j).symm.trans
    ((congrArg (fun M ↦ M i j) (h z z.property)).trans (Y.val_apply z.property i j))

@[simp] theorem val_zero (z : ℂ) : (0 : StokesHorizontalSection B₁ B₂ P U).val z = 0 := by
  by_cases hz : z ∈ stokesDomain U
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.zero_apply, val_apply _ hz]
    exact holomorphicStructureSheafModules.zero_apply _
  · simp [outside _ _ hz]
@[simp] theorem val_add (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X + Y).val z = X.val z + Y.val z := by
  by_cases hz : z ∈ stokesDomain U
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.add_apply, val_apply _ hz]
    exact holomorphicStructureSheafModules.add_apply _ _ _
  · simp [outside _ _ hz]
@[simp] theorem val_neg (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (-X).val z = -X.val z := by
  by_cases hz : z ∈ stokesDomain U
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.neg_apply, val_apply _ hz]
    exact holomorphicStructureSheafModules.neg_apply _ _
  · simp [outside _ _ hz]
@[simp] theorem val_sub (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X - Y).val z = X.val z - Y.val z := by rw [sub_eq_add_neg, val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_smul (c : ℂ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (c • X).val z = c • X.val z := by
  by_cases hz : z ∈ stokesDomain U
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.smul_apply, val_apply _ hz]
    exact holomorphicStructureSheafModules.smul_apply _ _ _
  · simp [outside _ _ hz]

@[simp] theorem val_nsmul (n : ℕ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).val z = n • X.val z := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, val_smul, Nat.cast_smul_eq_nsmul]

@[simp] theorem val_zsmul (n : ℤ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).val z = n • X.val z := by
  rw [← Int.cast_smul_eq_zsmul ℂ, val_smul, Int.cast_smul_eq_zsmul]

private def ofEntries (Y : Matrix r s ((𝓞).obj.obj (op (stokesDomainOpen U))))
    (X : ℂ → Matrix r s ℂ) (he : ∀ z (hz : z ∈ stokesDomain U), evalMatrix Y z hz = X z)
    (hs : ∀ z ∈ stokesDomain U, ∀ i j, P i j → X z i j = 0)
    (hh : ∀ z ∈ stokesDomain U, X ((q : ℂ) * z) * B₂ z = B₁ z * X z) :
    StokesHorizontalSection B₁ B₂ P U :=
  ⟨Y, fun z hz ↦ by rw [he, he]; exact ⟨hs z hz, hh z hz⟩⟩

/-- Extend a local horizontal section by zero off the lift. -/
def ofLocal (X : ℂ → Matrix r s ℂ)
    (hs : ∀ z ∈ stokesDomain U, ∀ i j, P i j → X z i j = 0)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun z ↦ X z i j) (stokesDomain U))
    (hh : ∀ z ∈ stokesDomain U, X ((q : ℂ) * z) * B₂ z = B₁ z * X z) :
    StokesHorizontalSection B₁ B₂ P U :=
  ofEntries (Matrix.of fun i j ↦ (sectionsLinearEquiv 𝓘(ℂ) ℂ _).symm
    (holomorphicStructureSheaf.ofAnalyticOnNhd (U := stokesDomainOpen U)
      (fun z ↦ X z i j) (ha i j))) X (fun _ _ ↦ Matrix.ext fun _ _ ↦
        (sectionsLinearEquiv_symm_apply _ _ _ _ _).trans
          (holomorphicStructureSheaf.ofAnalyticOnNhd_apply _ _ _)) hs hh

@[simp] theorem val_ofLocal (X : ℂ → Matrix r s ℂ) (hs ha hh) (hz : z ∈ stokesDomain U) :
    (ofLocal (B₁ := B₁) (B₂ := B₂) (U := U) (P := P) X hs ha hh).val z = X z :=
  Matrix.ext fun i j ↦ ((ofLocal X hs ha hh).val_apply hz i j).trans
    ((sectionsLinearEquiv_symm_apply _ _ _ _ _).trans
      (holomorphicStructureSheaf.ofAnalyticOnNhd_apply _ _ _))

private def restrictAux (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U) :
    StokesHorizontalSection B₁ B₂ P V :=
  ofEntries (Matrix.of fun i j ↦ (𝓞).obj.map (homOfLE
      (show stokesDomainOpen V ≤ stokesDomainOpen U from stokesDomain_mono h)).op (X.entries i j))
    X.val (fun _ hz ↦ Matrix.ext fun i j ↦
      (holomorphicStructureSheafModules.map_apply _ _ _ _ _).trans
        (X.val_apply (stokesDomain_mono h hz) i j).symm)
    (fun z hz ↦ X.support z (stokesDomain_mono h hz))
    (fun z hz ↦ X.horizontal z (stokesDomain_mono h hz))

private theorem val_restrictAux (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U)
    (hz : z ∈ stokesDomain V) : (restrictAux h X).val z = X.val z :=
  Matrix.ext fun i j ↦ ((restrictAux h X).val_apply hz i j).trans
    ((holomorphicStructureSheafModules.map_apply _ _ _ _ _).trans
      (X.val_apply (stokesDomain_mono h hz) i j).symm)

/-- Restriction to a smaller open as a complex-linear map. -/
def restrict (h : V ≤ U) :
    StokesHorizontalSection B₁ B₂ P U →ₗ[ℂ] StokesHorizontalSection B₁ B₂ P V where
  toFun := restrictAux h
  map_add' X Y := ext fun _ hz ↦ by simp only [val_restrictAux h _ hz, val_add]
  map_smul' c X := ext fun _ hz ↦ by
    simp only [RingHom.id_apply, val_restrictAux h _ hz, val_smul]

@[simp] theorem val_restrict (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U)
    (hz : z ∈ stokesDomain V) : (restrict h X).val z = X.val z :=
  val_restrictAux h X hz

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
@[expose] def _root_.Units.stokesHorizontalPresheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) where
  obj U :=
      AddCommGrpCat.of (StokesHorizontalSection B₁ B₂ P U.unop)
  map h :=
      AddCommGrpCat.ofHom (StokesHorizontalSection.restrict h.unop.le).toAddMonoidHom
  map_id _ := AddCommGrpCat.ext fun X ↦ StokesHorizontalSection.restrict_rfl X
  map_comp f g := AddCommGrpCat.ext fun X ↦
    (StokesHorizontalSection.restrict_restrict f.unop.le g.unop.le X).symm

@[simp] theorem _root_.Units.stokesHorizontalPresheaf_obj
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesHorizontalPresheaf q B₁ B₂ P).obj U =
      AddCommGrpCat.of (StokesHorizontalSection B₁ B₂ P U.unop) := (rfl)

@[simp] theorem _root_.Units.stokesHorizontalPresheaf_map
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V) :
    (stokesHorizontalPresheaf q B₁ B₂ P).map h =
      AddCommGrpCat.ofHom (StokesHorizontalSection.restrict h.unop.le).toAddMonoidHom :=
  (rfl)

theorem _root_.Units.stokesHorizontalPresheaf_map_apply
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (h : U ⟶ V)
    (X : StokesHorizontalSection B₁ B₂ P U.unop) :
    (stokesHorizontalPresheaf q B₁ B₂ P).map h X =
      StokesHorizontalSection.restrict h.unop.le X := by
  rw [stokesHorizontalPresheaf_map]
  exact AddCommGrpCat.ofHom_apply _ _

/-- The horizontal presheaf is a sheaf. -/
theorem _root_.Units.stokesHorizontalPresheaf_isSheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    (stokesHorizontalPresheaf q B₁ B₂ P).IsSheaf :=
  (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2 fun _ O sf hc ↦ by
    let X : ∀ k, StokesHorizontalSection B₁ B₂ P (O k) := sf
    have agree (k l z) (hk : z ∈ stokesDomain (O k)) (hl : z ∈ stokesDomain (O l)) :
        (X k).val z = (X l).val z := by
        have hr := (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLELeft (O l)).op
          (X k)).symm.trans <|
            (hc k l).trans
              (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLERight (O l)).op (X l))
        exact val_eq_val_of_restrict_eq_of_mem_stokesDomain (F := StokesHorizontalSection B₁ B₂ P)
          StokesHorizontalSection.val (fun h x ↦ StokesHorizontalSection.restrict h x)
          StokesHorizontalSection.val_restrict (x := X k) (y := X l) hr hk hl
    let W := fun k ↦ stokesDomainOpen (O k)
    let L := stokesDomainOpen (iSup O)
    let inc : ∀ k, W k ⟶ L := fun k ↦ homOfLE (stokesDomain_mono (le_iSup O k))
    have cover : L ≤ iSup W := fun z hz ↦ Opens.mem_iSup.mpr (mem_stokesDomain_iSup.mp hz)
    have compat (i : r) (j : s) : TopCat.Presheaf.IsCompatible (𝓞).obj W
        (fun k ↦ (X k).entries i j) := by
      intro k l
      refine holomorphicStructureSheafModules.ext fun z ↦ ?_
      rw [holomorphicStructureSheafModules.map_apply, holomorphicStructureSheafModules.map_apply]
      exact ((X k).val_apply z.property.1 i j).symm.trans
        ((congrArg (fun M ↦ M i j) (agree k l z z.property.1 z.property.2)).trans
          ((X l).val_apply z.property.2 i j))
    choose G hG using fun i j ↦ ((𝓞).existsUnique_gluing' W L inc cover
      (fun k ↦ (X k).entries i j) (compat i j)).exists
    let Y : Matrix r s ((𝓞).obj.obj (op L)) := Matrix.of G
    have he (k z) (hz : z ∈ stokesDomain (O k)) :
        evalMatrix Y z (stokesDomain_mono (le_iSup O k) hz) = (X k).val z := by
      refine Matrix.ext fun i j ↦ ?_
      have e := congrArg (fun a : (𝓞).obj.obj (op (W k)) ↦ a ⟨z, hz⟩) (hG i j k)
      rw [holomorphicStructureSheafModules.map_apply] at e
      exact e.trans ((X k).val_apply hz i j).symm
    let S : StokesHorizontalSection B₁ B₂ P (iSup O) := ⟨Y, fun z hz ↦ by
      obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
      rw [he k z hk, he k _ (mul_mem_stokesDomain hk)]
      exact ⟨(X k).support z hk, (X k).horizontal z hk⟩⟩
    have hs (k z) (hz : z ∈ stokesDomain (O k)) : S.val z = (X k).val z :=
      (Matrix.ext (S.val_apply (stokesDomain_mono (le_iSup O k) hz))).trans (he k z hz)
    refine ⟨S, fun k ↦ StokesHorizontalSection.ext fun z hz ↦ ?_,
      fun T hT ↦ StokesHorizontalSection.ext fun z hz ↦ ?_⟩
    · rw [stokesHorizontalPresheaf_map_apply, StokesHorizontalSection.val_restrict _ _ hz]
      exact hs k z hz
    · obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
      have hres : StokesHorizontalSection.restrict (le_iSup O k) T = X k :=
        (stokesHorizontalPresheaf_map_apply q B₁ B₂ P (Opens.leISup O k).op T).symm.trans (hT k)
      rw [hs k z hk, ← hres]
      exact (StokesHorizontalSection.val_restrict (le_iSup O k) T hk).symm

/-- The abelian sheaf of horizontal matrices on `ℂˣ ⧸ ⟨q⟩`. -/
def _root_.Units.stokesHorizontalSheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesHorizontalPresheaf q B₁ B₂ P, stokesHorizontalPresheaf_isSheaf q B₁ B₂ P⟩

@[simp] theorem _root_.Units.stokesHorizontalSheaf_obj
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj = stokesHorizontalPresheaf q B₁ B₂ P := (rfl)

/-- Sections of the bundled horizontal sheaf in horizontal matrix coordinates. -/
def _root_.Units.stokesHorizontalSheafObjEquiv (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ)
    (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U ≃+ StokesHorizontalSection B₁ B₂ P U.unop :=
  AddEquiv.refl _

/-- Restriction in the horizontal sheaf agrees with restriction in section coordinates. -/
@[simp] theorem _root_.Units.stokesHorizontalSheafObjEquiv_map (q : ℂˣ)
    (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (X : (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U) :
    stokesHorizontalSheafObjEquiv q B₁ B₂ P V ((stokesHorizontalSheaf q B₁ B₂ P).obj.map f X) =
      StokesHorizontalSection.restrict f.unop.le
        (stokesHorizontalSheafObjEquiv q B₁ B₂ P U X) := (rfl)

end TauCeti
