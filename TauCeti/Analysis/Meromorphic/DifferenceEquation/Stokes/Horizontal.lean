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


variable {q : ℂˣ} {U V : Opens (ℂˣ ⧸ Subgroup.zpowers q)} {z : ℂ}

variable {r s : Type*} [Fintype r] [Fintype s]

open scoped Manifold
open holomorphicStructureSheafModules

local notation "𝓞" => holomorphicStructureSheafModules 𝓘(ℂ) ℂ

private def evalMatrix (X : Matrix r s ((𝓞).obj.obj (op U.stokesDomainOpen)))
    (z : ℂ) (hz : z ∈ stokesDomain U) : Matrix r s ℂ :=
  Matrix.of fun i j ↦ X i j ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩

/-- Matrices of holomorphic sections satisfying the support and horizontal equations. -/
def stokesHorizontalSubmodule (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :
    Submodule ℂ (Matrix r s ((𝓞).obj.obj (op U.stokesDomainOpen))) where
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

theorem mem_stokesHorizontalSubmodule_iff {B₁ : ℂ → Matrix r r ℂ} {B₂ : ℂ → Matrix s s ℂ}
    {P : r → s → Prop} {X : Matrix r s ((𝓞).obj.obj (op U.stokesDomainOpen))} :
    X ∈ stokesHorizontalSubmodule B₁ B₂ P U ↔ ∀ z (hz : z ∈ stokesDomain U),
      (∀ i j, P i j → X i j ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩ = 0) ∧
      (Matrix.of fun i j ↦ X i j
        ⟨(q : ℂ) * z, Opens.mem_stokesDomainOpen.mpr (mul_mem_stokesDomain hz)⟩) * B₂ z =
        B₁ z * (Matrix.of fun i j ↦ X i j ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩) :=
  Iff.rfl

/-- The space of holomorphic horizontal matrices from `B₂` to `B₁` vanishing on `P`. -/
abbrev StokesHorizontalSection (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ)
    (P : r → s → Prop) (U : Opens (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ↥(stokesHorizontalSubmodule B₁ B₂ P U)

namespace StokesHorizontalSection

variable {B₁ : ℂ → Matrix r r ℂ} {B₂ : ℂ → Matrix s s ℂ} {P : r → s → Prop}

/-- Evaluate a horizontal section, extending by zero outside the lifted open. -/
def eval (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) : Matrix r s ℂ :=
  Matrix.of fun i j ↦ holomorphicStructureSheaf.extend (I := 𝓘(ℂ)) (U := U.stokesDomainOpen)
    (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.val i j)) z

theorem eval_apply (X : StokesHorizontalSection B₁ B₂ P U) (hz : z ∈ stokesDomain U) (i j) :
    X.eval z i j = X.val i j ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩ :=
  (holomorphicStructureSheaf.extend_apply (I := 𝓘(ℂ)) (U := U.stokesDomainOpen)
    (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.val i j))
    ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩).trans
      (sectionsLinearEquiv_apply _ _ _ _ _)

theorem outside (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∉ stokesDomain U) :
    X.eval z = 0 :=
  Matrix.ext fun _ _ ↦ holomorphicStructureSheaf.extend_apply_of_notMem
    (I := 𝓘(ℂ)) (U := U.stokesDomainOpen) _ (hz ∘ Opens.mem_stokesDomainOpen.mp)

theorem analytic (X : StokesHorizontalSection B₁ B₂ P U) (i j) :
    AnalyticOnNhd ℂ (fun z ↦ X.eval z i j) (stokesDomain U) :=
  Opens.coe_stokesDomainOpen ▸ holomorphicStructureSheaf.analyticOnNhd_extend
    (U := U.stokesDomainOpen) (sectionsLinearEquiv 𝓘(ℂ) ℂ _ (X.val i j))

private theorem equations (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    (∀ i j, P i j → X.eval z i j = 0) ∧ X.eval ((q : ℂ) * z) * B₂ z = B₁ z * X.eval z := by
  have he (w) (hw : w ∈ stokesDomain U) : X.eval w = evalMatrix X.val w hw :=
    Matrix.ext (X.eval_apply hw)
  rw [he z hz, he _ (mul_mem_stokesDomain hz)]
  exact X.property z hz

theorem support (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    ∀ i j, P i j → X.eval z i j = 0 := (X.equations z hz).1

theorem horizontal (X : StokesHorizontalSection B₁ B₂ P U) (z) (hz : z ∈ stokesDomain U) :
    X.eval ((q : ℂ) * z) * B₂ z = B₁ z * X.eval z := (X.equations z hz).2

@[ext] theorem ext {X Y : StokesHorizontalSection B₁ B₂ P U}
    (h : ∀ z ∈ stokesDomain U, X.eval z = Y.eval z) : X = Y := by
  refine Subtype.ext (Matrix.ext fun i j ↦ holomorphicStructureSheafModules.ext fun z ↦ ?_)
  have hz := Opens.mem_stokesDomainOpen.mp z.property
  exact (X.eval_apply hz i j).symm.trans
    ((congrArg (fun M ↦ M i j) (h z hz)).trans (Y.eval_apply hz i j))

/-- Evaluation at a point as a linear map, with value zero outside the lifted open. -/
def evalₗ (z : ℂ) : StokesHorizontalSection B₁ B₂ P U →ₗ[ℂ] Matrix r s ℂ :=
  have h : (∀ X Y : StokesHorizontalSection B₁ B₂ P U,
      (X + Y).eval z = X.eval z + Y.eval z) ∧
      (∀ (c : ℂ) (X : StokesHorizontalSection B₁ B₂ P U), (c • X).eval z = c • X.eval z) := by
    by_cases hz : z ∈ stokesDomain U
    · constructor
      · intro X Y
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.add_apply, eval_apply _ hz]
        exact holomorphicStructureSheafModules.add_apply _ _ _
      · intro c X
        refine Matrix.ext fun i j ↦ ?_
        simp only [Matrix.smul_apply, eval_apply _ hz]
        exact holomorphicStructureSheafModules.smul_apply _ _ _
    · exact ⟨fun X Y ↦ by simp [outside _ _ hz], fun c X ↦ by simp [outside _ _ hz]⟩
  { toFun := (·.eval z)
    map_add' := h.1
    map_smul' := h.2 }

@[simp] theorem evalₗ_apply (z : ℂ) (X : StokesHorizontalSection B₁ B₂ P U) :
    evalₗ z X = X.eval z :=
  (rfl)

@[simp] theorem eval_zero (z : ℂ) : (0 : StokesHorizontalSection B₁ B₂ P U).eval z = 0 :=
  (evalₗ (B₁ := B₁) (B₂ := B₂) (P := P) (U := U) z).map_zero

@[simp] theorem eval_add (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X + Y).eval z = X.eval z + Y.eval z :=
  (evalₗ z).map_add X Y

@[simp] theorem eval_neg (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (-X).eval z = -X.eval z :=
  (evalₗ z).map_neg X

@[simp] theorem eval_sub (X Y : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (X - Y).eval z = X.eval z - Y.eval z :=
  (evalₗ z).map_sub X Y

@[simp] theorem eval_smul (c : ℂ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (c • X).eval z = c • X.eval z :=
  (evalₗ z).map_smul c X

@[simp] theorem eval_nsmul (n : ℕ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).eval z = n • X.eval z :=
  map_nsmul (evalₗ z) n X

@[simp] theorem eval_zsmul (n : ℤ) (X : StokesHorizontalSection B₁ B₂ P U) (z : ℂ) :
    (n • X).eval z = n • X.eval z :=
  map_zsmul (evalₗ z) n X

private def ofEntries (Y : Matrix r s ((𝓞).obj.obj (op U.stokesDomainOpen)))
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
    (holomorphicStructureSheaf.ofAnalyticOnNhd (U := U.stokesDomainOpen)
      (fun z ↦ X z i j) (Opens.coe_stokesDomainOpen.symm ▸ ha i j))) X
      (fun _ _ ↦ Matrix.ext fun _ _ ↦
        (sectionsLinearEquiv_symm_apply _ _ _ _ _).trans
          (holomorphicStructureSheaf.ofAnalyticOnNhd_apply _ _ _)) hs hh

@[simp] theorem eval_ofLocal (X : ℂ → Matrix r s ℂ) (hs ha hh) (hz : z ∈ stokesDomain U) :
    (ofLocal (B₁ := B₁) (B₂ := B₂) (U := U) (P := P) X hs ha hh).eval z = X z :=
  Matrix.ext fun i j ↦ ((ofLocal X hs ha hh).eval_apply hz i j).trans
    ((sectionsLinearEquiv_symm_apply _ _ _ _ _).trans
      (holomorphicStructureSheaf.ofAnalyticOnNhd_apply _ _ _))

private def restrictAux (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U) :
    StokesHorizontalSection B₁ B₂ P V :=
  ofEntries (Matrix.of fun i j ↦ (𝓞).obj.map (homOfLE
      (Opens.stokesDomainOpen_mono h)).op (X.val i j))
    X.eval (fun _ hz ↦ Matrix.ext fun i j ↦
      (holomorphicStructureSheafModules.map_apply _ _ _ _ _).trans
        (X.eval_apply (stokesDomain_mono h hz) i j).symm)
    (fun z hz ↦ X.support z (stokesDomain_mono h hz))
    (fun z hz ↦ X.horizontal z (stokesDomain_mono h hz))

private theorem eval_restrictAux (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U)
    (hz : z ∈ stokesDomain V) : (restrictAux h X).eval z = X.eval z :=
  Matrix.ext fun i j ↦ ((restrictAux h X).eval_apply hz i j).trans
    ((holomorphicStructureSheafModules.map_apply _ _ _ _ _).trans
      (X.eval_apply (stokesDomain_mono h hz) i j).symm)

/-- Restriction to a smaller open as a complex-linear map. -/
def restrict (h : V ≤ U) :
    StokesHorizontalSection B₁ B₂ P U →ₗ[ℂ] StokesHorizontalSection B₁ B₂ P V where
  toFun := restrictAux h
  map_add' X Y := ext fun _ hz ↦ by simp only [eval_restrictAux h _ hz, eval_add]
  map_smul' c X := ext fun _ hz ↦ by
    simp only [RingHom.id_apply, eval_restrictAux h _ hz, eval_smul]

@[simp] theorem eval_restrict (h : V ≤ U) (X : StokesHorizontalSection B₁ B₂ P U)
    (hz : z ∈ stokesDomain V) : (restrict h X).eval z = X.eval z :=
  eval_restrictAux h X hz

@[simp] theorem restrict_rfl (X : StokesHorizontalSection B₁ B₂ P U) : restrict le_rfl X = X :=
  StokesHorizontalSection.ext fun _ hz ↦ eval_restrict le_rfl X hz

@[simp]
theorem restrict_restrict
    {W : Opens (ℂˣ ⧸ Subgroup.zpowers q)} (h : V ≤ U) (h' : W ≤ V)
    (X : StokesHorizontalSection B₁ B₂ P U) :
    restrict h' (restrict h X) =
      restrict (h'.trans h) X :=
  StokesHorizontalSection.ext fun _ hz ↦ by
    rw [eval_restrict h' _ hz, eval_restrict h _
      (stokesDomain_mono h' hz), eval_restrict (h'.trans h) _ hz]

end StokesHorizontalSection

/-- Presheaf of horizontal matrices with prescribed support.

The definition is exposed so the restriction lemmas can take
`StokesHorizontalSection` arguments directly. -/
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
    have agree (k l z) (hk : z ∈ stokesDomain (O k)) (hl : z ∈ stokesDomain (O l)) :
        (X k).eval z = (X l).eval z := by
        have hr := (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLELeft (O l)).op
          (X k)).symm.trans <|
            (hc k l).trans
              (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLERight (O l)).op (X l))
        exact val_eq_val_of_restrict_eq_of_mem_stokesDomain (F := StokesHorizontalSection B₁ B₂ P)
          StokesHorizontalSection.eval (fun h x ↦ StokesHorizontalSection.restrict h x)
          StokesHorizontalSection.eval_restrict (x := X k) (y := X l) hr hk hl
    let W := fun k ↦ (O k).stokesDomainOpen
    let L := (iSup O).stokesDomainOpen
    let inc : ∀ k, W k ⟶ L := fun k ↦ homOfLE (Opens.stokesDomainOpen_mono (le_iSup O k))
    have cover : L ≤ iSup W := fun z hz ↦ by
      obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp (Opens.mem_stokesDomainOpen.mp hz)
      exact Opens.mem_iSup.mpr ⟨k, Opens.mem_stokesDomainOpen.mpr hk⟩
    have compat (i : r) (j : s) : TopCat.Presheaf.IsCompatible (𝓞).obj W
        (fun k ↦ (X k).val i j) := by
      intro k l
      refine holomorphicStructureSheafModules.ext fun z ↦ ?_
      rw [holomorphicStructureSheafModules.map_apply, holomorphicStructureSheafModules.map_apply]
      have hk := Opens.mem_stokesDomainOpen.mp z.property.1
      have hl := Opens.mem_stokesDomainOpen.mp z.property.2
      exact ((X k).eval_apply hk i j).symm.trans
        ((congrArg (fun M ↦ M i j) (agree k l z hk hl)).trans ((X l).eval_apply hl i j))
    choose G hG using fun i j ↦ ((𝓞).existsUnique_gluing' W L inc cover
      (fun k ↦ (X k).val i j) (compat i j)).exists
    let Y : Matrix r s ((𝓞).obj.obj (op L)) := Matrix.of G
    have he (k z) (hz : z ∈ stokesDomain (O k)) :
        evalMatrix Y z (stokesDomain_mono (le_iSup O k) hz) = (X k).eval z := by
      refine Matrix.ext fun i j ↦ ?_
      have e := congrArg (fun a : (𝓞).obj.obj (op (W k)) ↦
        a ⟨z, Opens.mem_stokesDomainOpen.mpr hz⟩) (hG i j k)
      rw [holomorphicStructureSheafModules.map_apply] at e
      exact e.trans ((X k).eval_apply hz i j).symm
    let S : StokesHorizontalSection B₁ B₂ P (iSup O) := ⟨Y, fun z hz ↦ by
      obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
      rw [he k z hk, he k _ (mul_mem_stokesDomain hk)]
      exact ⟨(X k).support z hk, (X k).horizontal z hk⟩⟩
    have hs (k z) (hz : z ∈ stokesDomain (O k)) : S.eval z = (X k).eval z :=
      (Matrix.ext (S.eval_apply (stokesDomain_mono (le_iSup O k) hz))).trans (he k z hz)
    refine ⟨S, fun k ↦ StokesHorizontalSection.ext fun z hz ↦ ?_,
      fun T hT ↦ StokesHorizontalSection.ext fun z hz ↦ ?_⟩
    · rw [stokesHorizontalPresheaf_map_apply, StokesHorizontalSection.eval_restrict _ _ hz]
      exact hs k z hz
    · obtain ⟨k, hk⟩ := mem_stokesDomain_iSup.mp hz
      have hres : StokesHorizontalSection.restrict (le_iSup O k) T = X k :=
        (stokesHorizontalPresheaf_map_apply q B₁ B₂ P (Opens.leISup O k).op T).symm.trans (hT k)
      rw [hs k z hk, ← hres]
      exact (StokesHorizontalSection.eval_restrict (le_iSup O k) T hk).symm

/-- The abelian sheaf of horizontal matrices on `ℂˣ ⧸ ⟨q⟩`. -/
def stokesHorizontalSheaf
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)) :=
  ⟨stokesHorizontalPresheaf q B₁ B₂ P, stokesHorizontalPresheaf_isSheaf q B₁ B₂ P⟩

@[simp] theorem stokesHorizontalSheaf_obj
    (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj = stokesHorizontalPresheaf q B₁ B₂ P := (rfl)

/-- Sections of the bundled horizontal sheaf in horizontal matrix coordinates. -/
def stokesHorizontalSheafObjAddEquiv (q : ℂˣ) (B₁ : ℂ → Matrix r r ℂ)
    (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    (U : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ) :
    (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U ≃+ StokesHorizontalSection B₁ B₂ P U.unop :=
  AddEquiv.refl _

/-- Restriction in the horizontal sheaf agrees with restriction in section coordinates. -/
@[simp] theorem stokesHorizontalSheafObjAddEquiv_map (q : ℂˣ)
    (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (X : (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U) :
    stokesHorizontalSheafObjAddEquiv q B₁ B₂ P V ((stokesHorizontalSheaf q B₁ B₂ P).obj.map f X) =
      StokesHorizontalSection.restrict f.unop.le
        (stokesHorizontalSheafObjAddEquiv q B₁ B₂ P U X) := (rfl)

end TauCeti
