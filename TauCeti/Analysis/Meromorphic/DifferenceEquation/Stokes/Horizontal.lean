/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.Stokes.Sheaf
import TauCeti.Data.Set.Function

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
    obtain ⟨G, hG, _⟩ := exists_gluing_stokesDomain (q := q) (W := O)
      (fun k ↦ (X k).val) (fun _ ↦ 0)
      fun k l z hk hl ↦ by
        have hr := (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLELeft (O l)).op
          (X k)).symm.trans <|
            (hc k l).trans
              (stokesHorizontalPresheaf_map_apply q B₁ B₂ P ((O k).infLERight (O l)).op (X l))
        exact val_eq_val_of_restrict_eq_of_mem_stokesDomain (F := StokesHorizontalSection B₁ B₂ P)
          StokesHorizontalSection.val (fun h x ↦ StokesHorizontalSection.restrict h x)
          StokesHorizontalSection.val_restrict (x := X k) (y := X l) hr hk hl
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
    · have hrestrict (k) : StokesHorizontalSection.restrict (le_iSup O k) T = X k :=
        (stokesHorizontalPresheaf_map_apply q B₁ B₂ P (Opens.leISup O k).op T).symm.trans (hT k)
      exact (val_eq_of_restrict_eq_of_mem_stokesDomain_iSup (F := StokesHorizontalSection B₁ B₂ P)
        StokesHorizontalSection.val (fun h x ↦ StokesHorizontalSection.restrict h x)
        StokesHorizontalSection.val_restrict (x := T) (y := X) hrestrict hG hz).trans
          (hSval z hz).symm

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

/-- Evaluating a restricted horizontal section in coordinates preserves its value. -/
theorem _root_.Units.stokesHorizontalSheafObjEquiv_map_val (q : ℂˣ)
    (B₁ : ℂ → Matrix r r ℂ) (B₂ : ℂ → Matrix s s ℂ) (P : r → s → Prop)
    {U V : (Opens (TopCat.of (ℂˣ ⧸ Subgroup.zpowers q)))ᵒᵖ} (f : U ⟶ V)
    (X : (stokesHorizontalSheaf q B₁ B₂ P).obj.obj U) {z : ℂ} (hz : z ∈ stokesDomain V.unop) :
    (stokesHorizontalSheafObjEquiv q B₁ B₂ P V
      ((stokesHorizontalSheaf q B₁ B₂ P).obj.map f X)).val z =
      (stokesHorizontalSheafObjEquiv q B₁ B₂ P U X).val z := by
  rw [stokesHorizontalSheafObjEquiv_map, StokesHorizontalSection.val_restrict _ _ hz]

end TauCeti
