/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.Data.Finset.Max
public import TauCeti.CategoryTheory.Filtration.Basic
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Subobject.Cokernel
import TauCeti.CategoryTheory.Subobject.Pullback

/-!
# Purity structures and ascending filtrations

Let `A` be an abelian category and `T` a linearly ordered type (in applications, `ℚ`). A *purity
structure* on `A` indexed by `T` (`TauCeti.PurityStructure`) assigns to each `μ : T` a class
`pure μ : ObjectProperty A` containing zero, closed under kernels, cokernels and extensions (hence
replete and abelian as a full subcategory), such that every morphism from an object of `pure ν` to
an object of `pure μ` vanishes whenever `μ < ν`.

An *ascending filtration* (`TauCeti.PurityStructure.AscendingFiltration`) on an object `X : A` is an
increasing family `step : T → Subobject X` with finitely many jumps — zero below the smallest jump,
equal to `⊤` from the largest jump onward, and constant between consecutive jumps — whose quotient
`step μ / prevStep μ` at each `μ : T` lies in `pure μ`. Morphisms are morphisms in `A` carrying
each step into the corresponding step. We use the full subcategory of `FilteredObject A T`
satisfying these conditions. The jump set is not stored as data.

This file equips `P.AscendingFiltration` with its additive category structure, zero object, binary
biproducts, finite products, and faithful additive forgetful functor `forget`. It also constructs
top-jump truncation (`truncate`) with its short exact sequence
`0 ⟶ prevStep m ⟶ obj ⟶ grObj m ⟶ 0` (`truncate_shortExact`), and deduces vanishing of morphisms
from a pure object of slope `ν` to any filtration supported strictly below `ν`
(`hom_eq_zero_of_forall_lt`).

## References

* T. Bridgeland and M. van der Put, *Riemann–Hilbert for linear q-difference equations*,
  arXiv:2612.33045v1 (2026), Definition 3.1.
-/

public noncomputable section

open CategoryTheory Limits
open scoped ZeroObject

universe v u w

namespace CategoryTheory.FilteredObject

variable {C I : Type*} [Category* C] [Category* I]

instance : (forget (C := C) (I := I)).Faithful where
  map_injective h := hom_ext h

variable [Preadditive C]

/-- Addition of filtered morphisms is pointwise on the underlying object and on each step. -/
instance instPreadditive : Preadditive (FilteredObject C I) where
  homGroup F G := by
    letI : Zero (F ⟶ G) := ⟨homMk 0 (fun _ ↦ 0) (by simp)⟩
    letI : Add (F ⟶ G) := ⟨fun f g ↦ homMk (f.hom + g.hom)
      (fun i ↦ f.natTrans.app i + g.natTrans.app i) (by simp)⟩
    letI : Neg (F ⟶ G) := ⟨fun f ↦ homMk (-f.hom) (fun i ↦ -f.natTrans.app i) (by simp)⟩
    letI : Sub (F ⟶ G) := ⟨fun f g ↦ homMk (f.hom - g.hom)
      (fun i ↦ f.natTrans.app i - g.natTrans.app i) (by simp)⟩
    letI : SMul ℕ (F ⟶ G) := ⟨fun n f ↦ homMk (n • f.hom) (fun i ↦ n • f.natTrans.app i)
      (by simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul])⟩
    letI : SMul ℤ (F ⟶ G) := ⟨fun n f ↦ homMk (n • f.hom) (fun i ↦ n • f.natTrans.app i)
      (by simp [Preadditive.zsmul_comp, Preadditive.comp_zsmul])⟩
    exact Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ hom_ext) rfl (fun _ _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add ..)

instance : (forget (C := C) (I := I)).Additive where
  map_add := rfl

end CategoryTheory.FilteredObject

namespace TauCeti

/-- A *purity structure* on an abelian category `A` indexed by a linear order `T`: for each `μ : T`,
a full replete subcategory `pure μ` containing zero and closed under kernels, cokernels and
extensions, with no nonzero morphisms from `pure ν` to `pure μ` for `μ < ν`. -/
structure PurityStructure (A : Type u) [Category.{v} A] [Abelian A]
    (T : Type w) [LinearOrder T] where
  /-- The pure objects of slope `μ`. -/
  pure : T → ObjectProperty A
  /-- Each pure subcategory contains a zero object. -/
  containsZero : ∀ μ, (pure μ).ContainsZero := by infer_instance
  /-- Each pure subcategory is closed under kernels. -/
  isClosedUnderKernels : ∀ μ, (pure μ).IsClosedUnderKernels := by infer_instance
  /-- Each pure subcategory is closed under cokernels. -/
  isClosedUnderCokernels : ∀ μ, (pure μ).IsClosedUnderCokernels := by infer_instance
  /-- Each pure subcategory is closed under extensions. -/
  isClosedUnderExtensions : ∀ μ, (pure μ).IsClosedUnderExtensions := by infer_instance
  /-- There is no nonzero morphism from a pure object of higher slope to one of lower slope. -/
  hom_eq_zero : ∀ ⦃ν μ : T⦄, μ < ν → ∀ ⦃X Y : A⦄, pure ν X → pure μ Y → ∀ f : X ⟶ Y, f = 0

namespace PurityStructure

variable {A : Type u} [Category.{v} A] [Abelian A] {T : Type w} [LinearOrder T]
  (P : PurityStructure A T)

instance (μ : T) : (P.pure μ).ContainsZero := P.containsZero μ
instance (μ : T) : (P.pure μ).IsClosedUnderKernels := P.isClosedUnderKernels μ
instance (μ : T) : (P.pure μ).IsClosedUnderCokernels := P.isClosedUnderCokernels μ
instance (μ : T) : (P.pure μ).IsClosedUnderExtensions := P.isClosedUnderExtensions μ

/-! ### Subobject and cokernel helpers -/

private lemma exists_finset_sup {X Y : A} (f : X ⟶ Y) {ι : Type*} (s : Finset ι)
    (g : ι → Subobject X) :
    (Subobject.exists f).obj (s.sup g) = s.sup fun i ↦ (Subobject.exists f).obj (g i) :=
  Finset.apply_sup_eq_sup_comp _ (fun _ _ ↦ (Subobject.existsPullbackAdj f).gc.l_sup)
    (Subobject.existsPullbackAdj f).gc.l_bot

private def cokernelOfLEMapIso {B C : A} (i : B ⟶ C) [Mono i] {U V : Subobject B} (h : U ≤ V) :
    cokernel (Subobject.ofLE ((Subobject.map i).obj U) ((Subobject.map i).obj V)
      ((Subobject.map i).monotone h)) ≅ cokernel (Subobject.ofLE U V h) :=
  let eU := Subobject.isoOfEqMk ((Subobject.map i).obj U) (U.arrow ≫ i)
    (by rw [← Subobject.exists_iso_map, Subobject.exists_eq_mk_of_mono])
  let eV := Subobject.isoOfEqMk ((Subobject.map i).obj V) (V.arrow ≫ i)
    (by rw [← Subobject.exists_iso_map, Subobject.exists_eq_mk_of_mono])
  cokernel.mapIso _ _ eU eV (by rw [← cancel_mono V.arrow, ← cancel_mono i]; simp [eU, eV])

private lemma isZero_cokernel_ofLE_of_eq {X : A} {U V : Subobject X} (h : U = V) :
    IsZero (cokernel (Subobject.ofLE U V h.le)) := by
  subst h
  have : Epi (Subobject.ofLE U U le_rfl) := by rw [Subobject.ofLE_refl]; infer_instance
  exact isZero_cokernel_of_epi _

private lemma exists_inl_sup_exists_inr {X Y : A} (U : Subobject X) (V : Subobject Y) :
    (Subobject.exists (biprod.inl : X ⟶ X ⊞ Y)).obj U ⊔
      (Subobject.exists (biprod.inr : Y ⟶ X ⊞ Y)).obj V =
      Subobject.mk (biprod.map U.arrow V.arrow) := by
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [Subobject.exists_eq_mk_of_mono]
    exact Subobject.mk_le_mk_of_comm biprod.inl (by simp)
  · rw [Subobject.exists_eq_mk_of_mono]
    exact Subobject.mk_le_mk_of_comm biprod.inr (by simp)
  let S := (Subobject.exists (biprod.inl : X ⟶ X ⊞ Y)).obj U ⊔
    (Subobject.exists (biprod.inr : Y ⟶ X ⊞ Y)).obj V
  have h1 : S.Factors (U.arrow ≫ biprod.inl) :=
    Subobject.factors_of_exists_le (le_sup_left : _ ≤ S)
  have h2 : S.Factors (V.arrow ≫ biprod.inr) :=
    Subobject.factors_of_exists_le (le_sup_right : _ ≤ S)
  have hfac : S.Factors (biprod.map U.arrow V.arrow) := by
    rw [biprod.map_eq]
    exact Subobject.factors_add _ _ (Subobject.factors_of_factors_right _ h1)
      (Subobject.factors_of_factors_right _ h2)
  exact Subobject.mk_le_of_comm (S.factorThru _ hfac) (Subobject.factorThru_arrow _ _ _)

/-! ### Ascending filtrations -/

/-- The finite support and purity conditions on a filtered object. -/
structure IsAscending (F : FilteredObject A T) : Prop where
  /-- The filtration has finitely many jumps, starts at `⊥`, and reaches `⊤`. -/
  exists_finset : ∃ s : Finset T,
    (∀ t, F.step t = (s.filter (· ≤ t)).sup F.step) ∧ s.sup F.step = ⊤
  /-- Each step modulo the supremum of the preceding steps is pure of the given slope. -/
  pure_gr : ∀ (μ : T) (L : Subobject F.X), IsLUB (insert ⊥ (F.step '' Set.Iio μ)) L →
    (hL : L ≤ F.step μ) → P.pure μ (cokernel (Subobject.ofLE L (F.step μ) hL))

/-- The full subcategory of filtered objects with finitely many jumps and pure quotients in `P`. -/
abbrev AscendingFiltration := ObjectProperty.FullSubcategory P.IsAscending

namespace AscendingFiltration

variable {P}

private lemma supported_mono {X : A} {step : T → Subobject X} {s s' : Finset T}
    (hstep : ∀ t, step t = (s.filter (· ≤ t)).sup step) (htop : s.sup step = ⊤) (hsub : s ⊆ s') :
    (∀ t, step t = (s'.filter (· ≤ t)).sup step) ∧ s'.sup step = ⊤ :=
  ⟨fun t ↦ le_antisymm (by rw [hstep t]; exact Finset.sup_mono (Finset.filter_subset_filter _ hsub))
      (Finset.sup_le fun μ hμ ↦ by
        rw [hstep t, hstep μ]; exact Finset.sup_mono fun x hx ↦ Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hx).1,
            (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hμ).2⟩),
    le_antisymm le_top (htop.symm.le.trans (Finset.sup_mono hsub))⟩

private lemma isLUB_sup_filter_lt {X : A} {step : T → Subobject X} {s : Finset T}
    (hs : ∀ t, step t = (s.filter (· ≤ t)).sup step) (μ : T) :
    IsLUB (insert ⊥ (step '' Set.Iio μ)) ((s.filter (· < μ)).sup step) :=
  ⟨by rintro _ (rfl | ⟨t, ht, rfl⟩)
      · exact bot_le
      · rw [hs t]; exact Finset.sup_mono fun ν hν ↦ Finset.mem_filter.2
          ⟨(Finset.mem_filter.1 hν).1, lt_of_le_of_lt (Finset.mem_filter.1 hν).2 ht⟩,
    fun _ hU ↦ Finset.sup_le fun ν hν ↦
      hU (Set.mem_insert_of_mem _ ⟨ν, (Finset.mem_filter.1 hν).2, rfl⟩)⟩

/-- Below every jump in a supporting finset, the filtration step is `⊥`. -/
lemma step_eq_bot_of_forall_lt (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) {t : T} (ht : ∀ μ ∈ s, t < μ) :
    X.obj.step t = ⊥ := by
  rw [hs t, Finset.filter_eq_empty_iff.2 (fun μ hμ ↦ (ht μ hμ).not_ge), Finset.sup_empty]

/-- At or above every jump in a supporting finset, the filtration step is `⊤`. -/
lemma step_eq_top_of_forall_le (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    {t : T} (ht : ∀ μ ∈ s, μ ≤ t) : X.obj.step t = ⊤ := by
  rw [hs t, Finset.filter_eq_self.2 ht, htop]

/-- Between jumps of a supporting finset, the filtration is constant. -/
lemma step_eq_of_forall_le_or_lt (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) {t₁ t₂ : T} (h : t₁ ≤ t₂)
    (hgap : ∀ μ ∈ s, μ ≤ t₁ ∨ t₂ < μ) : X.obj.step t₁ = X.obj.step t₂ := by
  rw [hs t₁, hs t₂]; congr 1; ext μ; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hμ, h1⟩ ↦ ⟨hμ, h1.trans h⟩, fun ⟨hμ, h2⟩ ↦ ⟨hμ, (hgap μ hμ).resolve_right h2.not_gt⟩⟩

/-- A filtration supported on the empty set sits on a zero object. -/
lemma isZero_of_empty_support (X : P.AscendingFiltration)
    (htop : (∅ : Finset T).sup X.obj.step = ⊤) : IsZero X.obj.X := by
  by_contra h
  have := Subobject.nontrivial_of_not_isZero h
  exact bot_ne_top (by rwa [Finset.sup_empty] at htop)

/-- The previous step `F_{< μ}` of an ascending filtration. -/
def prevStep (X : P.AscendingFiltration) (μ : T) : Subobject X.obj.X :=
  ((X.property.exists_finset.choose).filter (· < μ)).sup X.obj.step

/-- The previous step `F_{< μ}` is the least upper bound of `⊥` and all `F_{≤ t}` with `t < μ`. -/
lemma isLUB_prevStep (X : P.AscendingFiltration) (μ : T) :
    IsLUB (insert ⊥ (X.obj.step '' Set.Iio μ)) (X.prevStep μ) :=
  isLUB_sup_filter_lt X.property.exists_finset.choose_spec.1 μ

/-- On any supporting finset `s`, `X.prevStep μ` is the supremum of `X.obj.step ν` over `ν ∈ s` with
`ν < μ`. -/
lemma prevStep_eq_sup (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (μ : T) :
    X.prevStep μ = (s.filter (· < μ)).sup X.obj.step :=
  (X.isLUB_prevStep μ).unique (isLUB_sup_filter_lt hs μ)

lemma prevStep_le_step (X : P.AscendingFiltration) (μ : T) : X.prevStep μ ≤ X.obj.step μ :=
  (X.isLUB_prevStep μ).2 <| by
    rintro _ (rfl | ⟨_, ht, rfl⟩)
    · exact bot_le
    · exact X.obj.step_le_step_of_hom (homOfLE ht.le)

lemma prevStep_mono (X : P.AscendingFiltration) : Monotone X.prevStep := fun _ μ₂ h ↦
  (X.isLUB_prevStep _).2 <| by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact bot_le
    · exact (X.isLUB_prevStep μ₂).1 (Set.mem_insert_of_mem _ ⟨t, lt_of_lt_of_le ht h, rfl⟩)

/-- The graded quotient `F_{≤ μ} / F_{< μ}` of an ascending filtration at index `μ`. -/
@[expose] def grObj (X : P.AscendingFiltration) (μ : T) : A :=
  cokernel (Subobject.ofLE (X.prevStep μ) (X.obj.step μ) (X.prevStep_le_step μ))

/-- The canonical projection `(X.obj.step μ : A) ⟶ X.grObj μ`. -/
@[expose] def grπ (X : P.AscendingFiltration) (μ : T) : (X.obj.step μ : A) ⟶ X.grObj μ :=
  cokernel.π (Subobject.ofLE (X.prevStep μ) (X.obj.step μ) (X.prevStep_le_step μ))

/-- The graded quotient `grObj X μ` is pure of slope `μ`. -/
lemma pure_grObj (X : P.AscendingFiltration) (μ : T) : P.pure μ (X.grObj μ) :=
  X.property.pure_gr μ (X.prevStep μ) (X.isLUB_prevStep μ) (X.prevStep_le_step μ)

/-- Construct an ascending filtration from an explicit supporting finset `s`, checking purity of the
graded quotients only at indices `μ ∈ s`. -/
@[expose] def mk' (obj : A) (step : T → Subobject obj) (s : Finset T)
    (hstep : ∀ t, step t = (s.filter (· ≤ t)).sup step) (htop : s.sup step = ⊤)
    (hpure : ∀ μ ∈ s, ∀ (hL : (s.filter (· < μ)).sup step ≤ step μ),
      P.pure μ (cokernel (Subobject.ofLE _ _ hL))) : P.AscendingFiltration :=
  have hmono : Monotone step := fun i j h ↦ by
    rw [hstep i, hstep j]
    exact Finset.sup_mono fun μ hμ ↦ Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hμ).1, (Finset.mem_filter.1 hμ).2.trans h⟩
  let F : FilteredObject A T := ⟨obj, ⟨hmono.functor ⋙ Subobject.representative⟩⟩
  ⟨F, by
    have heq : F.step = step := by
      funext t
      simp only [← F.mk_stepι, ← F.filtration_ι_app]
      exact Subobject.mk_arrow (step t)
    refine ⟨⟨s, by rwa [heq], by rwa [heq]⟩, ?_⟩
    rw [heq]
    intro μ L hL hle
    have hEq : L = (s.filter (· < μ)).sup step := hL.unique (isLUB_sup_filter_lt hstep μ)
    subst hEq
    by_cases hμ : μ ∈ s
    · exact hpure μ hμ hle
    · have hfilt : s.filter (· < μ) = s.filter (· ≤ μ) := by
        ext ν; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (fun heq ↦ hμ (heq ▸ h1))⟩⟩
      exact (P.pure μ).prop_of_isZero (isZero_cokernel_ofLE_of_eq (by rw [hstep μ, hfilt]))⟩

/-- The subobjects of the filtration constructed from `step` recover that family. -/
@[simp] lemma step_mk' (obj : A) (step : T → Subobject obj) (s : Finset T)
    (hstep : ∀ t, step t = (s.filter (· ≤ t)).sup step) (htop : s.sup step = ⊤)
    (hpure : ∀ μ ∈ s, ∀ (hL : (s.filter (· < μ)).sup step ≤ step μ),
      P.pure μ (cokernel (Subobject.ofLE _ _ hL))) :
    (mk' obj step s hstep htop hpure).obj.step = step := by
  funext t
  simp only [← FilteredObject.mk_stepι, ← FilteredObject.filtration_ι_app]
  exact Subobject.mk_arrow (step t)

/-! ### Morphisms, zero object, biproducts, and forgetful functor -/

/-- The inclusion into filtered objects followed by the underlying object functor. -/
abbrev forget (P : PurityStructure A T) : P.AscendingFiltration ⥤ A :=
  ObjectProperty.ι P.IsAscending ⋙ FilteredObject.forget

lemma map_prevStep_le {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (Subobject.exists f.hom.hom).obj (X.prevStep μ) ≤ Y.prevStep μ := by
  obtain ⟨sX, hsX, _⟩ := X.property.exists_finset
  rw [X.prevStep_eq_sup hsX μ, exists_finset_sup]
  refine Finset.sup_le fun ν hν ↦ le_trans ?_
    ((Y.isLUB_prevStep μ).1 (Set.mem_insert_of_mem _ ⟨ν, (Finset.mem_filter.1 hν).2, rfl⟩))
  refine Subobject.exists_le_of_comm _
    ((X.obj.stepIso ν).hom ≫ f.hom.natTrans.app ν ≫ (Y.obj.stepIso ν).inv) ?_
  rw [Category.assoc, Category.assoc, ← Y.obj.stepIso_hom_stepι, Iso.inv_hom_id_assoc,
    f.hom.natTrans_app_stepι, X.obj.stepIso_hom_stepι_assoc]

/-- The morphism induced on the previous step at `μ`. -/
def prevStepMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (X.prevStep μ : A) ⟶ (Y.prevStep μ : A) :=
  (Y.prevStep μ).factorThru _ (Subobject.factors_of_exists_le (map_prevStep_le f μ))

@[reassoc (attr := simp)]
lemma prevStepMap_arrow {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    prevStepMap f μ ≫ (Y.prevStep μ).arrow = (X.prevStep μ).arrow ≫ f.hom.hom :=
  Subobject.factorThru_arrow _ _ _

/-- The morphism induced on the graded quotient at index `μ`. -/
def grMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) : X.grObj μ ⟶ Y.grObj μ :=
  cokernel.map _ _ (prevStepMap f μ)
    ((X.obj.stepIso μ).hom ≫ f.hom.natTrans.app μ ≫ (Y.obj.stepIso μ).inv) (by
      rw [← cancel_mono (Y.obj.step μ).arrow]
      simp only [Category.assoc, Subobject.ofLE_arrow, prevStepMap_arrow]
      rw [← Y.obj.stepIso_hom_stepι, Iso.inv_hom_id_assoc, f.hom.natTrans_app_stepι,
        X.obj.stepIso_hom_stepι_assoc, Subobject.ofLE_arrow_assoc])

@[reassoc (attr := simp)] lemma grπ_grMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    X.grπ μ ≫ grMap f μ =
      ((X.obj.stepIso μ).hom ≫ f.hom.natTrans.app μ ≫ (Y.obj.stepIso μ).inv) ≫ Y.grπ μ :=
  cokernel.π_desc _ _ _

/-- The zero ascending filtration on the zero object of `A`. -/
def zeroObj : P.AscendingFiltration :=
  mk' (0 : A) (fun _ ↦ ⊥) ∅ (fun _ ↦ by simp) (by
    rw [Finset.sup_empty, ← Subobject.isIso_arrow_iff_eq_top]
    exact ⟨0, (IsZero.of_mono (⊥ : Subobject (0 : A)).arrow (isZero_zero A)).eq_of_src _ _,
      (isZero_zero A).eq_of_src _ _⟩) (fun _ h ↦ absurd h (Finset.notMem_empty _))

lemma isZero_zeroObj : IsZero (zeroObj (P := P)) := by
  rw [IsZero.iff_id_eq_zero]
  exact (forget P).map_injective ((isZero_zero A).eq_of_src _ _)

instance : HasZeroObject P.AscendingFiltration := ⟨zeroObj, isZero_zeroObj⟩

private lemma biprod_sup_eq (X Y : P.AscendingFiltration) (s : Finset T) :
    s.sup (fun μ ↦ Subobject.mk (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)) =
      Subobject.mk (biprod.map (s.sup X.obj.step).arrow (s.sup Y.obj.step).arrow) := by
  rw [Finset.sup_congr rfl fun μ _ ↦ (exists_inl_sup_exists_inr (X.obj.step μ) (Y.obj.step μ)).symm,
    show s.sup (fun μ ↦
      (Subobject.exists (biprod.inl : X.obj.X ⟶ X.obj.X ⊞ Y.obj.X)).obj (X.obj.step μ) ⊔
      (Subobject.exists (biprod.inr : Y.obj.X ⟶ X.obj.X ⊞ Y.obj.X)).obj (Y.obj.step μ)) = _
      from Finset.sup_sup,
    ← exists_finset_sup, ← exists_finset_sup, exists_inl_sup_exists_inr]

private lemma biprod_supported (X Y : P.AscendingFiltration) {sX sY : Finset T}
    (hX : ∀ t, X.obj.step t = (sX.filter (· ≤ t)).sup X.obj.step) (htX : sX.sup X.obj.step = ⊤)
    (hY : ∀ t, Y.obj.step t = (sY.filter (· ≤ t)).sup Y.obj.step) (htY : sY.sup Y.obj.step = ⊤) :
    let s := sX ∪ sY
    (∀ t, Subobject.mk (biprod.map (X.obj.step t).arrow (Y.obj.step t).arrow) =
      (s.filter (· ≤ t)).sup fun μ ↦
        Subobject.mk (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)) ∧
    s.sup (fun μ ↦ Subobject.mk (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)) = ⊤ := by
  have hX' := supported_mono (s' := sX ∪ sY) hX htX Finset.subset_union_left
  have hY' := supported_mono (s' := sX ∪ sY) hY htY Finset.subset_union_right
  refine ⟨fun t ↦ by rw [biprod_sup_eq, ← hX'.1 t, ← hY'.1 t], ?_⟩
  rw [biprod_sup_eq, hX'.2, hY'.2]
  exact Subobject.mk_eq_top_of_isIso
    (biprod.mapIso (asIso (⊤ : Subobject X.obj.X).arrow) (asIso (⊤ : Subobject Y.obj.X).arrow)).hom

/-- The biproduct of two ascending filtrations, with stepwise biproduct filtration. -/
def biprodObj (X Y : P.AscendingFiltration) : P.AscendingFiltration :=
  let s := X.property.exists_finset.choose ∪ Y.property.exists_finset.choose
  have hX := X.property.exists_finset.choose_spec
  have hY := Y.property.exists_finset.choose_spec
  have hX' := supported_mono (s' := s) hX.1 hX.2 Finset.subset_union_left
  have hY' := supported_mono (s' := s) hY.1 hY.2 Finset.subset_union_right
  have hsup := biprod_supported X Y hX.1 hX.2 hY.1 hY.2
  mk' (X.obj.X ⊞ Y.obj.X)
    (fun μ ↦ Subobject.mk (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)) s
    hsup.1 hsup.2 fun μ _ hL ↦ by
      have hprev : (s.filter (· < μ)).sup
          (fun ν ↦ Subobject.mk (biprod.map (X.obj.step ν).arrow (Y.obj.step ν).arrow)) =
          Subobject.mk (biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow) := by
        rw [biprod_sup_eq, ← X.prevStep_eq_sup hX'.1 μ, ← Y.prevStep_eq_sup hY'.1 μ]
      let fX := Subobject.ofLE (X.prevStep μ) (X.obj.step μ) (X.prevStep_le_step μ)
      let fY := Subobject.ofLE (Y.prevStep μ) (Y.obj.step μ) (Y.prevStep_le_step μ)
      have hkc := IsKernelCokernelPair.biprod
        (IsKernelCokernelPair.of_shortExact ⟨ShortComplex.exact_of_g_is_cokernel
          (ShortComplex.mk fX (cokernel.π fX) (cokernel.condition fX)) (cokernelIsCokernel fX)⟩)
        (IsKernelCokernelPair.of_shortExact ⟨ShortComplex.exact_of_g_is_cokernel
          (ShortComplex.mk fY (cokernel.π fY) (cokernel.condition fY)) (cokernelIsCokernel fY)⟩)
      let eL := Subobject.isoOfEqMk _ (biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow) hprev
      let eU := Subobject.underlyingIso (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)
      have hcomm : Subobject.ofLE _ _ hL ≫ eU.hom = eL.hom ≫ biprod.map fX fY := by
        rw [← cancel_mono (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow), Category.assoc,
          Category.assoc,
          show biprod.map fX fY ≫ biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow =
            biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow by
              apply biprod.hom_ext <;> simp [fX, fY],
          Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
        dsimp only [eL, Subobject.isoOfEqMk]; exact (Subobject.ofLEMk_comp _).symm
      have hmap : cokernel (Subobject.ofLE _ _ hL) ≅ X.grObj μ ⊞ Y.grObj μ :=
        (cokernel.mapIso (Subobject.ofLE _ _ hL) (biprod.map fX fY) eL eU hcomm).trans
          (hkc.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (biprod.map fX fY))).symm
      exact (P.pure μ).prop_of_iso hmap.symm
        ((P.pure μ).prop_biprod (X.pure_grObj μ) (Y.pure_grObj μ))

/-- The binary biproduct data for two ascending filtrations. -/
def biprodData (X Y : P.AscendingFiltration) : BinaryBiproductData X Y :=
  -- Each step of the chosen filtration is a representative of the biproduct subobject.
  let e (μ : T) : (biprodObj X Y).obj.filtration.obj μ ≅
      (X.obj.step μ : A) ⊞ (Y.obj.step μ : A) :=
    Subobject.underlyingIso (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)
  have he (μ : T) : (e μ).hom ≫ biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow =
      (biprodObj X Y).obj.stepι μ := by
    rw [← FilteredObject.filtration_ι_app]
    exact Subobject.underlyingIso_hom_comp_eq_mk
      (biprod.map (X.obj.step μ).arrow (Y.obj.step μ).arrow)
  let b : BinaryBicone X Y :=
    { pt := biprodObj X Y
      fst := ObjectProperty.homMk (FilteredObject.homMk biprod.fst
        (fun μ ↦ (e μ).hom ≫ biprod.fst ≫ (X.obj.stepIso μ).hom) (fun μ ↦ by
          erw [FilteredObject.filtration_ι_app, FilteredObject.filtration_ι_app, Category.assoc,
            Category.assoc, X.obj.stepIso_hom_stepι, ← he, Category.assoc, biprod.map_fst]))
      snd := ObjectProperty.homMk (FilteredObject.homMk biprod.snd
        (fun μ ↦ (e μ).hom ≫ biprod.snd ≫ (Y.obj.stepIso μ).hom) (fun μ ↦ by
          erw [FilteredObject.filtration_ι_app, FilteredObject.filtration_ι_app, Category.assoc,
            Category.assoc, Y.obj.stepIso_hom_stepι, ← he, Category.assoc, biprod.map_snd]))
      inl := ObjectProperty.homMk (FilteredObject.homMk biprod.inl
        (fun μ ↦ (X.obj.stepIso μ).inv ≫ biprod.inl ≫ (e μ).inv) (fun μ ↦ by
          erw [FilteredObject.filtration_ι_app, FilteredObject.filtration_ι_app, ← he,
            Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_map,
            ← X.obj.stepIso_hom_stepι_assoc, Iso.inv_hom_id_assoc]
          rfl))
      inr := ObjectProperty.homMk (FilteredObject.homMk biprod.inr
        (fun μ ↦ (Y.obj.stepIso μ).inv ≫ biprod.inr ≫ (e μ).inv) (fun μ ↦ by
          erw [FilteredObject.filtration_ι_app, FilteredObject.filtration_ι_app, ← he,
            Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_map,
            ← Y.obj.stepIso_hom_stepι_assoc, Iso.inv_hom_id_assoc]
          rfl))
      inl_fst := (forget P).map_injective biprod.inl_fst
      inl_snd := (forget P).map_injective biprod.inl_snd
      inr_fst := (forget P).map_injective biprod.inr_fst
      inr_snd := (forget P).map_injective biprod.inr_snd }
  ⟨b, isBinaryBilimitOfTotal b ((forget P).map_injective biprod.total)⟩

instance : HasBinaryBiproducts P.AscendingFiltration := ⟨fun X Y ↦ ⟨⟨biprodData X Y⟩⟩⟩
instance : HasFiniteProducts P.AscendingFiltration := hasFiniteProducts_of_has_binary_and_terminal

/-! ### Top-jump truncation and hom-vanishing -/

/-- Truncating the top jump `m = s.max' hne` yields a filtration on `X.prevStep m` supported on
`s.erase m`. -/
lemma truncate_supported (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) :
    let m := s.max' hne
    let L := X.prevStep m
    (∀ t, (Subobject.pullback L.arrow).obj (X.obj.step t) =
      ((s.erase m).filter (· ≤ t)).sup fun ν ↦ (Subobject.pullback L.arrow).obj (X.obj.step ν)) ∧
    (s.erase m).sup (fun ν ↦ (Subobject.pullback L.arrow).obj (X.obj.step ν)) = ⊤ := by
  intro m L
  have hL : L = (s.erase m).sup X.obj.step := by
    dsimp only [L]
    rw [X.prevStep_eq_sup hs m]; congr 1; ext ν
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hν, hlt⟩ ↦ ⟨hlt.ne, hν⟩,
      fun ⟨hn, hν⟩ ↦ ⟨hν, lt_of_le_of_ne (Finset.le_max' s ν hν) hn⟩⟩
  have hstep_le : ∀ μ ∈ s.erase m, X.obj.step μ ≤ L := fun μ hμ ↦
    (Finset.le_sup (f := X.obj.step) hμ).trans_eq hL.symm
  have hself : (Subobject.pullback L.arrow).obj L = ⊤ := by
    simpa only [Subobject.mk_arrow] using Subobject.pullback_self L.arrow
  have hmap_sup : ∀ u : Finset T, (∀ ν ∈ u, ν ∈ s.erase m) →
      (Subobject.map L.arrow).obj (u.sup fun ν ↦ (Subobject.pullback L.arrow).obj (X.obj.step ν)) =
      u.sup X.obj.step := fun u hu ↦ by
    rw [← Subobject.exists_iso_map, exists_finset_sup]
    exact Finset.sup_congr rfl fun ν hν ↦ by
      rw [Subobject.exists_iso_map]
      exact Subobject.map_pullback_arrow_of_le (S := X.obj.step ν) (Z := L) (hstep_le ν (hu ν hν))
  refine ⟨fun t ↦ ?_, by
    rw [← Subobject.pullback_map_self L.arrow ((s.erase m).sup fun ν ↦
      (Subobject.pullback L.arrow).obj (X.obj.step ν)), hmap_sup _ (fun _ h ↦ h), ← hL, hself]⟩
  have hinf : X.obj.step t ⊓ L = ((s.erase m).filter (· ≤ t)).sup X.obj.step := by
    rw [hs t]; by_cases htm : m ≤ t
    · rw [Finset.filter_eq_self.2 (fun ν hν ↦ (Finset.le_max' s ν hν).trans htm), htop,
        top_inf_eq, hL]
      exact congrArg (fun u : Finset T ↦ u.sup X.obj.step) (by
        ext ν; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, (Finset.le_max' s ν h2).trans htm⟩, fun ⟨h, _⟩ ↦ h⟩)
    · rw [show s.filter (· ≤ t) = (s.erase m).filter (· ≤ t) by
          ext ν; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hν, hle⟩ ↦ ⟨⟨fun h ↦ htm (h ▸ hle), hν⟩, hle⟩,
            fun ⟨⟨_, hν⟩, hle⟩ ↦ ⟨hν, hle⟩⟩,
        inf_eq_left.2 (Finset.sup_le fun ν hν ↦ hstep_le ν (Finset.mem_filter.1 hν).1)]
  rw [show (Subobject.pullback L.arrow).obj (X.obj.step t) =
      (Subobject.pullback L.arrow).obj (X.obj.step t ⊓ L) by
        rw [(Subobject.existsPullbackAdj L.arrow).gc.u_inf, hself, inf_top_eq],
    hinf, ← hmap_sup _ (fun _ h ↦ (Finset.mem_filter.1 h).1), Subobject.pullback_map_self]

/-- Truncate an ascending filtration supported on a nonempty finset `s` by dropping its largest
jump `m = s.max' hne`, giving the induced filtration on `X.prevStep m` supported on `s.erase m`. -/
@[expose] def truncate (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) : P.AscendingFiltration :=
  let m := s.max' hne
  let L := X.prevStep m
  have hsup := truncate_supported X hs htop hne
  mk' (L : A) (fun t ↦ (Subobject.pullback L.arrow).obj (X.obj.step t)) (s.erase m) hsup.1 hsup.2
    fun μ hμ hle ↦ by
      have hμm : μ < m := lt_of_le_of_ne (Finset.le_max' s μ (Finset.mem_of_mem_erase hμ))
        (Finset.ne_of_mem_erase hμ)
      have hleL : ∀ ν < m, X.obj.step ν ≤ L := fun ν hν ↦
        (X.isLUB_prevStep m).1 (Set.mem_insert_of_mem _ ⟨ν, hν, rfl⟩)
      have hmap_prev : (Subobject.map L.arrow).obj
          (((s.erase m).filter (· < μ)).sup fun ν ↦
            (Subobject.pullback L.arrow).obj (X.obj.step ν)) =
          X.prevStep μ := by
        have hm : m ∉ s.filter (· < μ) := fun h ↦ hμm.not_gt (Finset.mem_filter.1 h).2
        rw [← Subobject.exists_iso_map, exists_finset_sup, Finset.filter_erase,
          Finset.erase_eq_of_notMem hm, X.prevStep_eq_sup hs μ]
        exact Finset.sup_congr rfl fun ν hν ↦ by
          rw [Subobject.exists_iso_map]
          exact Subobject.map_pullback_arrow_of_le (hleL ν ((Finset.mem_filter.1 hν).2.trans hμm))
      have hiso := (cokernelOfLEMapIso L.arrow hle).symm.trans
        (Subobject.cokernelOfLEIsoOfEq hmap_prev
          (Subobject.map_pullback_arrow_of_le (hleL μ hμm)) _ (X.prevStep_le_step μ))
      exact (P.pure μ).prop_of_iso hiso.symm (X.pure_grObj μ)

/-- The identification of `X.obj.X` with its top step at `m = s.max' hne`. -/
def truncateIsoTop (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) : X.obj.X ≅ (X.obj.step (s.max' hne) : A) :=
  (Subobject.isoOfEqMk (⊤ : Subobject X.obj.X) (𝟙 X.obj.X)
    (Subobject.mk_eq_top_of_isIso (𝟙 X.obj.X)).symm).symm ≪≫
    Subobject.isoOfEq _ _ (X.step_eq_top_of_forall_le hs htop
      (fun μ hμ ↦ Finset.le_max' s μ hμ)).symm

/-- The morphism `X.prevStep m ⟶ X.obj.X` composed with `truncateIsoTop` is the inclusion
`X.prevStep m ⟶ X.obj.step m`. -/
@[reassoc (attr := simp)] lemma prevStep_arrow_comp_truncateIsoTop (X : P.AscendingFiltration)
    {s : Finset T} (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step)
    (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) :
    (X.prevStep (s.max' hne)).arrow ≫ (truncateIsoTop X hs htop hne).hom =
      Subobject.ofLE _ _ (X.prevStep_le_step _) := by
  rw [← cancel_mono (X.obj.step (s.max' hne)).arrow]; simp [truncateIsoTop]

/-- The canonical projection `X.obj.X ⟶ X.grObj (s.max' hne)` onto the top graded quotient. -/
def truncateProj (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) : X.obj.X ⟶ X.grObj (s.max' hne) :=
  (truncateIsoTop X hs htop hne).hom ≫ X.grπ (s.max' hne)

@[reassoc (attr := simp)] lemma prevStep_arrow_comp_truncateProj (X : P.AscendingFiltration)
    {s : Finset T} (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step)
    (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) : (X.prevStep (s.max' hne)).arrow ≫ truncateProj X hs htop hne = 0 := by
  rw [truncateProj, ← Category.assoc, prevStep_arrow_comp_truncateIsoTop]
  exact cokernel.condition _

/-- The truncation short exact sequence `0 ⟶ X.prevStep m ⟶ X.obj.X ⟶ X.grObj m ⟶ 0`. -/
lemma truncate_shortExact (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.obj.step t = (s.filter (· ≤ t)).sup X.obj.step) (htop : s.sup X.obj.step = ⊤)
    (hne : s.Nonempty) :
    (ShortComplex.mk (X.prevStep (s.max' hne)).arrow (truncateProj X hs htop hne)
      (prevStep_arrow_comp_truncateProj X hs htop hne)).ShortExact := by
  let S₀ := ShortComplex.mk (Subobject.ofLE (X.prevStep (s.max' hne)) (X.obj.step (s.max' hne))
    (X.prevStep_le_step _)) (X.grπ (s.max' hne)) (cokernel.condition _)
  have hS : S₀.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel S₀ (cokernelIsCokernel _)
      mono_f := inferInstance, epi_g := inferInstanceAs (Epi (cokernel.π _)) }
  exact ShortComplex.shortExact_of_iso
    (ShortComplex.isoMk (S₁ := S₀) (Iso.refl _) (truncateIsoTop X hs htop hne).symm (Iso.refl _)
      (by dsimp [S₀]; rw [Category.id_comp, ← prevStep_arrow_comp_truncateIsoTop X hs htop hne,
            Category.assoc, Iso.hom_inv_id, Category.comp_id])
      (by dsimp [S₀, truncateProj]; rw [Category.comp_id, Iso.inv_hom_id_assoc])) hS

/-- There is no nonzero morphism from a pure object of slope `ν` to an ascending filtration whose
supporting jumps are all strictly smaller than `ν`. -/
theorem hom_eq_zero_of_forall_lt {ν : T} {Z : A} (hZ : P.pure ν Z)
    (W : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, W.obj.step t = (s.filter (· ≤ t)).sup W.obj.step) (htop : s.sup W.obj.step = ⊤)
    (hlt : ∀ μ ∈ s, μ < ν) (g : Z ⟶ W.obj.X) : g = 0 := by
  suffices ∀ n (W : P.AscendingFiltration) (s : Finset T), s.card = n →
      (∀ t, W.obj.step t = (s.filter (· ≤ t)).sup W.obj.step) → s.sup W.obj.step = ⊤ →
      (∀ μ ∈ s, μ < ν) → ∀ g : Z ⟶ W.obj.X, g = 0 from this s.card W s rfl hs htop hlt g
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W s hcard hs htop hlt g
    by_cases hne : s.Nonempty
    · let m := s.max' hne
      have hgp : g ≫ truncateProj W hs htop hne = 0 :=
        P.hom_eq_zero (hlt m (Finset.max'_mem s hne)) hZ (W.pure_grObj m) _
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (truncate_shortExact W hs htop hne).fIsKernel g hgp
      have hsup := truncate_supported W hs htop hne
      have hstep : (W.truncate hs htop hne).obj.step =
          fun t ↦ (Subobject.pullback (W.prevStep m).arrow).obj (W.obj.step t) := by
        simp only [truncate, step_mk', m]
        rfl
      have hl0 : l = 0 := ih _ (hcard ▸ Finset.card_erase_lt_of_mem (Finset.max'_mem s hne))
        (W.truncate hs htop hne) (s.erase m) rfl (by rw [hstep]; exact hsup.1)
        (by rw [hstep]; exact hsup.2)
        (fun μ hμ ↦ hlt μ (Finset.mem_of_mem_erase hμ)) l
      rw [← hl, hl0, zero_comp]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact (W.isZero_of_empty_support htop).eq_of_tgt g 0

end AscendingFiltration
end PurityStructure
end TauCeti
