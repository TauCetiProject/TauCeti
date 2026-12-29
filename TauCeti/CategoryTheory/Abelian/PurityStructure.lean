/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Data.Finset.Max
public import TauCeti.CategoryTheory.ObjectProperty.Extensions
public import TauCeti.CategoryTheory.ObjectProperty.Kernels
public import TauCeti.CategoryTheory.Subobject.Limits
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Subobject.Basic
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
each step into the corresponding step. The jump set is not stored as data, so filtrations are
extensional on `obj` and `step`.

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

namespace TauCeti

universe v u w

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

/-- Every zero object belongs to every pure subcategory. -/
lemma pure_of_isZero (μ : T) {X : A} (hX : IsZero X) : P.pure μ X :=
  (P.pure μ).prop_of_isZero hX

/-- Every pure subcategory is closed under binary biproducts. -/
lemma pure_biprod (μ : T) {X Y : A} (hX : P.pure μ X) (hY : P.pure μ Y) : P.pure μ (X ⊞ Y) :=
  (P.pure μ).prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hX hY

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
    (by conv_lhs => rw [← Subobject.mk_arrow U]; rw [Subobject.map_mk])
  let eV := Subobject.isoOfEqMk ((Subobject.map i).obj V) (V.arrow ≫ i)
    (by conv_lhs => rw [← Subobject.mk_arrow V]; rw [Subobject.map_mk])
  cokernel.mapIso _ _ eU eV (by rw [← cancel_mono V.arrow, ← cancel_mono i]; simp [eU, eV])

private lemma isZero_cokernel_ofLE_of_eq {X : A} {U V : Subobject X} (h : U = V) :
    IsZero (cokernel (Subobject.ofLE U V h.le)) := by
  subst h
  have : Epi (Subobject.ofLE U U le_rfl) := by rw [Subobject.ofLE_refl]; infer_instance
  exact IsZero.of_epi_eq_zero (cokernel.π (Subobject.ofLE U U le_rfl))
    (by rw [← cancel_epi (Subobject.ofLE U U le_rfl), cokernel.condition, comp_zero])

private lemma filter_erase_lt_eq {s : Finset T} (hne : s.Nonempty) {μ : T} (hμ : μ ≤ s.max' hne) :
    (s.erase (s.max' hne)).filter (· < μ) = s.filter (· < μ) := by
  ext ν; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨(lt_of_lt_of_le h2 hμ).ne, h1⟩, h2⟩⟩

private lemma mono_biprod_map {X₁ Y₁ X₂ Y₂ : A} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [Mono f] [Mono g] :
    Mono (biprod.map f g) :=
  ⟨fun _ _ h ↦ biprod.hom_ext _ _
    ((cancel_mono f).1 (by simpa using congrArg (· ≫ biprod.fst) h))
    ((cancel_mono g).1 (by simpa using congrArg (· ≫ biprod.snd) h))⟩

private lemma exists_inl_sup_exists_inr {X Y : A} (U : Subobject X) (V : Subobject Y) :
    (Subobject.exists (biprod.inl : X ⟶ X ⊞ Y)).obj U ⊔
      (Subobject.exists (biprod.inr : Y ⟶ X ⊞ Y)).obj V =
      Subobject.mk (biprod.map U.arrow V.arrow) := by
  have := mono_biprod_map U.arrow V.arrow
  have hU : (Subobject.exists (biprod.inl : X ⟶ X ⊞ Y)).obj U =
      Subobject.mk (U.arrow ≫ biprod.inl) := by
    rw [Subobject.exists_iso_map]; conv_lhs => rw [← Subobject.mk_arrow U]; rw [Subobject.map_mk]
  have hV : (Subobject.exists (biprod.inr : Y ⟶ X ⊞ Y)).obj V =
      Subobject.mk (V.arrow ≫ biprod.inr) := by
    rw [Subobject.exists_iso_map]; conv_lhs => rw [← Subobject.mk_arrow V]; rw [Subobject.map_mk]
  refine le_antisymm (sup_le (by rw [hU]; exact Subobject.mk_le_mk_of_comm biprod.inl (by simp))
    (by rw [hV]; exact Subobject.mk_le_mk_of_comm biprod.inr (by simp))) ?_
  let S := (Subobject.exists (biprod.inl : X ⟶ X ⊞ Y)).obj U ⊔
    (Subobject.exists (biprod.inr : Y ⟶ X ⊞ Y)).obj V
  have h1 : S.Factors (U.arrow ≫ biprod.inl) :=
    Subobject.factors_of_exists_le (le_sup_left : _ ≤ S)
  have h2 : S.Factors (V.arrow ≫ biprod.inr) :=
    Subobject.factors_of_exists_le (le_sup_right : _ ≤ S)
  have hfac : S.Factors (biprod.map U.arrow V.arrow) := by
    rw [show biprod.map U.arrow V.arrow =
      biprod.fst ≫ U.arrow ≫ biprod.inl + biprod.snd ≫ V.arrow ≫ biprod.inr by
        apply biprod.hom_ext' <;> simp]
    exact Subobject.factors_add _ _ (Subobject.factors_of_factors_right _ h1)
      (Subobject.factors_of_factors_right _ h2)
  exact Subobject.mk_le_of_comm (S.factorThru _ hfac) (Subobject.factorThru_arrow _ _ _)

private lemma isZero_of_bot_eq_top {X : A} (h : (⊥ : Subobject X) = ⊤) : IsZero X := by
  have : IsIso (⊥ : Subobject X).arrow := (Subobject.isIso_arrow_iff_eq_top _).2 h
  exact IsZero.of_mono_eq_zero (𝟙 X) (by
    rw [← cancel_epi (⊥ : Subobject X).arrow, Category.comp_id, Subobject.bot_arrow, comp_zero])

/-! ### Ascending filtrations -/

/-- A finite-jump ascending filtration on an object of `A` with pure quotients in `P`. -/
@[ext]
structure AscendingFiltration where
  /-- The underlying object. -/
  obj : A
  /-- The ascending family of subobjects `F_{≤ μ}`. -/
  step : T → Subobject obj
  /-- The family has finitely many jumps, starts at `⊥`, and reaches `⊤`. -/
  exists_finset : ∃ s : Finset T, (∀ t, step t = (s.filter (· ≤ t)).sup step) ∧ s.sup step = ⊤
  /-- At every index `μ`, the quotient of `step μ` by the supremum of earlier steps is pure of
  slope `μ`. -/
  pure_gr : ∀ (μ : T) (L : Subobject obj), IsLUB (insert ⊥ (step '' Set.Iio μ)) L →
    (hL : L ≤ step μ) → P.pure μ (cokernel (Subobject.ofLE L (step μ) hL))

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

/-- The step function of an ascending filtration is monotone. -/
lemma step_mono (X : P.AscendingFiltration) : Monotone X.step := by
  intro t₁ t₂ h; obtain ⟨s, hs, _⟩ := X.exists_finset; rw [hs t₁, hs t₂]
  exact Finset.sup_mono fun μ hμ ↦
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hμ).1, (Finset.mem_filter.1 hμ).2.trans h⟩

/-- Below every jump in a supporting finset, the filtration step is `⊥`. -/
lemma step_eq_bot_of_forall_lt (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) {t : T} (ht : ∀ μ ∈ s, t < μ) :
    X.step t = ⊥ := by
  rw [hs t, Finset.filter_eq_empty_iff.2 (fun μ hμ ↦ (ht μ hμ).not_ge), Finset.sup_empty]

/-- At or above every jump in a supporting finset, the filtration step is `⊤`. -/
lemma step_eq_top_of_forall_le (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    {t : T} (ht : ∀ μ ∈ s, μ ≤ t) : X.step t = ⊤ := by
  rw [hs t, Finset.filter_eq_self.2 ht, htop]

/-- Between jumps of a supporting finset, the filtration is constant. -/
lemma step_eq_of_forall_le_or_lt (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) {t₁ t₂ : T} (h : t₁ ≤ t₂)
    (hgap : ∀ μ ∈ s, μ ≤ t₁ ∨ t₂ < μ) : X.step t₁ = X.step t₂ := by
  rw [hs t₁, hs t₂]; congr 1; ext μ; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hμ, h1⟩ ↦ ⟨hμ, h1.trans h⟩, fun ⟨hμ, h2⟩ ↦ ⟨hμ, (hgap μ hμ).resolve_right h2.not_gt⟩⟩

/-- A filtration supported on the empty set sits on a zero object. -/
lemma isZero_of_empty_support (X : P.AscendingFiltration)
    (htop : (∅ : Finset T).sup X.step = ⊤) : IsZero X.obj :=
  isZero_of_bot_eq_top (by rwa [Finset.sup_empty] at htop)

/-- The previous step `F_{< μ}` of an ascending filtration. -/
def prevStep (X : P.AscendingFiltration) (μ : T) : Subobject X.obj :=
  ((X.exists_finset.choose).filter (· < μ)).sup X.step

/-- The previous step `F_{< μ}` is the least upper bound of `⊥` and all `F_{≤ t}` with `t < μ`. -/
lemma isLUB_prevStep (X : P.AscendingFiltration) (μ : T) :
    IsLUB (insert ⊥ (X.step '' Set.Iio μ)) (X.prevStep μ) :=
  isLUB_sup_filter_lt X.exists_finset.choose_spec.1 μ

/-- On any supporting finset `s`, `X.prevStep μ` is the supremum of `X.step ν` over `ν ∈ s` with
`ν < μ`. -/
lemma prevStep_eq_sup (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (μ : T) :
    X.prevStep μ = (s.filter (· < μ)).sup X.step :=
  (X.isLUB_prevStep μ).unique (isLUB_sup_filter_lt hs μ)

lemma prevStep_le_step (X : P.AscendingFiltration) (μ : T) : X.prevStep μ ≤ X.step μ :=
  (X.isLUB_prevStep μ).2 <| by
    rintro _ (rfl | ⟨_, ht, rfl⟩) <;> [exact bot_le; exact X.step_mono ht.le]

lemma prevStep_mono (X : P.AscendingFiltration) : Monotone X.prevStep := fun _ μ₂ h ↦
  (X.isLUB_prevStep _).2 <| by
    rintro _ (rfl | ⟨t, ht, rfl⟩)
    · exact bot_le
    · exact (X.isLUB_prevStep μ₂).1 (Set.mem_insert_of_mem _ ⟨t, lt_of_lt_of_le ht h, rfl⟩)

/-- The graded quotient `F_{≤ μ} / F_{< μ}` of an ascending filtration at index `μ`. -/
@[expose] def grObj (X : P.AscendingFiltration) (μ : T) : A :=
  cokernel (Subobject.ofLE (X.prevStep μ) (X.step μ) (X.prevStep_le_step μ))

/-- The canonical projection `(X.step μ : A) ⟶ X.grObj μ`. -/
@[expose] def grπ (X : P.AscendingFiltration) (μ : T) : (X.step μ : A) ⟶ X.grObj μ :=
  cokernel.π (Subobject.ofLE (X.prevStep μ) (X.step μ) (X.prevStep_le_step μ))

/-- The graded quotient `grObj X μ` is pure of slope `μ`. -/
lemma pure_grObj (X : P.AscendingFiltration) (μ : T) : P.pure μ (X.grObj μ) :=
  X.pure_gr μ (X.prevStep μ) (X.isLUB_prevStep μ) (X.prevStep_le_step μ)

/-- Construct an ascending filtration from an explicit supporting finset `s`, checking purity of the
graded quotients only at indices `μ ∈ s`. -/
@[expose] def mk' (obj : A) (step : T → Subobject obj) (s : Finset T)
    (hstep : ∀ t, step t = (s.filter (· ≤ t)).sup step) (htop : s.sup step = ⊤)
    (hpure : ∀ μ ∈ s, ∀ (hL : (s.filter (· < μ)).sup step ≤ step μ),
      P.pure μ (cokernel (Subobject.ofLE _ _ hL))) : P.AscendingFiltration where
  obj := obj
  step := step
  exists_finset := ⟨s, hstep, htop⟩
  pure_gr μ L hL hle := by
    have hEq : L = (s.filter (· < μ)).sup step := hL.unique (isLUB_sup_filter_lt hstep μ)
    subst hEq
    by_cases hμ : μ ∈ s
    · exact hpure μ hμ hle
    · have hfilt : s.filter (· < μ) = s.filter (· ≤ μ) := by
        ext ν; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, lt_of_le_of_ne h2 (fun heq ↦ hμ (heq ▸ h1))⟩⟩
      exact P.pure_of_isZero μ (isZero_cokernel_ofLE_of_eq (by rw [hstep μ, hfilt]))

/-! ### Category, preadditive structure, zero object, biproducts, and forgetful functor -/

/-- A morphism of ascending filtrations is a morphism in `A` preserving every step. -/
@[ext]
structure Hom (X Y : P.AscendingFiltration) where
  /-- The underlying morphism in `A`. -/
  hom : X.obj ⟶ Y.obj
  /-- The image of each step lies in the corresponding step of the target. -/
  map_step_le : ∀ μ : T, (Subobject.exists hom).obj (X.step μ) ≤ Y.step μ

instance : Category P.AscendingFiltration where
  Hom := Hom
  id X := ⟨𝟙 X.obj, fun μ ↦ by rw [Subobject.exists_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, fun μ ↦ by
    rw [Subobject.exists_comp]
    exact ((Subobject.exists g.hom).monotone (f.map_step_le μ)).trans (g.map_step_le μ)⟩

@[ext] lemma Hom.ext' {X Y : P.AscendingFiltration} {f g : X ⟶ Y} (h : f.hom = g.hom) :
    f = g := Hom.ext h
@[simp] lemma id_hom (X : P.AscendingFiltration) : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := rfl
@[simp, reassoc] lemma comp_hom {X Y Z : P.AscendingFiltration} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

lemma Hom.factors_step {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (Y.step μ).Factors ((X.step μ).arrow ≫ f.hom) :=
  Subobject.factors_of_exists_le (f.map_step_le μ)

lemma Hom.map_prevStep_le {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (Subobject.exists f.hom).obj (X.prevStep μ) ≤ Y.prevStep μ := by
  obtain ⟨sX, hsX, _⟩ := X.exists_finset
  rw [X.prevStep_eq_sup hsX μ, exists_finset_sup]
  exact Finset.sup_le fun ν hν ↦ (f.map_step_le ν).trans
    ((Y.isLUB_prevStep μ).1 (Set.mem_insert_of_mem _ ⟨ν, (Finset.mem_filter.1 hν).2, rfl⟩))

lemma Hom.factors_prevStep {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (Y.prevStep μ).Factors ((X.prevStep μ).arrow ≫ f.hom) :=
  Subobject.factors_of_exists_le (f.map_prevStep_le μ)

/-- The morphism induced on step `μ`. -/
def Hom.stepMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (X.step μ : A) ⟶ (Y.step μ : A) :=
  (Y.step μ).factorThru ((X.step μ).arrow ≫ f.hom) (f.factors_step μ)

@[reassoc (attr := simp)]
lemma Hom.stepMap_arrow {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    f.stepMap μ ≫ (Y.step μ).arrow = (X.step μ).arrow ≫ f.hom := Subobject.factorThru_arrow _ _ _

/-- The morphism induced on previous step `μ`. -/
def Hom.prevStepMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    (X.prevStep μ : A) ⟶ (Y.prevStep μ : A) :=
  (Y.prevStep μ).factorThru ((X.prevStep μ).arrow ≫ f.hom) (f.factors_prevStep μ)

@[reassoc (attr := simp)]
lemma Hom.prevStepMap_arrow {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    f.prevStepMap μ ≫ (Y.prevStep μ).arrow = (X.prevStep μ).arrow ≫ f.hom :=
  Subobject.factorThru_arrow _ _ _

/-- The morphism induced on the graded quotient at index `μ`. -/
def Hom.grMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) : X.grObj μ ⟶ Y.grObj μ :=
  cokernel.map _ _ (f.prevStepMap μ) (f.stepMap μ) (by
    rw [← cancel_mono (Y.step μ).arrow]
    simp only [Category.assoc, Subobject.ofLE_arrow, Hom.prevStepMap_arrow, Hom.stepMap_arrow,
      Subobject.ofLE_arrow_assoc])

@[reassoc (attr := simp)] lemma Hom.grπ_grMap {X Y : P.AscendingFiltration} (f : X ⟶ Y) (μ : T) :
    X.grπ μ ≫ f.grMap μ = f.stepMap μ ≫ Y.grπ μ := cokernel.π_desc _ _ _

instance (X Y : P.AscendingFiltration) : Zero (X ⟶ Y) :=
  ⟨⟨0, fun _ ↦ Subobject.exists_le_of_factors (by rw [comp_zero]; exact Subobject.factors_zero)⟩⟩
instance (X Y : P.AscendingFiltration) : Add (X ⟶ Y) :=
  ⟨fun f g ↦ ⟨f.hom + g.hom, fun μ ↦ Subobject.exists_le_of_factors (by
    rw [Preadditive.comp_add]
    exact Subobject.factors_add _ _ (f.factors_step μ) (g.factors_step μ))⟩⟩
instance (X Y : P.AscendingFiltration) : Neg (X ⟶ Y) :=
  ⟨fun f ↦ ⟨-f.hom, fun μ ↦ Subobject.exists_le_of_factors
    ((Subobject.factors_iff _ _).2 ⟨-((Y.step μ).factorThru _ (f.factors_step μ)), by simp⟩)⟩⟩
instance (X Y : P.AscendingFiltration) : Sub (X ⟶ Y) :=
  ⟨fun f g ↦ ⟨f.hom - g.hom, fun μ ↦ Subobject.exists_le_of_factors
    ((Subobject.factors_iff _ _).2
      ⟨(Y.step μ).factorThru _ (f.factors_step μ) - (Y.step μ).factorThru _ (g.factors_step μ),
        by simp⟩)⟩⟩
instance (X Y : P.AscendingFiltration) : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f ↦ ⟨n • f.hom, fun μ ↦ Subobject.exists_le_of_factors (
    (by rw [Preadditive.nsmul_comp, Subobject.factorThru_arrow, Preadditive.comp_nsmul] :
      (n • (Y.step μ).factorThru _ (f.factors_step μ)) ≫ (Y.step μ).arrow =
        (X.step μ).arrow ≫ (n • f.hom)) ▸ Subobject.factors_comp_arrow _)⟩⟩
instance (X Y : P.AscendingFiltration) : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f ↦ ⟨n • f.hom, fun μ ↦ Subobject.exists_le_of_factors (
    (by rw [Preadditive.zsmul_comp, Subobject.factorThru_arrow, Preadditive.comp_zsmul] :
      (n • (Y.step μ).factorThru _ (f.factors_step μ)) ≫ (Y.step μ).arrow =
        (X.step μ).arrow ≫ (n • f.hom)) ▸ Subobject.factors_comp_arrow _)⟩⟩

@[simp] lemma zero_hom (X Y : P.AscendingFiltration) : (0 : X ⟶ Y).hom = 0 := rfl
@[simp] lemma add_hom {X Y : P.AscendingFiltration} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := rfl
@[simp] lemma neg_hom {X Y : P.AscendingFiltration} (f : X ⟶ Y) : (-f).hom = -f.hom := rfl
@[simp] lemma sub_hom {X Y : P.AscendingFiltration} (f g : X ⟶ Y) :
    (f - g).hom = f.hom - g.hom := rfl

instance (X Y : P.AscendingFiltration) : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.hom (fun _ _ ↦ Hom.ext) rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Preadditive P.AscendingFiltration where
  homGroup _ _ := inferInstance
  add_comp _ _ _ _ _ _ := Hom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The zero ascending filtration on the zero object of `A`. -/
def zeroObj : P.AscendingFiltration :=
  mk' (0 : A) (fun _ ↦ ⊥) ∅ (fun _ ↦ by simp) (by
    rw [Finset.sup_empty, ← Subobject.isIso_arrow_iff_eq_top]
    exact ⟨0, (IsZero.of_mono (⊥ : Subobject (0 : A)).arrow (isZero_zero A)).eq_of_src _ _,
      (isZero_zero A).eq_of_src _ _⟩) (fun _ h ↦ absurd h (Finset.notMem_empty _))

lemma isZero_zeroObj : IsZero (zeroObj (P := P)) where
  unique_to _ := ⟨⟨0⟩, fun f ↦ Hom.ext ((isZero_zero A).eq_of_src f.hom (0 : zeroObj ⟶ _).hom)⟩
  unique_from _ := ⟨⟨0⟩, fun f ↦ Hom.ext ((isZero_zero A).eq_of_tgt f.hom (0 : _ ⟶ zeroObj).hom)⟩

instance : HasZeroObject P.AscendingFiltration := ⟨zeroObj, isZero_zeroObj⟩

private lemma biprod_sup_eq (X Y : P.AscendingFiltration) (s : Finset T) :
    s.sup (fun μ ↦ Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)) =
      Subobject.mk (biprod.map (s.sup X.step).arrow (s.sup Y.step).arrow) := by
  rw [Finset.sup_congr rfl fun μ _ ↦ (exists_inl_sup_exists_inr (X.step μ) (Y.step μ)).symm,
    show s.sup (fun μ ↦ (Subobject.exists (biprod.inl : X.obj ⟶ X.obj ⊞ Y.obj)).obj (X.step μ) ⊔
      (Subobject.exists (biprod.inr : Y.obj ⟶ X.obj ⊞ Y.obj)).obj (Y.step μ)) = _
      from Finset.sup_sup,
    ← exists_finset_sup, ← exists_finset_sup, exists_inl_sup_exists_inr]

private lemma biprod_supported (X Y : P.AscendingFiltration) {sX sY : Finset T}
    (hX : ∀ t, X.step t = (sX.filter (· ≤ t)).sup X.step) (htX : sX.sup X.step = ⊤)
    (hY : ∀ t, Y.step t = (sY.filter (· ≤ t)).sup Y.step) (htY : sY.sup Y.step = ⊤) :
    let s := sX ∪ sY
    (∀ t, Subobject.mk (biprod.map (X.step t).arrow (Y.step t).arrow) =
      (s.filter (· ≤ t)).sup fun μ ↦ Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)) ∧
    s.sup (fun μ ↦ Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)) = ⊤ := by
  have hX' := supported_mono (s' := sX ∪ sY) hX htX Finset.subset_union_left
  have hY' := supported_mono (s' := sX ∪ sY) hY htY Finset.subset_union_right
  refine ⟨fun t ↦ by rw [biprod_sup_eq, ← hX'.1 t, ← hY'.1 t], ?_⟩
  rw [biprod_sup_eq, hX'.2, hY'.2]
  have : IsIso (biprod.map (⊤ : Subobject X.obj).arrow (⊤ : Subobject Y.obj).arrow) :=
    ⟨biprod.map (inv (⊤ : Subobject X.obj).arrow) (inv (⊤ : Subobject Y.obj).arrow),
      by apply biprod.hom_ext' <;> simp, by apply biprod.hom_ext' <;> simp⟩
  exact Subobject.mk_eq_top_of_isIso _

/-- The biproduct of two ascending filtrations, with stepwise biproduct filtration. -/
def biprodObj (X Y : P.AscendingFiltration) : P.AscendingFiltration :=
  let s := X.exists_finset.choose ∪ Y.exists_finset.choose
  have hX' := supported_mono (s' := s) X.exists_finset.choose_spec.1 X.exists_finset.choose_spec.2
    Finset.subset_union_left
  have hY' := supported_mono (s' := s) Y.exists_finset.choose_spec.1 Y.exists_finset.choose_spec.2
    Finset.subset_union_right
  have hsup := biprod_supported X Y X.exists_finset.choose_spec.1 X.exists_finset.choose_spec.2
    Y.exists_finset.choose_spec.1 Y.exists_finset.choose_spec.2
  mk' (X.obj ⊞ Y.obj) (fun μ ↦ Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)) s
    hsup.1 hsup.2 fun μ _ hL ↦ by
      have hprev : (s.filter (· < μ)).sup
          (fun ν ↦ Subobject.mk (biprod.map (X.step ν).arrow (Y.step ν).arrow)) =
          Subobject.mk (biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow) := by
        rw [biprod_sup_eq, ← X.prevStep_eq_sup hX'.1 μ, ← Y.prevStep_eq_sup hY'.1 μ]
      let fX := Subobject.ofLE (X.prevStep μ) (X.step μ) (X.prevStep_le_step μ)
      let fY := Subobject.ofLE (Y.prevStep μ) (Y.step μ) (Y.prevStep_le_step μ)
      have hkc := IsKernelCokernelPair.biprod
        (IsKernelCokernelPair.of_shortExact ⟨ShortComplex.exact_of_g_is_cokernel
          (ShortComplex.mk fX (cokernel.π fX) (cokernel.condition fX)) (cokernelIsCokernel fX)⟩)
        (IsKernelCokernelPair.of_shortExact ⟨ShortComplex.exact_of_g_is_cokernel
          (ShortComplex.mk fY (cokernel.π fY) (cokernel.condition fY)) (cokernelIsCokernel fY)⟩)
      let eL := Subobject.isoOfEqMk _ (biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow) hprev
      let eU := Subobject.underlyingIso (biprod.map (X.step μ).arrow (Y.step μ).arrow)
      have hcomm : Subobject.ofLE _ _ hL ≫ eU.hom = eL.hom ≫ biprod.map fX fY := by
        have := mono_biprod_map (X.step μ).arrow (Y.step μ).arrow
        rw [← cancel_mono (biprod.map (X.step μ).arrow (Y.step μ).arrow), Category.assoc,
          Category.assoc, show biprod.map fX fY ≫ biprod.map (X.step μ).arrow (Y.step μ).arrow =
            biprod.map (X.prevStep μ).arrow (Y.prevStep μ).arrow by
              apply biprod.hom_ext <;> simp [fX, fY],
          Subobject.underlyingIso_hom_comp_eq_mk, Subobject.ofLE_arrow]
        dsimp only [eL, Subobject.isoOfEqMk]; exact (Subobject.ofLEMk_comp _).symm
      have hmap : cokernel (Subobject.ofLE _ _ hL) ≅ X.grObj μ ⊞ Y.grObj μ :=
        (cokernel.mapIso (Subobject.ofLE _ _ hL) (biprod.map fX fY) eL eU hcomm).trans
          (hkc.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel (biprod.map fX fY))).symm
      exact (P.pure μ).prop_of_iso hmap.symm (P.pure_biprod μ (X.pure_grObj μ) (Y.pure_grObj μ))

private lemma biprod_lift_step_le {X Y Z : P.AscendingFiltration} (f : Z ⟶ X) (g : Z ⟶ Y) (μ : T) :
    (Subobject.exists (biprod.lift f.hom g.hom)).obj (Z.step μ) ≤
      Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow) :=
  Subobject.exists_le_of_factors (by
    rw [show biprod.lift f.hom g.hom = f.hom ≫ biprod.inl + g.hom ≫ biprod.inr by
      apply biprod.hom_ext <;> simp, Preadditive.comp_add, ← exists_inl_sup_exists_inr]
    refine Subobject.factors_add _ _
      (Subobject.sup_factors_of_factors_left (Subobject.factors_of_exists_le ?_))
      (Subobject.sup_factors_of_factors_right (Subobject.factors_of_exists_le ?_))
    · rw [Subobject.exists_comp]; exact (Subobject.exists biprod.inl).monotone (f.map_step_le μ)
    · rw [Subobject.exists_comp]; exact (Subobject.exists biprod.inr).monotone (g.map_step_le μ))

/-- The binary biproduct data for two ascending filtrations. -/
def biprodData (X Y : P.AscendingFiltration) : BinaryBiproductData X Y where
  bicone :=
    { pt := biprodObj X Y
      fst := ⟨biprod.fst, fun μ ↦ Subobject.exists_le_of_factors (
        (by rw [Category.assoc, ← biprod.map_fst, Subobject.underlyingIso_hom_comp_eq_mk_assoc] :
          ((Subobject.underlyingIso (biprod.map (X.step μ).arrow (Y.step μ).arrow)).hom ≫
            biprod.fst) ≫ (X.step μ).arrow = _ ≫ biprod.fst) ▸ Subobject.factors_comp_arrow _)⟩
      snd := ⟨biprod.snd, fun μ ↦ Subobject.exists_le_of_factors (
        (by rw [Category.assoc, ← biprod.map_snd, Subobject.underlyingIso_hom_comp_eq_mk_assoc] :
          ((Subobject.underlyingIso (biprod.map (X.step μ).arrow (Y.step μ).arrow)).hom ≫
            biprod.snd) ≫ (Y.step μ).arrow = _ ≫ biprod.snd) ▸ Subobject.factors_comp_arrow _)⟩
      inl := ⟨biprod.inl, fun μ ↦ by
        change (Subobject.exists (biprod.inl : X.obj ⟶ X.obj ⊞ Y.obj)).obj (X.step μ) ≤
          Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)
        rw [← exists_inl_sup_exists_inr]; exact le_sup_left⟩
      inr := ⟨biprod.inr, fun μ ↦ by
        change (Subobject.exists (biprod.inr : Y.obj ⟶ X.obj ⊞ Y.obj)).obj (Y.step μ) ≤
          Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)
        rw [← exists_inl_sup_exists_inr]; exact le_sup_right⟩
      inl_fst := Hom.ext biprod.inl_fst, inl_snd := Hom.ext biprod.inl_snd
      inr_fst := Hom.ext biprod.inr_fst, inr_snd := Hom.ext biprod.inr_snd }
  isBilimit :=
    { isLimit := BinaryFan.IsLimit.mk _
        (fun f g ↦ ⟨biprod.lift f.hom g.hom, biprod_lift_step_le f g⟩)
        (fun _ _ ↦ Hom.ext (biprod.lift_fst _ _)) (fun _ _ ↦ Hom.ext (biprod.lift_snd _ _))
        (fun _ _ _ h1 h2 ↦ Hom.ext (biprod.hom_ext _ _
          ((congrArg Hom.hom h1).trans (biprod.lift_fst _ _).symm)
          ((congrArg Hom.hom h2).trans (biprod.lift_snd _ _).symm)))
      isColimit := BinaryCofan.IsColimit.mk _
        (fun f g ↦ ⟨biprod.desc f.hom g.hom, fun μ ↦ by
          change (Subobject.exists (biprod.desc f.hom g.hom)).obj
            (Subobject.mk (biprod.map (X.step μ).arrow (Y.step μ).arrow)) ≤ _
          rw [← exists_inl_sup_exists_inr,
            (Subobject.existsPullbackAdj (biprod.desc f.hom g.hom)).gc.l_sup,
            ← Subobject.exists_comp, ← Subobject.exists_comp, biprod.inl_desc, biprod.inr_desc]
          exact sup_le (f.map_step_le μ) (g.map_step_le μ)⟩)
        (fun _ _ ↦ Hom.ext (biprod.inl_desc _ _)) (fun _ _ ↦ Hom.ext (biprod.inr_desc _ _))
        (fun _ _ _ h1 h2 ↦ Hom.ext (biprod.hom_ext' _ _
          ((congrArg Hom.hom h1).trans (biprod.inl_desc _ _).symm)
          ((congrArg Hom.hom h2).trans (biprod.inr_desc _ _).symm))) }

instance : HasBinaryBiproducts P.AscendingFiltration := ⟨fun X Y ↦ ⟨⟨biprodData X Y⟩⟩⟩
instance : HasFiniteProducts P.AscendingFiltration := hasFiniteProducts_of_has_binary_and_terminal

/-- The forgetful functor from ascending filtrations to the ambient abelian category. -/
@[expose] def forget (P : PurityStructure A T) : P.AscendingFiltration ⥤ A where
  obj X := X.obj
  map f := f.hom

@[simp] lemma forget_obj (X : P.AscendingFiltration) : (forget P).obj X = X.obj := rfl
@[simp] lemma forget_map {X Y : P.AscendingFiltration} (f : X ⟶ Y) :
    (forget P).map f = f.hom := rfl

instance : (forget P).Faithful := ⟨fun h ↦ Hom.ext h⟩
instance : (forget P).Additive := ⟨by intros; rfl⟩

/-! ### Top-jump truncation and hom-vanishing -/

/-- Truncating the top jump `m = s.max' hne` yields a filtration on `X.prevStep m` supported on
`s.erase m`. -/
lemma truncate_supported (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) :
    let m := s.max' hne
    let L := X.prevStep m
    (∀ t, (Subobject.pullback L.arrow).obj (X.step t) =
      ((s.erase m).filter (· ≤ t)).sup fun ν ↦ (Subobject.pullback L.arrow).obj (X.step ν)) ∧
    (s.erase m).sup (fun ν ↦ (Subobject.pullback L.arrow).obj (X.step ν)) = ⊤ := by
  intro m L
  have hL : L = (s.erase m).sup X.step := by
    change X.prevStep m = (s.erase m).sup X.step; rw [X.prevStep_eq_sup hs m]; congr 1; ext ν
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hν, hlt⟩ ↦ ⟨hlt.ne, hν⟩,
      fun ⟨hn, hν⟩ ↦ ⟨hν, lt_of_le_of_ne (Finset.le_max' s ν hν) hn⟩⟩
  have hstep_le : ∀ μ ∈ s.erase m, X.step μ ≤ L := fun μ hμ ↦
    (Finset.le_sup (f := X.step) hμ).trans_eq hL.symm
  have hself : (Subobject.pullback L.arrow).obj L = ⊤ := by
    simpa only [Subobject.mk_arrow] using Subobject.pullback_self L.arrow
  have hmap_sup : ∀ u : Finset T, (∀ ν ∈ u, ν ∈ s.erase m) →
      (Subobject.map L.arrow).obj (u.sup fun ν ↦ (Subobject.pullback L.arrow).obj (X.step ν)) =
      u.sup X.step := fun u hu ↦ by
    rw [← Subobject.exists_iso_map, exists_finset_sup]
    exact Finset.sup_congr rfl fun ν hν ↦ by
      rw [Subobject.exists_iso_map]
      exact Subobject.map_pullback_arrow_of_le (S := X.step ν) (Z := L) (hstep_le ν (hu ν hν))
  refine ⟨fun t ↦ ?_, by
    rw [← Subobject.pullback_map_self L.arrow ((s.erase m).sup fun ν ↦
      (Subobject.pullback L.arrow).obj (X.step ν)), hmap_sup _ (fun _ h ↦ h), ← hL, hself]⟩
  have hinf : X.step t ⊓ L = ((s.erase m).filter (· ≤ t)).sup X.step := by
    rw [hs t]; by_cases htm : m ≤ t
    · rw [Finset.filter_eq_self.2 (fun ν hν ↦ (Finset.le_max' s ν hν).trans htm), htop,
        top_inf_eq, hL]
      exact congrArg (fun u : Finset T ↦ u.sup X.step) (by
        ext ν; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, (Finset.le_max' s ν h2).trans htm⟩, fun ⟨h, _⟩ ↦ h⟩)
    · rw [show s.filter (· ≤ t) = (s.erase m).filter (· ≤ t) by
          ext ν; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨hν, hle⟩ ↦ ⟨⟨fun h ↦ htm (h ▸ hle), hν⟩, hle⟩,
            fun ⟨⟨_, hν⟩, hle⟩ ↦ ⟨hν, hle⟩⟩,
        inf_eq_left.2 (Finset.sup_le fun ν hν ↦ hstep_le ν (Finset.mem_filter.1 hν).1)]
  rw [show (Subobject.pullback L.arrow).obj (X.step t) =
      (Subobject.pullback L.arrow).obj (X.step t ⊓ L) by
        rw [(Subobject.existsPullbackAdj L.arrow).gc.u_inf, hself, inf_top_eq],
    hinf, ← hmap_sup _ (fun _ h ↦ (Finset.mem_filter.1 h).1), Subobject.pullback_map_self]

/-- Truncate an ascending filtration supported on a nonempty finset `s` by dropping its largest
jump `m = s.max' hne`, giving the induced filtration on `X.prevStep m` supported on `s.erase m`. -/
@[expose] def truncate (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) : P.AscendingFiltration :=
  let m := s.max' hne
  let L := X.prevStep m
  have hsup := truncate_supported X hs htop hne
  mk' (L : A) (fun t ↦ (Subobject.pullback L.arrow).obj (X.step t)) (s.erase m) hsup.1 hsup.2
    fun μ hμ hle ↦ by
      have hμm : μ < m := lt_of_le_of_ne (Finset.le_max' s μ (Finset.mem_of_mem_erase hμ))
        (Finset.ne_of_mem_erase hμ)
      have hleL : ∀ ν < m, X.step ν ≤ L := fun ν hν ↦
        (X.isLUB_prevStep m).1 (Set.mem_insert_of_mem _ ⟨ν, hν, rfl⟩)
      have hmap_prev : (Subobject.map L.arrow).obj
          (((s.erase m).filter (· < μ)).sup fun ν ↦ (Subobject.pullback L.arrow).obj (X.step ν)) =
          X.prevStep μ := by
        rw [← Subobject.exists_iso_map, exists_finset_sup, filter_erase_lt_eq hne hμm.le,
          X.prevStep_eq_sup hs μ]
        exact Finset.sup_congr rfl fun ν hν ↦ by
          rw [Subobject.exists_iso_map]
          exact Subobject.map_pullback_arrow_of_le (hleL ν ((Finset.mem_filter.1 hν).2.trans hμm))
      have hiso := (cokernelOfLEMapIso L.arrow hle).symm.trans
        (cokernel.mapIso _ (Subobject.ofLE (X.prevStep μ) (X.step μ) (X.prevStep_le_step μ))
          (Subobject.isoOfEq _ _ hmap_prev)
          (Subobject.isoOfEq _ _ (Subobject.map_pullback_arrow_of_le (hleL μ hμm)))
          (by rw [← cancel_mono (X.step μ).arrow]
              simp only [Category.assoc, Subobject.isoOfEq_hom, Subobject.ofLE_arrow]))
      exact (P.pure μ).prop_of_iso hiso.symm (X.pure_grObj μ)

/-- The identification of `X.obj` with its top step at `m = s.max' hne`. -/
def truncateIsoTop (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) : X.obj ≅ (X.step (s.max' hne) : A) :=
  (Subobject.isoOfEqMk (⊤ : Subobject X.obj) (𝟙 X.obj)
    (Subobject.mk_eq_top_of_isIso (𝟙 X.obj)).symm).symm ≪≫
    Subobject.isoOfEq _ _ (X.step_eq_top_of_forall_le hs htop
      (fun μ hμ ↦ Finset.le_max' s μ hμ)).symm

/-- The morphism `X.prevStep m ⟶ X.obj` composed with `truncateIsoTop` is the inclusion
`X.prevStep m ⟶ X.step m`. -/
@[reassoc (attr := simp)] lemma prevStep_arrow_comp_truncateIsoTop (X : P.AscendingFiltration)
    {s : Finset T} (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) :
    (X.prevStep (s.max' hne)).arrow ≫ (truncateIsoTop X hs htop hne).hom =
      Subobject.ofLE _ _ (X.prevStep_le_step _) := by
  rw [← cancel_mono (X.step (s.max' hne)).arrow]; simp [truncateIsoTop]

/-- The canonical projection `X.obj ⟶ X.grObj (s.max' hne)` onto the top graded quotient. -/
def truncateProj (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) : X.obj ⟶ X.grObj (s.max' hne) :=
  (truncateIsoTop X hs htop hne).hom ≫ X.grπ (s.max' hne)

@[reassoc (attr := simp)] lemma prevStep_arrow_comp_truncateProj (X : P.AscendingFiltration)
    {s : Finset T} (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) : (X.prevStep (s.max' hne)).arrow ≫ truncateProj X hs htop hne = 0 := by
  rw [truncateProj, ← Category.assoc, prevStep_arrow_comp_truncateIsoTop]
  exact cokernel.condition _

/-- The truncation short exact sequence `0 ⟶ X.prevStep m ⟶ X.obj ⟶ X.grObj m ⟶ 0`. -/
lemma truncate_shortExact (X : P.AscendingFiltration) {s : Finset T}
    (hs : ∀ t, X.step t = (s.filter (· ≤ t)).sup X.step) (htop : s.sup X.step = ⊤)
    (hne : s.Nonempty) :
    (ShortComplex.mk (X.prevStep (s.max' hne)).arrow (truncateProj X hs htop hne)
      (prevStep_arrow_comp_truncateProj X hs htop hne)).ShortExact := by
  let S₀ := ShortComplex.mk (Subobject.ofLE (X.prevStep (s.max' hne)) (X.step (s.max' hne))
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
    (hs : ∀ t, W.step t = (s.filter (· ≤ t)).sup W.step) (htop : s.sup W.step = ⊤)
    (hlt : ∀ μ ∈ s, μ < ν) (g : Z ⟶ W.obj) : g = 0 := by
  suffices ∀ n (W : P.AscendingFiltration) (s : Finset T), s.card = n →
      (∀ t, W.step t = (s.filter (· ≤ t)).sup W.step) → s.sup W.step = ⊤ →
      (∀ μ ∈ s, μ < ν) → ∀ g : Z ⟶ W.obj, g = 0 from this s.card W s rfl hs htop hlt g
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W s hcard hs htop hlt g
    by_cases hne : s.Nonempty
    · let m := s.max' hne
      have hgp : g ≫ truncateProj W hs htop hne = 0 :=
        P.hom_eq_zero (hlt m (Finset.max'_mem s hne)) hZ (W.pure_grObj m) _
      obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' (truncate_shortExact W hs htop hne).fIsKernel g hgp
      have hsup := truncate_supported W hs htop hne
      have hl0 : l = 0 := ih _ (hcard ▸ Finset.card_erase_lt_of_mem (Finset.max'_mem s hne))
        (W.truncate hs htop hne) (s.erase m) rfl hsup.1 hsup.2
        (fun μ hμ ↦ hlt μ (Finset.mem_of_mem_erase hμ)) l
      rw [← hl, hl0, zero_comp]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact (W.isZero_of_empty_support htop).eq_of_tgt g 0

end AscendingFiltration
end PurityStructure
end TauCeti
