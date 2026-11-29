/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import TauCeti.Algebra.Homology.SpectralSequence.LimitPage
public import TauCeti.Examples.Algebra.Homology.SpectralObject.Tower.TimesTwo

/-!
# Stabilization and limit pages of spectral sequences: checks

Concrete examples exercising stabilization, regularity, coregularity, degeneration, rebasing,
and limit pages:

1. **Graded spectral sequence with zero differentials** (`TauCeti.Examples.LimitPage.graded`):
   a spectral sequence in any abelian category `C` with constant objects `X pq` and zero
   differentials degenerates at `r₀`, satisfies `Z_∞ = ⊤` and `B_∞ = ⊥`, and has canonical
   isomorphisms `X pq ≅ limitPage pq`; when `X = 0`, its limit pages vanish.
2. **A two-term `ℤ`-module spectral sequence `E₂^{0,1} = ℤ →(×2) E₂^{2,0} = ℤ`**
   (`TauCeti.Examples.LimitPage.timesTwoPage2`): does not stabilize at `(0, 1)` or `(2, 0)` on
   page `2`, does not degenerate at page `2`, degenerates at page `3`, has vanishing limit page at
   `(0, 1)`, and has limit page isomorphic to `cokernel (×2)`
   (`TauCeti.Examples.LimitPage.targetCokIsoLimitPage`) and nonzero
   (`TauCeti.Examples.LimitPage.not_isZero_limitPage_timesTwoPage2_two_zero`) at `(2, 0)`.
3. **The filtered complex `ℤ →(×2) ℤ`** (`TauCeti.Examples.TimesTwo.spectralObject`): at `(1, -1)`
   the page-3 cycles vanish (`Z_3 = ⊥`), the object on page `3` vanishes, the spectral sequence
   stabilizes from page `3`, and `E_∞(1, -1) = 0`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian ZeroObject

namespace TauCeti.Examples.LimitPage

section Graded

variable {C κ : Type*} [Category* C] [Abelian C] (c : ℤ → ComplexShape κ) (r₀ : ℤ)

/-- The spectral sequence with constant terms `X pq` and zero differentials on every page. -/
def graded (X : κ → C) : SpectralSequence C c r₀ where
  page r _ := HomologicalComplex.graded (c r) X
  iso r _ pq _ _ :=
    ((HomologicalComplex.graded (c r) X).XIsoHomologyOfDEqZero pq (by simp) (by simp)).symm

private lemma graded_page (X : κ → C) (r : ℤ) (hr : r₀ ≤ r) :
    (graded c r₀ X).page r hr = HomologicalComplex.graded (c r) X :=
  rfl

lemma degeneratesAt_graded (X : κ → C) : (graded c r₀ X).DegeneratesAt r₀ le_rfl :=
  ((graded c r₀ X).degeneratesAt_iff r₀ le_rfl).mpr fun _ _ _ _ ↦ by rw [graded_page]

instance hasLimitPageAt_graded (X : κ → C) (pq : κ) : (graded c r₀ X).HasLimitPageAt pq :=
  (graded c r₀ X).hasLimitPageAt_of_stabilisesAt pq le_rfl
    ((degeneratesAt_graded c r₀ X).stabilisesAt pq)

lemma infiniteCycles_graded (X : κ → C) (pq : κ) :
    (graded c r₀ X).infiniteCycles pq = ⊤ := by
  rw [(graded c r₀ X).infiniteCycles_eq_of_stabilisesAt pq le_rfl
    ((degeneratesAt_graded c r₀ X).stabilisesAt pq)]
  exact SpectralSequence.cyclesSubobject_self _ _

lemma infiniteBoundaries_graded (X : κ → C) (pq : κ) :
    (graded c r₀ X).infiniteBoundaries pq = ⊥ := by
  rw [(graded c r₀ X).infiniteBoundaries_eq_of_stabilisesAt pq le_rfl
    ((degeneratesAt_graded c r₀ X).stabilisesAt pq)]
  exact SpectralSequence.boundariesSubobject_self _ _

/-- For a zero-differential spectral sequence, every object `X pq` is canonically isomorphic to
`E_∞(pq)`. -/
example (X : κ → C) (pq : κ) : Nonempty (X pq ≅ (graded c r₀ X).limitPage pq) :=
  ⟨((graded c r₀ X).limitPageIsoPageX pq r₀ le_rfl
    ((degeneratesAt_graded c r₀ X).stabilisesAt pq)).symm⟩

/-- Rebased to any later page `s ≥ r₀`, the limit page is unchanged. -/
example (X : κ → C) (s : ℤ) (hs : r₀ ≤ s) (pq : κ) :
    haveI := ((graded c r₀ X).hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
    haveI := ((graded c r₀ X).hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
    Nonempty (((graded c r₀ X).fromPage s hs).limitPage pq ≅ (graded c r₀ X).limitPage pq) :=
  haveI := ((graded c r₀ X).hasInfiniteCyclesAt_fromPage_iff pq s hs).mpr inferInstance
  haveI := ((graded c r₀ X).hasInfiniteBoundariesAt_fromPage_iff pq s hs).mpr inferInstance
  ⟨((graded c r₀ X).limitPageIsoFromPage pq s hs).symm⟩

/-- The zero spectral sequence has `IsZero (limitPage pq)`. -/
example (pq : κ) : IsZero ((graded c r₀ (fun _ : κ ↦ (0 : C))).limitPage pq) :=
  IsZero.of_iso (isZero_zero C)
    ((graded c r₀ (fun _ : κ ↦ (0 : C))).limitPageIsoPageX pq r₀ le_rfl
      ((degeneratesAt_graded c r₀ (fun _ : κ ↦ (0 : C))).stabilisesAt pq))

end Graded

section TimesTwoPage2

/-- First-quadrant cohomological complex shapes `c r` on `ℕ × ℕ`. -/
abbrev cohShape (r : ℤ) : ComplexShape (ℕ × ℕ) :=
  ComplexShape.spectralSequenceNat (r, 1 - r)

private lemma cohShape_rel_two : (cohShape 2).Rel (0, 1) (2, 0) := by
  simp [cohShape]

private lemma pair_ne : ((0 : ℕ), (1 : ℕ)) ≠ (2, 0) := by
  decide

/-- The free rank-one `ℤ`-module. -/
abbrev ZModZ : ModuleCat ℤ := ModuleCat.of ℤ ℤ

/-- Multiplication by `2` on `ℤ`. -/
abbrev mulTwo : ZModZ ⟶ ZModZ := 2 • 𝟙 ZModZ

private lemma mono_mulTwo : Mono mulTwo :=
  (ModuleCat.mono_iff_injective _).2 fun x y h ↦ by simpa [mulTwo] using h

/-- The cokernel `ℤ / 2ℤ` of multiplication by `2` on `ℤ`. -/
abbrev targetCok : ModuleCat ℤ := cokernel mulTwo

private abbrev page2 : HomologicalComplex (ModuleCat ℤ) (cohShape 2) :=
  HomologicalComplex.double mulTwo cohShape_rel_two

private def page3Obj (pq : ℕ × ℕ) : ModuleCat ℤ :=
  if pq = (2, 0) then targetCok else 0

private def page2HomologyIso (pq : ℕ × ℕ) : page2.homology pq ≅ page3Obj pq :=
  if h2 : pq = (2, 0) then
    eqToIso (by rw [h2]) ≪≫
      HomologicalComplex.doubleHomologyIso₁ pair_ne (cokernelIsCokernel mulTwo) ≪≫
      eqToIso (by simp [page3Obj, h2, targetCok])
  else if h1 : pq = (0, 1) then
    eqToIso (by rw [h1]) ≪≫
      (haveI := mono_mulTwo
      IsZero.iso
        ((isZero_kernel_of_mono mulTwo).of_iso
          (HomologicalComplex.doubleHomologyIso₀ pair_ne (limit.isLimit _)))
        (by dsimp only [page3Obj]; rw [ite_eq_right h2]; exact isZero_zero _))
  else
    IsZero.iso (HomologicalComplex.isZero_double_homology mulTwo cohShape_rel_two pq h1 h2)
      (by dsimp only [page3Obj]; rw [ite_eq_right h2]; exact isZero_zero _)

private def timesTwoPage (r : ℤ) : HomologicalComplex (ModuleCat ℤ) (cohShape r) :=
  if hr : r = 2 then hr ▸ page2 else HomologicalComplex.graded (cohShape r) page3Obj

@[simp]
private lemma timesTwoPage_two : timesTwoPage 2 = page2 := by
  simp [timesTwoPage]

private lemma timesTwoPage_of_ne {r : ℤ} (hr : r ≠ 2) :
    timesTwoPage r = HomologicalComplex.graded (cohShape r) page3Obj :=
  dite_eq_right hr

/-- Explicit `E₂`-spectral sequence with `E₂^{0,1} = ℤ →(×2) E₂^{2,0} = ℤ` and zero elsewhere,
degenerating at page `3`. -/
def timesTwoPage2 : SpectralSequence (ModuleCat ℤ) cohShape 2 where
  page r _ := timesTwoPage r
  iso r r' pq hrr' _ := by
    by_cases hr2 : r = 2
    · subst hr2
      have hr'3 : r' = 3 := by lia
      subst hr'3
      have h32 : (3 : ℤ) ≠ 2 := by norm_num
      exact eqToIso (congrArg (fun K ↦ K.homology pq) timesTwoPage_two) ≪≫
        page2HomologyIso pq ≪≫
        eqToIso (congrArg (fun K ↦ K.X pq) (timesTwoPage_of_ne h32).symm)
    · have hr'2 : r' ≠ 2 := by lia
      have h0 : (timesTwoPage r).d ((cohShape r).prev pq) pq = 0 := by
        rw [timesTwoPage_of_ne hr2]
      have h1 : (timesTwoPage r).d pq ((cohShape r).next pq) = 0 := by
        rw [timesTwoPage_of_ne hr2]
      refine (HomologicalComplex.XIsoHomologyOfDEqZero _ pq h0 h1).symm ≪≫ eqToIso ?_
      rw [timesTwoPage_of_ne hr2, timesTwoPage_of_ne hr'2]

private lemma timesTwoPage2_page (r : ℤ) (hr : 2 ≤ r) :
    timesTwoPage2.page r hr = timesTwoPage r :=
  rfl

lemma d_timesTwoPage2_two_ne_zero :
    (timesTwoPage2.page 2 le_rfl).d (0, 1) (2, 0) ≠ 0 := by
  intro h
  rw [timesTwoPage2_page, timesTwoPage_two] at h
  have h1 : (HomologicalComplex.doubleXIso₀ mulTwo cohShape_rel_two).hom ≫ mulTwo ≫
      (HomologicalComplex.doubleXIso₁ mulTwo cohShape_rel_two pair_ne).inv = 0 :=
    (HomologicalComplex.double_d mulTwo cohShape_rel_two pair_ne).symm.trans h
  have h2 : mulTwo = 0 := by
    rw [← cancel_epi (HomologicalComplex.doubleXIso₀ mulTwo cohShape_rel_two).hom,
      ← cancel_mono (HomologicalComplex.doubleXIso₁ mulTwo cohShape_rel_two pair_ne).inv,
      comp_zero, zero_comp, Category.assoc]
    exact h1
  have h3 := ConcreteCategory.congr_hom h2 (1 : ℤ)
  norm_num [mulTwo, ZModZ] at h3

lemma not_degeneratesAt_timesTwoPage2_two : ¬ timesTwoPage2.DegeneratesAt 2 le_rfl := by
  intro h
  exact d_timesTwoPage2_two_ne_zero (h.d_eq_zero le_rfl (0, 1) (2, 0))

lemma not_stabilisesAt_timesTwoPage2_zero_one :
    ¬ timesTwoPage2.StabilisesAt (0, 1) 2 le_rfl := by
  intro h
  have hd : (timesTwoPage2.page 2 le_rfl).dFrom (0, 1) = 0 := h.dFrom_eq_zero le_rfl
  exact d_timesTwoPage2_two_ne_zero (by
    rw [← (timesTwoPage2.page 2 le_rfl).dFrom_comp_xNextIso cohShape_rel_two, hd, zero_comp])

lemma not_stabilisesAt_timesTwoPage2_two_zero :
    ¬ timesTwoPage2.StabilisesAt (2, 0) 2 le_rfl := by
  intro h
  have hd : (timesTwoPage2.page 2 le_rfl).dTo (2, 0) = 0 := h.dTo_eq_zero le_rfl
  exact d_timesTwoPage2_two_ne_zero (by
    rw [← (timesTwoPage2.page 2 le_rfl).xPrevIso_comp_dTo cohShape_rel_two, hd, comp_zero])

lemma degeneratesAt_timesTwoPage2_three : timesTwoPage2.DegeneratesAt 3 (by norm_num) :=
  (timesTwoPage2.degeneratesAt_iff 3 (by norm_num)).mpr fun r h3r pq pq' ↦ by
    have hne : r ≠ 2 := by lia
    rw [timesTwoPage2_page, timesTwoPage_of_ne hne]

example : timesTwoPage2.IsRegularAt (0, 1) ∧ timesTwoPage2.IsCoregularAt (0, 1) :=
  ⟨(degeneratesAt_timesTwoPage2_three.stabilisesAt (0, 1)).isRegularAt,
    (degeneratesAt_timesTwoPage2_three.stabilisesAt (0, 1)).isCoregularAt⟩

example (r : ℤ) (h3r : 3 ≤ r) :
    Nonempty ((timesTwoPage2.page 3 (by norm_num)).X (2, 0) ≅
      (timesTwoPage2.page r (by lia)).X (2, 0)) :=
  ⟨timesTwoPage2.pageXIsoOfStabilises (2, 0) 3 (by norm_num)
    (degeneratesAt_timesTwoPage2_three.stabilisesAt (2, 0)) r h3r⟩

instance hasLimitPageAt_timesTwoPage2 (pq : ℕ × ℕ) : timesTwoPage2.HasLimitPageAt pq :=
  timesTwoPage2.hasLimitPageAt_of_stabilisesAt pq (by norm_num)
    (degeneratesAt_timesTwoPage2_three.stabilisesAt pq)

lemma isZero_limitPage_timesTwoPage2_zero_one : IsZero (timesTwoPage2.limitPage (0, 1)) := by
  have hst := degeneratesAt_timesTwoPage2_three.stabilisesAt (0, 1)
  have h3 : IsZero ((timesTwoPage2.page 3 (by norm_num)).X (0, 1)) := by
    rw [timesTwoPage2_page, timesTwoPage_of_ne (by norm_num)]
    dsimp only [HomologicalComplex.graded_X, page3Obj]
    rw [ite_eq_right (by decide)]
    exact isZero_zero _
  exact h3.of_iso (timesTwoPage2.limitPageIsoPageX (0, 1) 3 (by norm_num) hst)

/-- At `(2, 0)`, the limit page of `timesTwoPage2` is isomorphic to `cokernel (×2)`. -/
def targetCokIsoLimitPage : targetCok ≅ timesTwoPage2.limitPage (2, 0) :=
  have hst := degeneratesAt_timesTwoPage2_three.stabilisesAt (2, 0)
  eqToIso (by rw [timesTwoPage2_page, timesTwoPage_of_ne (by norm_num)]; simp [page3Obj]) ≪≫
    (timesTwoPage2.limitPageIsoPageX (2, 0) 3 (by norm_num) hst).symm

/-- At `(2, 0)`, the limit page of `timesTwoPage2` is nonzero. -/
lemma not_isZero_limitPage_timesTwoPage2_two_zero :
    ¬ IsZero (timesTwoPage2.limitPage (2, 0)) := by
  intro hz
  have hzCok : IsZero targetCok := hz.of_iso targetCokIsoLimitPage
  let φ : ZModZ ⟶ ModuleCat.of ℤ (ZMod 2) := ModuleCat.ofHom (Algebra.linearMap ℤ (ZMod 2))
  have hφ : mulTwo ≫ φ = 0 := by
    ext
    simp only [Linear.smul_comp, Category.id_comp, ModuleCat.hom_smul, LinearMap.smul_apply,
      nsmul_eq_mul, Nat.cast_ofNat, ModuleCat.hom_zero, LinearMap.zero_apply]
    decide
  have hzero : φ = 0 := by
    calc φ = cokernel.π mulTwo ≫ cokernel.desc mulTwo φ hφ := (cokernel.π_desc _ _ _).symm
      _ = 0 ≫ cokernel.desc mulTwo φ hφ := by rw [hzCok.eq_of_tgt (cokernel.π mulTwo) 0]
      _ = 0 := zero_comp
  have h1 := ConcreteCategory.congr_hom hzero (1 : ℤ)
  simp [φ, ZModZ] at h1

end TimesTwoPage2

section FilteredTimesTwo

/-- The spectral sequence of the filtered complex `ℤ →(×2) ℤ` from `TauCeti.Examples.TimesTwo`. -/
abbrev filteredTimesTwo :=
  TimesTwo.spectralObject.spectralSequence SpectralObject.coreE₂Cohomological

/-- At `(1, -1)`, `Z_3 = ⊥` implies `(filteredTimesTwo.page 3 _).X (1, -1)` is zero, so the
spectral sequence stabilizes at `(1, -1)` from page `3`, and has vanishing limit page
`E_∞(1, -1) = 0`. -/
example :
    IsZero ((filteredTimesTwo.page 3 (by norm_num)).X ((1 : ℤ), (-1 : ℤ))) ∧
      filteredTimesTwo.StabilisesAt ((1 : ℤ), (-1 : ℤ)) 3 (by norm_num) ∧
      ∀ [filteredTimesTwo.HasLimitPageAt ((1 : ℤ), (-1 : ℤ))],
        IsZero (filteredTimesTwo.limitPage ((1 : ℤ), (-1 : ℤ))) := by
  have hZ : filteredTimesTwo.cyclesSubobject ((1 : ℤ), (-1 : ℤ)) 3 (by norm_num) = ⊥ :=
    TimesTwo.cyclesSubobject_three_eq_bot
  have hX : IsZero ((filteredTimesTwo.page 3 (by norm_num)).X ((1 : ℤ), (-1 : ℤ))) := by
    have hBZ := filteredTimesTwo.boundariesSubobject_le_cyclesSubobject ((1 : ℤ), (-1 : ℤ))
      3 3 (by norm_num) (by norm_num)
    rw [filteredTimesTwo.isZero_page_X_iff ((1 : ℤ), (-1 : ℤ)) 3 (by norm_num)]
    rw [hZ] at hBZ ⊢
    exact le_antisymm hBZ bot_le
  have hst : filteredTimesTwo.StabilisesAt ((1 : ℤ), (-1 : ℤ)) 3 (by norm_num) :=
    filteredTimesTwo.stabilisesAt_of_isZero ((1 : ℤ), (-1 : ℤ)) 3 (by norm_num) hX
  refine ⟨hX, hst, fun {_} ↦ hX.of_iso (filteredTimesTwo.limitPageIsoPageX ((1 : ℤ), (-1 : ℤ))
    3 (by norm_num) hst)⟩

end FilteredTimesTwo

end TauCeti.Examples.LimitPage
