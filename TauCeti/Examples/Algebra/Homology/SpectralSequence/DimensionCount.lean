/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Category.ModuleCat.Filtration.Graded
public import TauCeti.Algebra.Homology.SpectralSequence.DimensionCount

/-!
# The dimension count is strict when `d_2 ≠ 0`

Take the `E₂` cohomological spectral sequence of `ℚ`-vector spaces with `E_2^{0,1} = ℚ`,
`E_2^{2,0} = ℚ`, `d_2 = ×2` between them and every other object zero (`timesTwo`): the `×2`
example of the cycle and boundary towers, tensored with `ℚ`. Since `d_2` is an isomorphism, page `3`
and every later page vanish, and the spectral sequence converges in every degree to the abutment
`0` (`timesTwoConvergence`).

In total degree `1` the only nonzero object of page `2` is `E_2^{0,1} = ℚ`, so the sum
`Σ_p dim E_2^{p,1-p}` is `1`, while `dim H^1 = 0` (`finrank_abutment_lt_sum`). The inequality
`dim H^1 ≤ Σ_p dim E_2^{p,1-p}` of
`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_le_sum` is strict. By
`CategoryTheory.SpectralSequence.Convergence.finrank_abutment_eq_sum_iff` this is because the
spectral sequence does not stabilise at `(0, 1)` from page `2` (`not_stabilisesAt_zero_one`), as
`d_2 ≠ 0` (`page_two_d_ne_zero`).

## Main declarations

* `TauCeti.Examples.DimensionCount.timesTwo`: the spectral sequence.
* `TauCeti.Examples.DimensionCount.timesTwoConvergence`: its convergence to `0`.
* `TauCeti.Examples.DimensionCount.finrank_abutment_lt_sum`: `dim H^1 = 0 < 1`.
* `TauCeti.Examples.DimensionCount.not_stabilisesAt_zero_one`: `E` does not stabilise at `(0, 1)`
  from page `2`.
-/

@[expose] public section

open CategoryTheory Limits FilteredObject SpectralSequence Module

namespace TauCeti.Examples.DimensionCount

/-- The vector space `ℚ` on page `2` and `0` on every other page. -/
noncomputable def obj (r : ℤ) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Fin (if r = 2 then 1 else 0) → ℚ)

lemma isZero_obj {r : ℤ} (hr : r ≠ 2) : IsZero (obj r) := by
  have h : (if r = 2 then 1 else 0) = 0 := by simp [hr]
  have : Subsingleton (Fin (if r = 2 then 1 else 0) → ℚ) := by
    rw [h]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton (ModuleCat.of ℚ (Fin (if r = 2 then 1 else 0) → ℚ))

instance instFiniteObj (r : ℤ) : Module.Finite ℚ (obj r) :=
  inferInstanceAs (Module.Finite ℚ (Fin _ → ℚ))

lemma finrank_obj_two : finrank ℚ (obj 2) = 1 := by
  simp only [obj]
  exact Module.finrank_fin_fun ℚ

/-- Multiplication by `2` on `obj r`. -/
noncomputable def two (r : ℤ) : obj r ⟶ obj r :=
  (2 : ℚ) • 𝟙 (obj r)

instance instIsIsoTwo (r : ℤ) : IsIso (two r) :=
  ⟨⟨(2⁻¹ : ℚ) • 𝟙 (obj r), by simp [two, smul_smul], by simp [two, smul_smul]⟩⟩

/-- The position `(r, 2 - r)` is the target of the page-`r` differential leaving `(0, 1)`. -/
lemma rel (r : ℤ) : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (0, 1) (r, 2 - r) := by
  simp only [ComplexShape.up', Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring

lemma ne_of_ne_zero {r : ℤ} (hr : r ≠ 0) : ((0, 1) : ℤ × ℤ) ≠ (r, 2 - r) :=
  fun h ↦ hr (congrArg Prod.fst h).symm

/-- Page `r`: `two r : obj r ⟶ obj r` from `(0, 1)` to `(r, 2 - r)`, and `0` elsewhere. -/
noncomputable abbrev page (r : ℤ) :
    HomologicalComplex (ModuleCat.{0} ℚ) (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) :=
  HomologicalComplex.double (two r) (rel r)

/-- Every page `r ≠ 0` is exact everywhere: its only differential is an isomorphism. -/
lemma isZero_page_homology {r : ℤ} (hr : r ≠ 0) (pq : ℤ × ℤ) : IsZero ((page r).homology pq) := by
  have hne := ne_of_ne_zero hr
  refine HomologicalComplex.ExactAt.isZero_homology ?_
  by_cases h₀ : pq = (0, 1)
  · subst h₀
    rw [HomologicalComplex.exactAt_iff' _ _ _ _ rfl ((ComplexShape.up' _).next_eq' (rel r))]
    refine (ShortComplex.exact_iff_mono _
      (HomologicalComplex.double_d_eq_zero₁ (two r) (rel r) _ _ hne)).2 ?_
    dsimp
    rw [HomologicalComplex.double_d (two r) (rel r) hne]
    infer_instance
  by_cases h₁ : pq = (r, 2 - r)
  · subst h₁
    rw [HomologicalComplex.exactAt_iff' _ _ _ _ ((ComplexShape.up' _).prev_eq' (rel r)) rfl]
    refine (ShortComplex.exact_iff_epi _
      (HomologicalComplex.double_d_eq_zero₀ (two r) (rel r) _ _ hne.symm)).2 ?_
    dsimp
    rw [HomologicalComplex.double_d (two r) (rel r) hne]
    infer_instance
  · exact ShortComplex.exact_of_isZero_X₂ _
      (HomologicalComplex.isZero_double_X (two r) (rel r) _ h₀ h₁)

/-- The `E₂` cohomological spectral sequence with `E_2^{0,1} = E_2^{2,0} = ℚ`, `d_2 = ×2`, every
other object of page `2` zero, and every later page zero. -/
noncomputable def timesTwo : E₂CohomologicalSpectralSequence (ModuleCat.{0} ℚ) where
  page r _ := page r
  iso r r' pq hrr' hr :=
    IsZero.iso (isZero_page_homology (by lia) pq) <| by
      by_cases h₀ : pq = (0, 1)
      · subst h₀
        exact (isZero_obj (r := r') (by lia)).of_iso (HomologicalComplex.doubleXIso₀ _ _)
      by_cases h₁ : pq = (r', 2 - r')
      · subst h₁
        exact (isZero_obj (r := r') (by lia)).of_iso (HomologicalComplex.doubleXIso₁ _ _
          (ne_of_ne_zero (by lia)))
      · exact HomologicalComplex.isZero_double_X (two r') (rel r') _ h₀ h₁

lemma timesTwo_page (r : ℤ) (hr : 2 ≤ r) : timesTwo.page r hr = page r := rfl

/-- Every object of every page from `3` on is zero. -/
lemma isZero_timesTwo_page_X {r : ℤ} (hr : 3 ≤ r) (pq : ℤ × ℤ) :
    IsZero ((timesTwo.page r (by lia)).X pq) := by
  rw [timesTwo_page]
  by_cases h₀ : pq = (0, 1)
  · subst h₀
    exact (isZero_obj (r := r) (by lia)).of_iso (HomologicalComplex.doubleXIso₀ _ _)
  by_cases h₁ : pq = (r, 2 - r)
  · subst h₁
    exact (isZero_obj (r := r) (by lia)).of_iso (HomologicalComplex.doubleXIso₁ _ _
      (ne_of_ne_zero (by lia)))
  · exact HomologicalComplex.isZero_double_X (two r) (rel r) _ h₀ h₁

/-- The position `(2, 0)` is `(r, 2 - r)` for `r = 2`. -/
lemma two_zero_eq : ((2, 0) : ℤ × ℤ) = (2, 2 - 2) := rfl

instance instFiniteTimesTwoPageTwoX : Module.Finite ℚ ((timesTwo.page 2 le_rfl).X (0, 1)) :=
  Module.Finite.equiv (HomologicalComplex.doubleXIso₀ (two 2) (rel 2)).toLinearEquiv.symm

/-- `E_2^{0,1} = ℚ`. -/
lemma finrank_timesTwo_page_two_X : finrank ℚ ((timesTwo.page 2 le_rfl).X (0, 1)) = 1 := by
  rw [timesTwo_page, (HomologicalComplex.doubleXIso₀ (two 2) (rel 2)).toLinearEquiv.finrank_eq,
    finrank_obj_two]

/-- `d_2 : E_2^{0,1} ⟶ E_2^{2,0}` is nonzero. -/
lemma page_two_d_ne_zero : (timesTwo.page 2 le_rfl).d (0, 1) (2, 0) ≠ 0 := by
  intro h
  rw [timesTwo_page, two_zero_eq, HomologicalComplex.double_d _ _ (ne_of_ne_zero two_ne_zero)] at h
  rw [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] at h
  have : Mono (0 : obj 2 ⟶ obj 2) := h ▸ inferInstance
  have := ModuleCat.subsingleton_of_isZero (IsZero.of_mono_zero (obj 2) (obj 2))
  have := finrank_obj_two
  rw [Module.finrank_zero_of_subsingleton] at this
  exact zero_ne_one this

/-- `E` does not stabilise at `(0, 1)` from page `2`: the differential leaving it is nonzero. -/
lemma not_stabilisesAt_zero_one : ¬ timesTwo.StabilisesAt (0, 1) 2 := by
  intro h
  apply page_two_d_ne_zero
  exact h.d_out le_rfl (2, 0)

/-- The zero vector space with the constant filtration. -/
noncomputable abbrev zeroFiltration : FilteredObject (ModuleCat.{0} ℚ) ℤᵒᵖ :=
  ofAntitone (fun _ : ℤ ↦ (⊤ : Submodule ℚ (Fin 0 → ℚ))) antitone_const

/-- `timesTwo` converges in every degree to the abutment `0`. -/
noncomputable def timesTwoConvergence :
    timesTwo.Convergence (BidegreeAssignment.cohomological 2) Set.univ fun _ ↦ zeroFiltration where
  hasLimitPageAt _ _ := inferInstance
  comparison pq _ := IsZero.iso (isZero_limitPage_of_isZero_page_X _ pq 3 (by lia)
    (isZero_timesTwo_page_X le_rfl pq)) (isZero_gr_ofAntitone_const _ _)
  isZero_gr _ _ s _ := isZero_gr_ofAntitone_const _ s
  isExhaustive _ _ := by
    have : Subsingleton (Subobject zeroFiltration.X) :=
      Subobject.subsingleton_of_isZero (ModuleCat.isZero_of_subsingleton _)
    exact isExhaustive_of_step_eq_top _ (i := Opposite.op 0) (Subsingleton.elim _ _)
  isSeparated _ _ := by
    have : Subsingleton (Subobject zeroFiltration.X) :=
      Subobject.subsingleton_of_isZero (ModuleCat.isZero_of_subsingleton _)
    exact isSeparated_of_step_eq_bot _ (i := Opposite.op 0) (Subsingleton.elim _ _)

lemma isZero_timesTwo_page_two_X_of_ne {pq : ℤ × ℤ} (h₀ : pq ≠ (0, 1)) (h₁ : pq ≠ (2, 0)) :
    IsZero ((timesTwo.page 2 le_rfl).X pq) :=
  HomologicalComplex.isZero_double_X (two 2) (rel 2) _ h₀ h₁

/-- In total degree `1`, the only possibly nonzero object of page `2` is at `(0, 1)`. -/
lemma isZero_timesTwo_page_two_X_of_deg_eq_one (pq : ℤ × ℤ)
    (hpq : (BidegreeAssignment.cohomological 2).deg pq = 1)
    (hpt : pq ∉ ({(0, 1)} : Finset (ℤ × ℤ))) : IsZero ((timesTwo.page 2 le_rfl).X pq) :=
  isZero_timesTwo_page_two_X_of_ne (by simpa using hpt) fun h ↦ by subst h; simp at hpq

lemma finite_timesTwo_page_two_X : ∀ pq ∈ ({(0, 1)} : Finset (ℤ × ℤ)),
    Module.Finite ℚ ((timesTwo.page 2 le_rfl).X pq) := by
  simp only [Finset.mem_singleton, forall_eq]
  infer_instance

/-- **The dimension count is strict.** In total degree `1`, `dim H^1 = 0` while the dimensions of
page `2` sum to `1`. The inequality of `Convergence.finrank_abutment_le_sum` is strict because
`timesTwo` does not stabilise at `(0, 1)` from page `2`. -/
theorem finrank_abutment_lt_sum :
    finrank ℚ zeroFiltration.X <
      ∑ pq ∈ ({(0, 1)} : Finset (ℤ × ℤ)), finrank ℚ ((timesTwo.page 2 le_rfl).X pq) := by
  have hle := timesTwoConvergence.finrank_abutment_le_sum (n := 1) (Set.mem_univ 1) le_rfl
    {(0, 1)} (by simp) finite_timesTwo_page_two_X isZero_timesTwo_page_two_X_of_deg_eq_one
  refine lt_of_le_of_ne hle fun heq ↦ not_stabilisesAt_zero_one ?_
  exact (timesTwoConvergence.finrank_abutment_eq_sum_iff (n := 1) (Set.mem_univ 1) le_rfl
    {(0, 1)} (by simp) finite_timesTwo_page_two_X isZero_timesTwo_page_two_X_of_deg_eq_one).1
    heq (0, 1) (by simp)

/-- The two sides of the dimension count in total degree `1`: `dim H^1 = 0` and the page-`2` sum is
`1`. -/
theorem finrank_abutment_eq_zero_and_sum_eq_one :
    finrank ℚ zeroFiltration.X = 0 ∧
      ∑ pq ∈ ({(0, 1)} : Finset (ℤ × ℤ)), finrank ℚ ((timesTwo.page 2 le_rfl).X pq) = 1 := by
  refine ⟨?_, by simpa using finrank_timesTwo_page_two_X⟩
  simp

end TauCeti.Examples.DimensionCount
