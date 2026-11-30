/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm

/-!
# Right translation of algebraic modular forms by the centralizer of the level

Right translation by an element commuting with the level preserves the level and its
character. If a power of such a translation returns to the level, that power acts by the
character value there. In particular this gives periodic operators for forming cyclic norms
of scalar translations at trivial character level.

The use of this action for scalar matrices follows `New.Data.algFormCentralRep_scalingGenerator_pow`
in `New/UpperBound/Size/ShortColumns.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
(revision `72fead102f663d5c7a407964a13dc0cf9d977207`).
-/

public section

open NumberField Representation

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (infiniteAdelicUnitaryGroup E s) W)
  {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (χ : K →* A)

/-- Right translation by the centralizer of `K` on algebraic modular forms of level `(K, χ)`.
No extension of `χ` to the centralizer is needed. -/
noncomputable def algebraicModularFormsOfLevelCentralizerAction :
    Representation A (Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)))
      (V.algebraicModularFormsOfLevel ρ K χ) :=
  Representation.subrepresentation
    ((coind V.finiteRationalEmbedding (V.coefficientRep ρ)).comp
      (Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι))).subtype) _ fun z f hf ↦ by
        rw [Submodule.mem_comap]
        rw [algebraicModularFormsOfLevel_def] at hf ⊢
        refine ⟨(V.algebraicModularForms ρ).apply_mem_toSubmodule z.val hf.1, ?_⟩
        refine map_mem_weightSpace_of_commute hf.2 fun k ↦ ?_
        have hk : Commute k.val z.val := Subgroup.mem_centralizer_iff.mp z.property k k.property
        exact hk.map (coind V.finiteRationalEmbedding (V.coefficientRep ρ))

/-- On values of a form, the centralizer acts by right translation. -/
@[simp]
theorem algebraicModularFormsOfLevelCentralizerAction_apply
    (z : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι)))
    (f : V.algebraicModularFormsOfLevel ρ K χ) (g : finiteAdelicUnitaryGroup E ι) :
    (V.algebraicModularFormsOfLevelCentralizerAction ρ χ z f).val.val g =
      f.val.val (g * z.val) :=
  (rfl)

/-- A power of a centralizing translation that returns to the level acts by the level
character. For `χ = 1` this power is the identity, so the translation has order dividing `n`. -/
theorem algebraicModularFormsOfLevelCentralizerAction_pow_eq_smul
    (z : Subgroup.centralizer (K : Set (finiteAdelicUnitaryGroup E ι))) {n : ℕ}
    (hz : z.val ^ n ∈ K) :
    (V.algebraicModularFormsOfLevelCentralizerAction ρ χ z) ^ n =
      χ ⟨z.val ^ n, hz⟩ • 1 := by
  rw [← map_pow]
  refine LinearMap.ext fun f ↦ Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [algebraicModularFormsOfLevelCentralizerAction_apply, Subgroup.coe_pow]
  exact ((V.mem_algebraicModularFormsOfLevel_iff ρ).mp f.property).2 ⟨z.val ^ n, hz⟩ g

end TauCeti.FramedHermitianSpace
