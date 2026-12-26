/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.HalfIntegral.CuspForm.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.NumberTheory.ModularForms.WithCenter

/-!
# Forms on a subgroup and on its extension by `-I`

In half-integral weight the central element `-I` acts trivially, so a form on `Γ` extends to
`Γ.adjoinNegOne` with the same underlying function. More generally, restriction is a linear
equivalence when `Γ' ≤ Γ ≤ Γ'.adjoinNegOne`. These equivalences preserve cusp forms.

The extension equivalence identifies the cusp subspaces on `Γ` and `Γ.adjoinNegOne`
(`TauCeti.HalfIntegralForm.map_cuspSpace_adjoinNegOneEquiv`). At level `4`, restriction
identifies the cusp subspaces on `Γ₀(4)` and `Γ₁(4)`.

## Main definitions

* `TauCeti.HalfIntegralForm.adjoinNegOne`: extend a form to `Γ.adjoinNegOne`.
* `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne`: restriction as a linear equivalence.
* `TauCeti.HalfIntegralForm.adjoinNegOneEquiv`: extension as a linear equivalence.

## Main results

* `TauCeti.HalfIntegralForm.restrict_bijective_of_le_adjoinNegOne`: restriction is bijective.
* `TauCeti.HalfIntegralForm.isCuspForm_adjoinNegOne_iff`: extension preserves cusp forms.
* `TauCeti.HalfIntegralForm.map_cuspSpace_adjoinNegOneEquiv`: the cusp subspaces correspond.
* `TauCeti.HalfIntegralForm.map_cuspSpace_restrict_Gamma1_four`: restriction sends the cusp
  subspace on `Γ₀(4)` onto that on `Γ₁(4)`.
-/
public section

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups

namespace TauCeti

namespace HalfIntegralForm

variable {k : ℕ} {Γ Γ' : Subgroup SL(2, ℤ)}

/-! ### Forms on `Γ` are forms on `±Γ` -/

/-- **A form on `Γ` is a form on `±Γ`**: in half-integral weight `-I` acts trivially, since
`-γ` acts on `ℍ` as `γ` does, so the transformation laws for `γ` and `-γ` are the same. -/
def adjoinNegOne (f : HalfIntegralForm k Γ) : HalfIntegralForm k Γ.adjoinNegOne where
  toFun := f
  holo' := f.holo
  law' γ hγ z := by
    rcases Subgroup.mem_adjoinNegOne_iff.mp hγ with h | h
    · exact f.law h z
    · simpa only [ModularGroup.SL_neg_smul] using f.law h z
  bdd' := f.bdd

/-- Passing to `±Γ` does not change the underlying function. -/
@[simp]
theorem coe_adjoinNegOne (f : HalfIntegralForm k Γ) : ⇑(adjoinNegOne f) = f :=
  (rfl)

/-- **Restriction is bijective between `Γ` and `Γ'` whenever `Γ' ≤ Γ ≤ ±Γ'`.** -/
theorem restrict_bijective_of_le_adjoinNegOne (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne) :
    Function.Bijective (restrict (k := k) h) :=
  ⟨restrict_injective h, fun f ↦ ⟨restrict h' (adjoinNegOne f), ext fun _ ↦ by simp⟩⟩

/-- **Restriction as a linear equivalence** from forms on `Γ` to forms on `Γ'`, when
`Γ' ≤ Γ ≤ ±Γ'`. -/
noncomputable def restrictEquivOfLeAdjoinNegOne (k : ℕ) (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne) :
    HalfIntegralForm k Γ ≃ₗ[ℂ] HalfIntegralForm k Γ' :=
  LinearEquiv.ofBijective (restrict h) (restrict_bijective_of_le_adjoinNegOne h h')

/-- The equivalence `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne` does not change the
underlying function. -/
@[simp]
theorem coe_restrictEquivOfLeAdjoinNegOne (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne)
    (f : HalfIntegralForm k Γ) : ⇑(restrictEquivOfLeAdjoinNegOne k h h' f) = f := by
  simp [restrictEquivOfLeAdjoinNegOne]

/-- The inverse of `TauCeti.HalfIntegralForm.restrictEquivOfLeAdjoinNegOne` does not change the
underlying function either. -/
@[simp]
theorem coe_restrictEquivOfLeAdjoinNegOne_symm (h : Γ' ≤ Γ) (h' : Γ ≤ Γ'.adjoinNegOne)
    (f : HalfIntegralForm k Γ') : ⇑((restrictEquivOfLeAdjoinNegOne k h h').symm f) = f := by
  conv_rhs => rw [← (restrictEquivOfLeAdjoinNegOne k h h').apply_symm_apply f]
  rw [coe_restrictEquivOfLeAdjoinNegOne]

/-- **Forms on `Γ` and on `±Γ` are the same**: the inverse of restriction from `±Γ` to `Γ`, a
linear equivalence sending a form to `TauCeti.HalfIntegralForm.adjoinNegOne` of it. -/
noncomputable def adjoinNegOneEquiv (k : ℕ) (Γ : Subgroup SL(2, ℤ)) :
    HalfIntegralForm k Γ ≃ₗ[ℂ] HalfIntegralForm k Γ.adjoinNegOne :=
  (restrictEquivOfLeAdjoinNegOne k Γ.le_adjoinNegOne le_rfl).symm

/-- `TauCeti.HalfIntegralForm.adjoinNegOneEquiv` is `TauCeti.HalfIntegralForm.adjoinNegOne`. -/
@[simp]
theorem adjoinNegOneEquiv_apply (f : HalfIntegralForm k Γ) :
    adjoinNegOneEquiv k Γ f = adjoinNegOne f :=
  ext fun _ ↦ by simp [adjoinNegOneEquiv]

/-- The inverse of `TauCeti.HalfIntegralForm.adjoinNegOneEquiv` is restriction. -/
@[simp]
theorem adjoinNegOneEquiv_symm_apply (f : HalfIntegralForm k Γ.adjoinNegOne) :
    (adjoinNegOneEquiv k Γ).symm f = restrict Γ.le_adjoinNegOne f :=
  ext fun _ ↦ by simp [adjoinNegOneEquiv]

/-- **Cusp forms correspond**: a form on `Γ` is a cusp form exactly when it is one on `±Γ`. -/
@[simp]
theorem isCuspForm_adjoinNegOne_iff {f : HalfIntegralForm k Γ} :
    IsCuspForm (adjoinNegOne f) ↔ IsCuspForm f := by
  rw [isCuspForm_iff, isCuspForm_iff, coe_adjoinNegOne]

/-- **The cusp-form subspaces correspond** under `TauCeti.HalfIntegralForm.adjoinNegOneEquiv`. -/
@[simp]
theorem map_cuspSpace_adjoinNegOneEquiv :
    (cuspSpace k Γ).map (adjoinNegOneEquiv k Γ : HalfIntegralForm k Γ →ₗ[ℂ] _) =
      cuspSpace k Γ.adjoinNegOne := by
  ext f
  rw [Submodule.mem_map_equiv, adjoinNegOneEquiv_symm_apply,
    mem_cuspSpace, mem_cuspSpace, isCuspForm_restrict_iff]

/-- Restriction maps the cusp subspace on `Γ₀(4)` onto the cusp subspace on `Γ₁(4)`. -/
@[simp]
theorem map_cuspSpace_restrict_Gamma1_four :
    (cuspSpace k (Gamma0 4)).map (restrict (Gamma1_le_Gamma0 4)) = cuspSpace k (Gamma1 4) := by
  have hle : Gamma0 4 ≤ (Gamma1 4).adjoinNegOne := by
    rw [← Subgroup.withCenter_eq_adjoinNegOne, Subgroup.withCenter_def, ← sl2zToPSL2R_ker,
      ← Subgroup.comap_map_eq, Gamma1_map_eq_Gamma0_map (N := 4) (by decide)]
    exact Subgroup.le_comap_map _ _
  have hsurj := (restrict_bijective_of_le_adjoinNegOne (k := k) (Gamma1_le_Gamma0 4) hle).2
  rw [← comap_restrict_cuspSpace (Gamma1_le_Gamma0 4)]
  exact Submodule.map_comap_eq_of_surjective hsurj _

end HalfIntegralForm

end TauCeti
