/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.NumberTheory.ModularForms.SlashActions

/-!
# All-cusp conditions for vector-valued functions

The weight-`k` slash acts by a change of variable on the upper half-plane and a scalar
automorphy factor. Boundedness and vanishing at all cusps are the corresponding conditions
at infinity for every slash transform.
-/

public section

namespace TauCeti.VectorValued

open scoped MatrixGroups ModularForm UpperHalfPlane

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Applying a linear coordinate to the weight-`k` transform gives the scalar slash. -/
theorem coord_slash (k : ℤ) (γ : SL(2, ℤ)) (ℓ : V →ₗ[ℂ] ℂ) (F : ℍ → V) (τ : ℍ) :
    ℓ (UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ)) = ((fun τ ↦ ℓ (F τ)) ∣[k] γ) τ := by
  simp [ModularForm.SL_slash_apply, mul_comm]

/-- The weight-`k` transform commutes with codomain restriction to a submodule. -/
theorem slash_codRestrict (p : Submodule ℂ V) {F : ℍ → V} (hF : ∀ τ, F τ ∈ p)
    (k : ℤ) (γ : SL(2, ℤ)) :
    (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • Set.codRestrict F p hF (γ • τ)) =
      Set.codRestrict (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ)) p
        (fun τ ↦ p.smul_mem _ (hF (γ • τ))) := by
  funext τ
  apply Subtype.ext
  rw [Set.val_codRestrict_apply]
  exact Submodule.coe_smul _ _

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Boundedness at infinity of every weight-`k` slash transform. -/
def IsBoundedAtAllCusps (k : ℤ) (F : ℍ → E) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsBoundedAtImInfty
    (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ))

/-- Vanishing at infinity of every weight-`k` slash transform. -/
def IsZeroAtAllCusps (k : ℤ) (F : ℍ → E) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsZeroAtImInfty
    (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ))

/-- Boundedness at all cusps is boundedness at infinity after each slash. -/
theorem isBoundedAtAllCusps_iff {k : ℤ} {F : ℍ → E} :
    IsBoundedAtAllCusps k F ↔ ∀ γ : SL(2, ℤ),
      UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ)) :=
  Iff.rfl

/-- Vanishing at all cusps is vanishing at infinity after each slash. -/
theorem isZeroAtAllCusps_iff {k : ℤ} {F : ℍ → E} :
    IsZeroAtAllCusps k F ↔ ∀ γ : SL(2, ℤ),
      UpperHalfPlane.IsZeroAtImInfty
        (fun τ : ℍ ↦ UpperHalfPlane.denom γ τ ^ (-k) • F (γ • τ)) := Iff.rfl

/-- Codomain restriction to a submodule preserves and reflects boundedness at infinity. -/
theorem isBoundedAtImInfty_codRestrict_iff (p : Submodule ℂ E)
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    UpperHalfPlane.IsBoundedAtImInfty (Set.codRestrict F p hF) ↔
      UpperHalfPlane.IsBoundedAtImInfty F := by
  simp only [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  rw [← Asymptotics.isBigO_norm_left, ← Asymptotics.isBigO_norm_left (f' := F)]
  have hnorm : (fun τ ↦ ‖Set.codRestrict F p hF τ‖) = (fun τ ↦ ‖F τ‖) := by
    funext τ
    exact (Submodule.norm_coe (Set.codRestrict F p hF τ)).symm.trans
      (congrArg norm (Set.val_codRestrict_apply F p hF τ))
  rw [hnorm]

/-- Codomain restriction to a submodule preserves and reflects vanishing at infinity. -/
theorem isZeroAtImInfty_codRestrict_iff (p : Submodule ℂ E)
    {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    UpperHalfPlane.IsZeroAtImInfty (Set.codRestrict F p hF) ↔
      UpperHalfPlane.IsZeroAtImInfty F := by
  simp only [UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter]
  rw [tendsto_subtype_rng]
  rfl

/-- Codomain restriction to a submodule preserves and reflects boundedness at every cusp. -/
theorem isBoundedAtAllCusps_codRestrict_iff (p : Submodule ℂ E)
    (k : ℤ) {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    IsBoundedAtAllCusps k (Set.codRestrict F p hF) ↔ IsBoundedAtAllCusps k F := by
  rw [isBoundedAtAllCusps_iff, isBoundedAtAllCusps_iff]
  exact forall_congr' fun γ ↦ by
    rw [slash_codRestrict p hF k γ, isBoundedAtImInfty_codRestrict_iff]

/-- Codomain restriction to a submodule preserves and reflects vanishing at every cusp. -/
theorem isZeroAtAllCusps_codRestrict_iff (p : Submodule ℂ E)
    (k : ℤ) {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    IsZeroAtAllCusps k (Set.codRestrict F p hF) ↔ IsZeroAtAllCusps k F := by
  rw [isZeroAtAllCusps_iff, isZeroAtAllCusps_iff]
  exact forall_congr' fun γ ↦ by
    rw [slash_codRestrict p hF k γ, isZeroAtImInfty_codRestrict_iff]

end Normed

end TauCeti.VectorValued
