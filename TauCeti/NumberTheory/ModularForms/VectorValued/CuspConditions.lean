/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash

/-!
# All-cusp conditions for vector-valued functions

The weight-`k` slash acts by a change of variable on the upper half-plane and a scalar
automorphy factor. Boundedness and vanishing at all cusps are the corresponding conditions
at infinity for every slash transform.
-/

public section

namespace TauCeti.VectorValued

open scoped MatrixGroups ModularForm UpperHalfPlane

variable {V : Type*} [AddCommMonoid V]

/-- A linear map commutes with a slash transform defined by unit-valued automorphy factors. -/
theorem _root_.LinearMap.comp_slash {R β G X W : Type*} [Semiring R] [Monoid G]
    [MulAction G X] [Module R V] [AddCommMonoid W] [Module R W]
    (L : V →ₗ[R] W) (J : β → AutomorphicBundles.AutomorphyFactor G X Rˣ)
    (k : β) (g : G) (F : X → V) :
    (fun x ↦ L ((AutomorphicBundles.slashActionOfAutomorphyFactor J).map k g F x)) =
      (AutomorphicBundles.slashActionOfAutomorphyFactor J).map k g (fun x ↦ L (F x)) := by
  funext x
  simp [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply, Units.smul_def]

variable [Module ℂ V]

/-- Applying a linear coordinate to the weight-`k` transform gives the scalar slash. -/
theorem coord_slash (k : ℤ) (γ : SL(2, ℤ)) (ℓ : V →ₗ[ℂ] ℂ) (F : ℍ → V) (τ : ℍ) :
    ℓ ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
        AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F τ) =
      ((fun τ ↦ ℓ (F τ)) ∣[k] γ) τ := by
  rw [← AutomorphicBundles.slashActionOfAutomorphyFactor_denom k γ]
  exact congrFun (ℓ.comp_slash
    (fun k : ℤ ↦ AutomorphicBundles.denomAutomorphyFactor ℤ ^ k) k γ F) τ

/-- The weight-`k` transform commutes with codomain restriction to a submodule. -/
theorem _root_.Submodule.slash_codRestrict (p : Submodule ℂ V) {F : ℍ → V} (hF : ∀ τ, F τ ∈ p)
    (k : ℤ) (γ : SL(2, ℤ)) :
    (AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
        AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ (Set.codRestrict F p hF) =
      Set.codRestrict
        ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
          AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F) p
        (fun τ ↦ by
          simp only [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply,
            Units.smul_def]
          exact p.smul_mem _ (hF (γ • τ))) := by
  funext τ
  apply Subtype.ext
  simp [AutomorphicBundles.slashActionOfAutomorphyFactor_map_apply,
    Units.smul_def]

section Boundedness

variable {E : Type*} [SeminormedAddCommGroup E] [Module ℂ E]

/-- Boundedness at infinity of every weight-`k` slash transform. -/
def IsBoundedAtAllCusps (k : ℤ) (F : ℍ → E) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsBoundedAtImInfty
    ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
      AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F)

/-- Boundedness at all cusps is boundedness at infinity after each slash. -/
theorem isBoundedAtAllCusps_iff {k : ℤ} {F : ℍ → E} :
    IsBoundedAtAllCusps k F ↔ ∀ γ : SL(2, ℤ),
      UpperHalfPlane.IsBoundedAtImInfty
        ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
          AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F) :=
  Iff.rfl

/-- Codomain restriction to a submodule preserves and reflects boundedness at every cusp. -/
@[simp↓]
theorem _root_.Submodule.isBoundedAtAllCusps_codRestrict_iff (p : Submodule ℂ E)
    (k : ℤ) {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    IsBoundedAtAllCusps k (Set.codRestrict F p hF) ↔ IsBoundedAtAllCusps k F := by
  rw [isBoundedAtAllCusps_iff, isBoundedAtAllCusps_iff]
  exact forall_congr' fun γ ↦ by
    rw [p.slash_codRestrict hF k γ, p.isBoundedAtImInfty_codRestrict_iff]

end Boundedness

section Vanishing

variable {E : Type*} [AddCommMonoid E] [Module ℂ E] [TopologicalSpace E]

/-- Vanishing at infinity of every weight-`k` slash transform. -/
def IsZeroAtAllCusps (k : ℤ) (F : ℍ → E) : Prop :=
  ∀ γ : SL(2, ℤ), UpperHalfPlane.IsZeroAtImInfty
    ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
      AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F)

/-- Vanishing at all cusps is vanishing at infinity after each slash. -/
theorem isZeroAtAllCusps_iff {k : ℤ} {F : ℍ → E} :
    IsZeroAtAllCusps k F ↔ ∀ γ : SL(2, ℤ),
      UpperHalfPlane.IsZeroAtImInfty
        ((AutomorphicBundles.slashActionOfAutomorphyFactor fun k : ℤ ↦
          AutomorphicBundles.denomAutomorphyFactor ℤ ^ k).map k γ F) := Iff.rfl

/-- Codomain restriction to a submodule preserves and reflects vanishing at every cusp. -/
@[simp↓]
theorem _root_.Submodule.isZeroAtAllCusps_codRestrict_iff (p : Submodule ℂ E)
    (k : ℤ) {F : ℍ → E} (hF : ∀ τ, F τ ∈ p) :
    IsZeroAtAllCusps k (Set.codRestrict F p hF) ↔ IsZeroAtAllCusps k F := by
  rw [isZeroAtAllCusps_iff, isZeroAtAllCusps_iff]
  exact forall_congr' fun γ ↦ by
    rw [p.slash_codRestrict hF k γ, p.isZeroAtImInfty_codRestrict_iff]

end Vanishing

end TauCeti.VectorValued
