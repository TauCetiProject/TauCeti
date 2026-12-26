/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Descent
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-!
# The modular automorphy factor on the projective image

For any subgroup `Γ` of `SL(2, ℤ)`, the weight-`k` factor `(cτ + d)^k` on the upper
half-plane descends to the image of `Γ` in `PSL(2, ℝ)` exactly when `-1 ∈ Γ → Even k`.
The descended factor is holomorphic and its sections are the functions invariant under
Mathlib's weight-`k` slash action of `Γ`. This removes the ineffective centre only.
For descent to the coarse modular curve one must still check elliptic stabilizers.
-/

public section

open scoped MatrixGroups ModularForm Manifold ContDiff
open UpperHalfPlane Matrix.SpecialLinearGroup

namespace TauCeti.AutomorphicBundles

variable (Γ : Subgroup SL(2, ℤ)) (k : ℤ)

/-- **Central descent for modular weights.** The weight factor on `Γ` is induced by a
unique factor on its projective image precisely when `Γ` excludes `-1` or the weight is even. -/
theorem existsUnique_projectiveDenomAutomorphyFactor_iff :
    (∃! K : AutomorphyFactor (Γ.map sl2zToPSL2R) ℍ ℂˣ, ∀ (g : Γ) (τ : ℍ),
      K (sl2zToPSL2R.subgroupMap Γ g) τ = denomAutomorphyFactor ℤ g τ ^ k) ↔
        (-1 ∈ Γ → Even k) := by
  have hdesc := ((denomAutomorphyFactor ℤ ^ k).comap Γ.subtype
    (by intros; rw [Subgroup.coe_subtype, Subgroup.smul_def])).existsUnique_comap_eq_iff
      (sl2zToPSL2R.subgroupMap Γ) (sl2zToPSL2R.subgroupMap_surjective Γ)
      (by simp only [Subgroup.smul_def, MonoidHom.subgroupMap_apply_coe,
        sl2zToPSL2R_smul, implies_true])
  simp only [AutomorphyFactor.comap_eq_iff, AutomorphyFactor.comap_apply,
    Subgroup.coe_subtype, Subgroup.ker_subgroupMap, sl2zToPSL2R_ker, Subgroup.mem_subgroupOf,
    mem_center_iff_eq_one_or_eq_neg_one, AutomorphyFactor.zpow_apply] at hdesc
  rw [hdesc]
  constructor
  · intro h hm
    have he := congrArg Units.val (h ⟨-1, hm⟩ (Or.inr rfl) UpperHalfPlane.I)
    by_contra ho
    simp only [Units.val_zpow_eq_zpow_val,
      coe_denomAutomorphyFactor_apply, mapGL_neg_one, denom_neg, denom_one,
      neg_one_zpow_eq_ite, ite_eq_right ho, Units.val_one] at he
    norm_num at he
  · intro h g hg τ
    rcases hg with h1 | hn
    · simp [h1]
    · have hk := h (hn ▸ g.property)
      rw [hn]
      apply Units.ext
      simp [denom_neg, denom_one, hk.neg_one_zpow]

variable (hk : -1 ∈ Γ → Even k)

/-- The factor `(cτ + d)^k` on the projective image, with entries taken from a lift in `Γ`.
For odd weight the lift is unique, and for even weight its sign is immaterial. -/
noncomputable def projectiveDenomAutomorphyFactor :
    AutomorphyFactor (Γ.map sl2zToPSL2R) ℍ ℂˣ :=
  ((existsUnique_projectiveDenomAutomorphyFactor_iff Γ k).2 hk).exists.choose

@[simp]
theorem projectiveDenomAutomorphyFactor_apply (g : Γ) (τ : ℍ) :
    projectiveDenomAutomorphyFactor Γ k hk (sl2zToPSL2R.subgroupMap Γ g) τ =
      denomAutomorphyFactor ℤ g τ ^ k :=
  ((existsUnique_projectiveDenomAutomorphyFactor_iff Γ k).2 hk).exists.choose_spec g τ

/-- The descended coefficient is holomorphic in the base point for every integer weight. -/
theorem contMDiff_projectiveDenomAutomorphyFactor (g : Γ.map sl2zToPSL2R) {n : ℕ∞ω} :
    CMDiff n (fun τ ↦ (projectiveDenomAutomorphyFactor Γ k hk g τ : ℂ)) := by
  obtain ⟨γ, rfl⟩ := sl2zToPSL2R.subgroupMap_surjective Γ g
  simpa only [projectiveDenomAutomorphyFactor_apply, Units.val_zpow_eq_zpow_val,
    coe_denomAutomorphyFactor_apply] using contMDiff_denom_zpow (n := n) (mapGL ℝ γ.val) k

/-- Sections for the projective action satisfy exactly the original modular transformation
law. Holomorphy and the cusp conditions on the function are separate requirements. -/
theorem mem_sections_projectiveDenomAutomorphyFactor_iff {f : ℍ → ℂ} :
    f ∈ (projectiveDenomAutomorphyFactor Γ k hk).sections ℂ ℂ ↔
      ∀ g ∈ Γ, f ∣[k] g = f := by
  rw [AutomorphyFactor.mem_sections_iff, (sl2zToPSL2R.subgroupMap_surjective Γ).forall]
  simp only [projectiveDenomAutomorphyFactor_apply, Subgroup.smul_def,
    MonoidHom.subgroupMap_apply_coe, sl2zToPSL2R_smul, Subtype.forall,
    ← slashActionOfAutomorphyFactor_denom, slashActionOfAutomorphyFactor_map_eq_self_iff,
    AutomorphyFactor.zpow_apply]

end TauCeti.AutomorphicBundles
