/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.AutomorphyFactor.Descent
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Geometry.Shimura.AutomorphicBundles.ClassicalForms.Slash
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.MapGL

/-!
# The modular automorphy factor on the projective image

For any subgroup `Γ` of `SL(2, ℝ)`, the weight-`k` factor `(cτ + d)^k` on the upper
half-plane descends to the image of `Γ` in `PSL(2, ℝ)` exactly when `-1 ∈ Γ → Even k`.
The descended factor is holomorphic. For an integral subgroup its sections are the
functions invariant under Mathlib's weight-`k` slash action. This removes only the ineffective
centre. For descent to the coarse modular curve one must still check elliptic stabilizers.
-/

public section

open scoped MatrixGroups ModularForm Manifold ContDiff
open UpperHalfPlane Matrix.SpecialLinearGroup

namespace TauCeti.AutomorphicBundles

variable (Γ : Subgroup SL(2, ℝ)) (k : ℤ)

/-- The central kernel acts trivially on the weight-`k` fibre exactly when membership of
`-1` in the subgroup forces even weight. -/
theorem denomAutomorphyFactor_zpow_eq_one_on_ker_iff :
    (∀ g ∈ ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ).ker, ∀ τ,
      (denomAutomorphyFactor ℝ ^ k).comap Γ.subtype (by simp [Subgroup.smul_def]) g τ = 1) ↔
        (-1 ∈ Γ → Even k) := by
  simp only [AutomorphyFactor.comap_apply, Subgroup.coe_subtype, Subgroup.ker_subgroupMap,
    QuotientGroup.ker_mk', Subgroup.mem_subgroupOf, mem_center_iff_eq_one_or_eq_neg_one,
    AutomorphyFactor.zpow_apply]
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

/-- **Central descent for modular weights.** The weight factor on `Γ` is induced by a
unique factor on its projective image precisely when `Γ` excludes `-1` or the weight is even. -/
theorem existsUnique_projectiveDenomAutomorphyFactor_iff :
    (∃! K : AutomorphyFactor (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) ℍ ℂˣ,
      ∀ (g : Γ) (τ : ℍ), K ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ g) τ =
        denomAutomorphyFactor ℝ g τ ^ k) ↔ (-1 ∈ Γ → Even k) := by
  rw [← denomAutomorphyFactor_zpow_eq_one_on_ker_iff,
    ← AutomorphyFactor.existsUnique_comap_eq_iff _
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ)
      ((QuotientGroup.mk' _).subgroupMap_surjective Γ) (by simp [Subgroup.smul_def])]
  simp only [AutomorphyFactor.comap_eq_iff, AutomorphyFactor.comap_apply,
    Subgroup.coe_subtype, AutomorphyFactor.zpow_apply]

variable (hk : -1 ∈ Γ → Even k)

/-- The factor `(cτ + d)^k` on the projective image, with entries taken from a lift in `Γ`.
For odd weight the lift is unique, and for even weight its sign is immaterial. -/
noncomputable def projectiveDenomAutomorphyFactor :
    AutomorphyFactor (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) ℍ ℂˣ :=
  ((denomAutomorphyFactor ℝ ^ k).comap Γ.subtype (by simp [Subgroup.smul_def])).descend
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ)
    ((QuotientGroup.mk' _).subgroupMap_surjective Γ) (by simp [Subgroup.smul_def])
    ((denomAutomorphyFactor_zpow_eq_one_on_ker_iff Γ k).2 hk)

@[simp]
theorem comap_projectiveDenomAutomorphyFactor :
    (projectiveDenomAutomorphyFactor Γ k hk).comap
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ) (by simp [Subgroup.smul_def]) =
        (denomAutomorphyFactor ℝ ^ k).comap Γ.subtype (by simp [Subgroup.smul_def]) := by
  rw [projectiveDenomAutomorphyFactor, AutomorphyFactor.comap_descend]

@[simp]
theorem projectiveDenomAutomorphyFactor_apply (g : Γ) (τ : ℍ) :
    projectiveDenomAutomorphyFactor Γ k hk
      ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ g) τ =
        denomAutomorphyFactor ℝ g τ ^ k := by
  rw [← AutomorphyFactor.comap_apply _
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ) (by simp [Subgroup.smul_def]),
    comap_projectiveDenomAutomorphyFactor,
    AutomorphyFactor.comap_apply, AutomorphyFactor.zpow_apply, Subgroup.coe_subtype]

@[simp]
theorem projectiveDenomAutomorphyFactor_zero :
    projectiveDenomAutomorphyFactor Γ 0 (fun _ ↦ Even.zero) = 1 := by
  apply AutomorphyFactor.ext
  rw [((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap_surjective Γ).forall]
  simp

/-- Adding admissible weights multiplies their factors on the projective image. -/
theorem projectiveDenomAutomorphyFactor_add (l : ℤ) (hl : -1 ∈ Γ → Even l) :
    projectiveDenomAutomorphyFactor Γ (k + l) (fun h ↦ (hk h).add (hl h)) =
      projectiveDenomAutomorphyFactor Γ k hk * projectiveDenomAutomorphyFactor Γ l hl := by
  apply AutomorphyFactor.ext
  rw [((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap_surjective Γ).forall]
  simp [zpow_add]

/-- The descended coefficient is holomorphic in the base point for every integer weight. -/
theorem contMDiff_projectiveDenomAutomorphyFactor {n : ℕ∞ω} :
    ∀ g, CMDiff n (fun τ ↦ (projectiveDenomAutomorphyFactor Γ k hk g τ : ℂ)) := by
  rw [((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap_surjective Γ).forall]
  intro γ
  simpa only [projectiveDenomAutomorphyFactor_apply,
    Units.val_zpow_eq_zpow_val, coe_denomAutomorphyFactor_apply] using
      contMDiff_denom_zpow (n := n) (mapGL ℝ γ.val) k

/-- Sections for the projective action satisfy exactly the original transformation law. -/
theorem mem_sections_projectiveDenomAutomorphyFactor_iff {f : ℍ → ℂ} :
    f ∈ (projectiveDenomAutomorphyFactor Γ k hk).sections ℂ ℂ ↔
      ∀ g ∈ Γ, ∀ τ, f (g • τ) = denom (mapGL ℝ g) τ ^ k * f τ := by
  rw [← AutomorphyFactor.sections_comap _
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).subgroupMap Γ) (by simp [Subgroup.smul_def])
    ((QuotientGroup.mk' _).subgroupMap_surjective Γ), comap_projectiveDenomAutomorphyFactor]
  simp only [AutomorphyFactor.mem_sections_iff, AutomorphyFactor.comap_apply,
    AutomorphyFactor.zpow_apply, Subgroup.coe_subtype, Subgroup.smul_def, Subtype.forall,
    Units.smul_def, smul_eq_mul, Units.val_zpow_eq_zpow_val, coe_denomAutomorphyFactor_apply]

/-- For an integral subgroup, projective sections are slash-invariant functions.
Holomorphy and the cusp conditions on the function are separate requirements. -/
theorem mem_sections_projectiveDenomAutomorphyFactor_iff_slash (H : Subgroup SL(2, ℤ))
    (h : -1 ∈ H → Even k) {f : ℍ → ℂ} :
    f ∈ (projectiveDenomAutomorphyFactor
      (H.map (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))) k
      (h ∘ not_imp_not.mp H.neg_one_notMem_map_specialLinearGroupMap)).sections ℂ ℂ ↔
        ∀ g ∈ H, f ∣[k] g = f := by
  rw [mem_sections_projectiveDenomAutomorphyFactor_iff]
  simp only [← SetLike.mem_coe, Subgroup.coe_map, Set.forall_mem_image, map_intCastRingHom_smul]
  simp only [← algebraMap_int_eq, mapGL_map_algebraMap, ← slashActionOfAutomorphyFactor_denom,
    slashActionOfAutomorphyFactor_map_eq_self_iff, AutomorphyFactor.zpow_apply, Units.smul_def,
    smul_eq_mul, Units.val_zpow_eq_zpow_val, coe_denomAutomorphyFactor_apply]

end TauCeti.AutomorphicBundles
