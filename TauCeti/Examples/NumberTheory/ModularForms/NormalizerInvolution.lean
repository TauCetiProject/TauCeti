/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.NormalizerInvolution
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.ModularLambda.ImaginaryAxis

/-!
# Checks for the normalizer involution: `λ` and `S` on `Γ(2)`

Take `Γ = Γ(2)` and `g = S`. Since `Γ(2)` is normal in `SL(2, ℤ)`, `S` normalizes it, and
`S² = -I ∈ Γ(2)`, while `S ∉ Γ(2)`. The modular function `λ` is invariant under `Γ(2)` in weight
`0`, and `λ(-1/τ) = 1 - λ(τ)`, so `λ ∣[0] S = 1 - λ`: slashing by `S` is neither the identity nor
minus the identity on `λ`, as `λ` is not constant. The splitting `λ = ½ + (λ - ½)` has
`λ - ½` in the sign part: it transforms under `Γ(2) ⊔ ⟨S⟩` by the sign character of `Γ(2)`.

In general, every modular form for `Γ` splits into the restriction of a form for `Γ ⊔ ⟨g⟩` and a
form changed in sign by `g`.
-/

public section

open UpperHalfPlane ModularGroup Matrix.SpecialLinearGroup Subgroup TauCeti.ModularForm Filter
  Topology
open scoped MatrixGroups ModularForm

namespace TauCeti.Examples.NormalizerInvolution

/-- On `Γ(2)`, slashing `λ` by `S` gives `1 - λ`, which is neither `λ` nor `-λ`, and `λ - ½`
transforms under `Γ(2) ⊔ ⟨S⟩` by the sign character of `Γ(2)`. -/
example :
    let Γ : Subgroup (GL (Fin 2) ℝ) := (CongruenceSubgroup.Gamma 2).map (mapGL ℝ)
    let g : GL (Fin 2) ℝ := mapGL ℝ S
    let lam : ℍ → ℂ := fun τ ↦ modularLambda τ
    lam ∣[(0 : ℤ)] g = (fun τ ↦ 1 - lam τ) ∧ lam ∣[(0 : ℤ)] g ≠ lam ∧ lam ∣[(0 : ℤ)] g ≠ -lam ∧
      ∀ γ ∈ Γ ⊔ zpowers g, (lam - fun _ : ℍ ↦ (1 : ℂ) / 2) ∣[(0 : ℤ)] γ =
        ((Γ.signIndicator γ : ℤ) : ℂ) • (lam - fun _ : ℍ ↦ (1 : ℂ) / 2) := by
  intro Γ g lam
  -- `S` normalizes `Γ(2)`, `S² = -I ∈ Γ(2)` and `S ∉ Γ(2)`.
  have hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ)) :=
    le_normalizer_map (H := CongruenceSubgroup.Gamma 2) (mapGL ℝ)
      (mem_map.mpr ⟨S, by rw [normalizer_eq_top_iff.mpr inferInstance]; exact mem_top S, rfl⟩)
  have hsq : g ^ 2 ∈ Γ := mem_map.mpr ⟨S ^ 2, by
    rw [TauCeti.ModularGroup.S_sq]; exact CongruenceSubgroup.neg_one_mem_Gamma_iff.mpr dvd_rfl,
    map_pow (mapGL ℝ) S 2⟩
  have hg : g ∉ Γ := by
    rintro ⟨δ, hδ, he⟩
    rw [mapGL_injective he] at hδ
    simp [CongruenceSubgroup.Gamma_mem, ModularGroup.S] at hδ
  -- `λ` is invariant under `Γ(2)`, and `λ ∣[0] S = 1 - λ`.
  have hf : ∀ γ ∈ Γ, lam ∣[(0 : ℤ)] γ = lam := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact modularLambda_slash hδ
  have hS : lam ∣[(0 : ℤ)] g = fun τ ↦ 1 - lam τ := by
    change lam ∣[(0 : ℤ)] S = _
    rw [TauCeti.ModularForm.SL_slash_zero]
    funext τ
    simp only [lam, coe_S_smul, modularLambda_neg_one_div τ.im_pos]
  -- `λ` is not constant: `λ(it) → 0`, while `λ(i) = ½`.
  have hnc : ¬ ∀ τ : ℍ, modularLambda τ = 1 / 2 := fun h ↦ by
    have hlim := tendsto_modularLambda_I_mul_atTop
    have h' : (fun t : ℝ ↦ modularLambda (Complex.I * t)) =ᶠ[atTop] fun _ ↦ 1 / 2 :=
      (eventually_gt_atTop 0).mono fun t ht ↦ h ⟨Complex.I * t, by simpa using ht⟩
    have := tendsto_nhds_unique (hlim.congr' h') tendsto_const_nhds
    norm_num at this
  refine ⟨hS, fun h ↦ hnc fun τ ↦ ?_, fun h ↦ ?_, ?_⟩
  · have := congrFun (hS.symm.trans h) τ
    simp only [lam] at this
    linear_combination -this / 2
  · have := congrFun (hS.symm.trans h) UpperHalfPlane.I
    simp only [lam, Pi.neg_apply] at this
    norm_num at this
  · refine (TauCeti.ModularForm.forall_mem_sup_zpowers_slash_eq_signIndicator_smul_iff
      (fun γ hγ ↦ ?_) hn hsq hg).mpr ?_
    · rw [SlashAction.sub_slash, hf γ hγ]
      congr 1
      obtain ⟨δ, -, rfl⟩ := hγ
      change (fun _ : ℍ ↦ (1 : ℂ) / 2) ∣[(0 : ℤ)] δ = _
      rw [TauCeti.ModularForm.SL_slash_zero]
    · rw [SlashAction.sub_slash, hS]
      have hc : (fun _ : ℍ ↦ (1 : ℂ) / 2) ∣[(0 : ℤ)] g = fun _ : ℍ ↦ (1 : ℂ) / 2 := by
        change (fun _ : ℍ ↦ (1 : ℂ) / 2) ∣[(0 : ℤ)] S = _
        rw [TauCeti.ModularForm.SL_slash_zero]
      rw [hc]
      funext τ
      simp only [Pi.sub_apply, Pi.neg_apply]
      ring

/-- For any `g` of positive determinant normalizing `Γ` with `g² ∈ Γ`, every modular form for `Γ`
is the sum of the restriction of a modular form for `Γ ⊔ ⟨g⟩` and a form changed in sign by `g`. -/
example {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] {k : ℤ} {g : GL (Fin 2) ℝ}
    (hdet : 0 < g.det.val) (hn : g ∈ normalizer (Γ : Set (GL (Fin 2) ℝ))) (hsq : g ^ 2 ∈ Γ)
    (f : ModularForm Γ k) :
    ∃ fp fm : ModularForm Γ k, f = fp + fm ∧
      (∃ F : ModularForm (Γ ⊔ zpowers g) k, ⇑F = ⇑fp) ∧ ⇑fm ∣[k] g = -⇑fm := by
  have hmem : f ∈ Module.End.eigenspace (ModularForm.normalizerSlashₗ (k := k) hdet hn) 1 ⊔
      Module.End.eigenspace (ModularForm.normalizerSlashₗ (k := k) hdet hn) (-1) := by
    rw [(ModularForm.isCompl_eigenspace_normalizerSlashₗ hdet hn hsq).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨fp, hp, fm, hm, rfl⟩ := Submodule.mem_sup.mp hmem
  refine ⟨fp, fm, rfl,
    (ModularForm.mem_eigenspace_one_normalizerSlashₗ_iff_exists hdet hn hsq).mp hp, ?_⟩
  rw [ModularForm.mem_eigenspace_normalizerSlashₗ_iff, neg_one_smul] at hm
  exact hm

end TauCeti.Examples.NormalizerInvolution
