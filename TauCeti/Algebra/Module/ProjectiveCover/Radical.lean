/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Support

/-!
# Radical bounds from labelled projective covers

Suppose the radical of each covering projective omits its own simple label.
Then the Loewy length of a module is at most the number of labels in its support,
even when the module has infinite length. Indeed, the images of maps from the
projectives generate the module. Passing to the image of the radical of each
projective removes at least one label, so induction applies to these images.
-/

public section

open CategoryTheory

namespace TauCeti.LabelledCovers

universe u v w

variable {R : Type u} [Ring R] {I : Type w} (D : LabelledCovers.{u, v} R I)

/-- If no label in `s` occurs in the radical of its own projective cover, the
`s.card`-th power of the Jacobson radical annihilates every module supported on `s`. -/
theorem jacobson_pow_le_annihilator_of_supportedOn {s : Finset I} {M : ModuleCat.{v} R}
    (h : ∀ i ∈ s, D.supportedOn {i}ᶜ (ModuleCat.of R (Module.jacobson R (D.P i))))
    (hM : D.supportedOn ↑s M) :
    Ring.jacobson R ^ s.card ≤ Module.annihilator R M := by
  classical
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    have hgen : (⊤ : Submodule R M) = ⨆ i, ⨆ f : D.P i →ₗ[R] M, LinearMap.range f := by
      by_contra he
      obtain ⟨i, f, hf⟩ := D.exists_range_not_le _ (Ne.symm he)
      exact hf (le_iSup₂_of_le i f le_rfl)
    rw [← Submodule.annihilator_top, hgen, Submodule.annihilator_iSup]
    refine le_iInf fun i ↦ ?_
    rw [Submodule.annihilator_iSup]
    refine le_iInf fun f ↦ ?_
    by_cases hf : f = 0
    · simp [hf, Submodule.annihilator_bot]
    have hi : i ∈ s := D.mem_of_supportedOn_of_ne_zero hM (ModuleCat.ofHom f)
      (fun he ↦ hf (congrArg ModuleCat.Hom.hom he))
    let J := Module.jacobson R (D.P i)
    have hN : D.supportedOn ↑(s.erase i) (ModuleCat.of R (J.map f)) := by
      rw [Finset.coe_erase, Set.sdiff_eq, D.supportedOn_inter, ObjectProperty.prop_inf_iff]
      have : Epi (ModuleCat.ofHom (f.submoduleMap J)) :=
        (ModuleCat.epi_iff_surjective _).mpr (f.submoduleMap_surjective J)
      exact ⟨(D.supportedOn ↑s).prop_of_mono (ModuleCat.ofHom (J.map f).subtype) hM,
        (D.supportedOn {i}ᶜ).prop_of_epi (ModuleCat.ofHom (f.submoduleMap J)) (h i hi)⟩
    have h' := ih _ (Finset.erase_ssubset hi) (fun j hj ↦ h j (Finset.mem_of_mem_erase hj)) hN
    rw [← Finset.card_erase_add_one hi, Submodule.pow_succ,
      Submodule.le_annihilator_iff,
      Submodule.mul_smul, ← Submodule.le_annihilator_iff]
    apply h'.trans
    apply Submodule.annihilator_mono
    rw [← Submodule.map_top, ← Submodule.map_smul'']
    exact Submodule.map_mono (Ring.jacobson_smul_top_le R (D.P i))

/-- If each projective radical omits the label of its head, the ring is semiprimary. -/
theorem isSemiprimaryRing_of_supportedOn_jacobson [Small.{v} R]
    (h : ∀ i, D.supportedOn {i}ᶜ (ModuleCat.of R (Module.jacobson R (D.P i)))) :
    IsSemiprimaryRing R := by
  have := D.isSemiperfectRing
  have := D.finite
  let := Fintype.ofFinite I
  refine ⟨inferInstance, Fintype.card I, ?_⟩
  have hR := D.jacobson_pow_le_annihilator_of_supportedOn
    (s := Finset.univ) (M := ModuleCat.of R (Shrink.{v} R)) (fun i _ ↦ h i) (by simp)
  exact bot_unique (hR.trans ((Shrink.linearEquiv.{v} R R).annihilator_eq.trans
    (Module.annihilator_eq_bot.mpr inferInstance)).le)

end TauCeti.LabelledCovers
