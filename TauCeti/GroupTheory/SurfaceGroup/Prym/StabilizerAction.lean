/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Tactic.Group
public import TauCeti.GroupTheory.SurfaceGroup.Prym.Basic

/-!
# The Prym stabilizer as an orbit stabilizer

For a homomorphism `φ : Orientable g n →* H`, the Prym stabilizer `prymStabilizer φ` consists of
the pure automorphisms `γ` of the surface group for which `φ ∘ γ = c_h ∘ φ` for some `h : H`. This
is exactly the stabilizer of the conjugacy class `φ.conjugacyClass` under the action of the pure
mapping class group `pureMappingClassAut g n` by pullback. This file records the action
characterization and the resulting identification with a mapped stabilizer subgroup, together
with the closed-surface specialization.

## Main results

* `TauCeti.SurfaceGroup.Orientable.mem_prymStabilizer_iff_smul`: `γ ∈ prymStabilizer φ` iff `γ` is
  pure and `γ • φ.conjugacyClass = φ.conjugacyClass`.
* `TauCeti.SurfaceGroup.Orientable.prymStabilizer_eq_map_stabilizer`: `prymStabilizer φ` is the
  image of the stabilizer of `φ.conjugacyClass` in `pureMappingClassAut g n`.
* `TauCeti.SurfaceGroup.Orientable.prymStabilizer_zero`: for a closed surface, the pure group is
  all automorphisms, so the Prym stabilizer is the full conjugacy-class stabilizer.
-/

public section

noncomputable section

namespace TauCeti.SurfaceGroup.Orientable

open MonoidHom

variable {g n : ℕ} {H : Type*} [Group H] {φ : Orientable g n →* H}

/-- Pulling back by an automorphism stabilizes the conjugacy class exactly when the automorphism
lies in the conjugacy-class stabilizer. -/
private theorem smul_conjugacyClass_eq_iff {γ : MulAut (Orientable g n)} :
    γ ∈ φ.conjClassStabilizer ↔ γ • φ.conjugacyClass = φ.conjugacyClass := by
  rw [mem_conjClassStabilizer_iff]
  constructor
  · rintro ⟨h, hh⟩
    rw [ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def, conjugacyClass_eq_iff]
    refine ⟨h⁻¹, ?_⟩
    refine MonoidHom.ext fun x => ?_
    have hx := DFunLike.congr_fun hh (γ⁻¹ x)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
    have hx' : φ x = h * φ (γ⁻¹ x) * h⁻¹ := by
      simpa using hx
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc
      φ (γ⁻¹ x) = h⁻¹ * (h * φ (γ⁻¹ x) * h⁻¹) * h := by group
      _ = h⁻¹ * φ x * h := by rw [← hx']
      _ = h⁻¹ * φ x * h⁻¹⁻¹ := by group
  · rintro hsm
    rw [ConjugacyClass.smul_conjugacyClass, MonoidHom.mulAut_smul_def, conjugacyClass_eq_iff]
      at hsm
    obtain ⟨h, hh⟩ := hsm
    refine ⟨h⁻¹, ?_⟩
    refine MonoidHom.ext fun x => ?_
    have hx := DFunLike.congr_fun hh (γ x)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
    have hx' : φ x = h * φ (γ x) * h⁻¹ := by
      simpa using hx
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc
      φ (γ x) = h⁻¹ * (h * φ (γ x) * h⁻¹) * h := by group
      _ = h⁻¹ * φ x * h := by rw [← hx']
      _ = h⁻¹ * φ x * h⁻¹⁻¹ := by group

/-- **The Prym stabilizer is the stabilizer of the conjugacy class under the pure action.** An
automorphism `γ` lies in `prymStabilizer φ` exactly when it is pure and fixes
`φ.conjugacyClass`. -/
theorem mem_prymStabilizer_iff_smul (γ : MulAut (Orientable g n)) :
    γ ∈ prymStabilizer φ ↔
      γ ∈ pureMappingClassAut g n ∧ γ • φ.conjugacyClass = φ.conjugacyClass := by
  rw [mem_prymStabilizer_iff]
  constructor
  · rintro ⟨hpure, hconj⟩
    exact ⟨hpure, smul_conjugacyClass_eq_iff.mp (mem_conjClassStabilizer_iff.mpr hconj)⟩
  · rintro ⟨hpure, hsm⟩
    exact ⟨hpure, mem_conjClassStabilizer_iff.mp (smul_conjugacyClass_eq_iff.mpr hsm)⟩

/-- **The Prym stabilizer as a mapped stabilizer.** The stabilizer of `φ.conjugacyClass` in the
pure mapping class group, mapped into `MulAut (Orientable g n)`, is `prymStabilizer φ`. -/
theorem prymStabilizer_eq_map_stabilizer :
    prymStabilizer φ =
      (MulAction.stabilizer (pureMappingClassAut g n) φ.conjugacyClass).map
        (pureMappingClassAut g n).subtype := by
  ext γ
  rw [mem_prymStabilizer_iff_smul, Subgroup.mem_map]
  constructor
  · rintro ⟨hpure, hsm⟩
    refine ⟨⟨γ, hpure⟩, ?_, rfl⟩
    rw [MulAction.mem_stabilizer_iff]
    exact hsm
  · rintro ⟨x, hx, hxval⟩
    rw [MulAction.mem_stabilizer_iff] at hx
    rw [← hxval]
    exact ⟨x.property, by simpa [Subgroup.smul_def] using hx⟩

/-- **Closed surfaces.** Without peripheral elements the pure mapping class group is the whole
automorphism group, so the Prym stabilizer is the full conjugacy-class stabilizer. -/
theorem prymStabilizer_zero (φ : Orientable g 0 →* H) :
    prymStabilizer φ = φ.conjClassStabilizer := by
  ext γ
  rw [mem_prymStabilizer_iff, MonoidHom.mem_conjClassStabilizer_iff]
  simp [pureMappingClassAut_zero]

end TauCeti.SurfaceGroup.Orientable
