/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.RepresentationTheory.CharacterTable.GL2.PrincipalSeries.Basic
public import TauCeti.RepresentationTheory.Smooth.GL2.PrincipalSeries
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal.SmoothCharacter

/-!
# Examples of irreducible principal series of `GL₂` over a local field

The criterion `TauCeti.SmoothRep.isIrreducible_normalizedParabolicIndGL_fin_two_iff` applies to the
character `χ₁ ⊗ χ₂` of the diagonal matrices for all smooth characters `χ₁` and `χ₂` of `Fˣ`. The
representations `I(1, 1)` and `I(χ, χ)` are irreducible. The local field may have any
characteristic.
-/

public section

open Matrix ValuativeRel TauCeti TauCeti.SmoothRep

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r : ℂˣ} (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])

include hr in
/-- The criterion for the character `χ₁ ⊗ χ₂` of the diagonal matrices, for smooth characters `χ₁`
and `χ₂` of `Fˣ`. It is the restriction of `GL2Borel.linearChar χ₁ χ₂`. -/
example {χ₁ χ₂ : Fˣ →* ℂˣ} (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    have hT : leviSubgroup (id : Fin 2 → Fin 2) F ≤ GL2Borel F :=
      leviSubgroup_le_blockTriangularGroup.trans
        (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le
    ∃ hχ : IsSmoothCharacter ((GL2Borel.linearChar χ₁ χ₂).comp (Subgroup.inclusion hT)),
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible ↔
        χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ) ∧
          χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹ := by
  intro hT
  have h (a d : Fˣ) (ht : GL2Borel.mk a d 0 ∈ leviSubgroup (id : Fin 2 → Fin 2) F) :
      (GL2Borel.linearChar χ₁ χ₂).comp (Subgroup.inclusion hT) ⟨_, ht⟩ = χ₁ a * χ₂ d :=
    (GL2Borel.linearChar_apply χ₁ χ₂ _).trans <|
      congrArg (fun p ↦ χ₁ p.fst * χ₂ p.snd) (GL2Borel.diag_mk a d 0)
  exact ⟨(isSmoothCharacter_leviSubgroup_fin_two_iff h).2 ⟨h₁, h₂⟩,
    isIrreducible_normalizedParabolicIndGL_fin_two_iff _ hr h⟩

include hr in
/-- The unramified principal series `I(1, 1)` is irreducible. -/
example : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj
    (isSmoothCharacter_one (G := leviSubgroup (id : Fin 2 → Fin 2) F)
      (A := ℂ)).smoothRep).obj.ρ.IsIrreducible :=
  isIrreducible_normalizedParabolicIndGL_fin_two_of_norm_eq (χ₁ := 1) (χ₂ := 1) _ hr
    (fun _ _ _ ↦ (mul_one 1).symm) fun _ ↦ rfl

include hr in
/-- For a smooth character `χ` of `Fˣ` the principal series `I(χ, χ)` is irreducible. -/
example {χ : Fˣ →* ℂˣ} (hχ : IsSmoothCharacter χ) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj
      ((hχ.comp GeneralLinearGroup.continuous_det).comp
        (continuous_subtypeVal (p := (· ∈ leviSubgroup (id : Fin 2 → Fin 2) F)))
          (f := (leviSubgroup id F).subtype)).smoothRep).obj.ρ.IsIrreducible :=
  isIrreducible_normalizedParabolicIndGL_fin_two_of_norm_eq (χ₁ := χ) (χ₂ := χ) _ hr
    (fun a d _ ↦ (congrArg χ (GL2Borel.det_mk a d 0)).trans (map_mul χ a d)) fun _ ↦ rfl
