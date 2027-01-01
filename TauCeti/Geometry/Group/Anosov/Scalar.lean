/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Geometry.Group.Anosov

/-!
# Scalar twists preserve `k`-Anosov representations

Twisting a matrix representation `ρ : Γ →* GL_n(𝕜)` by a character `η : Γ →* 𝕜ˣ` multiplies
`ρ γ` by the scalar matrix `η γ`. Since scalar matrices are central and only rescale all singular
values by the same positive factor, the logarithmic singular-value gaps are unchanged. Therefore
the `k`-Anosov property is invariant under scalar twists. This is the kernel part of the
`PGL_d` invariance of the Anosov property: two lifts of the same projective representation differ
by a character.

## Main definitions

* `TauCeti.Group.Generators.scalarTwist`: the twist `γ ↦ scalar (η γ) * ρ γ`.

## Main results

* `TauCeti.Group.Generators.singularValueGap_scalarTwist`: the gap at every `k` is unchanged by
  scalar twisting.
* `TauCeti.Group.Generators.isKAnosov_iff_scalarTwist`: `k`-Anosov is invariant under scalar
  twisting.
-/

public section

noncomputable section

namespace Group.Generators

open Matrix Matrix.GeneralLinearGroup

variable {𝕜 n Γ ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Group Γ]

/-- The **scalar twist** of a matrix representation `ρ : Γ →* GL_n(𝕜)` by a character
`η : Γ →* 𝕜ˣ`: the representation sending `γ` to the scalar matrix `η γ` times `ρ γ`. -/
def scalarTwist (η : Γ →* 𝕜ˣ) (ρ : Γ →* GL n 𝕜) : Γ →* GL n 𝕜 :=
  (((GeneralLinearGroup.scalar n).comp η).noncommCoprod ρ fun _ _ =>
    GeneralLinearGroup.scalar_commute _ _).comp ((MonoidHom.id Γ).prod (MonoidHom.id Γ))

/-- The scalar twist at `γ` is the scalar matrix `η γ` times `ρ γ`. -/
@[simp]
theorem scalarTwist_apply (η : Γ →* 𝕜ˣ) (ρ : Γ →* GL n 𝕜) (γ : Γ) :
    scalarTwist η ρ γ = GeneralLinearGroup.scalar n (η γ) * ρ γ :=
  (rfl)

/-- The matrix of a scalar twist is the matrix of `ρ γ` scaled by `η γ`. -/
theorem coe_scalarTwist_apply (η : Γ →* 𝕜ˣ) (ρ : Γ →* GL n 𝕜) (γ : Γ) :
    (scalarTwist η ρ γ : Matrix n n 𝕜) = (η γ : 𝕜) • (ρ γ : Matrix n n 𝕜) := by
  rw [scalarTwist_apply, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.smul_eq_diagonal_mul]

/-- A scalar matrix multiplies every singular value by `‖η γ‖`. -/
private theorem singularValues_scalar_mul (u : 𝕜ˣ) (g : GL n 𝕜) :
    (toEuclideanLin ((GeneralLinearGroup.scalar n u * g : GL n 𝕜) :
      Matrix n n 𝕜)).singularValues =
      fun i ↦ ‖(u : 𝕜)‖ * (toEuclideanLin (g : Matrix n n 𝕜)).singularValues i := by
  have hmat : ((GeneralLinearGroup.scalar n u * g : GL n 𝕜) : Matrix n n 𝕜) =
      (u : 𝕜) • (g : Matrix n n 𝕜) := by
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.smul_eq_diagonal_mul]
  rw [hmat]
  have hlin : toEuclideanLin ((u : 𝕜) • (g : Matrix n n 𝕜)) =
      (u : 𝕜) • toEuclideanLin (g : Matrix n n 𝕜) :=
    map_smul _ _ _
  rw [hlin, LinearMap.singularValues_smul]
  ext i
  rfl

/-- Scalar multiplication of an invertible matrix does not change any singular-value gap. -/
theorem singularValueGap_scalar_mul (u : 𝕜ˣ) (g : GL n 𝕜) (k : ℕ) :
    singularValueGap k (GeneralLinearGroup.scalar n u * g) = singularValueGap k g := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · simp
  · by_cases hklt : k < Fintype.card n
    · rw [singularValueGap_eq_log_sub_log hklt, singularValueGap_eq_log_sub_log hklt]
      have hsv := singularValues_scalar_mul u g
      have hu : 0 < ‖(u : 𝕜)‖ := norm_pos_iff.mpr (Units.ne_zero u)
      have h1pos : 0 < (toEuclideanLin (g : Matrix n n 𝕜)).singularValues (k - 1) :=
        singularValues_toEuclideanLin_pos g.det_ne_zero ((Nat.sub_le k 1).trans_lt hklt)
      have h2pos : 0 < (toEuclideanLin (g : Matrix n n 𝕜)).singularValues k :=
        singularValues_toEuclideanLin_pos g.det_ne_zero hklt
      rw [congrFun hsv (k - 1), congrFun hsv k,
        Real.log_mul hu.ne' h1pos.ne', Real.log_mul hu.ne' h2pos.ne']
      ring
    · have hcard : Fintype.card n ≤ k := le_of_not_gt hklt
      simp only [singularValueGap_of_card_le hcard]

/-- The singular-value gap is unchanged by scalar twisting. -/
@[simp]
theorem singularValueGap_scalarTwist (η : Γ →* 𝕜ˣ) (ρ : Γ →* GL n 𝕜) (γ : Γ) (k : ℕ) :
    singularValueGap k (scalarTwist η ρ γ) = singularValueGap k (ρ γ) := by
  rw [scalarTwist_apply]
  exact singularValueGap_scalar_mul (η γ) (ρ γ) k

/-- **Scalar twists preserve `k`-Anosov representations**: a representation is `k`-Anosov if and
only if its twist by any character is. -/
theorem isKAnosov_iff_scalarTwist (S : Group.Generators Γ ι) (η : Γ →* 𝕜ˣ)
    (ρ : Γ →* GL n 𝕜) (k : ℕ) :
    S.IsKAnosov k (scalarTwist η ρ) ↔ S.IsKAnosov k ρ := by
  constructor
  · intro h
    obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    simpa only [singularValueGap_scalarTwist] using hle γ
  · intro h
    obtain ⟨c, hc, C, hC, hle⟩ := isKAnosov_iff.1 h
    refine isKAnosov_iff.2 ⟨c, hc, C, hC, fun γ ↦ ?_⟩
    simpa only [singularValueGap_scalarTwist] using hle γ

end Group.Generators

end

end
