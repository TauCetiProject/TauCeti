/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Twist

/-!
# The integral ideal of a norm-one twist

The finite support of a twist determines a squarefree ideal. Its absolute norm is the
product of the residue-field sizes, so the coprimality condition on the twist can be used
when combining its modulus with the fixed part of an integral level.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields.MFoldTwist

variable {L : Type*} [Field L] [NumberField L] [IsCMField L] {M m : ℕ}

/-- The finite modulus of a twist as an ideal, with each prime in the support appearing once. -/
noncomputable def modulusIdeal (ξ : MFoldTwist L M m) : Ideal (𝓞 L) :=
  ∏ w ∈ ξ.modulus, w.asIdeal

/-- The ideal is the product of the primes in the finite support. -/
theorem modulusIdeal_eq_prod (ξ : MFoldTwist L M m) :
    ξ.modulusIdeal = ∏ w ∈ ξ.modulus, w.asIdeal := (rfl)

/-- The norm of the ideal recovers the modulus norm. -/
@[simp] theorem absNorm_modulusIdeal (ξ : MFoldTwist L M m) :
    ξ.modulusIdeal.absNorm = ξ.modulusNorm := by
  rw [modulusIdeal_eq_prod, modulusNorm_def, map_prod]

/-- The twist modulus is nonzero. -/
@[simp] theorem modulusIdeal_ne_bot (ξ : MFoldTwist L M m) : ξ.modulusIdeal ≠ ⊥ := by
  exact mt Ideal.absNorm_eq_zero_iff.mpr (by simpa using ξ.modulusNorm_pos.ne')

/-- The trivial twist introduces no ideal factor. -/
@[simp] theorem modulusIdeal_one : (1 : MFoldTwist L M m).modulusIdeal = 1 := by
  simp [modulusIdeal_eq_prod]

/-- A permitted power retains the same ideal. -/
@[simp] theorem modulusIdeal_pow (ξ : MFoldTwist L M m) (j : ℕ) {k : ℕ}
    (hj : 0 < j) (hjk : j * k ≤ m) : (ξ.pow j hj hjk).modulusIdeal = ξ.modulusIdeal := by
  simp [modulusIdeal_eq_prod]

/-- The modulus ideal is comaximal with any ideal containing the level integer. -/
theorem isCoprime_modulusIdeal_of_natCast_mem (ξ : MFoldTwist L M m) {I : Ideal (𝓞 L)}
    (hI : (M : 𝓞 L) ∈ I) : IsCoprime ξ.modulusIdeal I := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ((Ideal.eq_top_iff_one _).mpr ?_)
  obtain ⟨u, v, huv⟩ := ξ.coprime_modulusNorm_level.isCoprime.map (algebraMap ℤ (𝓞 L))
  have hQ : (ξ.modulusNorm : 𝓞 L) ∈ ξ.modulusIdeal := by
    rw [← absNorm_modulusIdeal]
    exact Ideal.absNorm_mem _
  exact Submodule.mem_sup.mpr ⟨u * ξ.modulusNorm, Ideal.mul_mem_left _ _ hQ,
    v * M, Ideal.mul_mem_left _ _ hI, by simpa only [map_natCast] using huv⟩

end TauCeti.GlobalNumberFields.MFoldTwist
