/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.RankOne
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Classical congruence subgroups as genus-one symplectic levels

The homomorphism `Matrix.SpecialLinearGroup.toGSp` embeds `SL₂(R)` into the genus-one
symplectic similitude group, in the coordinate order `(left, right) = (0, 1)`. Its multiplier
is one. Pulling the three similitude congruence subgroups back to `SL₂(ℤ)` recovers Mathlib's
classical `Γ(N)`, `Γ₁(N)` and `Γ₀(N)`.

The comparison holds after any change of coefficients followed by a map to `ZMod N`.
In particular it applies to `ℤ → ℤ_p → ℤ/pᵐ`, including `m = 0`. The multiplier-one condition
in the similitude `Γ₀` becomes automatic on `SL₂`; it must be retained for general `GL₂`.

## References

* P. Scholze, *On torsion in the cohomology of locally symmetric varieties* (2015), §3.1,
  Definition 3.1.1: symplectic similitude level groups.
-/

public section

open Matrix

namespace TauCeti.GSp

variable {R : Type*} [CommRing R] (N : ℕ) (f : R →+* ZMod N)

/-- Pulling a genus-one principal level back to `SL₂(ℤ)` recovers the classical principal
congruence subgroup, independently of the intermediate coefficient ring. -/
@[simp]
theorem Gamma_comap_toGSp_map_intCast :
    (Gamma (Fin 1) f).comap
      (SpecialLinearGroup.toGSp.comp (SpecialLinearGroup.map (Int.castRingHom R))) =
        CongruenceSubgroup.Gamma N := by
  ext M
  simp only [Subgroup.mem_comap, MonoidHom.comp_apply, mem_Gamma_iff,
    SpecialLinearGroup.coe_toGSp, ← Matrix.ext_iff]
  simp [Sum.forall, Fin.forall_fin_one, finSumFinEquiv, CongruenceSubgroup.Gamma_mem, and_assoc]

/-- Pulling the genus-one `Γ₁` level back to `SL₂(ℤ)` gives the classical `Γ₁(N)`. -/
@[simp]
theorem Gamma1_comap_toGSp_map_intCast :
    (Gamma1 (Fin 1) f).comap
      (SpecialLinearGroup.toGSp.comp (SpecialLinearGroup.map (Int.castRingHom R))) =
        CongruenceSubgroup.Gamma1 N := by
  ext M
  simp only [Subgroup.mem_comap, MonoidHom.comp_apply, mem_Gamma1_iff,
    SpecialLinearGroup.coe_toGSp, ← Matrix.ext_iff]
  simp [Fin.forall_fin_one, finSumFinEquiv,
    Matrix.toBlocks₁₁, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    CongruenceSubgroup.Gamma1_mem]
  tauto

/-- On `SL₂(ℤ)` the multiplier condition in the similitude `Γ₀` is automatic, and its
pullback is precisely the classical `Γ₀(N)`. -/
@[simp]
theorem Gamma0_comap_toGSp_map_intCast :
    (Gamma0 (Fin 1) f).comap
      (SpecialLinearGroup.toGSp.comp (SpecialLinearGroup.map (Int.castRingHom R))) =
        CongruenceSubgroup.Gamma0 N := by
  ext M
  simp only [Subgroup.mem_comap, MonoidHom.comp_apply, mem_Gamma0_iff,
    SpecialLinearGroup.coe_toGSp, SpecialLinearGroup.multiplier_toGSp,
    ← Matrix.ext_iff]
  simp [Fin.forall_fin_one, finSumFinEquiv,
    Matrix.toBlocks₂₁, CongruenceSubgroup.Gamma0_mem]

end TauCeti.GSp
