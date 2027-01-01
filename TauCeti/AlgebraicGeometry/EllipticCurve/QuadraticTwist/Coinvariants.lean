/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.TateModule
public import TauCeti.LinearAlgebra.End.Coinvariants
import Mathlib.FieldTheory.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Determinant
import TauCeti.LinearAlgebra.End.Coinvariants.Determinant
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Rank-one Tate-module coinvariants of quadratic twists

At an odd prime, existence of a cyclotomic-kernel element with free rank-one coinvariants
on the integral Tate module is invariant under quadratic twist. A witness with nontrivial
quadratic character can be squared without changing its integral coinvariant module.

## References

* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures
  for GL₂*, Theorem 1.1.2(b) and its proof, p. 12.
-/

public section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

/-- At an odd prime, a quadratic twist has a cyclotomic-kernel element with free rank-one
coinvariants on its integral Tate module exactly when the original curve does. -/
theorem exists_hasRankOneCoinvariants_tateModuleGaloisRepresentation_quadraticTwist_iff
    {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L]
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L] [Algebra K M]
    [DecidableEq M] [IsSepClosed M]
    (W : WeierstrassCurve K) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : M) ≠ 0) (hodd : ℓ ≠ 2) :
    (∃ σ : M ≃ₐ[K] M, cyclotomicCharacter M ℓ σ.toRingEquiv = 1 ∧
      Module.End.HasRankOneCoinvariants ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ σ)) ↔
    (∃ σ : M ≃ₐ[K] M, cyclotomicCharacter M ℓ σ.toRingEquiv = 1 ∧
      Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ σ)) := by
  -- The finite free Tate module API uses classical decidable equality on the extension.
  obtain rfl : ‹DecidableEq M› = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  classical
  let i : L →ₐ[K] M := IsSepClosed.lift
  let : Algebra L M := i.toRingHom.toAlgebra
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun x ↦ (i.commutes x).symm
  let c : (M ≃ₐ[K] M) →* ℤ_[ℓ]ˣ :=
    (cyclotomicCharacter M ℓ).comp
      { toFun := AlgEquiv.toRingEquiv
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl }
  let q : (M ≃ₐ[K] M) →* ℤˣ :=
    (Algebra.IsQuadraticExtension.quadraticCharacter K L).comp (AlgEquiv.restrictNormalHom L)
  have h2 : IsUnit (2 : ℤ_[ℓ]) := by
    apply PadicInt.isUnit_natCast_iff.mpr
    exact fun h ↦ hodd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left
      (Fact.out : ℓ.Prime).ne_one)
  have improve (V : WeierstrassCurve K) [V.IsElliptic] {σ : M ≃ₐ[K] M}
      (hc : c σ = 1)
      (hσ : Module.End.HasRankOneCoinvariants (V.tateModuleGaloisRepresentation ℓ σ)) :
      ∃ τ : M ≃ₐ[K] M, c τ = 1 ∧ q τ = 1 ∧
        Module.End.HasRankOneCoinvariants (V.tateModuleGaloisRepresentation ℓ τ) := by
    by_cases hq : q σ = 1
    · exact ⟨σ, hc, hq, hσ⟩
    have hneg : q σ = -1 := (Int.units_eq_one_or (q σ)).resolve_left hq
    refine ⟨σ ^ 2, by rw [map_pow, hc, one_pow], by rw [map_pow, hneg]; simp, ?_⟩
    have := (V⁄M).free_tateModule hℓ
    have hc' : cyclotomicCharacter M ℓ σ.toRingEquiv = 1 := hc
    have hd : LinearMap.det (V.tateModuleGaloisRepresentation ℓ σ) = 1 := by
      rw [det_tateModuleGaloisRepresentation hℓ, hc', Units.val_one]
    rw [map_pow]
    exact hσ.pow_two ((V⁄M).finrank_tateModule hℓ) hd h2
  have transfer {τ : M ≃ₐ[K] M} (hq : q τ = 1) :
      Module.End.HasRankOneCoinvariants ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ τ) ↔
      Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ τ) := by
    apply Module.End.hasRankOneCoinvariants_congr_iff (W.quadraticTwistTateModuleEquiv L M ℓ)
    apply LinearMap.ext
    intro x
    have hq' : Algebra.IsQuadraticExtension.quadraticCharacter K L (τ.restrictNormal L) = 1 := hq
    simpa only [hq', Units.val_one, one_zsmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using
      W.quadraticTwistTateModuleEquiv_galois L M ℓ τ x
  constructor
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨τ, hτ, hq, hτ'⟩ := improve (W.quadraticTwist L) hχ hσ
    exact ⟨τ, hτ, (transfer hq).mp hτ'⟩
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨τ, hτ, hq, hτ'⟩ := improve W hχ hσ
    exact ⟨τ, hτ, (transfer hq).mpr hτ'⟩

end WeierstrassCurve
