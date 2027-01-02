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

At an odd prime `ℓ` invertible in a separably closed extension `M` of `K`, the existence
of an automorphism of `M` over `K` in the cyclotomic kernel with free rank-one coinvariants
on the integral Tate module of an elliptic curve is invariant under separable quadratic twist.
For such an automorphism the action minus the identity is square-zero. When its quadratic
character is nontrivial, squaring makes the character trivial and preserves the coinvariants
condition because two is invertible. The integral twist equivalence intertwines these actions.

## References

* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures
  for GL₂*, Theorem 1.1.2(b) and its proof, p. 12.
-/

public section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

/-- Let `ℓ` be an odd prime invertible in a separably closed extension `M` of `K` with decidable
equality. For an elliptic curve `W` and its separable quadratic twist by `L/K`, there exists a
`K`-automorphism of `M` in the cyclotomic kernel whose action on the integral Tate module has
free rank-one coinvariants for the twist exactly when such an automorphism exists for `W`. -/
theorem exists_cyclotomicCharacter_eq_one_and_hasRankOneCoinvariants_quadraticTwist_iff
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
    (cyclotomicCharacter M ℓ).comp (MulSemiringAction.toRingAut (M ≃ₐ[K] M) M)
  let q : (M ≃ₐ[K] M) →* ℤˣ :=
    (Algebra.IsQuadraticExtension.quadraticCharacter K L).comp (AlgEquiv.restrictNormalHom L)
  -- These formulas connect the two composed homomorphisms to the pointwise characters.
  have hc_apply (σ : M ≃ₐ[K] M) : c σ = cyclotomicCharacter M ℓ σ.toRingEquiv := by
    simp only [c, MonoidHom.comp_apply, MulSemiringAction.toRingAut_apply,
      MulSemiringAction.toRingEquiv_algEquiv]
  have hq_apply (σ : M ≃ₐ[K] M) :
      q σ = Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) := by
    simp only [q, MonoidHom.comp_apply, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal]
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
    rw [hc_apply] at hc
    have hd : LinearMap.det (V.tateModuleGaloisRepresentation ℓ σ) = 1 := by
      rw [det_tateModuleGaloisRepresentation hℓ, hc, Units.val_one]
    rw [map_pow]
    exact (Module.End.hasRankOneCoinvariants_pow_iff
      (V.tateModuleGaloisRepresentation ℓ σ) (n := 2)
      ⟨2, hσ.sub_one_sq_eq_zero ((V⁄M).finrank_tateModule hℓ) hd⟩
      (PadicInt.isUnit_two hodd)).2 hσ
  have transfer {τ : M ≃ₐ[K] M} (hq : q τ = 1) :
      Module.End.HasRankOneCoinvariants ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ τ) ↔
      Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ τ) := by
    apply Module.End.hasRankOneCoinvariants_congr_iff (W.quadraticTwistTateModuleEquiv L M ℓ)
    apply LinearMap.ext
    intro x
    rw [hq_apply] at hq
    simpa only [hq, Units.val_one, one_zsmul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] using
      W.quadraticTwistTateModuleEquiv_galois L M ℓ τ x
  constructor
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨τ, hτ, hq, hτ'⟩ := improve (W.quadraticTwist L) (by rwa [hc_apply]) hσ
    exact ⟨τ, hc_apply τ ▸ hτ, (transfer hq).mp hτ'⟩
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨τ, hτ, hq, hτ'⟩ := improve W (by rwa [hc_apply]) hσ
    exact ⟨τ, hc_apply τ ▸ hτ, (transfer hq).mpr hτ'⟩

end WeierstrassCurve
