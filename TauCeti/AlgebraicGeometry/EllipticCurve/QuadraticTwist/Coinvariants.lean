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
For such an automorphism the action minus the identity is square-zero. Squaring fixes the
quadratic extension and preserves the coinvariants condition because two is invertible.
The integral twist equivalence intertwines the resulting actions.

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
  let r : (M ≃ₐ[K] M) →* (L ≃ₐ[K] L) := AlgEquiv.restrictNormalHom L
  have hc_apply (σ : M ≃ₐ[K] M) : c σ = cyclotomicCharacter M ℓ σ.toRingEquiv := by
    simp only [c, MonoidHom.comp_apply, MulSemiringAction.toRingAut_apply,
      MulSemiringAction.toRingEquiv_algEquiv]
  have improve (V : WeierstrassCurve K) [V.IsElliptic] {σ : M ≃ₐ[K] M}
      (hc : c σ = 1)
      (hσ : Module.End.HasRankOneCoinvariants (V.tateModuleGaloisRepresentation ℓ σ)) :
      c (σ ^ 2) = 1 ∧ σ ^ 2 ∈ r.ker ∧
        Module.End.HasRankOneCoinvariants (V.tateModuleGaloisRepresentation ℓ (σ ^ 2)) := by
    refine ⟨by rw [map_pow, hc, one_pow], ?_, ?_⟩
    · rw [MonoidHom.mem_ker, map_pow, pow_two]
      exact Algebra.IsQuadraticExtension.algEquiv_mul_self K L (r σ)
    have := (V⁄M).free_tateModule hℓ
    rw [hc_apply] at hc
    have hd : LinearMap.det (V.tateModuleGaloisRepresentation ℓ σ) = 1 := by
      rw [det_tateModuleGaloisRepresentation hℓ, hc, Units.val_one]
    rw [map_pow]
    exact (Module.End.hasRankOneCoinvariants_pow_iff
      (V.tateModuleGaloisRepresentation ℓ σ) (n := 2)
      ⟨2, hσ.sub_one_sq_eq_zero ((V⁄M).finrank_tateModule hℓ) hd⟩
      (PadicInt.isUnit_two hodd)).2 hσ
  let e := W.quadraticTwistTateModuleRepresentationEquiv ℓ r.ker fun σ hσ ↦ by
    simpa only [r, MonoidHom.mem_ker, AlgEquiv.restrictNormalHom_apply_eq_restrictNormal] using hσ
  have transfer {τ : M ≃ₐ[K] M} (hτ : τ ∈ r.ker) :
      Module.End.HasRankOneCoinvariants ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ τ) ↔
      Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ τ) :=
    Module.End.hasRankOneCoinvariants_congr_iff e.toLinearEquiv (e.isIntertwining' ⟨τ, hτ⟩)
  constructor
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨hc, hfix, hσ'⟩ := improve (W.quadraticTwist L) (by rwa [hc_apply]) hσ
    exact ⟨σ ^ 2, hc_apply (σ ^ 2) ▸ hc, (transfer hfix).mp hσ'⟩
  · rintro ⟨σ, hχ, hσ⟩
    obtain ⟨hc, hfix, hσ'⟩ := improve W (by rwa [hc_apply]) hσ
    exact ⟨σ ^ 2, hc_apply (σ ^ 2) ▸ hc, (transfer hfix).mpr hσ'⟩

end WeierstrassCurve
