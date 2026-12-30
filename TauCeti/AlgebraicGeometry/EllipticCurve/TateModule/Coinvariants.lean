/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Galois
public import TauCeti.LinearAlgebra.End.Coinvariants

/-!
# Rank-one coinvariants on the Tate module of an elliptic curve

Let `W` be an elliptic curve over a field `F`, let `K` be a separably closed extension of `F` in
which the prime `ℓ` is invertible, and let `σ` be an `F`-automorphism of `K`. The maximal ideal of
`ℤ_ℓ` times the Tate module `T_ℓ E` is `ℓ T_ℓ E`, the kernel of the projection `T_ℓ E → E[ℓ]`, so
`σ - 1` maps `T_ℓ E` into it exactly when `σ` acts trivially on `E[ℓ]`. Hence, when
`(σ - 1) ^ 2 = 0` on `T_ℓ E`, the coinvariants `T_ℓ E / (σ - 1) T_ℓ E` are free of rank one over
`ℤ_ℓ` exactly when `σ` acts nontrivially on `E[ℓ]`.

This is the image condition (Im) of Burungale, Castella and Skinner, read on a single unipotent
automorphism: inertia at a prime of multiplicative reduction, of residue characteristic different
from `ℓ`, acts on `T_ℓ E` with `(σ - 1) ^ 2 = 0`, so an inertia element witnesses (Im) exactly when
it is residually nontrivial.

## Main results

* `WeierstrassCurve.range_tateModuleGaloisRepresentation_sub_one_le_maximalIdeal_smul_top_iff`:
  `σ - 1` maps `T_ℓ E` into the maximal ideal times `T_ℓ E` exactly when `σ` acts trivially on
  `E[ℓ]`.
* `WeierstrassCurve.hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff`: for `σ` with
  `(σ - 1) ^ 2 = 0` on `T_ℓ E`, free rank-one coinvariants are equivalent to a nontrivial action on
  `E[ℓ]`.

## References

* C. Skinner, *Multiplicative reduction and the cyclotomic main conjecture for GL₂*,
  arXiv:1407.1093, §2.5.
* A. Burungale, F. Castella and C. Skinner, *Base change and Iwasawa main conjectures for GL₂*,
  arXiv:2405.00270, Theorem 1.1.2.
-/

public section

open TauCeti
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] {W : WeierstrassCurve F}
  {ℓ : ℕ} [Fact ℓ.Prime] [IsSepClosed K] [W.IsElliptic]

/-- **Residual triviality on the Tate module.** Over a separably closed field in which `ℓ` is
invertible, `σ - 1` maps `T_ℓ E` into the maximal ideal of `ℤ_ℓ` times `T_ℓ E`, that is into
`ℓ T_ℓ E`, exactly when `σ` acts trivially on `E[ℓ]`. -/
theorem range_tateModuleGaloisRepresentation_sub_one_le_maximalIdeal_smul_top_iff (hℓ : (ℓ : K) ≠ 0)
    {σ : K ≃ₐ[F] K} :
    LinearMap.range (W.tateModuleGaloisRepresentation ℓ σ - 1) ≤
        IsLocalRing.maximalIdeal ℤ_[ℓ] • ⊤ ↔
      W.torsionGaloisRepresentation K ℓ σ = 1 := by
  rw [torsionGaloisRepresentation_eq_one_iff]
  have h := TateModule.range_mapLinearMap_sub_one_le_maximalIdeal_pow_smul_top_iff
    (f := Affine.Point.map (W' := W) σ.toAlgHom) ((W⁄K).tateModule_proj_surjective hℓ 1)
  rw [pow_one, pow_one] at h
  rwa [show W.tateModuleGaloisRepresentation ℓ σ = TateModule.mapLinearMap _ from
    LinearMap.ext fun x ↦ (tateModuleGaloisRepresentation_apply σ x).trans
      (TateModule.mapLinearMap_apply _ x).symm]

/-- **Rank-one coinvariants of a unipotent automorphism.** Over a separably closed field in which
`ℓ` is invertible, an automorphism `σ` with `(σ - 1) ^ 2 = 0` on `T_ℓ E` has coinvariants
`T_ℓ E / (σ - 1) T_ℓ E` free of rank one over `ℤ_ℓ` exactly when it acts nontrivially on
`E[ℓ]`. -/
theorem hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff (hℓ : (ℓ : K) ≠ 0)
    {σ : K ≃ₐ[F] K} (hsq : (W.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0) :
    Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ σ) ↔
      W.torsionGaloisRepresentation K ℓ σ ≠ 1 := by
  rw [Ne, ← range_tateModuleGaloisRepresentation_sub_one_le_maximalIdeal_smul_top_iff hℓ]
  -- The rank of `T_ℓ E` is stated with the classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  have := (W⁄K).free_tateModule hℓ
  exact Module.End.hasRankOneCoinvariants_iff_not_range_sub_one_le_maximalIdeal_smul_top
    ((W⁄K).finrank_tateModule hℓ) hsq

end WeierstrassCurve
