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
automorphism: inertia at a prime of multiplicative reduction acts on `T_ℓ E` with
`(σ - 1) ^ 2 = 0`, so an inertia element witnesses (Im) exactly when it is residually nontrivial.

## Main results

* `WeierstrassCurve.range_tateModuleGaloisRepresentation_sub_one_le_iff`: `σ - 1` maps `T_ℓ E`
  into the maximal ideal times `T_ℓ E` exactly when `σ` acts trivially on `E[ℓ]`.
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
theorem range_tateModuleGaloisRepresentation_sub_one_le_iff (hℓ : (ℓ : K) ≠ 0)
    {σ : K ≃ₐ[F] K} :
    LinearMap.range (W.tateModuleGaloisRepresentation ℓ σ - 1) ≤
        IsLocalRing.maximalIdeal ℤ_[ℓ] • ⊤ ↔
      W.torsionGaloisRepresentation K ℓ σ = 1 := by
  -- `𝔪 T_ℓ E = ℓ T_ℓ E` is the kernel of the projection to `E[ℓ]`.
  have hmem (z : TateModule ℓ (W⁄K).toAffine.Point) :
      z ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] • (⊤ : Submodule ℤ_[ℓ] _) ↔
        TateModule.proj 1 z = 0 := by
    rw [PadicInt.maximalIdeal_eq_span_p, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists, TateModule.proj_eq_zero_iff]
    simp [Nat.cast_smul_eq_nsmul, eq_comm]
  have hproj (x : TateModule ℓ (W⁄K).toAffine.Point) :
      (TateModule.proj 1 ((W.tateModuleGaloisRepresentation ℓ σ - 1) x) :
          (W⁄K).toAffine.Point) =
        Affine.Point.map σ.toAlgHom (TateModule.proj 1 x : (W⁄K).toAffine.Point) -
          (TateModule.proj 1 x : (W⁄K).toAffine.Point) := by
    rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, AddSubgroupClass.coe_sub,
      coe_proj_tateModuleGaloisRepresentation]
  rw [torsionGaloisRepresentation_eq_one_iff]
  constructor
  · intro h P hP
    -- The count of `E[ℓ ^ n]` is stated with the classical decidable equality on `K`.
    have hcard (n : ℕ) :
        Nat.card (TateModuleLevel ℓ (W⁄K).toAffine.Point n) = (ℓ ^ n) ^ 2 := by
      convert (W⁄K).natCard_tateModuleLevel hℓ n
    -- Every point of `E[ℓ]` is the first component of a point of `T_ℓ E`.
    obtain ⟨x, hx⟩ := TateModule.proj_surjective
      (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : ℓ.Prime).ne_zero hcard) 1
      ⟨P, AddSubgroup.torsionBy.nsmul_iff.2 (by rwa [pow_one])⟩
    have h0 := congrArg Subtype.val ((hmem _).1 (h ⟨x, rfl⟩))
    rwa [hproj, hx, ZeroMemClass.coe_zero, sub_eq_zero] at h0
  · rintro h _ ⟨x, rfl⟩
    refine (hmem _).2 (Subtype.ext ?_)
    rw [hproj, ZeroMemClass.coe_zero, sub_eq_zero]
    exact h _ (by simpa using AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj 1 x).property)

/-- **Rank-one coinvariants of a unipotent automorphism.** Over a separably closed field in which
`ℓ` is invertible, an automorphism `σ` with `(σ - 1) ^ 2 = 0` on `T_ℓ E` has coinvariants
`T_ℓ E / (σ - 1) T_ℓ E` free of rank one over `ℤ_ℓ` exactly when it acts nontrivially on
`E[ℓ]`. -/
theorem hasRankOneCoinvariants_tateModuleGaloisRepresentation_iff (hℓ : (ℓ : K) ≠ 0)
    {σ : K ≃ₐ[F] K} (hsq : (W.tateModuleGaloisRepresentation ℓ σ - 1) ^ 2 = 0) :
    Module.End.HasRankOneCoinvariants (W.tateModuleGaloisRepresentation ℓ σ) ↔
      W.torsionGaloisRepresentation K ℓ σ ≠ 1 := by
  rw [Ne, ← range_tateModuleGaloisRepresentation_sub_one_le_iff hℓ]
  -- The rank of `T_ℓ E` is stated with the classical decidable equality on `K`.
  obtain rfl : ‹DecidableEq K› = fun _ _ ↦ Classical.propDecidable _ := Subsingleton.elim _ _
  have := (W⁄K).free_tateModule hℓ
  exact Module.End.hasRankOneCoinvariants_iff_not_range_sub_one_le
    ((W⁄K).finrank_tateModule hℓ) hsq

end WeierstrassCurve
