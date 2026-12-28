/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.Character
public import Mathlib.GroupTheory.Divisible
import TauCeti.Algebra.Group.Hom.TwistedNorm.Commute
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Fixed representatives in the coset of a normalizing point

Let `φ : D(X) → G` be a closed immersion of a diagonalizable group with coordinate map `π`, and let
`f` be a rational point of `G` normalizing `D(X)` and acting on `X` by an automorphism of finite
order. The main example is the dual maximal torus of an L-group, with `f` the image of Frobenius.
Conjugation by a torus point `φ(y)` preserves the coset of the points `φ(t) f`, and changes `t` by
the factor `y · (f y f⁻¹)⁻¹`. When `X` is torsion-free and the units of the base are divisible, this
suffices to make `φ(t)` commute with `f`: if `t₀ = δ ^ m`, where `f ^ m` acts trivially on `X`, then
`t₀` can be replaced by the twisted norm of `δ`.

## Main results

* `BialgHom.exists_conj_mapDomain_mul_eq`: every point `φ(t₀) f` is conjugate under the torus to
  some `φ(t) f` with `φ(t)` commuting with `f`.

## References

* A. Borel, *Automorphic L-functions*, §6, for representatives of semisimple classes in the coset of
  a Frobenius.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup WithConv

namespace BialgHom

variable {R H X : Type*} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] [CommRing H]
  [HopfAlgebra R H] [CommGroup X]

/-- **Fixed representatives in the coset of a normalizing point.** Let `f` be a normalizing point
whose action on `X` has finite order, such as the image of Frobenius. If `X` is torsion-free and
`Rˣ` is divisible, for instance when `R` is an algebraically closed field, then every point
`φ(t₀) f` is conjugate by a torus point to some `φ(t) f` with `φ(t)` commuting with `f`. -/
theorem exists_conj_mapDomain_mul_eq [IsMulTorsionFree X] [IsRootableBy Rˣ ℕ]
    (π : H →ₐc[R] MonoidAlgebra R X) (hπ : Function.Surjective π)
    (f : normalizerPoints π hπ) {m : ℕ} (hm : m ≠ 0) (hf : normalizerCharacterHom π hπ f ^ m = 1)
    (t₀ : WithConv (MonoidAlgebra R X →ₐ[R] R)) :
    ∃ y t : WithConv (MonoidAlgebra R X →ₐ[R] R),
      Commute (mapDomain π t) f ∧
        mapDomain π y * (mapDomain π t₀ * f) * (mapDomain π y)⁻¹ = mapDomain π t * f := by
  -- `P` sends a character to the torus point it defines, and conjugation by `f` acts through `τ`.
  let P : (X →* Rˣ) →* WithConv (H →ₐ[R] R) :=
    (mapDomain π).comp (pointsMulEquiv (R := R) (A := R) (G := X)).symm.toMonoidHom
  let w : X →* X := (normalizerCharacterHom π hπ f⁻¹).toMonoidHom
  let τ : (X →* Rˣ) →* (X →* Rˣ) := MonoidHom.compHom' w
  have hP_apply (χ : X →* Rˣ) : P χ = mapDomain π (toConv (point χ)) := by simp [P]
  have hτ_apply (χ : X →* Rˣ) : τ χ = χ.comp w := by ext; simp [τ]
  have hP (χ : X →* Rˣ) : (f : WithConv (H →ₐ[R] R)) * P χ * (f : WithConv (H →ₐ[R] R))⁻¹ =
      P (τ χ) := by
    simpa only [hP_apply, hτ_apply, ofConv_toConv, charOfPoint_point, Subgroup.coe_inv, inv_inv]
      using inv_mul_mapDomain_mul π hπ f⁻¹ (toConv (point χ))
  have hw : normalizerCharacterHom π hπ f⁻¹ ^ m = 1 := by
    rw [map_inv, inv_pow, hf, inv_one]
  have hτ (n : ℕ) (χ : X →* Rˣ) (x : X) :
      (⇑τ)^[n] χ x = χ ((normalizerCharacterHom π hπ f⁻¹ ^ n) x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih => simp [Function.iterate_succ_apply', hτ_apply, ih, pow_succ, w]
  obtain ⟨δ, hδ⟩ := (charOfPoint t₀.ofConv).exists_pow_eq_of_isRootableBy hm
  obtain ⟨y, hy⟩ := τ.exists_mul_pow_mul_inv_apply_eq_twistedNorm m δ
  have hfix : τ (τ.twistedNorm m δ) = τ.twistedNorm m δ :=
    τ.apply_twistedNorm_eq_self (MonoidHom.ext fun x ↦ by rw [hτ, hw, MulAut.one_apply])
      fun i _ ↦ mul_comm δ ((⇑τ)^[i] δ)
  have ht₀ : mapDomain π t₀ = P (δ ^ m) := by rw [hδ, hP_apply, point_charOfPoint, toConv_ofConv]
  refine ⟨toConv (point y), toConv (point (τ.twistedNorm m δ)), ?_, ?_⟩
  · rw [← hP_apply, commute_iff_eq, eq_comm, ← mul_inv_eq_iff_eq_mul, hP, hfix]
  · -- Both sides are words in `P y`, `P (δ ^ m)` and `f`.
    simp only [← hP_apply, ht₀, ← hy, map_mul P, map_inv P, ← hP]
    group

end BialgHom
