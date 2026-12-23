/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Faithful
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow

/-!
# Quasi-unipotence of a point that is conjugate to a proper power

Let `g` and `s` be points of an affine group of finite type with `s * g * s⁻¹ = g ^ q` and `1 < q`.
Then a positive power of `g` is unipotent. In the application `s` is the image of a Frobenius
element and `g` is the image of a generator of tame inertia. This is the algebraic step of the local
monodromy theorem of Grothendieck, for affine groups in place of `GLₙ`.

## Main results

* `TauCeti.HopfAlgebra.exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow`: a positive power of
  `g`, with exponent prime to `q`, is unipotent.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open WithConv

universe u

namespace TauCeti.HopfAlgebra

variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  [Field K] [Algebra k K]

/-- The case of a perfect field of `exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow`: one
faithful finite-dimensional representation detects unipotent points. -/
private theorem exists_pos_isUnipotentPoint_pow_of_perfectField [PerfectField K]
    {g s : WithConv (H →ₐ[k] K)} {q : ℕ} (hq : 1 < q) (h : s * g * s⁻¹ = g ^ q) :
    ∃ m : ℕ, 0 < m ∧ q.Coprime m ∧ IsUnipotentPoint (g ^ m) := by
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let ρ := Comodule.pointsRepresentation (R := k) (H := H) (A := K) M
  have hinj (x : WithConv (H →ₐ[k] K)) : Function.Injective (ρ x) :=
    Function.LeftInverse.injective (g := ρ x⁻¹) fun v ↦ by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  have hrel : ρ g * ρ s⁻¹ = ρ s⁻¹ * ρ g ^ q := by
    rw [← map_pow, ← map_mul, ← map_mul, ← h]
    congr 1
    group
  obtain ⟨m, hm, hcop, hu⟩ := Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow
    (ρ g) hq hrel (hinj _) (hinj _)
  refine ⟨m, hm, hcop, (isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful M hM _).2 ?_⟩
  rw [LinearMap.GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff, Comodule.pointsAction_toLinearMap]
  rwa [← map_pow, Comodule.pointsRepresentation_apply] at hu

/-- **Quasi-unipotence.** If a point `g` of an affine group of finite type is conjugate to `g ^ q`
for some `1 < q`, then `g ^ m` is unipotent for some positive `m` prime to `q`. -/
theorem exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow {g s : WithConv (H →ₐ[k] K)} {q : ℕ}
    (hq : 1 < q) (h : s * g * s⁻¹ = g ^ q) :
    ∃ m : ℕ, 0 < m ∧ q.Coprime m ∧ IsUnipotentPoint (g ^ m) := by
  let i : K →ₐ[k] AlgebraicClosure K := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  obtain ⟨m, hm, hcop, hu⟩ := exists_pos_isUnipotentPoint_pow_of_perfectField
    (g := AlgHom.mapValue i g) (s := AlgHom.mapValue i s) hq
    (by rw [← map_inv, ← map_mul, ← map_mul, h, map_pow])
  rw [← map_pow] at hu
  exact ⟨m, hm, hcop, (isUnipotentPoint_mapValue_iff_of_injective _ i i.injective).1 hu⟩

end TauCeti.HopfAlgebra
