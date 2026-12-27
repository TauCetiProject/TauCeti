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
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow

/-!
# Quasi-unipotence of a point that is conjugate to a proper power

Let `g` and `s` be points, with values in a domain, of an affine group of finite type over a field,
with `s * g * s⁻¹ = g ^ q` and `1 < q`. Then a positive power of `g` is unipotent. In the
application `s` is the image of a Frobenius element and `g` is the image of a generator of tame
inertia. This is the algebraic step of the local monodromy theorem of Grothendieck, for affine
groups in place of `GLₙ`.

The criterion `TauCeti.HopfAlgebra.isQuasiUnipotentPoint_of_mul_mapDomain_eq_pow_mul_of_finiteType`
treats points with values in a commutative `ℚ`-algebra, reduced or not, and a relation that is
twisted by an endomorphism of the group. Here the domain can have positive characteristic, the
exponent is prime to `q`, and the conclusion is `TauCeti.HopfAlgebra.IsUnipotentPoint`, which is a
condition on all finite-dimensional representations.

## Main results

* `TauCeti.HopfAlgebra.exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow`: a positive power of
  `g`, with values in a domain and with exponent prime to `q`, is unipotent.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open WithConv

universe u

namespace TauCeti.HopfAlgebra

variable {k H K : Type u} [Field k] [CommRing H] [_root_.HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing K] [IsDomain K] [Algebra k K]

/-- The case of a perfect field of `exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow`: one
faithful finite-dimensional representation detects unipotent points. -/
private theorem exists_pos_isUnipotentPoint_pow_of_perfectField {K : Type u} [Field K] [Algebra k K]
    [PerfectField K] {g s : WithConv (H →ₐ[k] K)} {q : ℕ} (hq : 1 < q) (h : s * g * s⁻¹ = g ^ q) :
    ∃ m : ℕ, 0 < m ∧ q.Coprime m ∧ IsUnipotentPoint (g ^ m) := by
  obtain ⟨M, hM⟩ := Comodule.exists_isFaithful (k := k) (H := H)
  let ρ := Comodule.pointsRepresentation (R := k) (H := H) (A := K) M
  have hrel : ρ g * ρ s⁻¹ = ρ s⁻¹ * ρ g ^ q :=
    (MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow
      ((congrArg ρ h).trans (map_pow ρ g q))).eq.symm
  obtain ⟨m, hm, hcop, hu⟩ := Module.End.exists_pos_isNilpotent_pow_sub_one_of_mul_eq_mul_pow
    (ρ g) hq hrel (ρ.apply_bijective _).injective
    (ρ.apply_bijective _).injective
  refine ⟨m, hm, hcop, (isUnipotentPoint_iff_isUnipotent_pointsAction_of_isFaithful M hM _).2 ?_⟩
  rw [LinearMap.GeneralLinearGroup.isUnipotent_ofLinearEquiv_iff, Comodule.pointsAction_toLinearMap]
  rwa [← map_pow, Comodule.pointsRepresentation_apply] at hu

/-- **Quasi-unipotence.** If a point `g`, with values in a domain, of an affine group of finite type
over a field is conjugate to `g ^ q` for some `1 < q`, then `g ^ m` is unipotent for some positive
`m` prime to `q`. -/
theorem exists_pos_isUnipotentPoint_pow_of_mul_mul_inv_eq_pow {g s : WithConv (H →ₐ[k] K)} {q : ℕ}
    (hq : 1 < q) (h : s * g * s⁻¹ = g ^ q) :
    ∃ m : ℕ, 0 < m ∧ q.Coprime m ∧ IsUnipotentPoint (g ^ m) := by
  let L := AlgebraicClosure (FractionRing K)
  let i : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have := FaithfulSMul.trans K (FractionRing K) L
  have hi : Function.Injective i := FaithfulSMul.algebraMap_injective K L
  obtain ⟨m, hm, hcop, hu⟩ := exists_pos_isUnipotentPoint_pow_of_perfectField
    (g := AlgHom.mapValue i g) (s := AlgHom.mapValue i s) hq
    (by rw [← map_inv, ← map_mul, ← map_mul, h, map_pow])
  rw [← map_pow] at hu
  exact ⟨m, hm, hcop, (isUnipotentPoint_mapValue_iff_of_injective _ i hi).1 hu⟩

end TauCeti.HopfAlgebra
