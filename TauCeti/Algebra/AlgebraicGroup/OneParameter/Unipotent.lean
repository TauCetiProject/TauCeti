/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Basic
public import TauCeti.RingTheory.Nilpotent.BinomialPow
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Basic
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Translation
import TauCeti.Algebra.Group.ForwardDiff.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne
import TauCeti.RingTheory.Nilpotent.NewtonPolyPow

/-!
# The one-parameter subgroup through a unipotent point

Let `G` be an affine group over a commutative `ℚ`-algebra `k`, whose coordinate Hopf algebra `H` is
a projective `k`-module; over a field of characteristic zero this is every affine group. For every
unipotent point `u` of `G` there is exactly one homomorphism `c_u : 𝔾ₐ → G` with `c_u(1) = u`. The
group need not be of finite type. The homomorphisms from `𝔾ₐ` are written as bialgebra homomorphisms
`H →ₐc[k] SymmetricAlgebra k k`, in the opposite direction.

Over a field of characteristic zero, on a finite-dimensional representation on which `u` acts by
`U`, the point `c_u(t)` acts by the binomial power `U ^ t = ∑ j, (t choose j) • (U - 1) ^ j`. The
value of `c_u` at a natural number `n` is `u ^ n`, by
`BialgHom.mapDomain_gaPointsMulEquiv_symm_natCast`, and its derivative at `0` is the logarithm of
`u`, by `BialgHom.derivationComp_eq_logPoint`.

## Main declarations

* `TauCeti.HopfAlgebra.IsUnipotentPoint.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq`: the
  existence and uniqueness of `c_u`.
* `TauCeti.HopfAlgebra.oneParameterEquiv`: the homomorphisms `𝔾ₐ → G` are in bijection with the
  unipotent points of `G`, by the value at `1`.
* `TauCeti.HopfAlgebra.forall_isUnipotentPoint_eq_one_iff`: `G` has no unipotent point other than
  `1` exactly when it has no nonzero tangent vector at the identity with locally nilpotent
  left-invariant derivation.
* `TauCeti.Comodule.basePointsRepresentation_mapDomain_gaPointsMulEquiv_symm`: the binomial formula
  for the action of `c_u(t)`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open Polynomial WithConv SymmetricAlgebra TauCeti.AdditiveGroup

namespace TauCeti

universe u v w

variable {k : Type u} {H : Type v}

namespace HopfAlgebra

section OneParameter

variable [CommRing k] [Algebra ℚ k] [CommRing H] [_root_.HopfAlgebra k H] [Module.Projective k H]

/-- **The one-parameter subgroup through a unipotent point.** For a unipotent point `u` of an
affine group over a commutative `ℚ`-algebra, with projective coordinate algebra, exactly one
homomorphism from the additive group has the value `u` at `1`. -/
theorem IsUnipotentPoint.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq
    {u : WithConv (H →ₐ[k] k)} (hu : IsUnipotentPoint u) :
    ∃! φ : H →ₐc[k] SymmetricAlgebra k k,
      BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd (1 : k))) = u := by
  let : Algebra ℚ H := ((algebraMap k H).comp (algebraMap ℚ k)).toAlgebra
  have h : ∀ x, ∃ n : ℕ, (((rightTranslationAlgHom u).toLinearMap - 1) ^ n) x = 0 :=
    isUnipotentPoint_iff_forall_exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero.1 hu
  refine ⟨Bialgebra.expPointBialgHom (logPoint u h)
    (exists_iterate_leftInvariantDerivation_logPoint_eq_zero u h), ?_,
    fun φ hφ ↦ φ.eq_expPointBialgHom_logPoint hφ h⟩
  -- The value at `1` is `exp (log u)`.
  exact (Bialgebra.mapDomain_expPointBialgHom _ _ _).trans <|
    (Bialgebra.expPointAt_one _ _).trans (by rw [expPoint_logPoint, toConv_ofConv])

/-- **Homomorphisms from the additive group correspond to unipotent points** of an affine group
over a commutative `ℚ`-algebra, with projective coordinate algebra, by the value at `1`. The inverse
sends a unipotent point `u` to the one-parameter subgroup `c_u` through `u`. -/
noncomputable def oneParameterEquiv :
    (H →ₐc[k] SymmetricAlgebra k k) ≃ {u : WithConv (H →ₐ[k] k) // IsUnipotentPoint u} :=
  .ofBijective
    (fun φ ↦ ⟨BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd (1 : k))),
      (AdditiveGroup.isUnipotentPoint k _).mapDomain φ⟩)
    ((Function.bijective_iff_existsUnique _).2 fun u ↦ by
      simpa only [Subtype.ext_iff] using
        u.property.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq)

/-- The unipotent point of a homomorphism from the additive group is its value at `1`. -/
@[simp]
theorem coe_oneParameterEquiv_apply (φ : H →ₐc[k] SymmetricAlgebra k k) :
    (oneParameterEquiv φ : WithConv (H →ₐ[k] k)) =
      BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd (1 : k))) :=
  (rfl)

/-- The one-parameter subgroup through a unipotent point `u` has the value `u` at `1`. -/
@[simp↓]
theorem mapDomain_oneParameterEquiv_symm
    (u : {u : WithConv (H →ₐ[k] k) // IsUnipotentPoint u}) :
    BialgHom.mapDomain (oneParameterEquiv.symm u)
      ((gaPointsMulEquiv (R := k)).symm (.ofAdd (1 : k))) = u := by
  rw [← coe_oneParameterEquiv_apply, Equiv.apply_symm_apply]

/-- **Naturality of the one-parameter subgroup**: a homomorphism of affine groups, here a bialgebra
homomorphism `f` in the opposite direction, carries the one-parameter subgroup through `u` to the
one-parameter subgroup through the image of `u`. -/
theorem oneParameterEquiv_symm_comp {H' : Type w} [CommRing H'] [_root_.HopfAlgebra k H']
    [Module.Projective k H'] (f : H' →ₐc[k] H)
    (u : {u : WithConv (H →ₐ[k] k) // IsUnipotentPoint u}) :
    (oneParameterEquiv.symm u).comp f =
      oneParameterEquiv.symm ⟨BialgHom.mapDomain f u, u.property.mapDomain f⟩ := by
  simp only [Equiv.eq_symm_apply, Subtype.ext_iff, coe_oneParameterEquiv_apply,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, mapDomain_oneParameterEquiv_symm]

/-- **Groups without unipotent points.** An affine group over a commutative `ℚ`-algebra, with
projective coordinate algebra, has no unipotent point other than `1` exactly when `0` is the only
tangent vector at the identity whose left-invariant derivation is locally nilpotent. -/
theorem forall_isUnipotentPoint_eq_one_iff :
    (∀ u : WithConv (H →ₐ[k] k), IsUnipotentPoint u → u = 1) ↔
      ∀ d : Derivation k H (Bialgebra.CounitAlgebra k H k),
        (∀ x, ∃ n, (Bialgebra.leftInvariantDerivation d)^[n] x = 0) → d = 0 := by
  -- The exponential homomorphisms need `H` to be a `ℚ`-algebra, which it is through `k`.
  let : Algebra ℚ H := ((algebraMap k H).comp (algebraMap ℚ k)).toAlgebra
  let φ₀ : H →ₐc[k] SymmetricAlgebra k k :=
    (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)
  constructor
  · intro h d hd
    -- The homomorphism `t ↦ exp (t d)` has the value `1` at `1`, so it is trivial.
    have h1 : Bialgebra.expPointBialgHom d hd = φ₀ := oneParameterEquiv.injective <|
      Subtype.ext ((h _ (Subtype.property _)).trans (h _ (Subtype.property _)).symm)
    rw [← Bialgebra.derivationComp_expPointBialgHom d hd, h1,
      derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]
  · intro h u hu
    -- The homomorphism from `𝔾ₐ` through `u` has derivative `0` at `0`, so it is trivial.
    obtain ⟨φ, rfl⟩ := hu.existsUnique_mapDomain_gaPointsMulEquiv_symm_one_eq.exists
    have h1 : φ = φ₀ := BialgHom.derivationComp_gaTangentLinearEquiv_symm_one_injective <| by
      simpa [φ₀] using
        h _ (φ.exists_iterate_leftInvariantDerivation_derivationComp_symmetricAlgebra_eq_zero _)
    rw [h1, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]

end OneParameter

end HopfAlgebra

/-- **The binomial formula for a one-parameter subgroup.** Let `φ` be a homomorphism from the
additive group to an affine group over a field of characteristic zero. If its value at `1` acts on a
finite-dimensional representation by `U`, then its value at `t` acts by the binomial power
`U ^ t = ∑ j, (t choose j) • (U - 1) ^ j`. -/
theorem Comodule.basePointsRepresentation_mapDomain_gaPointsMulEquiv_symm [Field k] [CharZero k]
    [Semiring H] [_root_.HopfAlgebra k H] (φ : H →ₐc[k] SymmetricAlgebra k k)
    (M : Type w) [AddCommGroup M] [Module k M] [Module.Finite k M] [Comodule k H M] (t : k) :
    basePointsRepresentation (H := H) M
        (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd t))) =
      binomialPow (basePointsRepresentation (H := H) M
        (BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd (1 : k))))) t := by
  let ρ := basePointsRepresentation (R := k) (H := H) M
  let c (s : k) := BialgHom.mapDomain φ ((gaPointsMulEquiv (R := k)).symm (.ofAdd s))
  have hc (n : ℕ) : c n = c 1 ^ n := φ.mapDomain_gaPointsMulEquiv_symm_natCast n
  obtain ⟨d, hd⟩ : IsNilpotent (ρ (c 1) - 1) := (isNilpotent_endOfPoint_sub_one_iff _).1
    (((AdditiveGroup.isUnipotentPoint k _).mapDomain φ).isNilpotent_endOfPoint_sub_one M)
  refine LinearMap.ext fun m ↦ sub_eq_zero.1 <|
    (Module.forall_dual_apply_eq_zero_iff k _).1 fun l ↦ ?_
  rw [map_sub, sub_eq_zero]
  -- Both sides, in the coordinate `U ↦ l (U m)`, are polynomials in `t`.
  let f : Module.End k M →ₗ[k] k := l ∘ₗ LinearMap.applyₗ m
  let P := equivPolynomial (φ (matrixCoefficient (C := H) l m))
  have hP (s : k) : P.eval s = f (ρ (c s)) := by
    have h : P.eval s = ((gaPointsMulEquiv (R := k)).symm (.ofAdd s)).ofConv
        (φ (matrixCoefficient (C := H) l m)) := by
      simpa only [gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd] using
        eval_equivPolynomial ((gaPointsMulEquiv (R := k)).symm (.ofAdd s)).ofConv
          (φ (matrixCoefficient (C := H) l m))
    exact h.trans ((BialgHom.mapDomain_apply_apply φ _ _).symm.trans
      (apply_matrixCoefficient (c s) l m))
  -- They agree at the natural numbers, where both are `l (U ^ n m)`.
  have h : P = newtonPolyPow d (ρ (c 1)) f.toAddMonoidHom := by
    refine sub_eq_zero.1 (eq_zero_of_eval_natCast_eq_zero _ fun n _ ↦ ?_)
    simp only [eval_sub, hP, eval_newtonPolyPow_natCast hd, hc, map_pow,
      LinearMap.toAddMonoidHom_coe, sub_self]
  exact (hP t).symm.trans ((congrArg (eval t) h).trans (eval_newtonPolyPow hd f t))

end TauCeti
