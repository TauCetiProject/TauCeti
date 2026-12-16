/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Commute
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Logarithm
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.LocallyNilpotent

/-!
# The exponential and the logarithm of a unipotent group in characteristic zero

Let `G` be a unipotent affine group over a field `k` of characteristic zero, with coordinate Hopf
algebra `H` (so `H` is a `ℚ`-algebra). Every tangent vector of `G` at the identity has a locally
nilpotent left-invariant vector field, and every rational point of `G` is locally unipotent
(`TauCeti.unipotentCommHopfAlgProperty.exists_iterate_leftInvariantDerivation_eq_zero` and
`exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero` in the same namespace). So the polynomial
exponential `TauCeti.Bialgebra.expPoint` is defined on the whole Lie algebra of `G`, the logarithm
`TauCeti.HopfAlgebra.logPoint` is defined on all of `G(k)`, and they are inverse bijections

```text
exp : Lie(G) ≃ G(k) : log.
```

This is the statement on rational points of Milne's Proposition 14.32. No matrix realization of
`G` enters: the bijection is defined from the group alone, `G` need not be of finite type, and it
is natural in `G`. For a homomorphism `f : G' → G` of unipotent groups,
`f (exp d) = exp (df d)` and `df (log g) = log (f g)`; in particular the exponential is
equivariant for conjugation by a rational point, `exp (Ad g d) = g (exp d) g⁻¹`.

The exponential is not additive in general: `exp (d + e) = exp d * exp e` holds when `⁅d, e⁆ = 0`.
When the Lie algebra of `G` is abelian, in particular when `G` is commutative, the exponential is
an isomorphism from the additive group of the Lie algebra onto `G(k)`: a commutative unipotent
group in characteristic zero has the rational points of the vector group of its Lie algebra.

## Main declarations

* `TauCeti.unipotentCommHopfAlgProperty.expPointEquiv`: the bijection `exp : Lie(G) ≃ G(k)`, with
  inverse the logarithm.
* `TauCeti.unipotentCommHopfAlgProperty.mapDomain_expPointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.derivationComp_expPointEquiv_symm`: naturality of the
  exponential and of the logarithm in the group.
* `TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_derivationComp_pointConjugationBialgEquiv`:
  equivariance for conjugation.
* `TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_add_of_lie_eq_zero`: the exponential of a
  sum of commuting tangent vectors.
* `TauCeti.unipotentCommHopfAlgProperty.expPointEquiv_smul`: the exponential along a line is the
  polynomial one-parameter subgroup.
* `TauCeti.unipotentCommHopfAlgProperty.expPointMulEquiv`: for a unipotent group with abelian Lie
  algebra, in particular a commutative one, the exponential as an isomorphism of groups.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.d, Proposition 14.32.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra ℚ H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

/-- **The exponential bijection of a unipotent group in characteristic zero.** For a unipotent
affine group `G` over a field of characteristic zero, the polynomial exponential is a bijection
from the Lie algebra of `G`, the tangent vectors at the identity, onto the rational points of `G`.
Its inverse is the logarithm. -/
noncomputable def expPointEquiv :
    Derivation k H (Bialgebra.CounitAlgebra k H k) ≃ WithConv (H →ₐ[k] k) :=
  ((Equiv.subtypeUnivEquiv (exists_iterate_leftInvariantDerivation_eq_zero hH)).symm.trans
    HopfAlgebra.expPointEquiv).trans
      (Equiv.subtypeUnivEquiv (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero hH))

/-- The exponential bijection sends a tangent vector to its exponential point. -/
theorem expPointEquiv_apply (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH d =
      toConv (Bialgebra.expPoint d (exists_iterate_leftInvariantDerivation_eq_zero hH d)) := by
  simp [expPointEquiv]

/-- The inverse of the exponential bijection sends a rational point to its logarithm. -/
theorem expPointEquiv_symm_apply (g : WithConv (H →ₐ[k] k)) :
    (expPointEquiv hH).symm g =
      HopfAlgebra.logPoint g (exists_pow_rightTranslationAlgHom_sub_one_apply_eq_zero hH g) := by
  simp [expPointEquiv]

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem expPointEquiv_zero : expPointEquiv hH 0 = 1 := by
  rw [expPointEquiv_apply, Bialgebra.expPoint_zero, Bialgebra.toConv_counitAlgHom]

/-- The logarithm of the identity point is the zero tangent vector. -/
@[simp]
theorem expPointEquiv_symm_one : (expPointEquiv hH).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, expPointEquiv_zero]

/-- **The exponential along a line is the one-parameter subgroup.** The exponential of the multiple
`t • d` of a tangent vector is the point at the parameter `t` of the polynomial exponential curve
`TauCeti.Bialgebra.expPointAt` of `d`. -/
theorem expPointEquiv_smul (t : k) (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH (t • d) =
      Bialgebra.expPointAt d (exists_iterate_leftInvariantDerivation_eq_zero hH d) t := by
  rw [expPointEquiv_apply, Bialgebra.expPointAt_eq_toConv_expPoint]

/-- **The exponential of a sum of commuting tangent vectors** of a unipotent group is the product
of their exponentials. The exponential is not additive without such a hypothesis, already for the
upper unitriangular `3 × 3` matrices. -/
theorem expPointEquiv_add_of_lie_eq_zero {d e : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hde : ⁅d, e⁆ = 0) :
    expPointEquiv hH (d + e) = expPointEquiv hH d * expPointEquiv hH e := by
  rw [expPointEquiv_apply, expPointEquiv_apply, expPointEquiv_apply]
  exact Bialgebra.toConv_expPoint_add_of_commute _ _
    (Bialgebra.commute_leftInvariantDerivation_iff.mpr hde)

/-- The exponential of the opposite tangent vector is the inverse point. -/
@[simp]
theorem expPointEquiv_neg (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH (-d) = (expPointEquiv hH d)⁻¹ := by
  have hd : ⁅-d, d⁆ = 0 := by rw [neg_lie, lie_self, neg_zero]
  rw [eq_inv_iff_mul_eq_one, ← expPointEquiv_add_of_lie_eq_zero hH hd, neg_add_cancel,
    expPointEquiv_zero]

/-- The logarithm of the inverse point is the opposite tangent vector. -/
@[simp]
theorem expPointEquiv_symm_inv (g : WithConv (H →ₐ[k] k)) :
    (expPointEquiv hH).symm g⁻¹ = -(expPointEquiv hH).symm g := by
  rw [Equiv.symm_apply_eq, expPointEquiv_neg, Equiv.apply_symm_apply]

section Naturality

variable {K : Type w} [CommRing K] [HopfAlgebra k K] [Algebra ℚ K]
  (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)

/-- **Naturality of the exponential.** A homomorphism of unipotent groups in characteristic zero
carries the exponential of a tangent vector to the exponential of its image under the
differential: `f ∘ exp = exp ∘ df`. -/
theorem mapDomain_expPointEquiv (d : Derivation k K (Bialgebra.CounitAlgebra k K k)) :
    BialgHom.mapDomain f (expPointEquiv hK d) = expPointEquiv hH (derivationComp f d) := by
  rw [expPointEquiv_apply, expPointEquiv_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    f.expPoint_comp d _ (exists_iterate_leftInvariantDerivation_eq_zero hH _)]

/-- **Naturality of the logarithm.** The differential of a homomorphism of unipotent groups in
characteristic zero carries the logarithm of a rational point to the logarithm of its image:
`df ∘ log = log ∘ f`. -/
theorem derivationComp_expPointEquiv_symm (g : WithConv (K →ₐ[k] k)) :
    derivationComp f ((expPointEquiv hK).symm g) =
      (expPointEquiv hH).symm (BialgHom.mapDomain f g) := by
  rw [Equiv.eq_symm_apply, ← mapDomain_expPointEquiv hH hK, Equiv.apply_symm_apply]

end Naturality

/-- **The exponential is equivariant for conjugation**: the exponential of the adjoint action of
a rational point `g` on a tangent vector `d` is the conjugate `g (exp d) g⁻¹`. -/
theorem expPointEquiv_derivationComp_pointConjugationBialgEquiv (g : WithConv (H →ₐ[k] k))
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expPointEquiv hH
        (derivationComp (HopfAlgebra.pointConjugationBialgEquiv g).toBialgHom d) =
      g * expPointEquiv hH d * g⁻¹ := by
  rw [← mapDomain_expPointEquiv hH hH, HopfAlgebra.mapDomain_pointConjugationBialgEquiv]
  simp

section Abelian

variable [IsLieAbelian (Derivation k H (Bialgebra.CounitAlgebra k H k))]

/-- **The exponential isomorphism of a commutative unipotent group in characteristic zero.** For
a unipotent affine group `G` over a field of characteristic zero whose Lie algebra is abelian, as
it is when `G` is commutative, the exponential is an isomorphism from the additive group of the
Lie algebra of `G` onto the group of rational points of `G`. -/
noncomputable def expPointMulEquiv :
    Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H k)) ≃* WithConv (H →ₐ[k] k) where
  toEquiv := Multiplicative.toAdd.trans (expPointEquiv hH)
  map_mul' d e := expPointEquiv_add_of_lie_eq_zero hH (trivial_lie_zero _ _ d.toAdd e.toAdd)

/-- The exponential isomorphism sends a tangent vector to its exponential point. -/
@[simp]
theorem expPointMulEquiv_apply
    (d : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H k))) :
    expPointMulEquiv hH d = expPointEquiv hH d.toAdd :=
  (rfl)

/-- The inverse of the exponential isomorphism sends a rational point to its logarithm. -/
@[simp]
theorem expPointMulEquiv_symm_apply (g : WithConv (H →ₐ[k] k)) :
    (expPointMulEquiv hH).symm g = Multiplicative.ofAdd ((expPointEquiv hH).symm g) :=
  (rfl)

/-- The exponential isomorphism of a unipotent group with abelian Lie algebra is the exponential
homomorphism `TauCeti.Bialgebra.expPointMonoidHom` of an abelian tangent space. -/
theorem toMonoidHom_expPointMulEquiv :
    (expPointMulEquiv hH).toMonoidHom =
      Bialgebra.expPointMonoidHom (exists_iterate_leftInvariantDerivation_eq_zero hH) :=
  MonoidHom.ext fun d ↦ by
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, expPointMulEquiv_apply,
      expPointEquiv_apply, Bialgebra.expPointMonoidHom_apply]

end Abelian

end unipotentCommHopfAlgProperty

end TauCeti
