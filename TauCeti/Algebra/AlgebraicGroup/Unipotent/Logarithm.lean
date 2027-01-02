/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Naturality
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Commute
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.ValuePoint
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

The same holds for points with values in any commutative `k`-algebra `A`. An `A`-valued tangent
vector of `G`, a `k`-derivation `H → A` at the identity, is a tangent vector of the base change
`G_A`, whose left-invariant vector fields are locally nilpotent and whose points are locally
unipotent (`exists_iterate_leftInvariantDerivation_baseChange_eq_zero` and
`exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero` in the namespace
`TauCeti.unipotentCommHopfAlgProperty`). So the exponential and the logarithm of `G_A` are inverse
bijections

```text
exp : Lie(G)(A) ≃ G(A) : log,
```

and they are natural in `A`: a homomorphism `φ : A →ₐ[k] B` carries the exponential of `d` to the
exponential of `φ ∘ d`. They form an isomorphism between the functor of points of `G` and the
functor `A ↦ Lie(G)(A)` of `A`-valued tangent vectors, the form of Milne's Proposition 14.32 on
points in every algebra. To first order this isomorphism is the identity: for `s` in `A` with
`s * s = 0`, the exponential of `s • d` is the point `ε + s d`. On the `A`-valued tangent vectors
`a • d` with `d` a tangent vector over `k`, the exponential is the polynomial exponential curve
`TauCeti.Bialgebra.expPointAt` of `d` at the parameter `a`; in particular it extends the
exponential on rational points. It is natural in `G` and multiplicative on commuting tangent
vectors, as on rational points.

For a closed unipotent subgroup `N` of an arbitrary affine group `G`, the exponential of `N` is a
bijection from `Lie(N)(A)`, inside the tangent vectors `Lie(G)(A)`, onto the subgroup `N(A)` of
`G(A)`, natural in `A`.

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
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv`: the bijection
  `exp : Lie(G)(A) ≃ G(A)` for a commutative `k`-algebra `A`, with inverse the logarithm.
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_eq_expValuePoint`: this is the
  exponential of tangent vectors with locally nilpotent vector field of a general affine group.
* `TauCeti.unipotentCommHopfAlgProperty.mapValue_expValuePointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.mapValue_expValuePointEquiv_symm`: naturality of the
  exponential and of the logarithm in the value algebra.
* `TauCeti.unipotentCommHopfAlgProperty.mapDomain_expValuePointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.derivationComp_expValuePointEquiv_symm`: naturality in the
  group.
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_smul_apply_of_mul_self_eq_zero`: the
  exponential to first order.
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_smul_mapValue_ofId`,
  `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_mapValue_ofId` and
  `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_self`: comparison with the
  exponential curve and with the exponential on rational points.
* `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_add_of_lie_eq_zero` and
  `TauCeti.unipotentCommHopfAlgProperty.expValuePointEquiv_symm_mul_of_lie_eq_zero`: the
  exponential of a sum of commuting tangent vectors with values in `A`, and the logarithm of a
  product of points with commuting logarithms.
* `TauCeti.unipotentCommHopfAlgProperty.expLieSubalgebraEquiv`: the exponential bijection
  `Lie(N)(A) ≃ N(A)` of a closed unipotent subgroup `N` of an affine group, with inverse the
  logarithm.
* `TauCeti.unipotentCommHopfAlgProperty.coe_expLieSubalgebraEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.coe_expLieSubalgebraEquiv_symm`: this exponential and
  logarithm in terms of those of `N`.
* `TauCeti.unipotentCommHopfAlgProperty.mapDomain_expLieSubalgebraEquiv`,
  `TauCeti.unipotentCommHopfAlgProperty.bijOn_mapDomain_quotientPointsSubgroup`: naturality of this
  exponential in the group, and, in characteristic zero, bijectivity on points of a homomorphism
  that is bijective on the Lie algebras.
* `TauCeti.unipotentCommHopfAlgProperty.exists_mem_baseChange_coe_expLieSubalgebraEquiv_eq`: every
  point of `N(A)` is the exponential of an element of `A ⊗ p`, for every subspace `p` of the Lie
  algebra of `G` that contains that of `N`.
* `TauCeti.unipotentCommHopfAlgProperty.baseChangePointsMulEquiv_mapDomain_expValuePointEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.baseChangePointsMulEquiv_expLieSubalgebraEquiv`: a
  homomorphism from a unipotent group to an affine monoid `G`, in particular the inclusion of `N`,
  carries the exponential of a tangent vector to the exponential in `G` of its image.
* `TauCeti.unipotentCommHopfAlgProperty.mapValue_expLieSubalgebraEquiv` and
  `TauCeti.unipotentCommHopfAlgProperty.mapValue_expLieSubalgebraEquiv_symm`: their naturality in
  `A`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §14.d, Proposition 14.32.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §15.
-/

public section

open WithConv TensorProduct

namespace TauCeti

universe u v w x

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

namespace unipotentCommHopfAlgProperty

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  (hH : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H))
include hH

section ValueAlgebra

variable (A : Type w) [CommRing A] [Algebra k A] [Algebra ℚ (A ⊗[k] H)]

/-- **The exponential bijection of a unipotent group on points in an algebra.** For a unipotent
affine group `G` over a field `k` and a commutative `k`-algebra `A` such that `A ⊗[k] H` is a
`ℚ`-algebra, as it is when `k` has characteristic zero, the polynomial exponential of the base
change `G_A` is a bijection from the `A`-valued tangent vectors of `G` at the identity onto the
`A`-points of `G`. Its inverse is the logarithm. -/
noncomputable def expValuePointEquiv :
    Derivation k H (Bialgebra.CounitAlgebra k H A) ≃ WithConv (H →ₐ[k] A) :=
  (((tangentBaseChangeLieEquiv (R := k) (K := A) (H := H)).toLinearEquiv.toEquiv.trans
    (Equiv.subtypeUnivEquiv
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A)).symm).trans
        HopfAlgebra.expPointEquiv).trans
    ((Equiv.subtypeUnivEquiv
      (exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero hH A)).trans
        (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).symm.toEquiv)

variable {A}

/-- The point of the base change `G_A` attached to the exponential of an `A`-valued tangent
vector `d` is the exponential of the extension of `d` to a tangent vector of `G_A`. -/
theorem baseChangePointsMulEquiv_expValuePointEquiv
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    AlgHom.baseChangePointsMulEquiv (expValuePointEquiv hH A d) =
      toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv d)
        (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _)) := by
  simp only [expValuePointEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.toEquiv_symm,
    Equiv.trans_apply, LinearEquiv.coe_toEquiv, LieEquiv.coe_toLinearEquiv,
    Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply,
    HopfAlgebra.coe_expPointEquiv_apply, MulEquiv.coe_toEquiv_symm, MulEquiv.apply_symm_apply]

/-- The exponential bijection of a unipotent group is the exponential
`TauCeti.Bialgebra.expValuePoint` of tangent vectors with locally nilpotent vector field, which is
defined for every affine group. -/
theorem expValuePointEquiv_eq_expValuePoint (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    expValuePointEquiv hH A d = Bialgebra.expValuePoint d
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePointEquiv, Bialgebra.baseChangePointsMulEquiv_expValuePoint]

/-- The exponential of an `A`-valued tangent vector `d` takes at `h` the value at `1 ⊗ h` of the
exponential of the extension of `d` to a tangent vector of the base change `G_A`. -/
theorem expValuePointEquiv_apply (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) (h : H) :
    (expValuePointEquiv hH A d).ofConv h =
      Bialgebra.expPoint (tangentBaseChangeLieEquiv d)
        (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) (1 ⊗ₜ[k] h) := by
  rw [expValuePointEquiv_eq_expValuePoint]
  exact Bialgebra.expValuePoint_apply _ h

/-- The inverse of the exponential bijection sends an `A`-point to the restriction to `H` of the
logarithm of the corresponding point of the base change `G_A`. -/
theorem expValuePointEquiv_symm_apply (g : WithConv (H →ₐ[k] A)) :
    (expValuePointEquiv hH A).symm g =
      tangentBaseChangeLieEquiv.symm (HopfAlgebra.logPoint (AlgHom.baseChangePointsMulEquiv g)
        (exists_pow_rightTranslationAlgHom_baseChange_sub_one_apply_eq_zero hH A _)) := by
  simp only [expValuePointEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.toEquiv_symm,
    Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_apply, EquivLike.coe_coe,
    Equiv.subtypeUnivEquiv_symm_apply, Equiv.subtypeUnivEquiv_apply,
    HopfAlgebra.coe_expPointEquiv_symm_apply, LinearEquiv.coe_symm_toEquiv,
    LinearEquiv.symm_apply_eq, LieEquiv.coe_toLinearEquiv, LieEquiv.apply_symm_apply]

/-- The exponential of the zero `A`-valued tangent vector is the identity point. -/
@[simp]
theorem expValuePointEquiv_zero : expValuePointEquiv hH A 0 = 1 := by
  rw [expValuePointEquiv_eq_expValuePoint, Bialgebra.expValuePoint_zero]

/-- The logarithm of the identity `A`-point is the zero tangent vector. -/
@[simp]
theorem expValuePointEquiv_symm_one : (expValuePointEquiv hH A).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_zero]

/-- **The exponential of a sum of commuting `A`-valued tangent vectors** of a unipotent group is
the product of their exponentials. -/
theorem expValuePointEquiv_add_of_lie_eq_zero
    {d e : Derivation k H (Bialgebra.CounitAlgebra k H A)} (hde : ⁅d, e⁆ = 0) :
    expValuePointEquiv hH A (d + e) = expValuePointEquiv hH A d * expValuePointEquiv hH A e := by
  simp only [expValuePointEquiv_eq_expValuePoint]
  exact Bialgebra.expValuePoint_add_of_lie_eq_zero _ _ hde _

/-- **The logarithm of a product of `A`-points with commuting logarithms** is the sum of their
logarithms. -/
theorem expValuePointEquiv_symm_mul_of_lie_eq_zero {g g' : WithConv (H →ₐ[k] A)}
    (hg : ⁅(expValuePointEquiv hH A).symm g, (expValuePointEquiv hH A).symm g'⁆ = 0) :
    (expValuePointEquiv hH A).symm (g * g') =
      (expValuePointEquiv hH A).symm g + (expValuePointEquiv hH A).symm g' := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_add_of_lie_eq_zero hH hg, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The exponential of the opposite `A`-valued tangent vector is the inverse point. -/
@[simp]
theorem expValuePointEquiv_neg (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    expValuePointEquiv hH A (-d) = (expValuePointEquiv hH A d)⁻¹ := by
  rw [expValuePointEquiv_eq_expValuePoint, expValuePointEquiv_eq_expValuePoint,
    Bialgebra.expValuePoint_neg]

/-- The logarithm of the inverse of an `A`-point is the opposite tangent vector. -/
@[simp]
theorem expValuePointEquiv_symm_inv (g : WithConv (H →ₐ[k] A)) :
    (expValuePointEquiv hH A).symm g⁻¹ = -(expValuePointEquiv hH A).symm g := by
  rw [Equiv.symm_apply_eq, expValuePointEquiv_neg, Equiv.apply_symm_apply]

/-- **The exponential to first order.** For `s` in `A` with `s * s = 0`, the exponential of
`s • d` is the point `ε + s d`: the derivative of the exponential at the origin is the
identity. -/
theorem expValuePointEquiv_smul_apply_of_mul_self_eq_zero {s : A} (hs : s * s = 0)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) (h : H) :
    (expValuePointEquiv hH A (s • d)).ofConv h =
      algebraMap k A (Coalgebra.counit (R := k) h) +
        s * Bialgebra.CounitAlgebra.algEquivSelf k H A (d h) := by
  have hsd : tangentBaseChangeLieEquiv (R := k) (K := A) (H := H) (s • d) =
      s • tangentBaseChangeLieEquiv d := map_smul _ s d
  rw [expValuePointEquiv_apply]
  simp only [hsd]
  rw [Bialgebra.expPoint_smul_apply_of_mul_self_eq_zero hs, tangentBaseChangeLieEquiv_tmul,
    AlgEquiv.apply_symm_apply, one_mul]
  simp [Algebra.algebraMap_eq_smul_one]

section Naturality

/-- **The exponential is natural in the value algebra.** A homomorphism `φ : A →ₐ[k] B` of
commutative `k`-algebras carries the exponential of an `A`-valued tangent vector `d` to the
exponential of the `B`-valued tangent vector `φ ∘ d`. -/
theorem mapValue_expValuePointEquiv {B : Type x} [CommRing B] [Algebra k B]
    [Algebra ℚ (B ⊗[k] H)] (φ : A →ₐ[k] B) (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    AlgHom.mapValue φ (expValuePointEquiv hH A d) =
      expValuePointEquiv hH B (Derivation.mapValue φ d) := by
  rw [expValuePointEquiv_eq_expValuePoint, expValuePointEquiv_eq_expValuePoint,
    AlgHom.mapValue_expValuePoint]

/-- **The logarithm is natural in the value algebra.** A homomorphism `φ : A →ₐ[k] B` of
commutative `k`-algebras carries the logarithm of an `A`-point `g` to the logarithm of the
`B`-point `φ ∘ g`. -/
theorem mapValue_expValuePointEquiv_symm {B : Type x} [CommRing B] [Algebra k B]
    [Algebra ℚ (B ⊗[k] H)] (φ : A →ₐ[k] B) (g : WithConv (H →ₐ[k] A)) :
    Derivation.mapValue φ ((expValuePointEquiv hH A).symm g) =
      (expValuePointEquiv hH B).symm (AlgHom.mapValue φ g) := by
  rw [Equiv.eq_symm_apply, ← mapValue_expValuePointEquiv, Equiv.apply_symm_apply]

/-- **A homomorphism from a unipotent group commutes with the exponential.** Let `f` be the
comorphism of a homomorphism from a unipotent group to an arbitrary affine monoid `G`. The point of
the base change `G_A` attached to the image of the exponential of an `A`-valued tangent vector `d`
is the exponential of the extension of the image of `d` to a tangent vector of `G_A`. -/
theorem baseChangePointsMulEquiv_mapDomain_expValuePointEquiv {K : Type x} [CommRing K]
    [Bialgebra k K] [Algebra ℚ (A ⊗[k] K)] (f : K →ₐc[k] H)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H A)) :
    AlgHom.baseChangePointsMulEquiv (BialgHom.mapDomain f (expValuePointEquiv hH A d)) =
      toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv (derivationComp f d))
        (exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero hH f d)) := by
  rw [expValuePointEquiv_eq_expValuePoint, f.mapDomain_expValuePoint,
    Bialgebra.baseChangePointsMulEquiv_expValuePoint]

variable {K : Type x} [CommRing K] [HopfAlgebra k K] [Algebra ℚ (A ⊗[k] K)]
  (hK : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k K)) (f : H →ₐc[k] K)

/-- **Naturality of the exponential on points in an algebra.** A homomorphism of unipotent groups
carries the exponential of an `A`-valued tangent vector to the exponential of its image under
the differential: `f ∘ exp = exp ∘ df`. -/
theorem mapDomain_expValuePointEquiv (d : Derivation k K (Bialgebra.CounitAlgebra k K A)) :
    BialgHom.mapDomain f (expValuePointEquiv hK A d) =
      expValuePointEquiv hH A (derivationComp f d) := by
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_mapDomain_expValuePointEquiv,
    baseChangePointsMulEquiv_expValuePointEquiv]

/-- **Naturality of the logarithm on points in an algebra.** The differential of a homomorphism
of unipotent groups carries the logarithm of an `A`-point to the logarithm of its image:
`df ∘ log = log ∘ f`. -/
theorem derivationComp_expValuePointEquiv_symm (g : WithConv (K →ₐ[k] A)) :
    derivationComp f ((expValuePointEquiv hK A).symm g) =
      (expValuePointEquiv hH A).symm (BialgHom.mapDomain f g) := by
  rw [Equiv.eq_symm_apply, ← mapDomain_expValuePointEquiv hH hK, Equiv.apply_symm_apply]

end Naturality

section Rational

variable [Algebra ℚ H]

/-- **The exponential along a line over the base field is the exponential curve.** For a tangent
vector `d` of a unipotent group over `k` and `a` in a commutative `k`-algebra `A`, the exponential
of the `A`-valued tangent vector `a • d` is the point at the parameter `a` of the polynomial
exponential curve `TauCeti.Bialgebra.expPointAt` of `d`. -/
theorem expValuePointEquiv_smul_mapValue_ofId (a : A)
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expValuePointEquiv hH A (a • Derivation.mapValue (Algebra.ofId k A) d) =
      Bialgebra.expPointAt d (exists_iterate_leftInvariantDerivation_eq_zero hH d) a := by
  have had : tangentBaseChangeLieEquiv (R := k) (K := A) (H := H)
      (a • Derivation.mapValue (Algebra.ofId k A) d) =
        a • tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId k A) d) :=
    map_smul _ a _
  apply (AlgHom.baseChangePointsMulEquiv (k := k) (K := A) (A := H) (R := A)).injective
  rw [baseChangePointsMulEquiv_expValuePointEquiv,
    ← Bialgebra.expPointAt_tangentBaseChangeLieEquiv_mapValue d _
      (exists_iterate_leftInvariantDerivation_baseChange_eq_zero hH A _) a,
    Bialgebra.expPointAt_eq_toConv_expPoint]
  simp only [had]

/-- **The exponential on points in an algebra extends the exponential on rational points**: the
exponential of a tangent vector over `k`, read with values in a commutative `k`-algebra `A`, is
the image in `G(A)` of its exponential in `G(k)`. -/
theorem expValuePointEquiv_mapValue_ofId (d : Derivation k H (Bialgebra.CounitAlgebra k H k)) :
    expValuePointEquiv hH A (Derivation.mapValue (Algebra.ofId k A) d) =
      AlgHom.mapValue (Algebra.ofId k A) (expPointEquiv hH d) := by
  rw [← one_smul A (Derivation.mapValue (Algebra.ofId k A) d),
    expValuePointEquiv_smul_mapValue_ofId, expPointEquiv_apply, ← Bialgebra.expPointAt_one,
    Bialgebra.mapValue_expPointAt, Algebra.ofId_apply, map_one]

/-- On points with values in the base field, the exponential bijection of a unipotent group is its
exponential bijection on rational points. -/
@[simp]
theorem expValuePointEquiv_self [Algebra ℚ (k ⊗[k] H)] :
    expValuePointEquiv hH k = expPointEquiv hH := by
  ext d : 1
  simpa [Algebra.ofId_self] using expValuePointEquiv_mapValue_ofId hH (A := k) d

end Rational

end ValueAlgebra

end unipotentCommHopfAlgProperty

namespace unipotentCommHopfAlgProperty

section ClosedSubgroup

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H] {J : HopfIdeal k H}
  (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))

/-- **The exponential bijection of a closed unipotent subgroup.** Let `N` be the closed subgroup cut
out by a Hopf ideal `J` in an affine group `G` over a field `k`, and let `B` be a commutative
`k`-algebra such that `B ⊗[k] (H ⧸ J)` is a `ℚ`-algebra, as it is when `k` has characteristic zero.
If `N` is unipotent, the exponential is a bijection from the Lie algebra of `N`, inside the
`B`-valued tangent vectors of `G`, onto the subgroup `N(B)` of `G(B)`. -/
noncomputable def expLieSubalgebraEquiv (B : Type w) [CommRing B] [Algebra k B]
    [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] :
    J.lieSubalgebra (B := B) ≃
      CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B) :=
  J.quotientLieEquiv.symm.toLinearEquiv.toEquiv.trans <| (expValuePointEquiv hJ B).trans
    (CommHopfAlgCat.quotientPointsSubgroupIso (.of k H) J (.of k B)).groupIsoToMulEquiv.toEquiv

variable {B : Type w} [CommRing B] [Algebra k B] [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))]

/-- The point of `G(B)` attached to a tangent vector `y` of the closed unipotent subgroup `N` is the
image of the exponential of `y` in `N(B)`. -/
theorem coe_expLieSubalgebraEquiv (y : J.lieSubalgebra (B := B)) :
    (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) =
      BialgHom.mapDomain (Bialgebra.Quotient.mkBialgHom J.toIdeal)
        (expValuePointEquiv hJ B (J.quotientLieEquiv.symm y)) := by
  simp only [expLieSubalgebraEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    LieEquiv.coe_toLinearEquiv, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
    CategoryTheory.Iso.groupIsoToMulEquiv, MonoidHom.toMulEquiv_apply]
  rw [CommHopfAlgCat.quotientPointsSubgroupIso_hom_apply, Subtype.coe_mk,
    CommHopfAlgCat.coe_quotientPointsHom, CommHopfAlgCat.hom_mkQuotient]

/-- The inverse of the exponential bijection sends a point `g` of `N(B)` to its logarithm: factor
`g` through the coordinate ring of `N`, take the logarithm in `N`, and include it in `Lie(G)(B)`. -/
theorem coe_expLieSubalgebraEquiv_symm
    (g : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    ((expLieSubalgebraEquiv hJ B).symm g : Derivation k H (Bialgebra.CounitAlgebra k H B)) =
      J.quotientLieHom ((expValuePointEquiv hJ B).symm
        (CommHopfAlgCat.liftQuotientPoint (.of k H) J (.of k B) g
          ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 g.property))) := by
  rw [← HopfIdeal.quotientLieEquiv_apply_coe, ← CommHopfAlgCat.quotientPointsSubgroupIso_inv_apply]
  simp only [expLieSubalgebraEquiv, Equiv.symm_trans_apply, MulEquiv.toEquiv_eq_coe,
    MulEquiv.coe_toEquiv_symm, LinearEquiv.coe_symm_toEquiv,
    CategoryTheory.Iso.groupIsoToMulEquiv, MonoidHom.toMulEquiv_symm_apply]
  refine congrArg Subtype.val ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [LieEquiv.coe_toLinearEquiv, LieEquiv.symm_apply_apply]

/-- **The points of a closed unipotent subgroup in coordinates.** Let `G` have finite-dimensional
Lie algebra `𝔤`, and let `p` be a subspace of `𝔤` containing the Lie algebra of the closed unipotent
subgroup `N`. Every point of `N(B)` is the exponential of an element of `B ⊗ p`. -/
theorem exists_mem_baseChange_coe_expLieSubalgebraEquiv_eq
    [Module.Finite k (Bialgebra.CotangentSpace k H)]
    {p : Submodule k (Module.Dual k (Bialgebra.CotangentSpace k H))}
    (hLie : (J.lieSubalgebra (B := k)).toSubmodule.comap
      (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k)).toLinearMap ≤ p)
    {n : WithConv (H →ₐ[k] B)}
    (hn : n ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    ∃ x ∈ p.baseChange B, ∃ hx : Derivation.tangentScalarExtensionEquiv x ∈
      J.lieSubalgebra (B := B), (expLieSubalgebraEquiv hJ B
        ⟨Derivation.tangentScalarExtensionEquiv x, hx⟩ : WithConv (H →ₐ[k] B)) = n := by
  obtain ⟨⟨y, hy⟩, hyn⟩ := (expLieSubalgebraEquiv hJ B).surjective ⟨n, hn⟩
  obtain ⟨x, rfl⟩ := Derivation.tangentScalarExtensionEquiv.surjective y
  exact ⟨x, Submodule.baseChange_mono B hLie
    ((J.tangentScalarExtensionEquiv_mem_lieSubalgebra_iff x).1 hy), hy, congrArg Subtype.val hyn⟩

omit [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))] in
include hJ in
/-- The left-invariant vector field on `G_B` of a `B`-valued tangent vector of a closed unipotent
subgroup is locally nilpotent. -/
theorem exists_iterate_leftInvariantDerivation_baseChange_lieSubalgebra_eq_zero
    (y : J.lieSubalgebra (B := B)) (x : B ⊗[k] H) :
    ∃ n, (Bialgebra.leftInvariantDerivation (tangentBaseChangeLieEquiv
      (y : Derivation k H (Bialgebra.CounitAlgebra k H B))))^[n] x = 0 := by
  rw [← J.quotientLieHom_quotientLieEquiv_symm y, HopfIdeal.quotientLieHom_apply]
  exact exists_iterate_leftInvariantDerivation_baseChange_derivationComp_eq_zero hJ _ _ x

/-- **The exponential of a closed unipotent subgroup is the exponential of the ambient group.** The
point of the base change `G_B` attached to the exponential of a tangent vector `y` of `N` is the
exponential of the extension of `y`, as a tangent vector of `G`, to a tangent vector of `G_B`. -/
theorem baseChangePointsMulEquiv_expLieSubalgebraEquiv [Algebra ℚ (B ⊗[k] H)]
    (y : J.lieSubalgebra (B := B)) :
    AlgHom.baseChangePointsMulEquiv (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) =
      toConv (Bialgebra.expPoint (tangentBaseChangeLieEquiv
          (y : Derivation k H (Bialgebra.CounitAlgebra k H B)))
        (exists_iterate_leftInvariantDerivation_baseChange_lieSubalgebra_eq_zero hJ y)) := by
  rw [coe_expLieSubalgebraEquiv, baseChangePointsMulEquiv_mapDomain_expValuePointEquiv]
  simp only [← HopfIdeal.quotientLieHom_apply, HopfIdeal.quotientLieHom_quotientLieEquiv_symm]

/-- The exponential of the zero tangent vector is the identity point. -/
@[simp]
theorem expLieSubalgebraEquiv_zero : expLieSubalgebraEquiv hJ B 0 = 1 := by
  apply Subtype.ext
  rw [coe_expLieSubalgebraEquiv, _root_.map_zero, expValuePointEquiv_zero, map_one,
    OneMemClass.coe_one]

/-- The logarithm of the identity point is the zero tangent vector. -/
@[simp]
theorem expLieSubalgebraEquiv_symm_one : (expLieSubalgebraEquiv hJ B).symm 1 = 0 := by
  rw [Equiv.symm_apply_eq, expLieSubalgebraEquiv_zero]

/-- **The exponential of a sum of commuting tangent vectors** of a closed unipotent subgroup is the
product of their exponentials. -/
theorem expLieSubalgebraEquiv_add_of_lie_eq_zero {y z : J.lieSubalgebra (B := B)}
    (hyz : ⁅y, z⁆ = 0) :
    expLieSubalgebraEquiv hJ B (y + z) =
      expLieSubalgebraEquiv hJ B y * expLieSubalgebraEquiv hJ B z := by
  have h : ⁅J.quotientLieEquiv.symm y, J.quotientLieEquiv.symm z⁆ = 0 := by
    rw [← LieEquiv.map_lie, hyz, _root_.map_zero]
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_expLieSubalgebraEquiv, coe_expLieSubalgebraEquiv,
    coe_expLieSubalgebraEquiv, map_add, expValuePointEquiv_add_of_lie_eq_zero hJ h, map_mul]

/-- **The logarithm of a product of points with commuting logarithms** of a closed unipotent
subgroup is the sum of their logarithms. -/
theorem expLieSubalgebraEquiv_symm_mul_of_lie_eq_zero
    {g g' : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)}
    (hg : ⁅(expLieSubalgebraEquiv hJ B).symm g, (expLieSubalgebraEquiv hJ B).symm g'⁆ = 0) :
    (expLieSubalgebraEquiv hJ B).symm (g * g') =
      (expLieSubalgebraEquiv hJ B).symm g + (expLieSubalgebraEquiv hJ B).symm g' := by
  rw [Equiv.symm_apply_eq, expLieSubalgebraEquiv_add_of_lie_eq_zero hJ hg, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The exponential of the opposite tangent vector is the inverse point. -/
@[simp]
theorem expLieSubalgebraEquiv_neg (y : J.lieSubalgebra (B := B)) :
    expLieSubalgebraEquiv hJ B (-y) = (expLieSubalgebraEquiv hJ B y)⁻¹ := by
  apply Subtype.ext
  rw [Subgroup.coe_inv, coe_expLieSubalgebraEquiv, coe_expLieSubalgebraEquiv, map_neg,
    expValuePointEquiv_neg, map_inv]

/-- The logarithm of the inverse point is the opposite tangent vector. -/
@[simp]
theorem expLieSubalgebraEquiv_symm_inv
    (g : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    (expLieSubalgebraEquiv hJ B).symm g⁻¹ = -(expLieSubalgebraEquiv hJ B).symm g := by
  rw [Equiv.symm_apply_eq, expLieSubalgebraEquiv_neg, Equiv.apply_symm_apply]

/-- **The exponential of a closed unipotent subgroup is natural in the value algebra.** -/
theorem mapValue_expLieSubalgebraEquiv {C : Type x} [CommRing C] [Algebra k C]
    [Algebra ℚ (C ⊗[k] (H ⧸ J.toIdeal))] (φ : B →ₐ[k] C) (y : J.lieSubalgebra (B := B)) :
    AlgHom.mapValue φ (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) =
      expLieSubalgebraEquiv hJ C
        ⟨Derivation.mapValue φ y, J.mapValue_mem_lieSubalgebra φ y.property⟩ := by
  rw [coe_expLieSubalgebraEquiv, coe_expLieSubalgebraEquiv, J.quotientLieEquiv_symm_mapValue,
    ← mapValue_expValuePointEquiv, BialgHom.mapDomain_mapValue_apply]

/-- **The logarithm of a closed unipotent subgroup is natural in the value algebra.** -/
theorem mapValue_expLieSubalgebraEquiv_symm {C : Type x} [CommRing C] [Algebra k C]
    [Algebra ℚ (C ⊗[k] (H ⧸ J.toIdeal))] (φ : B →ₐ[k] C)
    (g : CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
    Derivation.mapValue φ
        ((expLieSubalgebraEquiv hJ B).symm g : Derivation k H (Bialgebra.CounitAlgebra k H B)) =
      (expLieSubalgebraEquiv hJ C).symm ⟨AlgHom.mapValue φ (g : WithConv (H →ₐ[k] B)),
        CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup (.of k H) J φ g.property⟩ := by
  have h : expLieSubalgebraEquiv hJ C ⟨Derivation.mapValue φ ((expLieSubalgebraEquiv hJ B).symm g),
      J.mapValue_mem_lieSubalgebra φ ((expLieSubalgebraEquiv hJ B).symm g).property⟩ =
        ⟨AlgHom.mapValue φ (g : WithConv (H →ₐ[k] B)),
          CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup (.of k H) J φ g.property⟩ :=
    Subtype.ext (by rw [← mapValue_expLieSubalgebraEquiv, Equiv.apply_symm_apply])
  rw [← h, Equiv.symm_apply_apply]

end ClosedSubgroup

section Morphism

variable {k : Type u} {H H' : Type v} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {J : HopfIdeal k H} {J' : HopfIdeal k H'}
  (hJ : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H ⧸ J.toIdeal)))
  (hJ' : unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (H' ⧸ J'.toIdeal)))
  {B : Type w} [CommRing B] [Algebra k B] [Algebra ℚ (B ⊗[k] (H ⧸ J.toIdeal))]
  [Algebra ℚ (B ⊗[k] (H' ⧸ J'.toIdeal))] {φ : H' →ₐc[k] H} (hφ : J'.map φ ≤ J)

include hφ in
/-- **The exponentials of closed unipotent subgroups are natural in the group.** If a homomorphism
`G → G'` of affine groups, with coordinate map `φ`, maps the closed unipotent subgroup `N` of `G`
into the closed unipotent subgroup `N'` of `G'`, then it carries the exponential of a tangent vector
`y` of `N` to the exponential of the image `y'` of `y` under the differential. -/
theorem mapDomain_expLieSubalgebraEquiv {y : J.lieSubalgebra (B := B)}
    {y' : J'.lieSubalgebra (B := B)} (h : derivationComp (B := B) φ y = y') :
    BialgHom.mapDomain φ (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) =
      expLieSubalgebraEquiv hJ' B y' := by
  let ψ : H' ⧸ J'.toIdeal →ₐc[k] H ⧸ J.toIdeal :=
    (CommHopfAlgCat.quotientMap (H := .of k H') (K := .of k H) J' J (CommHopfAlgCat.ofHom φ) hφ).hom
  have hψ : ψ.comp (Bialgebra.Quotient.mkBialgHom J'.toIdeal) =
      (Bialgebra.Quotient.mkBialgHom J.toIdeal).comp φ := by
    ext h
    exact CommHopfAlgCat.quotientMap_mk J' J (CommHopfAlgCat.ofHom φ) hφ h
  -- The homomorphism `N → N'` with coordinate map `ψ` has differential `y ↦ y'`.
  have hd : derivationComp (B := B) ψ (J.quotientLieEquiv.symm y) =
      J'.quotientLieEquiv.symm y' := by
    apply J'.quotientLieHom_injective
    rw [HopfIdeal.quotientLieHom_quotientLieEquiv_symm, ← h,
      ← J.quotientLieHom_quotientLieEquiv_symm y, HopfIdeal.quotientLieHom_apply,
      HopfIdeal.quotientLieHom_apply, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← derivationComp_comp, ← derivationComp_comp, hψ]
  rw [coe_expLieSubalgebraEquiv, coe_expLieSubalgebraEquiv, ← hd,
    ← mapDomain_expValuePointEquiv hJ' hJ, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp, hψ]

include hJ hJ' hφ in
/-- **A homomorphism inducing a bijection on the Lie algebras of closed unipotent subgroups induces
a bijection on their points**, with values in an algebra `B` such that `B ⊗ k[N]` and `B ⊗ k[N']`
are `ℚ`-algebras, for instance in every algebra `B` if `k` has characteristic zero. -/
theorem bijOn_mapDomain_quotientPointsSubgroup
    (h : Set.BijOn (derivationComp (B := B) φ) (J.lieSubalgebra (B := B))
      (J'.lieSubalgebra (B := B))) :
    Set.BijOn (BialgHom.mapDomain (A := B) φ)
      (CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B))
      (CommHopfAlgCat.quotientPointsSubgroup (.of k H') J' (CommAlgCat.of k B)) := by
  have hexp (y : J.lieSubalgebra (B := B)) :=
    mapDomain_expLieSubalgebraEquiv hJ hJ' hφ (y := y) (y' := ⟨_, h.mapsTo y.property⟩) rfl
  have hsurj (g) (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k B)) :
      ∃ y, (expLieSubalgebraEquiv hJ B y : WithConv (H →ₐ[k] B)) = g :=
    ((expLieSubalgebraEquiv hJ B).surjective ⟨g, hg⟩).imp fun _ ↦ congrArg Subtype.val
  refine ⟨fun g hg ↦ ?_, fun g hg g' hg' hgg' ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj g hg
    exact hexp y ▸ Subtype.property _
  · obtain ⟨y, rfl⟩ := hsurj g hg
    obtain ⟨z, rfl⟩ := hsurj g' hg'
    rw [hexp, hexp] at hgg'
    have hyz := (expLieSubalgebraEquiv hJ' B).injective (Subtype.ext hgg')
    rw [Subtype.ext (h.injOn y.property z.property (congrArg Subtype.val hyz))]
  · obtain ⟨y', hy'⟩ := (expLieSubalgebraEquiv hJ' B).surjective ⟨g, hg⟩
    obtain ⟨y, hy, hyy'⟩ := h.surjOn y'.property
    exact ⟨expLieSubalgebraEquiv hJ B ⟨y, hy⟩, Subtype.property _,
      (mapDomain_expLieSubalgebraEquiv hJ hJ' hφ hyy').trans (congrArg Subtype.val hy')⟩

end Morphism

end unipotentCommHopfAlgProperty

end TauCeti
