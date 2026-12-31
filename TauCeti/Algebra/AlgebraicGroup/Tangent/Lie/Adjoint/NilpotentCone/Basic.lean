/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
public import TauCeti.Algebra.AlgebraicGroup.Representation.Fixed
public import TauCeti.Algebra.AlgebraicGroup.Representation.Orbit.Invariants
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.ComoduleAlgebra
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.Algebra.Lie.AdjointAction.InvariantZeroLocus
public import TauCeti.Algebra.Lie.TracePowerPolynomial
public import TauCeti.Algebra.Lie.Reductive.InvariantZeroLocus
public import TauCeti.Algebra.Lie.Killing.NilpotentCone
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Evaluation
import TauCeti.Algebra.Polynomial.Degree.Map
import TauCeti.LinearAlgebra.Eigenspace.AlgHom
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# The nilpotent cone of an affine group

Let `G = Spec H` be an affine group over a field `k` with finite-dimensional Lie algebra `𝔤`,
modelled as the dual of the augmentation cotangent space. The polynomial functions on `𝔤` are the
symmetric algebra `O(𝔤) = Sym(𝔤*)`, and `G` acts on them through the contragredient of the adjoint
representation (`TauCeti.adjointPolynomialComoduleAlgebra`). The invariant functions
`O(𝔤)^G` (`TauCeti.adjointInvariantPolynomials`) form the coordinate ring of the adjoint
quotient `χ : 𝔤 → 𝔤 // G`. The **nilpotent cone** is the scheme-theoretic zero fibre `χ⁻¹(0)`:
its ideal (`TauCeti.nilpotentConeIdeal`) is generated in `O(𝔤)` by the invariant functions
vanishing at the origin, that is, it is the ideal `Subalgebra.symmetricAlgebraHilbertIdeal` of the
coinvariants of the comodule `𝔤*`. It is a homogeneous ideal, so the cone is stable under scaling,
and it is a subcomodule, so the cone is stable under the adjoint action of `G`
(`TauCeti.nilpotentConeSubcomodule`). The quotient ring is the full coordinate ring of the zero
fibre; no reduction is taken.

Adjoint-invariant polynomials are constant on rational adjoint orbits and, for a finite-type group
over an algebraically closed field, across the closure order on `TauCeti.Comodule.VectorOrbit k H 𝔤`
(`TauCeti.lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials`,
`TauCeti.lift_eval_eq_of_mk_le_mk_of_mem_adjointInvariantPolynomials`), so the nilpotent cone is
closed under orbit specialization (`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_of_mk_le_mk`).
Similarly, the predicate `TauCeti.Comodule.VectorOrbit.IsNilpotentAd` of nilpotent rational adjoint
orbits is downward closed in the closure order (`TauCeti.Comodule.VectorOrbit.IsNilpotentAd.of_le`)
without any characteristic, connectedness, or Killing hypothesis, and the `k`-rational vectors
`{y : 𝔤 | mk y ≤ O}` whose orbit lies below a nilpotent orbit `O` decompose into `O` together with
the union of all strictly smaller nilpotent orbits
(`TauCeti.Comodule.VectorOrbit.setOf_mk_le_eq_union_biUnion_of_isNilpotentAd`).

The infinitesimal adjoint action of `x ∈ 𝔤` on `O(𝔤)` is the coadjoint action of `x` by
derivations (`TauCeti.differential_adjointPolynomialComoduleAlgebra`), so every group invariant is
a Lie invariant `S(𝔤*)^𝔤`. For a connected group over an algebraically closed field of
characteristic zero, a vector is fixed by the group exactly when the Lie algebra kills it, and the
two rings of invariants coincide (`TauCeti.adjointInvariantPolynomials_eq_lieInvariants`). When
the Killing form of `𝔤` is nondegenerate, the Lie-invariant functions of positive degree cut out the
`ad`-nilpotent elements (`TauCeti.isNilpotent_ad_iff_forall_lift_eval_eq_zero`). Hence the
`k`-points of the nilpotent cone are exactly the `ad`-nilpotent elements of `𝔤`
(`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff`), and for a connected Killing group the
rational orbits of these `k`-points are precisely the nilpotent `G`-orbits
(`TauCeti.image_vectorOrbit_mk_setOf_nilpotentConeIdeal_le_ker_lift_eval`). Each inclusion holds
under weaker hypotheses:
`ad`-nilpotent elements lie on the cone for every group with nondegenerate Killing form in
characteristic zero, and points of the cone are `ad`-nilpotent for every connected group over an
algebraically closed field of characteristic zero.

When `𝔤` is only reductive, `𝔤 = Z(𝔤) ⊕ ⁅𝔤, 𝔤⁆`, the linear functions vanishing on `⁅𝔤, 𝔤⁆` are
invariants of degree one, and the cone is cut out inside `⁅𝔤, 𝔤⁆`: its `k`-points are the
`ad`-nilpotent elements of the derived ideal
(`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad`). These
have zero central coordinate (`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_add_iff`), whereas
the `ad`-nilpotent elements of `𝔤` form the larger set `Z(𝔤) × 𝒩(⁅𝔤, 𝔤⁆)`: they are the sums of a
central element and a point of the cone
(`TauCeti.isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval`).

For a connected group whose Lie algebra has nondegenerate Killing form, over an algebraically
closed field of characteristic zero, the ideal of the cone is prime, so the cone is reduced
(`TauCeti.isPrime_nilpotentConeIdeal`, after Kostant). Without these hypotheses reducedness is not
established here, and the statement about `k`-points does not by itself say anything about points
with values in a nonreduced ring. For a connected affine group of finite type over an
algebraically closed field of characteristic zero, the trace-power polynomials
`x ↦ tr (ρ_M(x) ^ m)` of positive degree of a `d`-dimensional module `M` over `𝔤` lie in the ideal
of the cone. Over the coordinate ring of the cone, which is a `ℚ`-algebra, Newton's identities
then make the characteristic polynomial of the matrix `A` of the universal element acting on `M`
equal to `T ^ d`, and the Cayley–Hamilton theorem gives `A ^ d = 0` there. So every point of the
cone, with values in any semiring, acts on `M` by a matrix with `d`-th power zero.

The characteristic coefficients of `A` are Lie invariants as well, and all but the leading one
vanish at the origin, so they lie in the ideal of the cone directly, without Newton's identities.
Hence at every point of the cone with values in a commutative ring, the matrix of the point acting
on `M` has characteristic polynomial `T ^ d`. (Such a ring is always a `ℚ`-algebra, through `k`.)

## Main declarations

In this list a *connected group* is a connected affine group of finite type over an algebraically
closed field of characteristic zero, and the statements about orbit closures are for affine groups
of finite type over an algebraically closed field.

* `TauCeti.adjointPolynomialComoduleAlgebra`: the action of `G` on the polynomial functions on `𝔤`,
  with coaction on linear functions `TauCeti.adjointPolynomialComoduleAlgebra_coact_ι`.
* `TauCeti.adjointInvariantPolynomials`: the invariant polynomial functions `O(𝔤)^G`.
* `TauCeti.adjointInvariantPolynomials_le_lieInvariants` and
  `TauCeti.adjointInvariantPolynomials_eq_lieInvariants`: they are Lie invariants, and for a
  connected group they are all of them.
* `TauCeti.lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials` and
  `TauCeti.lift_eval_basePointsRepresentation_of_mem_lieInvariants`: invariant polynomial
  functions (and, for connected `G`, Lie-invariant polynomial functions) are constant on rational
  adjoint orbits.
* `TauCeti.nilpotentConeIdeal`: the ideal of the zero fibre of the adjoint quotient.
* `TauCeti.mem_adjointInvariantPolynomials_iff_mem_coinvariants` and
  `TauCeti.nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal`: the invariants and the ideal of
  the cone, in terms of the coinvariants of the symmetric algebra of the comodule `𝔤*`.
* `TauCeti.mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint`: the invariant
  polynomials are the functions that are invariant under the points of the group with values in all
  commutative algebras.
* `BialgHom.map_dualMap_mem_adjointInvariantPolynomials`: the differential of a homomorphism of
  groups pulls invariant polynomials back to invariant polynomials.
* `TauCeti.nilpotentConeIdeal_isHomogeneous` and `TauCeti.nilpotentConeSubcomodule`: the ideal
  is stable under scaling and under the adjoint action.
* `TauCeti.nilpotentConeComoduleAlgebra`: the descended coaction on the full quotient ring
  of the nilpotent cone, with computation and intertwining laws
  `TauCeti.nilpotentConeComoduleAlgebra_coact_mk` and
  `TauCeti.nilpotentConeComoduleAlgebra_coactAlgHom_comp_mk`.
* `TauCeti.polynomialCoact_eval_ι`: evaluating the group leg of a linear polynomial coaction at
  `g⁻¹` and the polynomial leg at the coordinates `x` of `z` gives the linear polynomial evaluated
  on `Ad(g) z`.
* `TauCeti.lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials`,
  `TauCeti.lift_eval_eq_of_mk_le_mk_of_mem_adjointInvariantPolynomials`, and
  `TauCeti.nilpotentConeIdeal_le_ker_lift_eval_of_mk_le_mk`: invariance of adjoint-invariant
  polynomials and stability of the nilpotent cone along the adjoint orbit closure order.
* `TauCeti.nilpotentConeIdeal_le_ker_lift_eval_basePointsRepresentation_iff`: the `k`-points of
  the nilpotent cone are stable under the adjoint action of rational points.
* `TauCeti.isNilpotent_ad_of_basePointsRepresentation_eq_smul`: an element scaled by the adjoint
  action of a rational point, by a factor that is not a root of unity, is nilpotent.
* `TauCeti.Comodule.VectorOrbit.charpoly_ad_eq_of_mk_le_mk` and
  `TauCeti.Comodule.VectorOrbit.isNilpotentAd_iff_of_le`: the characteristic polynomial of `ad`, and
  so nilpotency, is constant on adjoint orbit closures.
* `TauCeti.Comodule.VectorOrbit.IsNilpotentAd`, `TauCeti.Comodule.VectorOrbit.IsNilpotentAd.of_le`,
  and `TauCeti.Comodule.VectorOrbit.setOf_mk_le_eq_union_biUnion_of_isNilpotentAd`: nilpotent
  rational adjoint orbits, downward closure in the closure order, and decomposition of the
  `k`-rational vectors `{y : 𝔤 | mk y ≤ O}` whose orbit lies in the closure of a nilpotent orbit
  `O`.
* `TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff`: for a connected group whose Lie algebra has
  nondegenerate Killing form, the `k`-points of the cone are the `ad`-nilpotent elements, and their
  rational orbits are the nilpotent `G`-orbits
  (`TauCeti.image_vectorOrbit_mk_setOf_nilpotentConeIdeal_le_ker_lift_eval`). One inclusion,
  `TauCeti.nilpotentConeIdeal_le_ker_lift_eval_of_isNilpotent`, needs only characteristic zero and
  the nondegenerate Killing form; the other,
  `TauCeti.isNilpotent_ad_of_nilpotentConeIdeal_le_ker_lift_eval`, needs only a connected group.
  More generally, for a connected group the `k`-points of the cone act nilpotently on every
  finite-dimensional module (`TauCeti.isNilpotent_toEnd_of_nilpotentConeIdeal_le_ker_lift_eval`).
* `TauCeti.ι_mem_nilpotentConeIdeal`: for a connected group, the linear functions vanishing on
  `⁅𝔤, 𝔤⁆` lie in the ideal of the cone, so the cone lies in the derived ideal `⁅𝔤, 𝔤⁆`, and so do
  its `k`-points (`TauCeti.mem_derivedSeries_of_nilpotentConeIdeal_le_ker_lift_eval`). When `𝔤` is
  reductive this kills the central coordinates.
* `TauCeti.nilpotentConeIdeal_le_ker_iff`: for a connected group, a ring homomorphism kills the
  ideal of the cone exactly when it kills the Lie invariants of positive degree; in particular the
  `k`-points of the cone are the common zeros of these invariants.
* `TauCeti.nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants` and
  `TauCeti.ringKrullDim_quotient_nilpotentConeIdeal`: for a connected group, the ideal of the cone
  is generated by the Lie invariants of positive degree, and when `𝔤` has nondegenerate Killing
  form the cone has dimension `dim 𝔤 - rank 𝔤`
  (`TauCeti.ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants`).
* `TauCeti.exists_isRegular_ofList_eq_nilpotentConeIdeal`: for a connected group whose Lie algebra
  has nondegenerate Killing form, the cone is a complete intersection, its ideal being generated by
  a regular sequence of `rank 𝔤` homogeneous invariants of positive degree
  (`TauCeti.exists_isRegular_ofList_eq_symmetricAlgebraHilbertIdeal_lieInvariants`).
* `TauCeti.isPrime_radical_nilpotentConeIdeal`: for a connected group whose Lie algebra has
  nondegenerate Killing form, the cone is irreducible, the radical of its ideal being prime
  (`TauCeti.isPrime_radical_symmetricAlgebraHilbertIdeal_lieInvariants`).
* `TauCeti.isPrime_nilpotentConeIdeal`: for such a group the ideal of the cone is itself prime, so
  the cone is reduced as well as irreducible
  (`TauCeti.isPrime_symmetricAlgebraHilbertIdeal_lieInvariants`).
* `TauCeti.nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad`: for a
  connected group with reductive Lie algebra, the `k`-points of the cone are the `ad`-nilpotent
  elements of the derived ideal. In the coordinates `𝔤 = Z(𝔤) ⊕ ⁅𝔤, 𝔤⁆` the point `z + y` lies on
  the cone exactly when `z = 0` and `ad y` is nilpotent
  (`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_add_iff`), while the `ad`-nilpotent elements are
  the sums of an arbitrary central element and a point of the cone
  (`TauCeti.isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval`).
* `Module.Basis.genericActionMatrix_pow_card_apply_mem_nilpotentConeIdeal`: for a connected
  affine group of finite type over an algebraically closed field of characteristic zero, the
  universal element of the cone acts nilpotently with a uniform bound. In a basis of size `d` of a
  module `M` over the Lie algebra, the `d`-th power of the generic action matrix vanishes in the
  coordinate ring of the cone, because the trace-power polynomials of positive degree lie in its
  ideal (`TauCeti.tracePowerPolynomial_mem_nilpotentConeIdeal`). Consequently every point of the
  cone, with values in any semiring, acts on `M` by a matrix whose `d`-th power vanishes
  (`TauCeti.map_genericActionMatrix_pow_card_eq_zero_of_nilpotentConeIdeal_le_ker`).
* `TauCeti.charpoly_map_genericActionMatrix_eq_X_pow_of_nilpotentConeIdeal_le_ker`: for a
  connected group, at every point of the cone with values in a commutative ring the generic action
  matrix of a module of rank `d` over the Lie algebra has characteristic polynomial `X ^ d`.

## References

* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963),
  327–404.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, §1.3, §3.2, and §6.2.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 10.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v

attribute [local instance] Derivation.adjointComodule

section Basic

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- The polynomial functions `Sym(𝔤*)` on the Lie algebra `𝔤` of `Spec H`, as a comodule algebra:
`Spec H` acts on them through the contragredient of the adjoint representation.

This is not a global instance; select it explicitly or as a local instance. -/
@[implicit_reducible]
noncomputable def adjointPolynomialComoduleAlgebra :
    ComoduleAlgebra k H (SymmetricAlgebra k (Module.Dual k 𝔤)) :=
  letI := Comodule.dual k H 𝔤
  ComoduleAlgebra.symmetricAlgebra k H (Module.Dual k 𝔤)

attribute [local instance] adjointPolynomialComoduleAlgebra

/-- The coaction on a linear function on the Lie algebra, viewed as a polynomial function, is its
coaction `TauCeti.Comodule.dualCoact` under the contragredient of the adjoint representation. -/
theorem adjointPolynomialComoduleAlgebra_coact_ι (φ : Module.Dual k 𝔤) :
    Comodule.coact (R := k) (C := H) (SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ) =
      (SymmetricAlgebra.ι k (Module.Dual k 𝔤)).rTensor H
        (Comodule.dualCoact (R := k) (H := H) (M := 𝔤) φ) := by
  let := Comodule.dual k H 𝔤
  rw [ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply,
    Comodule.symmetricAlgebraCoact_ι, Comodule.dual_coact]

/-- The polynomial functions on the Lie algebra which are invariant under the adjoint action: the
coordinate ring of the adjoint quotient `𝔤 // G`. -/
noncomputable def adjointInvariantPolynomials :
    Subalgebra k (SymmetricAlgebra k (Module.Dual k 𝔤)) :=
  ComoduleAlgebra.coinvariants k H (SymmetricAlgebra k (Module.Dual k 𝔤))

section Evaluation

variable {A : Type u} [CommRing A] [Algebra k A]

attribute [local instance] Comodule.dual

/-- Evaluating the group leg of a coacted linear polynomial at `g⁻¹` and its polynomial leg at
the coordinates `x` of `z` gives the linear polynomial evaluated on `Ad(g) z`.
The hypothesis `hx` identifies `x` with evaluation at `z` after base change to `A`. -/
theorem polynomialCoact_eval_ι
    (g : WithConv (H →ₐ[k] A)) (x : Module.Dual k 𝔤 →ₗ[k] A) (z : A ⊗[k] 𝔤)
    (hx : ∀ φ, x φ = Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] φ) z)
    (φ : Module.Dual k 𝔤) :
    Algebra.TensorProduct.lift (SymmetricAlgebra.lift x) (g⁻¹).ofConv
        (fun _ _ ↦ Commute.all _ _)
        (Comodule.coact (R := k) (C := H) (SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ)) =
      Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] φ)
        ((Derivation.adjointAction (CommAlgCat.of k A) g).val z) := by
  obtain rfl : x = (Module.Dual.baseChange A).flip z := LinearMap.ext fun ψ ↦ by
    rw [hx, Module.Dual.baseChangeEvaluation_one_tmul, LinearMap.flip_apply]
  have htranslate := DFunLike.congr_fun
    (ComoduleAlgebra.lift_liftBaseChange_endOfPoint (g⁻¹).ofConv
      ((Module.Dual.baseChange A).flip z))
    (SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ)
  simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    TensorProduct.mk_apply, AlgHom.comp_apply] at htranslate
  rw [ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply, ← htranslate,
    Module.Dual.liftBaseChange_flip_baseChange,
    Comodule.baseChangeEvaluation_dual_endOfPoint, inv_inv,
    Derivation.hom_adjointAction]
  exact congrArg (Module.Dual.baseChangeEvaluation (1 ⊗ₜ[k] φ))
    (Derivation.adjointComodule_endOfPoint_eq_adjointActionHom (CommAlgCat.of k A) g z)

end Evaluation

variable {k H}

/-- A polynomial function on the Lie algebra is invariant when its coaction is trivial. -/
@[simp]
theorem mem_adjointInvariantPolynomials {p : SymmetricAlgebra k (Module.Dual k 𝔤)} :
    p ∈ adjointInvariantPolynomials k H ↔
      Comodule.coact (R := k) (C := H) p = p ⊗ₜ[k] (1 : H) :=
  ComoduleAlgebra.mem_coinvariants

/-- **The infinitesimal action on polynomial functions.** A tangent vector `d` at the identity acts
on the polynomial functions on `𝔤` by the coadjoint derivation of the corresponding element of
`𝔤`. -/
theorem differential_adjointPolynomialComoduleAlgebra
    (d : Derivation k H (Bialgebra.CounitAlgebra k H k))
    (p : SymmetricAlgebra k (Module.Dual k 𝔤)) :
    Comodule.differential (R := k) (H := H) d p =
      SymmetricAlgebra.lieModuleDerivation k 𝔤 (Module.Dual k 𝔤)
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm d) p := by
  let := Comodule.dual k H 𝔤
  have h : Comodule.differential (R := k) (H := H) (M := Module.Dual k 𝔤) d =
      LieModule.toEnd k 𝔤 (Module.Dual k 𝔤)
        ((Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm d) := by
    ext φ x
    rw [Comodule.differential_dual_apply, Derivation.differential_adjointComodule,
      LieModule.toEnd_apply_apply, Module.Dual.lie_apply]
  rw [ComoduleAlgebra.differential_symmetricAlgebra, h,
    SymmetricAlgebra.lieModuleDerivation_apply, Derivation.coeFn_coe]

/-- Invariant polynomial functions on the Lie algebra are killed by the coadjoint action of the Lie
algebra. No connectedness or characteristic assumption is needed. -/
theorem adjointInvariantPolynomials_le_lieInvariants :
    adjointInvariantPolynomials k H ≤ SymmetricAlgebra.lieInvariants k 𝔤 (Module.Dual k 𝔤) :=
  fun p hp ↦ SymmetricAlgebra.mem_lieInvariants.mpr fun x ↦ by
    have h := Comodule.differential_eq_zero_of_coact_eq_tmul_one
      (mem_adjointInvariantPolynomials.mp hp)
      (Derivation.cotangentDualLieEquiv (R := k) (H := H) x)
    rwa [differential_adjointPolynomialComoduleAlgebra, LieEquiv.symm_apply_apply] at h

variable (k H) in
/-- **The ideal of the nilpotent cone.** The ideal of `O(𝔤)` generated by the invariant polynomial
functions vanishing at the origin: the ideal of the scheme-theoretic zero fibre of the adjoint
quotient map `𝔤 → 𝔤 // G`. It is the ideal `Subalgebra.symmetricAlgebraHilbertIdeal` of the
coinvariants of the comodule `𝔤*`. -/
noncomputable def nilpotentConeIdeal : Ideal (SymmetricAlgebra k (Module.Dual k 𝔤)) :=
  (adjointInvariantPolynomials k H).symmetricAlgebraHilbertIdeal

/-- An invariant polynomial function vanishing at the origin lies in the ideal of the nilpotent
cone. -/
theorem mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)} (hp : p ∈ adjointInvariantPolynomials k H)
    (hp₀ : SymmetricAlgebra.algebraMapInv p = 0) : p ∈ nilpotentConeIdeal k H :=
  Subalgebra.mem_symmetricAlgebraHilbertIdeal_of_mem hp hp₀

/-- **The universal property of the ideal of the nilpotent cone.** An ideal contains it exactly
when it contains every invariant polynomial function vanishing at the origin. -/
theorem nilpotentConeIdeal_le_iff {I : Ideal (SymmetricAlgebra k (Module.Dual k 𝔤))} :
    nilpotentConeIdeal k H ≤ I ↔
      ∀ p ∈ adjointInvariantPolynomials k H, SymmetricAlgebra.algebraMapInv p = 0 → p ∈ I :=
  Subalgebra.symmetricAlgebraHilbertIdeal_le_iff

/-- The origin lies on the nilpotent cone: its ideal is contained in the augmentation ideal. -/
theorem nilpotentConeIdeal_le_ker_algebraMapInv :
    nilpotentConeIdeal k H ≤
      RingHom.ker ((SymmetricAlgebra.algebraMapInv :
        SymmetricAlgebra k (Module.Dual k 𝔤) →ₐ[k] k) : _ →+* k) :=
  nilpotentConeIdeal_le_iff.mpr fun _ _ hp₀ ↦ hp₀

/-- **The nilpotent cone is a cone.** Its ideal is homogeneous: it is generated by the homogeneous
components of positive degree of the invariant polynomial functions, which are again invariant. -/
theorem nilpotentConeIdeal_isHomogeneous :
    (nilpotentConeIdeal k H).IsHomogeneous
      (SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤)) :=
  let _ : Comodule k H (Module.Dual k 𝔤) := Comodule.dual k H 𝔤
  Subalgebra.isHomogeneous_symmetricAlgebraHilbertIdeal fun n _ hp ↦
    ComoduleAlgebra.decompose_mem_coinvariants_symmetricAlgebra hp n

/-- **The nilpotent cone is stable under the adjoint action.** The coaction carries its ideal into
the ideal it generates in `O(𝔤) ⊗ H`, since it is generated by invariants. -/
theorem coact_mem_map_includeLeft_nilpotentConeIdeal {p : SymmetricAlgebra k (Module.Dual k 𝔤)}
    (hp : p ∈ nilpotentConeIdeal k H) :
    Comodule.coact (R := k) (C := H) p ∈
      (nilpotentConeIdeal k H).map (Algebra.TensorProduct.includeLeft (R := k) (S := k)
        (A := SymmetricAlgebra k (Module.Dual k 𝔤)) (B := H)) :=
  ComoduleAlgebra.coact_mem_map_includeLeft_symmetricAlgebraHilbertIdeal hp

section Quotient

variable (k H)

local notation "P" => SymmetricAlgebra k (Module.Dual k 𝔤)
local notation "I" => nilpotentConeIdeal k H

/-- The polynomial coaction descends to the full coordinate ring of the nilpotent cone.
Its computation and intertwining laws are `nilpotentConeComoduleAlgebra_coact_mk` and
`nilpotentConeComoduleAlgebra_coactAlgHom_comp_mk`. -/
@[irreducible]
noncomputable def nilpotentConeComoduleAlgebra : ComoduleAlgebra k H (P ⧸ I) :=
  ComoduleAlgebra.quotient I fun _ hp ↦ coact_mem_map_includeLeft_nilpotentConeIdeal hp

/-- The descended coaction applies the quotient map to the polynomial tensor factor. -/
@[simp]
theorem nilpotentConeComoduleAlgebra_coact_mk (p : P) :
    letI := nilpotentConeComoduleAlgebra k H
    Comodule.coact (R := k) (C := H) (Ideal.Quotient.mk I p) =
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k H)
        (Comodule.coact (R := k) (C := H) p) := by
  unfold nilpotentConeComoduleAlgebra
  exact ComoduleAlgebra.quotient_coact_mk I
    (fun _ hp ↦ coact_mem_map_includeLeft_nilpotentConeIdeal hp) p

/-- The quotient map intertwines the polynomial and nilpotent-cone coactions. -/
theorem nilpotentConeComoduleAlgebra_coactAlgHom_comp_mk :
    letI := nilpotentConeComoduleAlgebra k H
    (ComoduleAlgebra.coactAlgHom k H (P ⧸ I)).comp (Ideal.Quotient.mkₐ k I) =
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (AlgHom.id k H)).comp
        (ComoduleAlgebra.coactAlgHom k H P) := by
  unfold nilpotentConeComoduleAlgebra
  exact ComoduleAlgebra.quotient_coactAlgHom_comp_mk I
    fun _ hp ↦ coact_mem_map_includeLeft_nilpotentConeIdeal hp

end Quotient

variable (k H) in
/-- The ideal of the nilpotent cone, as a subcomodule of the polynomial functions on the Lie
algebra: the adjoint action of `G` on `O(𝔤)` restricts to it, and so descends to the coordinate
ring of the cone. -/
noncomputable def nilpotentConeSubcomodule :
    Subcomodule k H (SymmetricAlgebra k (Module.Dual k 𝔤)) :=
  ComoduleAlgebra.spanSubcomodule (S := {p | p ∈ adjointInvariantPolynomials k H ∧
    SymmetricAlgebra.algebraMapInv p = 0}) fun _ ↦ And.left

/-- Membership in the subcomodule of the nilpotent cone is membership in its ideal. -/
@[simp]
theorem mem_nilpotentConeSubcomodule {p : SymmetricAlgebra k (Module.Dual k 𝔤)} :
    p ∈ nilpotentConeSubcomodule k H ↔ p ∈ nilpotentConeIdeal k H :=
  (ComoduleAlgebra.mem_spanSubcomodule _).trans <| by
    rw [nilpotentConeIdeal, Subalgebra.symmetricAlgebraHilbertIdeal_def]

/-- **Nilpotent elements lie on the nilpotent cone.** Over a field of characteristic zero, if the
Killing form of the Lie algebra is nondegenerate, then evaluation at an `ad`-nilpotent element kills
the ideal of the nilpotent cone. -/
theorem nilpotentConeIdeal_le_ker_lift_eval_of_isNilpotent [CharZero k]
    [LieAlgebra.IsKilling k 𝔤] {x : 𝔤} (hx : IsNilpotent (LieAlgebra.ad k 𝔤 x)) :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k) :=
  nilpotentConeIdeal_le_iff.mpr fun p hp hp₀ ↦
    isNilpotent_ad_iff_forall_lift_eval_eq_zero.mp hx p
      (adjointInvariantPolynomials_le_lieInvariants hp) hp₀

/-- **Adjoint-invariant polynomials are preserved by rational group points.** -/
theorem lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials
    (g : WithConv (H →ₐ[k] k)) (x : 𝔤) {p : SymmetricAlgebra k (Module.Dual k 𝔤)}
    (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 (Comodule.basePointsRepresentation 𝔤 g x)) p =
      SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p := by
  let _ := Comodule.dual k H 𝔤
  exact Comodule.lift_eval_basePointsRepresentation_of_mem_coinvariants x g hp

/-- **The nilpotent cone is stable under rational group points.** An element lies on the
nilpotent cone exactly when its image under the adjoint action of a rational point does. -/
@[simp]
theorem nilpotentConeIdeal_le_ker_lift_eval_basePointsRepresentation_iff
    (g : WithConv (H →ₐ[k] k)) (x : 𝔤) :
    nilpotentConeIdeal k H ≤ RingHom.ker
        (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 (Comodule.basePointsRepresentation 𝔤 g x)) :
          _ →+* k) ↔
      nilpotentConeIdeal k H ≤
        RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k) := by
  simp only [nilpotentConeIdeal_le_iff, RingHom.mem_ker, RingHom.coe_coe]
  exact forall₂_congr fun p hp ↦ by
    rw [lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials g x hp]

/-- **Adjoint-invariant polynomials are constant on adjoint orbit closures**, for an affine group of
finite type over an algebraically closed field. -/
theorem lift_eval_eq_of_mk_le_mk_of_mem_adjointInvariantPolynomials [IsAlgClosed k]
    [Algebra.FiniteType k H] {x y : 𝔤}
    (h : (Comodule.VectorOrbit.mk y : Comodule.VectorOrbit k H 𝔤) ≤ Comodule.VectorOrbit.mk x)
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)} (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) p =
      SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p := by
  let _ := Comodule.dual k H 𝔤
  exact Comodule.VectorOrbit.lift_eval_eq_of_mk_le_mk_of_mem_coinvariants h hp

/-- **The nilpotent cone is closed under adjoint orbit specialization.** For an affine group of
finite type over an algebraically closed field, if the adjoint orbit of `y` lies below that of `x`
in the closure order and `x` lies on the nilpotent cone, so does `y`. -/
theorem nilpotentConeIdeal_le_ker_lift_eval_of_mk_le_mk [IsAlgClosed k] [Algebra.FiniteType k H]
    {x y : 𝔤}
    (h : (Comodule.VectorOrbit.mk y : Comodule.VectorOrbit k H 𝔤) ≤ Comodule.VectorOrbit.mk x)
    (hx : nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k)) :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) : _ →+* k) :=
  nilpotentConeIdeal_le_iff.mpr fun p hp hp₀ ↦ by
    rw [RingHom.mem_ker, RingHom.coe_coe,
      lift_eval_eq_of_mk_le_mk_of_mem_adjointInvariantPolynomials h hp]
    exact nilpotentConeIdeal_le_iff.mp hx p hp hp₀

end Basic

section Coinvariants

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

/-- The invariant polynomial functions on the Lie algebra are the coinvariants of the symmetric
algebra of the contragredient of the adjoint comodule. -/
theorem mem_adjointInvariantPolynomials_iff_mem_coinvariants
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)} :
    letI := Comodule.dual k H 𝔤
    p ∈ adjointInvariantPolynomials k H ↔
      p ∈ ComoduleAlgebra.coinvariants k H (SymmetricAlgebra k (Module.Dual k 𝔤)) := by
  let := Comodule.dual k H 𝔤
  -- Both coactions are algebra maps extending the contragredient coaction on generators.
  have h : (letI := adjointPolynomialComoduleAlgebra k H
      ComoduleAlgebra.coactAlgHom k H (SymmetricAlgebra k (Module.Dual k 𝔤))) =
      Comodule.symmetricAlgebraCoact k H (Module.Dual k 𝔤) := by
    let := adjointPolynomialComoduleAlgebra k H
    refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun φ ↦ ?_)
    simp only [LinearMap.coe_comp, LinearMap.coe_ofClass, Function.comp_apply,
      ComoduleAlgebra.coactAlgHom_apply, adjointPolynomialComoduleAlgebra_coact_ι,
      Comodule.symmetricAlgebraCoact_ι, Comodule.dual_coact]
  have hp : (letI := adjointPolynomialComoduleAlgebra k H
      Comodule.coact (R := k) (C := H) p) = Comodule.symmetricAlgebraCoact k H _ p := by
    let := adjointPolynomialComoduleAlgebra k H
    rw [← ComoduleAlgebra.coactAlgHom_apply, h]
  rw [mem_adjointInvariantPolynomials, hp, ComoduleAlgebra.mem_coinvariants,
    ComoduleAlgebra.symmetricAlgebra_coact, AlgHom.toLinearMap_apply]

/-- The ideal of the adjoint nilpotent cone is the ideal generated by the coinvariants of the
symmetric algebra of the contragredient of the adjoint comodule vanishing at the origin. -/
theorem nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal :
    letI := Comodule.dual k H 𝔤
    nilpotentConeIdeal k H = (ComoduleAlgebra.coinvariants k H
      (SymmetricAlgebra k (Module.Dual k 𝔤))).symmetricAlgebraHilbertIdeal := by
  let := Comodule.dual k H 𝔤
  refine le_antisymm (nilpotentConeIdeal_le_iff.mpr fun p hp hp₀ ↦ ?_)
    (Subalgebra.symmetricAlgebraHilbertIdeal_le_iff.mpr fun p hp hp₀ ↦ ?_)
  · exact Subalgebra.mem_symmetricAlgebraHilbertIdeal_of_mem
      (mem_adjointInvariantPolynomials_iff_mem_coinvariants.mp hp) hp₀
  · exact mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials
      (mem_adjointInvariantPolynomials_iff_mem_coinvariants.mpr hp) hp₀

section Points

attribute [local instance] Derivation.adjointComodule

/-- **Invariant polynomials are invariant under all points of the group.** -/
theorem _root_.AlgHom.lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials {A : Type*}
    [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (z : A ⊗[k] 𝔤)
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)} (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip (Comodule.endOfPoint 𝔤 g z)) p =
      SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p := by
  let _ := Comodule.dual k H 𝔤
  exact Comodule.lift_flip_baseChange_endOfPoint_of_mem_coinvariants (WithConv.toConv g) z
    (mem_adjointInvariantPolynomials_iff_mem_coinvariants.mp hp)

/-- **The invariant polynomials are the functions on `𝔤` which are invariant under all points of the
group.** -/
theorem mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)} :
    p ∈ adjointInvariantPolynomials k H ↔
      ∀ (A : Type u) [CommRing A] [Algebra k A] (g : H →ₐ[k] A) (z : A ⊗[k] 𝔤),
        SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip (Comodule.endOfPoint 𝔤 g z)) p =
          SymmetricAlgebra.lift ((Module.Dual.baseChange A).flip z) p := by
  let _ := Comodule.dual k H 𝔤
  refine ⟨fun hp A _ _ g z ↦
    g.lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials z hp, fun h ↦ ?_⟩
  refine mem_adjointInvariantPolynomials_iff_mem_coinvariants.mpr <|
    Comodule.mem_coinvariants_iff_lift_flip_baseChange_endOfPoint.mpr fun A _ _ g z ↦ ?_
  -- A commutative semiring that is an algebra over the field `k` is a ring.
  let : CommRing A := { Algebra.semiringToRing k with mul_comm := mul_comm }
  exact h A g.ofConv z

/-- **Pullback of invariant polynomials.** The differential of a homomorphism of groups pulls
invariant polynomials back to invariant polynomials. -/
theorem _root_.BialgHom.map_dualMap_mem_adjointInvariantPolynomials {K : Type u} [CommRing K]
    [HopfAlgebra k K] [Module.Finite k (Bialgebra.CotangentSpace k K)] (φ : H →ₐc[k] K)
    {p : SymmetricAlgebra k (Module.Dual k (Module.Dual k (Bialgebra.CotangentSpace k H)))}
    (hp : p ∈ adjointInvariantPolynomials k H) :
    SymmetricAlgebra.map k (Derivation.dualCotangentMap φ).dualMap p ∈
      adjointInvariantPolynomials k K := by
  refine mem_adjointInvariantPolynomials_iff_lift_flip_baseChange_endOfPoint.mpr fun A _ _ g z ↦ ?_
  rw [SymmetricAlgebra.lift_flip_baseChange_map_dualMap,
    SymmetricAlgebra.lift_flip_baseChange_map_dualMap, LinearMap.baseChange_eq_lTensor,
    φ.lTensor_dualCotangentMap_endOfPoint (WithConv.toConv g),
    AlgHom.lift_flip_baseChange_endOfPoint_of_mem_adjointInvariantPolynomials _ _ hp]

end Points

end Coinvariants

section Connected

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum H)]

attribute [local instance] adjointPolynomialComoduleAlgebra

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **Group and Lie invariants coincide.** For a connected affine group over an algebraically
closed field of characteristic zero, a polynomial function on the Lie algebra is invariant under
the adjoint action exactly when it is killed by the coadjoint action of the Lie algebra. -/
theorem adjointInvariantPolynomials_eq_lieInvariants :
    adjointInvariantPolynomials k H = SymmetricAlgebra.lieInvariants k 𝔤 (Module.Dual k 𝔤) :=
  le_antisymm adjointInvariantPolynomials_le_lieInvariants fun p hp ↦
    mem_adjointInvariantPolynomials.mpr <|
    (Comodule.coact_eq_tmul_one_iff_forall_differential_eq_zero p).mpr fun d ↦ by
      rw [differential_adjointPolynomialComoduleAlgebra]
      exact SymmetricAlgebra.mem_lieInvariants.mp hp _

/-- **Points of the nilpotent cone are the common zeros of the Lie invariants.** For a connected
affine group over an algebraically closed field of characteristic zero, a ring homomorphism `f`
out of the polynomial functions on the Lie algebra kills the ideal of the nilpotent cone exactly
when it kills every polynomial function that is killed by the coadjoint action and vanishes at the
origin. For `f` the evaluation at an element `x` of the Lie algebra, this says that `x` lies on the
cone exactly when it is a common zero of these invariants. -/
theorem nilpotentConeIdeal_le_ker_iff {S F : Type*} [Semiring S]
    [FunLike F (SymmetricAlgebra k (Module.Dual k 𝔤)) S]
    [RingHomClass F (SymmetricAlgebra k (Module.Dual k 𝔤)) S] {f : F} :
    nilpotentConeIdeal k H ≤ RingHom.ker (f : SymmetricAlgebra k (Module.Dual k 𝔤) →+* S) ↔
      ∀ p ∈ SymmetricAlgebra.lieInvariants k 𝔤 (Module.Dual k 𝔤),
        SymmetricAlgebra.algebraMapInv p = 0 → f p = 0 := by
  simp only [nilpotentConeIdeal_le_iff, adjointInvariantPolynomials_eq_lieInvariants,
    RingHom.mem_ker, RingHom.coe_coe]

/-- **The ideal of the nilpotent cone is generated by Lie invariants.** For a connected affine
group over an algebraically closed field of characteristic zero, the ideal of the nilpotent cone is
the ideal generated by the polynomial functions on the Lie algebra that are killed by its coadjoint
action and vanish at the origin. -/
theorem nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants :
    nilpotentConeIdeal k H =
      (SymmetricAlgebra.lieInvariants k 𝔤 (Module.Dual k 𝔤)).symmetricAlgebraHilbertIdeal := by
  rw [nilpotentConeIdeal, adjointInvariantPolynomials_eq_lieInvariants]

/-- **The dimension of the nilpotent cone.** For a connected affine group of finite type over an
algebraically closed field of characteristic zero whose Lie algebra `𝔤` has nondegenerate Killing
form, the coordinate ring of the nilpotent cone has Krull dimension `dim 𝔤 - rank 𝔤`. -/
theorem ringKrullDim_quotient_nilpotentConeIdeal [LieAlgebra.IsKilling k 𝔤] :
    ringKrullDim (SymmetricAlgebra k (Module.Dual k 𝔤) ⧸ nilpotentConeIdeal k H) =
      (Module.finrank k 𝔤 - LieAlgebra.rank k 𝔤 : ℕ) := by
  rw [nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants]
  exact ringKrullDim_quotient_symmetricAlgebraHilbertIdeal_lieInvariants k 𝔤

/-- **Kostant: the nilpotent cone is a complete intersection.** For a connected affine group of
finite type over an algebraically closed field of characteristic zero whose Lie algebra `𝔤` has
nondegenerate Killing form, the ideal of the nilpotent cone is generated by `rank 𝔤` homogeneous
invariant polynomial functions of positive degree that form a regular sequence in `O(𝔤)`. -/
theorem exists_isRegular_ofList_eq_nilpotentConeIdeal [LieAlgebra.IsKilling k 𝔤] :
    ∃ rs : List (SymmetricAlgebra k (Module.Dual k 𝔤)), rs.length = LieAlgebra.rank k 𝔤 ∧
      (∀ r ∈ rs, r ∈ adjointInvariantPolynomials k H ∧
        ∃ d, 0 < d ∧ r ∈ SymmetricAlgebra.homogeneousSubmodule k (Module.Dual k 𝔤) d) ∧
      Ideal.ofList rs = nilpotentConeIdeal k H ∧
      RingTheory.Sequence.IsRegular (SymmetricAlgebra k (Module.Dual k 𝔤)) rs := by
  rw [nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants,
    adjointInvariantPolynomials_eq_lieInvariants]
  exact exists_isRegular_ofList_eq_symmetricAlgebraHilbertIdeal_lieInvariants k 𝔤

/-- **The nilpotent cone is irreducible.** For a connected affine group of finite type over an
algebraically closed field of characteristic zero whose Lie algebra `𝔤` has nondegenerate Killing
form, the radical of the ideal of the nilpotent cone is prime. -/
theorem isPrime_radical_nilpotentConeIdeal [LieAlgebra.IsKilling k 𝔤] :
    (nilpotentConeIdeal k H).radical.IsPrime := by
  rw [nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants]
  exact isPrime_radical_symmetricAlgebraHilbertIdeal_lieInvariants

/-- **Kostant: the nilpotent cone is reduced and irreducible.** For a connected affine group of
finite type over an algebraically closed field of characteristic zero whose Lie algebra `𝔤` has
nondegenerate Killing form, the ideal of the nilpotent cone is prime. In particular it is radical:
the nilpotent cone is a reduced and irreducible closed subscheme of `𝔤`. -/
theorem isPrime_nilpotentConeIdeal [LieAlgebra.IsKilling k 𝔤] :
    (nilpotentConeIdeal k H).IsPrime := by
  rw [nilpotentConeIdeal_eq_symmetricAlgebraHilbertIdeal_lieInvariants]
  exact isPrime_symmetricAlgebraHilbertIdeal_lieInvariants k 𝔤

/-- **The nilpotent cone lies in the derived ideal.** For a connected affine group over an
algebraically closed field of characteristic zero, a linear function on the Lie algebra vanishing on
all brackets, that is on the derived ideal `⁅𝔤, 𝔤⁆`, lies in the ideal of the nilpotent cone. So the
cone is a closed subscheme of the linear subspace `⁅𝔤, 𝔤⁆`. Only when `𝔤` is reductive does this
say that the cone has zero central coordinate
(`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_add_iff`). -/
theorem ι_mem_nilpotentConeIdeal {φ : Module.Dual k 𝔤} (hφ : ∀ x y : 𝔤, φ ⁅x, y⁆ = 0) :
    _root_.SymmetricAlgebra.ι k (Module.Dual k 𝔤) φ ∈ nilpotentConeIdeal k H := by
  refine mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials ?_
    (SymmetricAlgebra.algebraMapInv_ι φ)
  rw [adjointInvariantPolynomials_eq_lieInvariants]
  exact SymmetricAlgebra.ι_mem_lieInvariants_iff_apply_lie_eq_zero.mpr hφ

/-- **Points of the nilpotent cone lie in the derived ideal.** For a connected affine group over an
algebraically closed field of characteristic zero, if evaluation at an element `x` of the Lie
algebra kills the ideal of the nilpotent cone, then `x ∈ ⁅𝔤, 𝔤⁆`. -/
theorem mem_derivedSeries_of_nilpotentConeIdeal_le_ker_lift_eval {x : 𝔤}
    (hx : nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k)) :
    x ∈ LieAlgebra.derivedSeries k 𝔤 1 :=
  mem_derivedSeries_of_forall_lift_eval_eq_zero (nilpotentConeIdeal_le_ker_iff.mp hx)

/-- **Points of the nilpotent cone act nilpotently.** For a connected affine group over an
algebraically closed field of characteristic zero, if evaluation at an element `x` of the Lie
algebra kills the ideal of the nilpotent cone, then `x` acts nilpotently on every
finite-dimensional module over the Lie algebra. -/
theorem isNilpotent_toEnd_of_nilpotentConeIdeal_le_ker_lift_eval (M : Type*) [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] {x : 𝔤}
    (hx : nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k)) :
    IsNilpotent (LieModule.toEnd k 𝔤 M x) :=
  isNilpotent_toEnd_of_forall_lift_eval_eq_zero M (nilpotentConeIdeal_le_ker_iff.mp hx)

/-- **Points of the nilpotent cone are nilpotent.** For a connected affine group over an
algebraically closed field of characteristic zero, if evaluation at an element `x` of the Lie
algebra kills the ideal of the nilpotent cone, then `ad x` is nilpotent. -/
theorem isNilpotent_ad_of_nilpotentConeIdeal_le_ker_lift_eval {x : 𝔤}
    (hx : nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k)) :
    IsNilpotent (LieAlgebra.ad k 𝔤 x) :=
  isNilpotent_toEnd_of_nilpotentConeIdeal_le_ker_lift_eval 𝔤 hx

/-- **The rational points of the nilpotent cone.** For a connected affine group over an
algebraically closed field of characteristic zero whose Lie algebra has nondegenerate Killing form,
an element `x` of the Lie algebra lies on the nilpotent cone, that is evaluation at `x` kills its
ideal, exactly when `ad x` is nilpotent. -/
theorem nilpotentConeIdeal_le_ker_lift_eval_iff [LieAlgebra.IsKilling k 𝔤] {x : 𝔤} :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k) ↔
      IsNilpotent (LieAlgebra.ad k 𝔤 x) :=
  ⟨isNilpotent_ad_of_nilpotentConeIdeal_le_ker_lift_eval,
    nilpotentConeIdeal_le_ker_lift_eval_of_isNilpotent⟩

/-- **The rational points of the nilpotent cone of a group with reductive Lie algebra.** For a
connected affine group over an algebraically closed field of characteristic zero whose Lie algebra
is reductive, an element `x` of the Lie algebra lies on the nilpotent cone, that is evaluation at
`x` kills its ideal, exactly when `x` lies in the derived ideal `⁅𝔤, 𝔤⁆` and `ad x` is nilpotent.

The invariant linear functions are those vanishing on `⁅𝔤, 𝔤⁆`, so the cone has zero central
coordinate: unlike the set of `ad`-nilpotent elements, it contains no nonzero central element
(`TauCeti.nilpotentConeIdeal_le_ker_lift_eval_add_iff`). -/
theorem nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad
    [LieAlgebra.HasCentralRadical k 𝔤] {x : 𝔤} :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) : _ →+* k) ↔
      x ∈ LieAlgebra.derivedSeries k 𝔤 1 ∧ IsNilpotent (LieAlgebra.ad k 𝔤 x) := by
  rw [nilpotentConeIdeal_le_ker_iff,
    mem_derivedSeries_and_isNilpotent_ad_iff_forall_lift_eval_eq_zero]

/-- **The nilpotent cone of a group with reductive Lie algebra has zero central coordinate.** For a
connected affine group over an algebraically closed field of characteristic zero whose Lie algebra
`𝔤` is reductive, let `z` be central and `y ∈ ⁅𝔤, 𝔤⁆`. Then `z + y` lies on the nilpotent cone
exactly when the central coordinate `z` is zero and `ad y` is nilpotent. -/
theorem nilpotentConeIdeal_le_ker_lift_eval_add_iff [LieAlgebra.HasCentralRadical k 𝔤] {z y : 𝔤}
    (hz : z ∈ LieAlgebra.center k 𝔤) (hy : y ∈ LieAlgebra.derivedSeries k 𝔤 1) :
    nilpotentConeIdeal k H ≤
      RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 (z + y)) : _ →+* k) ↔
      z = 0 ∧ IsNilpotent (LieAlgebra.ad k 𝔤 y) := by
  rw [nilpotentConeIdeal_le_ker_iff, forall_lift_eval_add_eq_zero_iff hz hy]

/-- **The `ad`-nilpotent elements of a group with reductive Lie algebra.** For a connected affine
group over an algebraically closed field of characteristic zero whose Lie algebra `𝔤` is reductive,
`ad x` is nilpotent exactly when `x = z + y` with `z` central and `y` on the nilpotent cone. So the
`ad`-nilpotent locus `Z(𝔤) × 𝒩(⁅𝔤, 𝔤⁆)` is larger than the cone as soon as `𝔤` has nonzero
centre. -/
theorem isNilpotent_ad_iff_exists_mem_center_add_nilpotentConeIdeal_le_ker_lift_eval
    [LieAlgebra.HasCentralRadical k 𝔤] {x : 𝔤} :
    IsNilpotent (LieAlgebra.ad k 𝔤 x) ↔
      ∃ z ∈ LieAlgebra.center k 𝔤, ∃ y : 𝔤,
        nilpotentConeIdeal k H ≤
          RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 y) : _ →+* k) ∧
          z + y = x := by
  rw [isNilpotent_ad_iff_exists_mem_center_add]
  simp only [nilpotentConeIdeal_le_ker_lift_eval_iff_mem_derivedSeries_and_isNilpotent_ad,
    and_assoc]

section GenericActionMatrix

/-- For a connected affine group of finite type over an algebraically closed field of
characteristic zero, the trace-power polynomials `x ↦ tr (ρ_M(x) ^ m)` of positive degree of every
finite-dimensional module `M` over its Lie algebra lie in the ideal of the nilpotent cone. -/
theorem tracePowerPolynomial_mem_nilpotentConeIdeal {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] {m : ℕ} (hm : 0 < m) :
    tracePowerPolynomial k 𝔤 M m ∈ nilpotentConeIdeal k H := by
  refine mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials
    (by rw [adjointInvariantPolynomials_eq_lieInvariants]
        exact tracePowerPolynomial_mem_lieInvariants m) ?_
  -- a homogeneous element of positive degree lies in the irrelevant ideal
  exact SymmetricAlgebra.mem_irrelevant_iff_algebraMapInv_eq_zero.mp <|
    HomogeneousIdeal.mem_irrelevant_of_mem _ hm
      (tracePowerPolynomial_mem_homogeneousSubmodule (R := k) (L := 𝔤) (M := M) m)

variable {M : Type*} [AddCommGroup M] [Module k M]
  [LieRingModule (Module.Dual k (Bialgebra.CotangentSpace k H)) M]
  [LieModule k (Module.Dual k (Bialgebra.CotangentSpace k H)) M]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The universal element of the nilpotent cone is nilpotent.** For a connected affine group of
finite type over an algebraically closed field of characteristic zero and a basis `c` of size `d`
of a module `M` over its Lie algebra, every entry of the `d`-th power of the generic action matrix
lies in the ideal of the nilpotent cone. That is, `A ^ d = 0` in the coordinate ring of the cone,
where `A` is the matrix of the universal element of the cone acting on `M`. -/
theorem _root_.Module.Basis.genericActionMatrix_pow_card_apply_mem_nilpotentConeIdeal
    (c : Module.Basis κ k M) (p q : κ) :
    (genericActionMatrix k 𝔤 c ^ Fintype.card κ) p q ∈ nilpotentConeIdeal k H := by
  have := Module.Finite.of_basis c
  let I := nilpotentConeIdeal k H
  -- the coordinate ring of the cone is a vector space over a field of characteristic zero
  have := HasUniqueDiv.of_isTorsionFree k (SymmetricAlgebra k (Module.Dual k 𝔤) ⧸ I)
  have h := map_genericActionMatrix_pow_card_eq_zero (Ideal.Quotient.mk I) c
    fun j hj _ ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (tracePowerPolynomial_mem_nilpotentConeIdeal hj)
  have hpq := congrFun₂ h p q
  rw [← Matrix.map_pow, Matrix.map_apply, Matrix.zero_apply] at hpq
  exact Ideal.Quotient.eq_zero_iff_mem.mp hpq

/-- **Points of the nilpotent cone act nilpotently, with a uniform bound.** For a connected affine
group of finite type over an algebraically closed field of characteristic zero, let
`φ : O(𝔤) → B` be a point of the nilpotent cone with values in any semiring, possibly nonreduced:
a ring homomorphism killing the ideal of the cone. Let `A` be the generic action matrix of a module
`M` over the Lie algebra in a basis of size `d`. Then the matrix `φ A` of the point acting on `M`
satisfies `(φ A) ^ d = 0`. -/
theorem map_genericActionMatrix_pow_card_eq_zero_of_nilpotentConeIdeal_le_ker {B F : Type*}
    [Semiring B] [FunLike F (SymmetricAlgebra k (Module.Dual k 𝔤)) B]
    [RingHomClass F (SymmetricAlgebra k (Module.Dual k 𝔤)) B] (φ : F)
    (hφ : nilpotentConeIdeal k H ≤ RingHom.ker (φ : SymmetricAlgebra k (Module.Dual k 𝔤) →+* B))
    (c : Module.Basis κ k M) :
    (genericActionMatrix k 𝔤 c).map φ ^ Fintype.card κ = 0 := by
  ext p q
  rw [← RingHom.coe_coe φ, ← Matrix.map_pow, Matrix.map_apply, Matrix.zero_apply]
  exact hφ (c.genericActionMatrix_pow_card_apply_mem_nilpotentConeIdeal p q)

/-- **The characteristic polynomial of a module on the nilpotent cone.** For a connected affine
group over an algebraically closed field of characteristic zero, let `M` be a Lie module over its
Lie algebra with a basis `c` of size `N`. At every point of the nilpotent cone with values in a
commutative ring, that is after applying any ring homomorphism `f` killing the ideal of the cone,
the generic action matrix of `M` has characteristic polynomial `X ^ N`: its other characteristic
coefficients are invariant polynomial functions vanishing at the origin. -/
theorem charpoly_map_genericActionMatrix_eq_X_pow_of_nilpotentConeIdeal_le_ker {B : Type*}
    [CommRing B] {f : SymmetricAlgebra k (Module.Dual k 𝔤) →+* B}
    (hf : nilpotentConeIdeal k H ≤ RingHom.ker f) (c : Module.Basis κ k M) :
    ((genericActionMatrix k 𝔤 c).map f).charpoly = Polynomial.X ^ Fintype.card κ := by
  set A := genericActionMatrix k 𝔤 c
  have hcoeff (i : ℕ) (hi : i < Fintype.card κ) : f (A.charpoly.coeff i) = 0 := by
    refine hf (mem_nilpotentConeIdeal_of_mem_adjointInvariantPolynomials ?_
      (algebraMapInv_charpoly_coeff_genericActionMatrix_of_lt k 𝔤 c hi))
    rw [adjointInvariantPolynomials_eq_lieInvariants]
    exact charpoly_coeff_genericActionMatrix_mem_lieInvariants k 𝔤 c i
  rw [Matrix.charpoly_map, ← Matrix.charpoly_natDegree_eq_dim A]
  exact (Matrix.charpoly_monic A).map_eq_X_pow_of_map_coeff_eq_zero fun i hi ↦
    hcoeff i (A.charpoly_natDegree_eq_dim ▸ hi)

end GenericActionMatrix

end Connected

section ConnectedUnbundled

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **Lie-invariant polynomial functions are constant on rational adjoint orbits of a connected
group** of finite type over an algebraically closed field of characteristic zero. -/
theorem lift_eval_basePointsRepresentation_of_mem_lieInvariants
    {p : SymmetricAlgebra k (Module.Dual k 𝔤)}
    (hp : p ∈ SymmetricAlgebra.lieInvariants k 𝔤 (Module.Dual k 𝔤))
    (g : WithConv (H →ₐ[k] k)) (x : 𝔤) :
    SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 (Comodule.basePointsRepresentation 𝔤 g x)) p =
      SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 x) p :=
  lift_eval_basePointsRepresentation_of_mem_adjointInvariantPolynomials g x
    (by rwa [adjointInvariantPolynomials_eq_lieInvariants (H := FiniteTypeCommHopfAlgCat.of k H)])

end ConnectedUnbundled

section Scaled

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

/-- **An element scaled by the adjoint action is nilpotent.** If `Ad(g) x = c x` for a rational
point `g` and a scalar `c` that is not a root of unity, then `ad x` is nilpotent. The field may have
any characteristic. -/
theorem isNilpotent_ad_of_basePointsRepresentation_eq_smul {g : WithConv (H →ₐ[k] k)}
    {x : Module.Dual k (Bialgebra.CotangentSpace k H)} {c : k} (hc : ¬IsOfFinOrder c)
    (h : Comodule.basePointsRepresentation _ g x = c • x) :
    IsNilpotent (LieAlgebra.ad k _ x) := by
  refine (Algebra.IsIntegral.isIntegral (R := k) _).isNilpotent_of_mul_eq_smul_mul
    ((Group.isUnit g).map (Comodule.basePointsRepresentation (H := H) _)) hc ?_
  ext y
  simp [h]

end Scaled

namespace Comodule.VectorOrbit

section Predicate

variable {k : Type u} {H : Type v} [Field k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- A rational adjoint orbit is **nilpotent** when its elements act nilpotently under `ad`. -/
def IsNilpotentAd (O : VectorOrbit k H 𝔤) : Prop :=
  O.lift (fun x ↦ IsNilpotent (LieAlgebra.ad k 𝔤 x)) fun g x ↦ by
    rw [← Derivation.basePointsAdjointLieEquiv_apply]
    exact propext ((Derivation.basePointsAdjointLieEquiv g).isNilpotent_ad_apply_iff x)

/-- The orbit of `x ∈ 𝔤` is nilpotent precisely when `ad x` is nilpotent. -/
@[simp]
theorem isNilpotentAd_mk_iff {x : 𝔤} :
    (mk x : VectorOrbit k H 𝔤).IsNilpotentAd ↔ IsNilpotent (LieAlgebra.ad k 𝔤 x) := by
  rw [IsNilpotentAd, lift_mk]

/-- The zero adjoint orbit is nilpotent. -/
theorem isNilpotentAd_mk_zero : (mk (0 : 𝔤) : VectorOrbit k H 𝔤).IsNilpotentAd := by
  simp

end Predicate

section Closure

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

/-- **The characteristic polynomial of `ad` is constant on adjoint orbit closures.** The base field
is algebraically closed, of any characteristic, and the group is of finite type. -/
theorem charpoly_ad_eq_of_mk_le_mk {x y : 𝔤} (hle : (mk y : VectorOrbit k H 𝔤) ≤ mk x) :
    (LieAlgebra.ad k 𝔤 y).charpoly = (LieAlgebra.ad k 𝔤 x).charpoly := by
  classical
  let c := Module.Free.chooseBasis k 𝔤
  -- The coefficients of `charpoly (ad z)` are polynomial functions of `z`.
  have hcoeff (z : 𝔤) (i : ℕ) : (LieAlgebra.ad k 𝔤 z).charpoly.coeff i =
      SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 z)
        ((genericActionMatrix k 𝔤 c).charpoly.coeff i) := by
    rw [← LinearMap.charpoly_toMatrix _ c, LieAlgebra.ad, ← map_lift_eval_genericActionMatrix,
      ← RingHom.coe_coe (SymmetricAlgebra.lift (Module.Dual.eval k 𝔤 z)), Matrix.charpoly_map,
      Polynomial.coeff_map]
  ext i
  rw [← sub_eq_zero]
  have key := lift_eval_eq_zero_of_mk_le_mk_of_forall_lift_eval_basePointsRepresentation_eq_zero hle
    (p := (genericActionMatrix k 𝔤 c).charpoly.coeff i -
      algebraMap k _ ((LieAlgebra.ad k 𝔤 x).charpoly.coeff i)) fun g ↦ by
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, ← hcoeff,
      ← Derivation.basePointsAdjointLieEquiv_apply, ← LieAlgebra.conj_ad_apply,
      LinearEquiv.charpoly_conj, sub_self]
  rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, ← hcoeff] at key

/-- For an affine group of finite type over an algebraically closed field, two adjoint orbits that
are comparable in the closure order are both nilpotent or both not nilpotent. -/
theorem isNilpotentAd_iff_of_le {O O' : VectorOrbit k H 𝔤} (hle : O' ≤ O) :
    O'.IsNilpotentAd ↔ O.IsNilpotentAd := by
  induction O using VectorOrbit.ind with | h x =>
  induction O' using VectorOrbit.ind with | h y =>
  rw [isNilpotentAd_mk_iff, isNilpotentAd_mk_iff, LinearMap.isNilpotent_iff_charpoly,
    LinearMap.isNilpotent_iff_charpoly, charpoly_ad_eq_of_mk_le_mk hle]

/-- **Nilpotent orbits are downward closed in the closure order.** For any finite-type affine group
over an algebraically closed field, any rational adjoint orbit in the closure of a nilpotent orbit
is again nilpotent. -/
theorem IsNilpotentAd.of_le {O O' : VectorOrbit k H 𝔤} (hle : O' ≤ O)
    (hO : O.IsNilpotentAd) : O'.IsNilpotentAd :=
  (isNilpotentAd_iff_of_le hle).mpr hO

/-- **Decomposition of the `k`-rational vectors below a nilpotent orbit.** The `k`-rational vectors
`{y : 𝔤 | mk y ≤ O}` whose orbit lies in the closure of a nilpotent orbit `O` decompose into `O`
together with the union of all strictly smaller nilpotent orbits. -/
theorem setOf_mk_le_eq_union_biUnion_of_isNilpotentAd {O : VectorOrbit k H 𝔤}
    (hO : O.IsNilpotentAd) :
    {y : 𝔤 | (mk y : VectorOrbit k H 𝔤) ≤ O} =
      {y : 𝔤 | mk y = O} ∪
        ⋃ O' ∈ {O' : VectorOrbit k H 𝔤 | O'.IsNilpotentAd ∧ O' < O},
          {y : 𝔤 | mk y = O'} := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, exists_prop]
  refine ⟨fun hle ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨mk y, ⟨hO.of_le hle, hlt⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨-, hlt⟩, rfl⟩)
    · exact le_rfl
    · exact hlt.le

end Closure

end Comodule.VectorOrbit

section NilpotentCone

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]

/-- **Rational `G`-orbits on the nilpotent cone.** For a connected affine group of finite type over
an algebraically closed field of characteristic zero whose Lie algebra has nondegenerate Killing
form, the rational orbits of `k`-points of the nilpotent cone are the nilpotent `G`-orbits. -/
theorem image_vectorOrbit_mk_setOf_nilpotentConeIdeal_le_ker_lift_eval :
    Comodule.VectorOrbit.mk (k := k) (H := H) ''
        {x : Module.Dual k (Bialgebra.CotangentSpace k H) |
          nilpotentConeIdeal k H ≤
            RingHom.ker (SymmetricAlgebra.lift (Module.Dual.eval k _ x) : _ →+* k)} =
      {O : Comodule.VectorOrbit k H (Module.Dual k (Bialgebra.CotangentSpace k H)) |
        O.IsNilpotentAd} := by
  rw [← Set.image_preimage_eq
    {O : Comodule.VectorOrbit k H (Module.Dual k (Bialgebra.CotangentSpace k H)) | O.IsNilpotentAd}
    Comodule.VectorOrbit.mk_surjective]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Comodule.VectorOrbit.isNilpotentAd_mk_iff]
  exact nilpotentConeIdeal_le_ker_lift_eval_iff (H := FiniteTypeCommHopfAlgCat.of k H)

end NilpotentCone

end TauCeti
