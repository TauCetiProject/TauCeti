/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
public import TauCeti.NumberTheory.LocalField.AdjointModulus.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.FiniteIndex
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
import TauCeti.Algebra.AlgebraicGroup.Reductive.AdjointDeterminant
import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Determinant
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate

/-!
# The adjoint modulus and the unipotent radical

Let `E` be a nonarchimedean local field, let `k` be a field with a homomorphism to `E`, for instance
`k = E` or a number field with a completion `E`, and let `H` be an affine group of finite type over
`k`. If the identity component of `H` is reductive, then `|det Ad(h)| = 1` for all `h ∈ H(E)`: some
power of `h` lies in the identity component, where the determinant is one, and a positive real
number with a power equal to one is one. The determinant itself can be a nontrivial root of unity,
as for the orthogonal group `O₂`.

Let `N` be a smooth normal subgroup of `H` such that the identity component of `H ⧸ N` is reductive.
Then the adjoint modulus of `H` is computed on `N`:

`|det (Ad h | Lie H)| = |det (Ad h | Lie N)|`.

If `k` is perfect and `H` is reduced, for instance if `k` has characteristic zero, then the
unipotent radical `N = R_u(H)` is such a subgroup.

## Main results

* `TauCeti.LocalIntegration.adjointModulus_eq_one_of_reductive_identityComponent`: the adjoint
  modulus of a group with reductive identity component is trivial, in every characteristic.
* `TauCeti.LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq` and
  `TauCeti.LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_of_coinvariants`: the
  adjoint modulus is computed on a smooth normal subgroup `N` such that the identity component of
  the quotient by `N` is reductive.
* `TauCeti.LocalIntegration.adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical`: over a
  perfect field `k` the adjoint modulus of a reduced group is computed on the unipotent radical.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §§1.2, 11.21 and 14.2.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open CategoryTheory
open scoped NNReal

universe u

namespace TauCeti.LocalIntegration

/-- `adjointModulus_eq_one_of_reductive_identityComponent` for a group over the local field
itself. -/
private theorem adjointModulus_eq_one_of_reductive_identityComponent_self {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : FiniteTypeCommHopfAlgCat.{u, u} F}
    (hH : reductiveCommHopfAlgProperty F (FiniteTypeCommHopfAlgCat.identityComponent H)) :
    adjointModulus F H F = 1 := by
  ext1 g
  let I := HopfAlgebra.identityComponentHopfIdeal (k := F) (H := H)
  -- A power of `g` is a point `x` of the identity component.
  obtain ⟨n, hn, -, hg⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (FiniteTypeCommHopfAlgCat.finiteIndex_identityComponentPoints H).index_ne_zero g
  obtain ⟨x, hx⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).1 hg)
  -- The identity component has the same Lie algebra as the group.
  have hb : Function.Bijective (I.quotientLieHom (B := F)) := by
    refine ⟨I.quotientLieHom_injective, ?_⟩
    rw [← LieHom.range_eq_top, ← HopfIdeal.lieSubalgebra_eq_range]
    exact HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top
  rw [funext I.quotientLieHom_apply] at hb
  have hx₁ : adjointModulus F (FiniteTypeCommHopfAlgCat.identityComponent H) F x = 1 := by
    rw [adjointModulus_apply, hH.det_adjointRepresentation_eq_one, map_one, NNRat.cast_one]
  have h : adjointModulus F H F g ^ n = 1 := by
    rw [← map_pow, ← hx]
    exact (adjointModulus_mapDomain _ hb x).trans hx₁
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 h

variable {k E : Type u} [Field k] [Field E] [Algebra k E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

/-- **The adjoint modulus of a group with reductive identity component is trivial**, for an affine
group of finite type over a field `k` with a homomorphism to a nonarchimedean local field `E` of any
characteristic. The group may be disconnected. -/
theorem adjointModulus_eq_one_of_reductive_identityComponent
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent H)) :
    adjointModulus k H E = 1 := by
  ext1 g
  rw [← adjointModulus_baseChangePointsMulEquiv]
  exact DFunLike.congr_fun (adjointModulus_eq_one_of_reductive_identityComponent_self <|
    (FiniteTypeCommHopfAlgCat.reductive_identityComponent_baseChange_iff (K := E) H).mpr hH) _

/-- **The adjoint modulus of an extension of a group with reductive identity component.** Let `f` be
the coordinate map of a quotient homomorphism `H → Q` with smooth kernel `N` cut out by `I`, and
suppose that the identity component of `Q` is reductive. Then `|det (Ad h | Lie H)|` is
`|det (Ad h | Lie N)|` for every `h ∈ H(E)`. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq
    {Q H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hQ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent Q))
    (f : Q.obj ⟶ H.obj) (hf : Function.Injective f.hom) {I : HopfIdeal k H}
    (hker : CommHopfAlgCat.kernelHopfIdeal f = I) (hI : I.IsNormal)
    [Algebra.Smooth k (CommHopfAlgCat.quotient H.obj I)] (h : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E h =
      (normalizedAbsoluteValue E (LinearMap.det (hI.adjointRepresentation E h)) : ℝ≥0) := by
  have hQ₁ := DFunLike.congr_fun
    (adjointModulus_eq_one_of_reductive_identityComponent (E := E) hQ) (BialgHom.mapDomain f.hom h)
  rw [adjointModulus_apply, one_apply] at hQ₁
  rw [adjointModulus_apply,
    CommHopfAlgCat.Hom.det_adjointRepresentation_eq_mul_of_kernelHopfIdeal_eq f hf hker hI,
    map_mul, NNRat.cast_mul, hQ₁, mul_one]

/-- **The adjoint modulus is computed on a smooth normal subgroup** `N` of `H` such that the
identity component of `H ⧸ N` is reductive: `|det (Ad h | Lie H)|` is `|det (Ad h | Lie N)|`. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_det_of_coinvariants
    {H : FiniteTypeCommHopfAlgCat.{u, u} k} {N : HopfIdeal k H} (hN : N.IsNormal)
    (hQ : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.identityComponent
      ⟨CommHopfAlgCat.coinvariants hN,
        (finiteTypeCommHopfAlgProperty_iff _).mpr hN.finiteType_coinvariants⟩))
    [Algebra.Smooth k (CommHopfAlgCat.quotient H.obj N)] (h : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E h =
      (normalizedAbsoluteValue E (LinearMap.det (hN.adjointRepresentation E h)) : ℝ≥0) :=
  adjointModulus_eq_normalizedAbsoluteValue_det_of_kernelHopfIdeal_eq hQ
    (CommHopfAlgCat.coinvariantsι hN) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hN).injective
    (CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hN) hN h

/-- **Over a perfect field the adjoint modulus is computed on the unipotent radical**, for every
reduced affine group `H` of finite type over a perfect field `k` with a homomorphism to a
nonarchimedean local field `E`: `|det (Ad h | Lie H)|` is `|det (Ad h | Lie R_u(H))|`. In
characteristic zero every `H` is reduced. -/
theorem adjointModulus_eq_normalizedAbsoluteValue_det_unipotentRadical [PerfectField k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H] (h : WithConv (H →ₐ[k] E)) :
    adjointModulus k H E h = (normalizedAbsoluteValue E (LinearMap.det
      ((FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H).adjointRepresentation
        E h)) : ℝ≥0) :=
  have := (FiniteTypeCommHopfAlgCat.isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal
    H).smooth
  adjointModulus_eq_normalizedAbsoluteValue_det_of_coinvariants _
    H.reductive_identityComponent_coinvariants_unipotentRadical h

end TauCeti.LocalIntegration
