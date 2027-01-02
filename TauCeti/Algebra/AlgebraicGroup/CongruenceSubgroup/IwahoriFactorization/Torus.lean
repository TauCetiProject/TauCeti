/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Over
public import TauCeti.GroupTheory.Subgroup.IwahoriFactorization
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation

/-!
# Positive elements of a torus over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, let `G` be an affine group of finite
type over `R`, and let `T` be a closed subgroup of `G` that is a torus over `R`, that is, smooth
with geometric fibres that are tori. It need not be split. It splits over the discrete valuation
ring `S` of a place above `R` in some finite separable extension of `K`.

Let `Z` be a subgroup of `T(K)`, and let `N` and `N'` be subgroups of `G(K)`. This file proves two
facts about the submonoid `Z⁺` of `Z` of positive elements for `G(R)`, `N` and `N'`
(`Subgroup.positiveSubmonoid`).

* The positive elements for `G(R)` are positive for every congruence subgroup of `G(R)`.
* If `Z` normalizes `N` and `N'`, there is a finitely generated submonoid of `Z⁺` such that every
  element of `Z⁺` is a product of an element of this submonoid and an element of `G(R)`.

If `R` is the valuation ring of a nonarchimedean local field, then `Z⁺` itself is not finitely
generated in general. For instance, it contains the group `T(R)` if `Z = T(K)`, and if `T`
normalizes `N` and `N'`.

These are the theorems of
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Diagonalizable` for the
split torus over `S`.

## Main results

In the namespace `TauCeti.torusCommHopfAlgPropertyOver`:

* `positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup`: the first statement.
* `exists_fg_le_positiveSubmonoid_range`: the second statement.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
-/

public section

open TensorProduct WithConv TauCeti.HopfAlgebra
open scoped nonZeroDivisors

universe u

namespace TauCeti.torusCommHopfAlgPropertyOver

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type u} [Field K]
  [Algebra R K] [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra R H]
  [Algebra.FiniteType R H] {I : HopfIdeal R H}

/-- The map `G(R) → G(K)`. -/
local notation "ι" =>
  (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* WithConv (H →ₐ[R] K))

variable (K) in
/-- A closed subgroup that is a torus over `R` becomes diagonalizable over the discrete valuation
ring of a place above `R` in some finite separable extension of `K`. -/
private theorem exists_extension (hT : torusCommHopfAlgPropertyOver R (.quotient (.of R H) I)) :
    ∃ (E : FiniteDVRExtension R K) (X : Type u) (_ : CommGroup X)
      (π : E.localRing ⊗[R] H →ₐc[E.localRing] MonoidAlgebra E.localRing X),
      ∀ z ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R K),
        AlgHom.baseChangePointsMulEquiv (K := E.localRing)
          (AlgHom.mapValue (IsScalarTower.toAlgHom R K E.extensionField) z) ∈
            (BialgHom.mapDomain π).range := by
  -- The coordinate algebra of the closed subgroup is the quotient of `H` by its ideal.
  have : Algebra.Smooth R (H ⧸ I.toIdeal) := hT.smooth
  obtain ⟨E, hE⟩ := hT.exists_groupLikeSetSpan_localRing_eq_top K
  let q := Bialgebra.Quotient.mkBialgHom (R := R) I.toIdeal
  let e := GroupLike.evaluationBialgEquiv E.localRing (E.localRing ⊗[R] (H ⧸ I.toIdeal))
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 hE)
  refine ⟨E, _, GroupLike.instCommGroup,
    e.symm.toBialgHom.comp (Bialgebra.TensorProduct.map (.id _ _) q), fun z hz ↦ ?_⟩
  -- A point of the torus is a point `w` of the quotient. It is transported to `D(X)` along `e`.
  obtain ⟨w, rfl⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff_toIdeal_le_ker _ _ _ _).1 hz)
  rw [← BialgHom.mapDomain_mapValue_apply, BialgHom.baseChangePointsMulEquiv_mapDomain]
  refine ⟨e.mapDomainMulEquiv (AlgHom.baseChangePointsMulEquiv
    (AlgHom.mapValue (IsScalarTower.toAlgHom R K E.extensionField) w)), ?_⟩
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← BialgEquiv.mapDomainMulEquiv_symm_apply,
    MulEquiv.symm_apply_apply]

variable (hT : torusCommHopfAlgPropertyOver R (.quotient (.of R H) I))
  {Z : Subgroup (WithConv (H →ₐ[R] K))}
  (hZ : Z ≤ CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R K))

include hT hZ

/-- Let `T` be a closed subgroup of `G` that is a torus over `R`, let `Z` be a subgroup of `T(K)`,
and let `N` and `N'` be subgroups of `G(K)`. The elements of `Z` that are positive for `G(R)` are
positive for every congruence subgroup of `G(R)`. -/
theorem positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup
    (N N' : Subgroup (WithConv (H →ₐ[R] K))) (J : Ideal R) :
    (ι).range.positiveSubmonoid N N' Z.subtype ≤
      ((congruenceSubgroup R H J).map ι).positiveSubmonoid N N' Z.subtype := by
  obtain ⟨E, X, _, π, hπ⟩ := exists_extension K hT
  have : Module.FaithfullyFlat R E.localRing := .of_flat_of_isLocalHom
  exact π.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup R⁰
    (fun z hz ↦ hπ z (hZ hz)) J

/-- Let `T` be a closed subgroup of `G` that is a torus over `R`, and let `Z` be a subgroup of
`T(K)` that normalizes the subgroups `N` and `N'` of `G(K)`. There is a finitely generated monoid
`P` of positive elements of `Z` for `G(R)`, such that every positive element is a product of an
element of `P` and an element of `Z ∩ G(R)`. -/
theorem exists_fg_le_positiveSubmonoid_range {N N' : Subgroup (WithConv (H →ₐ[R] K))}
    (hN : Z ≤ Subgroup.normalizer N) (hN' : Z ≤ Subgroup.normalizer N') :
    ∃ P : Submonoid Z, P.FG ∧ P ≤ (ι).range.positiveSubmonoid N N' Z.subtype ∧
      ∀ z ∈ (ι).range.positiveSubmonoid N N' Z.subtype, ∃ t ∈ P,
        t⁻¹ * z ∈ (ι).range.comap Z.subtype := by
  obtain ⟨E, X, _, π, hπ⟩ := exists_extension K hT
  have : Module.FaithfullyFlat R E.localRing := .of_flat_of_isLocalHom
  exact π.exists_fg_le_positiveSubmonoid_range R⁰ (fun z hz ↦ hπ z (hZ hz)) hN hN'

end TauCeti.torusCommHopfAlgPropertyOver
