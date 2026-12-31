/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scale
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.RootSystem.Base
public import Mathlib.LinearAlgebra.RootSystem.Hom
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.SchematicDensity
import TauCeti.Algebra.AlgebraicGroup.Pinning.Reindex
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Homomorphisms which match tori and root vectors

Let `G` and `G'` be affine groups of finite type over a commutative ring `R`, with split maximal
tori `T` and `T'` and systems of root groups `x_i : 𝔾ₐ → G` and `x'_j : 𝔾ₐ → G'` for root data `P`
and `Q` (`TauCeti.SplitMaximalTorus.RootGroups`). Let `e` be an isomorphism from `P` to `Q`. This
file studies homomorphisms `φ : G' → G` whose restriction to `T'` is the isomorphism `T' ≅ T` which
`e` gives.

If the differential of `φ` sends the root vector `X'_{e(i)}` to `c X_i`, then
`φ(x'_{e(i)}(t)) = x_i(c t)`: a homomorphism `𝔾ₐ → G` with the weight `α_i` is determined by its
differential, since no multiple `n α_i` with `n ≥ 2` is a weight on the Lie algebra. If `c` is a
unit, then the relation of `SL₂` between opposite root groups gives
`φ(x'_{-e(i)}(t)) = x_{-i}(c⁻¹ t)`.

So if `R → S` is injective, a homomorphism `G'_S → G_S` of this kind for which the scalars `c` at
the simple roots are units of `R` is given over `R` on `T'` and on the root groups of the simple
roots and their negatives. If `R` is Noetherian and `G'` is flat with connected geometric fibres,
these subgroups are schematically dense, and the homomorphism is defined over `R`.

Homomorphisms are written contravariantly on coordinate Hopf algebras.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_comp_eq_gaScale_comp`: the restriction of `φ` to the
  root group of `e(i)`.
* `TauCeti.SplitMaximalTorus.RootGroups.rootHom_reflectionPerm_comp_eq_gaScale_comp`: the
  restriction of `φ` to the opposite root group.
* `TauCeti.SplitMaximalTorus.RootGroups.existsUnique_map_eq_of_rootVector`: a homomorphism over `S`
  which matches the tori, and the simple root vectors up to units of `R`, is defined over `R`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Section 4.1, and
  Exposé XXIII, Sections 1 to 4.
-/

public section

open CategoryTheory TauCeti.AdditiveGroup TauCeti.HopfIdeal WithConv
open scoped TensorProduct

universe u v w v' w'

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H L : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Algebra.FiniteType R L] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {ι' : Type v'}
  {Y' : Type w'} [AddCommGroup Y'] {T : SplitMaximalTorus R H r} {T' : SplitMaximalTorus R L r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} {Q : RootDatum ι' (ULift.{u} (Fin r) →₀ ℤ) Y'}
  (D : T.RootGroups P) (D' : T'.RootGroups Q) (e : P.Equiv Q)

omit [Algebra.FiniteType R L] in
/-- The coordinate map of a reindexed torus, as a map to the group algebra. -/
private theorem hom_reindex_coordinateMap
    (φ : (ULift.{u} (Fin r) →₀ ℤ) ≃+ (ULift.{u} (Fin r) →₀ ℤ)) :
    (T.reindex φ).coordinateMap.hom =
      (MonoidAlgebra.mapDomainBialgHom R (AddEquiv.toMultiplicative φ).toMonoidHom).comp
        T.coordinateMap.hom := by
  rw [reindex_coordinateMap, CommHopfAlgCat.hom_comp,
    SplitTorus.hom_characterCoordinateRingIso_hom, MonoidAlgebra.domCongrBialgEquiv_toBialgHom]

include D in
/-- The multiples `n e(α_i)` with `n ≥ 2` are not weights on the Lie algebra of `G` for the torus
`T` reindexed by `e`. -/
theorem adjointWeightSpace_reindex_ofAdd_root_pow_eq_bot
    [Module.Projective R (Bialgebra.CotangentSpace R H)] [P.IsReduced] (i : ι) {n : ℕ}
    (hn : 2 ≤ n) : Derivation.adjointWeightSpace
      (T.reindex e.weightEquiv.toAddEquiv).coordinateMap.hom
        (.ofAdd (Q.root (e.indexEquiv i)) ^ n) = ⊥ := by
  have hroot : e.weightEquiv (P.root i) = Q.root (e.indexEquiv i) := by
    simp [RootPairing.Hom.root_weightMap_apply]
  refine (congrArg _ (ofAdd_nsmul n (Q.root (e.indexEquiv i))).symm).trans ?_
  refine (T.adjointWeightSpace_reindex _ _).trans
    (Eq.trans ?_ (D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn))
  refine congrArg _ (Eq.trans (congrArg _ ?_) (ofAdd_nsmul n (P.root i)))
  rw [← hroot, ← map_nsmul]
  exact e.weightEquiv.toAddEquiv.symm_apply_apply _

section Hom

variable {f : H →ₐc[R] L}
  (hT : T'.coordinateMap.hom.comp f = (T.reindex e.weightEquiv.toAddEquiv).coordinateMap.hom)

include hT

/-- **Homomorphisms on root groups.** Let `φ : G' → G` restrict on the tori to the isomorphism given
by `e`. If the differential of `φ` sends the root vector `X'_{e(i)}` to `c X_i`, then
`φ(x'_{e(i)}(t)) = x_i(c t)`. -/
theorem rootHom_comp_eq_gaScale_comp [Module.Projective R (Bialgebra.CotangentSpace R H)]
    [P.IsReduced] {i : ι} {c : R}
    (h : Derivation.dualCotangentMap f
        (Derivation.cotangentLinearEquiv.symm (D'.rootVector (e.indexEquiv i))) =
      c • Derivation.cotangentLinearEquiv.symm (D.rootVector i)) :
    (D'.rootHom (e.indexEquiv i)).hom.comp f = (gaScale c).comp (D.rootHom i).hom := by
  have hroot : e.weightEquiv (P.root i) = Q.root (e.indexEquiv i) := by
    simp [RootPairing.Hom.root_weightMap_apply]
  refine (hT ▸ (D'.hasConjugationWeight _).comp f).eq_of_coeff_one
    (α := Multiplicative.ofAdd (Q.root (e.indexEquiv i))) ?_ (fun n hn ↦ ?_) fun a ↦ ?_
  · rw [hom_reindex_coordinateMap, ← hroot]
    exact ((D.hasConjugationWeight i).gaScale_comp c).mapDomainBialgHom_comp _
  · exact D.adjointWeightSpace_reindex_ofAdd_root_pow_eq_bot e i hn
  · have h := LinearMap.congr_fun h (Bialgebra.cotangentMap R H a)
    rwa [Derivation.dualCotangentMap_apply_cotangentMap, LinearMap.smul_apply,
      cotangentLinearEquiv_symm_rootVector_apply_cotangentMap,
      cotangentLinearEquiv_symm_rootVector_apply_cotangentMap, smul_eq_mul,
      ← coeff_one_gaScale] at h

/-- A homomorphism which restricts on the tori to the isomorphism given by `e` sends the coroot of
`e(i)` to the coroot of `i`. -/
theorem cocharacter_coroot_comp (i : ι) :
    (T'.cocharacter Q (Q.coroot (e.indexEquiv i))).comp f = T.cocharacter P (P.coroot i) := by
  rw [hom_reindex_coordinateMap] at hT
  rw [cocharacter_def, cocharacter_def]
  refine (BialgHom.cocharacter_comp_of_comp_eq _ hT _).trans ?_
  congr 1
  refine MonoidHom.ext fun x ↦ ?_
  exact (LinearMap.coweightCocharacter_apply Q.toLinearMap _ _).trans <|
    (congrArg Multiplicative.ofAdd (e.coroot'_weightEquiv i x.toAdd)).trans
      (LinearMap.coweightCocharacter_apply P.toLinearMap _ _).symm

/-- **Homomorphisms on opposite root groups.** Let `φ : G' → G` restrict on the tori to the
isomorphism given by `e`, and let `c` be a unit. If `φ(x'_{e(i)}(t)) = x_i(c t)`, then
`φ(x'_{-e(i)}(t)) = x_{-i}(c⁻¹ t)`. -/
theorem rootHom_reflectionPerm_comp_eq_gaScale_comp {i : ι} {c : Rˣ}
    (h : (D'.rootHom (e.indexEquiv i)).hom.comp f = (gaScale (c : R)).comp (D.rootHom i).hom) :
    (D'.rootHom (Q.reflectionPerm (e.indexEquiv i) (e.indexEquiv i))).hom.comp f =
      (gaScale (↑c⁻¹ : R)).comp (D.rootHom (P.reflectionPerm i i)).hom := by
  have h₁ := (D'.hasOppositeRootRelation (e.indexEquiv i) (LaurentPolynomial R)).comp f
  have h₂ := (D.hasOppositeRootRelation i (LaurentPolynomial R)).gaScale_comp c
  rw [h, cocharacter_coroot_comp e hT] at h₁
  exact BialgHom.HasOppositeRootRelation.right_unique (a := 1) (by simpa using h₁)
    (by simpa using h₂)

end Hom

section Descent

variable [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R L)]

/-- A homomorphism over `S` which sends `x'_j(t)` to `x_i(c t)`, for a scalar `c` of `R`, is defined
over `R` on the root group of `j`. -/
private theorem exists_map_id_eq_rootHom_comp {S : Type u} [CommRing S] [Algebra R S]
    {F : S ⊗[R] H →ₐc[S] S ⊗[R] L} {i : ι} {j : ι'} {c : R}
    (h : ((D'.baseChange S).rootHom j).hom.comp F =
      (gaScale (algebraMap R S c)).comp ((D.baseChange S).rootHom i).hom) :
    ∃ f : H →ₐc[R] SymmetricAlgebra R R,
      (Bialgebra.TensorProduct.map (.id S S) (D'.rootHom j).hom).comp F =
        Bialgebra.TensorProduct.map (.id S S) f := by
  refine ⟨(gaScale c).comp (D.rootHom i).hom, ?_⟩
  rw [baseChange_rootHom, baseChange_rootHom,
    hom_baseChangeMap_comp_coordinateHopfAlgebraBaseChangeIso_hom,
    hom_baseChangeMap_comp_coordinateHopfAlgebraBaseChangeIso_hom, BialgHom.comp_assoc,
    ← BialgHom.comp_assoc (gaScale _), ← gaScalarTensorBialgEquiv_comp_map_gaScale,
    BialgHom.comp_assoc, ← TauCeti.Bialgebra.TensorProduct.map_id_comp] at h
  ext a
  exact (gaScalarTensorBialgEquiv (k := R) (K := S)).injective (DFunLike.congr_fun h a)

variable (S : Type u) [CommRing S] [Algebra R S] [FaithfulSMul R S] [IsNoetherianRing R]
  [Module.Flat R L] (b : P.Base)

include D D' e b

/-- **Descent of homomorphisms which match tori and simple root vectors.** Let `R` be Noetherian,
let `R → S` be injective, and suppose that `G'` is flat over `R` with connected geometric fibres.
Let `G'_S → G_S` be a homomorphism which restricts on the tori to the isomorphism given by `e`, and
whose differential sends the root vector `X'_{e(i)}`, for every `i` in the base `b`, to a multiple
of `X_i` by a unit of `R`. Then it is the base change of a unique homomorphism `G' → G` over `R`. -/
theorem existsUnique_map_eq_of_rootVector
    (hconn : ∀ (E : Type u) [Field E] [IsAlgClosed E] [Algebra R E],
      ConnectedSpace (PrimeSpectrum (E ⊗[R] L)))
    {F : S ⊗[R] H →ₐc[S] S ⊗[R] L}
    (hT : (T'.baseChange S).coordinateMap.hom.comp F =
      ((T.reindex e.weightEquiv.toAddEquiv).baseChange S).coordinateMap.hom)
    (hD : ∀ i ∈ b.support, ∃ c : Rˣ, Derivation.dualCotangentMap F
        (Derivation.cotangentLinearEquiv.symm ((D'.baseChange S).rootVector (e.indexEquiv i))) =
      algebraMap R S c • Derivation.cotangentLinearEquiv.symm ((D.baseChange S).rootVector i)) :
    ∃! f : H →ₐc[R] L, Bialgebra.TensorProduct.map (.id S S) f = F := by
  obtain hR | hR := subsingleton_or_nontrivial R
  · have := Module.subsingleton R L
    have := Module.subsingleton R (S ⊗[R] L)
    exact ⟨(Bialgebra.unitBialgHom R L).comp (Bialgebra.counitBialgHom R H),
      BialgHom.ext fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ BialgHom.ext fun _ ↦
        Subsingleton.elim _ _⟩
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  have hT' : (T'.baseChange S).coordinateMap.hom.comp F =
      ((T.baseChange S).reindex e.weightEquiv.toAddEquiv).coordinateMap.hom := by
    rw [hT, baseChange_reindex]
  refine existsUnique_map_eq_of_vanishingIdeal_eq_bot (π := T'.coordinateMap.hom)
    (x := fun j : {j // j ∈ (b.map e).support ∨ Q.reflectionPerm j j ∈ (b.map e).support} ↦
      (D'.rootHom j).hom) (fun E _ _ _ ↦ ?_) F
    ⟨(T.reindex e.weightEquiv.toAddEquiv).coordinateMap.hom, ?_⟩ ?_
  · have := hconn E
    have : Infinite E := IsAlgClosed.instInfinite
    simpa only [simpleRootTorusSubgroup_def, range_rootPoints] using
      D'.vanishingIdeal_map_simpleRootTorusSubgroup_eq_bot (b.map e) E
  · rw [hom_baseChange_coordinateMap, hom_baseChange_coordinateMap,
      BialgHom.monoidAlgebraBaseChange_def, BialgHom.monoidAlgebraBaseChange_def,
      BialgHom.comp_assoc] at hT
    ext a
    exact (MonoidAlgebra.scalarTensorBialgEquiv R S).injective (DFunLike.congr_fun hT a)
  · have hsupp {j : ι'} (hj : j ∈ (b.map e).support) : ∃ i ∈ b.support, e.indexEquiv i = j := by
      classical
      simpa [RootPairing.Base.support_map_eq] using hj
    rintro ⟨j, hj | hj⟩ <;> obtain ⟨i, hi, hij⟩ := hsupp hj <;> obtain ⟨c, hc⟩ := hD i hi <;>
      have h := (D.baseChange S).rootHom_comp_eq_gaScale_comp (D'.baseChange S) e hT' hc
    · exact D.exists_map_id_eq_rootHom_comp D' (hij ▸ h)
    · have h' := (D.baseChange S).rootHom_reflectionPerm_comp_eq_gaScale_comp (D'.baseChange S) e
        hT' (c := Units.map (algebraMap R S).toMonoidHom c) h
      rw [hij, Q.reflectionPerm_reflectionPerm_self] at h'
      exact D.exists_map_id_eq_rootHom_comp D' (c := ↑c⁻¹) (by simpa using h')

end Descent

end TauCeti.SplitMaximalTorus.RootGroups
