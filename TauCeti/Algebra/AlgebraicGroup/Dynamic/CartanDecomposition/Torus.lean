/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Diagonalizable
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Torus
import TauCeti.Algebra.AlgebraicGroup.Torus.AlgebraicallyClosed
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive
import TauCeti.Algebra.AlgebraicGroup.Torus.Splitting
import TauCeti.Algebra.Bialgebra.GroupLike.Evaluation
import TauCeti.Algebra.Coalgebra.BaseChange

/-!
# The Cartan decomposition if the centralizer of the cocharacter is a torus

Let `R` be a discrete valuation ring with fraction field `K`, let `G` be an affine group of finite
type over `R`, and let `λ` be a cocharacter of `G` over `R` whose centralizer `Z(λ)` is a torus over
`R`, that is, smooth with geometric fibres that are tori. This happens if `G` is reductive and
`P(λ)` is a Borel subgroup over `R`, so that `G` is quasi-split. The torus need not be split: over a
finite extension of discrete valuation rings `S / R` it is a split torus.

This file proves three facts about the submonoid `Z(λ)⁺` of `Z(λ)(K)` of positive elements for
`G(R)` (`Subgroup.positiveSubmonoid`).

* The positive elements for `G(R)` are positive for every congruence subgroup of `G(R)`.
* The monoid `Z(λ)⁺` is finitely generated, up to elements of `G(R)`.
* If `R` is henselian with finite residue field, `G` is smooth with connected fibres, and `P(λ)` and
  `P(-λ)` are parabolic, then `G(K) = G(R) T G(R)` for a finitely generated submonoid `T` of
  `Z(λ)⁺`.

If `R` is the valuation ring of a nonarchimedean local field, then `Z(λ)⁺` itself is not finitely
generated in general, since it contains the group `Z(λ)(R)`.

The first two facts are the theorems of
`TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Diagonalizable` for the
closed subgroup `Z(λ)` of `G`. The third follows by the Cartan decomposition
`G(K) = G(R) Z(λ)⁺ G(R)` of `TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic`.

## Main results

* `TauCeti.Cocharacter.isMulCommutative_levi`: the groups of points of `Z(λ)` are commutative.
* `TauCeti.Cocharacter.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup`
* `TauCeti.Cocharacter.exists_fg_le_positiveSubmonoid_range`
* `TauCeti.Cocharacter.exists_fg_range_mul_map_mul_range_eq_univ`: the Cartan decomposition with a
  finitely generated monoid.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
* J. Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), §3.3.
-/

public section

open IsLocalRing TensorProduct WithConv TauCeti.HopfAlgebra
open scoped Pointwise

universe u

namespace TauCeti

/-- Let `D → G` be a homomorphism of affine groups, such that the coordinate algebra of `D_S` is
spanned by group-like elements. Then `D_S` is the diagonalizable group of an abstract group `X`. -/
private theorem exists_bialgHom_monoidAlgebra {R S H Q : Type u} [CommRing R] [CommRing S]
    [IsDomain S] [Algebra R S] [CommRing H] [HopfAlgebra R H] [CommRing Q] [HopfAlgebra R Q]
    [Module.Flat R Q] (q : H →ₐc[R] Q)
    (hQ : Subcoalgebra.groupLikeSetSpan (R := S) (C := S ⊗[R] Q) Set.univ = ⊤) :
    ∃ (X : Type u) (_ : CommGroup X) (π : S ⊗[R] H →ₐc[S] MonoidAlgebra S X),
      ∀ {L : Type u} [CommRing L] [Algebra R L] [Algebra S L]
        [IsScalarTower R S L] (g : WithConv (Q →ₐ[R] L)),
          AlgHom.baseChangePointsMulEquiv (K := S) (BialgHom.mapDomain q g) ∈
            (BialgHom.mapDomain π).range := by
  let e := GroupLike.evaluationBialgEquiv S (S ⊗[R] Q)
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top.1 hQ)
  let p := Bialgebra.TensorProduct.map (BialgHom.id S S) q
  refine ⟨_, GroupLike.instCommGroup, e.symm.toBialgHom.comp p, fun g ↦
    ⟨BialgHom.mapDomain e.toBialgHom (AlgHom.baseChangePointsMulEquiv g), ?_⟩⟩
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext' fun a h ↦ ?_)
  simp [p]

variable {R : Type u} [CommRing R]

/-- The fibres of a torus over `R` are tori, not only the geometric ones. -/
private theorem torus_baseChange {Q : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hQ : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R Q) (k : Type u)
    [Field k] [Algebra R k] :
    torusCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.baseChange (K := k) Q) :=
  torusCommHopfAlgProperty.of_baseChange k (AlgebraicClosure k) _ <|
    (torusCommHopfAlgProperty_iff_split _ _).1 <|
      (hQ.baseChange k).geometricFiber (AlgebraicClosure k)

variable [IsDomain R]

namespace Cocharacter

variable {H : Type u} [CommRing H] [HopfAlgebra R H] [Algebra.FiniteType R H]
  {l : H →ₐc[R] LaurentPolynomial R}

omit [IsDomain R] in
/-- The coordinate algebra of `Z(λ)` is flat if `Z(λ)` is a torus over `R`. -/
private theorem flat_levi
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l))) :
    Module.Flat R (H ⧸ (leviDefiningHopfIdeal l).toIdeal) :=
  have := hT.smooth
  inferInstanceAs (Module.Flat R
    (FiniteTypeCommHopfAlgCat.quotient (.of R H) (leviDefiningHopfIdeal l)))

/-- If the centralizer `Z(λ)` of a cocharacter `λ` is a torus over an integral domain `R`, then its
groups of points are commutative. -/
theorem isMulCommutative_levi
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l)))
    (A : Type u) [CommRing A] [Algebra R A] : IsMulCommutative (levi A l) := by
  have := flat_levi hT
  have : Coalgebra.IsCocomm (FractionRing R)
      (FractionRing R ⊗[R] (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :=
    torusCommHopfAlgProperty.isCocomm _ _ (torus_baseChange hT (FractionRing R))
  have : Coalgebra.IsCocomm R (H ⧸ (leviDefiningHopfIdeal l).toIdeal) :=
    Coalgebra.IsCocomm.of_baseChange_of_flat (K := FractionRing R)
  rw [← quotientPointsSubgroup_leviDefiningHopfIdeal l (.of R A)]
  exact CommHopfAlgCat.instIsMulCommutativeQuotientPointsSubgroup (.of R H)
    (leviDefiningHopfIdeal l) (CommAlgCat.of R A)

end Cocharacter

variable [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A torus over `R` has a coordinate algebra which is spanned by group-like elements over a finite
extension of `R`. -/
private theorem exists_groupLikeSetSpan_eq_top {Q : FiniteTypeCommHopfAlgCat.{u, u} R}
    (hQ : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R Q) :
    ∃ E : FiniteDVRExtension R K, Subcoalgebra.groupLikeSetSpan (R := E.localRing)
      (C := E.localRing ⊗[R] Q) Set.univ = ⊤ := by
  have hK := torus_baseChange hQ K
  obtain ⟨E, hE⟩ := hK.exists_finiteDVRExtension_split R
  let 𝒯 : IntegralModel.SmoothModel R K (FiniteTypeCommHopfAlgCat.baseChange (K := K) Q) :=
    ⟨Q, hQ.smooth, CategoryTheory.Iso.refl _⟩
  have h𝒯 : 𝒯.IsReductive :=
    𝒯.isReductive_iff.2 ⟨hK.reductive, (torus_baseChange hQ (ResidueField R)).reductive⟩
  exact ⟨E, h𝒯.groupLikeSetSpan_localRing_eq_top E hE⟩

namespace Cocharacter

variable {H : Type u} [CommRing H] [HopfAlgebra R H] [Algebra.FiniteType R H]
  {l : H →ₐc[R] LaurentPolynomial R}

/-- The map `G(R) → G(K)`. -/
local notation "ι" =>
  (AlgHom.mapValue (Algebra.ofId R K) : WithConv (H →ₐ[R] R) →* WithConv (H →ₐ[R] K))

/-- If `Z(λ)` is a torus over `R`, then it becomes diagonalizable over a finite extension of `R`. -/
private theorem exists_extension
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l))) :
    ∃ (E : FiniteDVRExtension R K) (X : Type u) (_ : CommGroup X)
      (π : E.localRing ⊗[R] H →ₐc[E.localRing] MonoidAlgebra E.localRing X),
      ∀ z ∈ levi K l, AlgHom.baseChangePointsMulEquiv (K := E.localRing)
        (AlgHom.mapValue (IsScalarTower.toAlgHom R K E.extensionField) z) ∈
          (BialgHom.mapDomain π).range := by
  have := flat_levi hT
  obtain ⟨E, hE⟩ := exists_groupLikeSetSpan_eq_top K hT
  obtain ⟨X, _, π, h⟩ := exists_bialgHom_monoidAlgebra
    (Bialgebra.Quotient.mkBialgHom (R := R) (leviDefiningHopfIdeal l).toIdeal) hE
  refine ⟨E, X, _, π, fun z hz ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (HopfIdeal.mem_range_mapDomain_mkBialgHom_iff _).2
    ((BialgHom.mem_levi_iff_toIdeal_le_ker l z).1 hz)
  rw [← BialgHom.mapDomain_mapValue_apply]
  exact h _

/-- Let the centralizer `Z(λ)` of `λ` be a torus over `R`, and let `N` and `N'` be subgroups of
`G(K)`. The elements of `Z(λ)(K)` that are positive for `G(R)` are positive for every congruence
subgroup of `G(R)`. -/
theorem positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l)))
    (N N' : Subgroup (WithConv (H →ₐ[R] K))) (J : Ideal R) :
    (ι).range.positiveSubmonoid N N' (levi K l).subtype ≤
      ((congruenceSubgroup R H J).map ι).positiveSubmonoid N N' (levi K l).subtype := by
  obtain ⟨E, X, _, π, hπ⟩ := exists_extension K hT
  have : Module.FaithfullyFlat R E.localRing := .of_flat_of_isLocalHom
  exact BialgHom.positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup hπ J

/-- Let the centralizer `Z(λ)` of `λ` be a torus over `R`. The monoid of positive elements of
`Z(λ)(K)` for `G(R)` is the product of a finitely generated submonoid `T` and of
`Z(λ)(K) ∩ G(R)`. -/
theorem exists_fg_le_positiveSubmonoid_range
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l))) :
    ∃ T : Submonoid (levi K l), T.FG ∧
      T ≤ (ι).range.positiveSubmonoid (unipotent K l) (unipotent K l.oppositeCocharacter)
        (levi K l).subtype ∧
      ∀ z ∈ (ι).range.positiveSubmonoid (unipotent K l) (unipotent K l.oppositeCocharacter)
        (levi K l).subtype, ∃ t ∈ T, t⁻¹ * z ∈ (ι).range.comap (levi K l).subtype := by
  obtain ⟨E, X, _, π, hπ⟩ := exists_extension K hT
  have : Module.FaithfullyFlat R E.localRing := .of_flat_of_isLocalHom
  refine BialgHom.exists_fg_le_positiveSubmonoid_range hπ ?_ ?_
  · simpa using BialgHom.range_subtype_levi_le_normalizer_unipotent (A := K) l
  · simpa using BialgHom.range_subtype_levi_le_normalizer_unipotent_oppositeCocharacter (A := K) l

variable [HenselianLocalRing R] [Finite (ResidueField R)]
  [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))]
  [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]

/-- **Cartan decomposition with a finitely generated monoid.** Let `R` be a henselian discrete
valuation ring with finite residue field and fraction field `K`, and let `G` be a smooth affine
group over `R` with connected fibres. Let `λ` be a cocharacter such that `P(λ)` and `P(-λ)` are
parabolic subgroups of `G` and the centralizer `Z(λ)` is a torus over `R`. Then
`G(K) = G(R) T G(R)` for a finitely generated monoid `T` of positive elements of `Z(λ)(K)`. -/
theorem exists_fg_range_mul_map_mul_range_eq_univ [Algebra.Smooth R H]
    (hl : HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l))
    (hl' : HopfIdeal.IsParabolicOver R (.of R H)
      (parabolicDefiningHopfIdeal l.oppositeCocharacter))
    (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty R
      (.quotient (.of R H) (leviDefiningHopfIdeal l))) :
    ∃ T : Submonoid (levi K l), T.FG ∧
      T ≤ (ι).range.positiveSubmonoid (unipotent K l) (unipotent K l.oppositeCocharacter)
        (levi K l).subtype ∧
      ((ι).range : Set (WithConv (H →ₐ[R] K))) * (T.map (levi K l).subtype : Set _) *
        ((ι).range : Set _) = Set.univ := by
  obtain ⟨T, hT, hTle, h⟩ := exists_fg_le_positiveSubmonoid_range K hT
  refine ⟨T, hT, hTle, Set.eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨x, z, hz, y, rfl⟩ := exists_mapValue_ofId_mul_mul_mapValue_ofId_eq hl hl' g
  obtain ⟨t, ht, w, hw⟩ := h z hz
  refine ⟨ι x * t, ⟨ι x, ⟨x, rfl⟩, t, ⟨t, ht, rfl⟩, rfl⟩, ι (w * y), ⟨_, rfl⟩, ?_⟩
  simp only [map_mul, hw]
  simp [mul_assoc]

end Cocharacter

end TauCeti
