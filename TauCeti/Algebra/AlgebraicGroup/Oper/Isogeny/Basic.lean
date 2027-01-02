/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Oper.Gauge
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.CharZero
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Filtration
import TauCeti.Algebra.AlgebraicGroup.Oper.MapDomain
import TauCeti.Algebra.Group.TypeTags.Hom

/-!
# Opers along a based homomorphism

Let `G → G'` be a central isogeny of split reductive groups with étale kernel. The projection of a
semisimple group onto its adjoint group is an example if the centre of the group is étale, in
particular in characteristic zero; for `SL₂` the prime `2` has to be invertible. The isogeny maps a
split maximal torus `T` of `G` onto a split maximal torus `T'` of `G'`. On characters it is an
injective map `M' → M` which matches the roots of `G'` with those of `G`, and the coroots with the
coroots: a homomorphism of root data `f : P' → P` in the sense of `RootPairing.Hom`. If `b'` is a
base of `P'` and `b` is the matching base of `P`, then the notions of an oper for `G` and for `G'`
correspond.

The part of this structure that is used is recorded in two steps. Here `G → G'` is given by
`φ : H' →ₐc[R] H`, and `T → G` and `T' → G'` are homomorphisms of affine groups given by `π` and
`π'`.

* `BialgHom.IsBasedHom` is the compatibility with tori, root data and bases. It makes the two
  cocharacters `2ρ^∨` correspond (`BialgHom.IsBasedHom.cocharacter_comp`), and the homomorphism maps
  the gauge group `T(B) N(B)` of opers of `G` into that of `G'`
  (`BialgHom.IsBasedHom.mapDomain_mem_operGaugeGroup`). The kernel need not be étale: the projection
  `SL_p → PGL_p` in characteristic `p` is included.
* `BialgHom.IsBasedTangentIso`, a **based tangent isomorphism**, adds that `G → G'` is bijective on
  tangent vectors at the identity and that `M' → M` is injective. Then a connection on the trivial
  `G`-torsor is an oper exactly when its image on the trivial `G'`-torsor is one
  (`BialgHom.IsBasedTangentIso.isOper_derivationComp_iff`). As in `Derivation.IsOper`, the Borel
  reduction of the trivial torsor is always the constant one.

This complements `TauCeti.Algebra.AlgebraicGroup.Oper.MapDomain`, where the torus of `G'` is taken
to be `T` itself, acting through `T → G → G'`. The gauge group of opers of `G'` is then
`im(T(B)) N'(B)`, which is in general smaller than `T'(B) N'(B)`: for `SL₂ → PGL₂` the map
`T(B) → T'(B)` is the squaring map of `Bˣ`.

## Main definitions

* `BialgHom.IsBasedHom`: the compatibility of `G → G'` with the tori, the root data and the
  bases.
* `BialgHom.IsBasedTangentIso`: a based homomorphism which is bijective on tangent vectors and
  injective on characters.
* `BialgHom.IsBasedTangentIso.mapNegSimpleFrame`: the images in `𝔤'` of generators `fᵢ` of the
  weight spaces `𝔤_{-αᵢ}`, as generators of the weight spaces `𝔤'_{-α'ᵢ}`.

## Main results

* `BialgHom.IsBasedHom.comp` and `BialgHom.IsBasedTangentIso.comp`: both notions are stable under
  composition.
* `BialgHom.IsBasedHom.operGaugeGroup_inf_ker_mapDomain`: the elements of `T(B) N(B)` which
  become trivial in `G'(B)` are the points of the kernel of `T → T'`.
* `BialgHom.IsBasedHom.bijOn_mapDomain_unipotent`: over a field of characteristic zero
  `N(B) → N'(B)` is bijective if the differential is.
* `BialgHom.IsBasedTangentIso.hasOperSymbol_derivationComp_iff`: the symbol can be computed in `G'`.
* `BialgHom.IsBasedTangentIso.isOper_derivationComp_iff`: the oper condition can be checked in `G'`.

## References

* A. Beilinson, V. Drinfeld, *Opers*, [arXiv:math/0501398](https://arxiv.org/abs/math/0501398),
  §1.
* J. S. Milne, *Algebraic Groups* (2017), §23.a, for central isogenies and root data.
-/

public section

open TauCeti RootPairing WithConv Derivation

universe u v v' w w'

namespace BialgHom

section Defs

variable {R : Type u} {H H' : Type v} {ι ι' M M' N N' : Type*} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [CommRing H'] [HopfAlgebra R H']
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  {P : RootDatum ι M N} {P' : RootDatum ι' M' N'}

/-- **A based homomorphism** `G → G'`, given by `φ : H' →ₐc[R] H`, relative to homomorphisms `T → G`
and `T' → G'` from the split tori of root data `P` and `P'` with bases `b` and `b'`, given by `π`
and `π'`, and to a homomorphism of root data `f : P' → P`:

* `G → G'` restricts to the homomorphism `T → T'` given by the map `M' → M` of `f` on characters;
* `f` carries the simple roots of `b'` to simple roots of `b`.

A central isogeny of split reductive groups satisfies these conditions for split maximal tori and
matching bases. Neither the surjectivity of `G → G'` nor the finiteness or the centrality of its
kernel is part of the definition. -/
structure IsBasedHom (φ : H' →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M))
    (π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')) (b : P.Base) (b' : P'.Base)
    (f : P'.Hom P) : Prop where
  /-- `G → G'` restricts to the homomorphism `T → T'` given by `f` on characters. -/
  comp_eq : π.comp φ = (MonoidAlgebra.mapDomainBialgHom R
    f.weightMap.toAddMonoidHom.toMultiplicative).comp π'
  /-- The simple roots of `b'` correspond to simple roots of `b`. -/
  indexEquiv_mem_support : ∀ i ∈ b'.support, f.indexEquiv i ∈ b.support

/-- A **based tangent isomorphism**: a based homomorphism `G → G'` whose differential is bijective
and whose map `M' → M` on characters is injective. A central isogeny of split reductive groups with
étale kernel satisfies these conditions for split maximal tori and matching bases. Surjectivity of
`G → G'` and finiteness or centrality of its kernel play no role for opers on the trivial torsor
with its constant Borel reduction. -/
structure IsBasedTangentIso (φ : H' →ₐc[R] H) (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M))
    (π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')) (b : P.Base) (b' : P'.Base)
    (f : P'.Hom P) : Prop extends φ.IsBasedHom π π' b b' f where
  /-- The map on characters is injective. -/
  injective_weightMap : Function.Injective f.weightMap
  /-- The differential `𝔤 → 𝔤'` is bijective. -/
  bijective_dualCotangentMap : Function.Bijective (dualCotangentMap φ)

/-- The identity is a based homomorphism. -/
theorem IsBasedHom.id (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)) (b : P.Base) :
    (BialgHom.id R H).IsBasedHom π π b b (RootPairing.Hom.id P) where
  comp_eq := by
    ext
    simp
  indexEquiv_mem_support _ hi := by simpa using hi

/-- The identity is a based tangent isomorphism. -/
theorem IsBasedTangentIso.id (π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)) (b : P.Base) :
    (BialgHom.id R H).IsBasedTangentIso π π b b (RootPairing.Hom.id P) where
  toIsBasedHom := .id π b
  injective_weightMap _ _ hxy := by simpa using hxy
  bijective_dualCotangentMap := by
    rw [dualCotangentMap_id]
    exact Function.bijective_id

/-- **The composite of based homomorphisms `G → G' → G''` is a based homomorphism.** -/
theorem IsBasedHom.comp {H'' : Type v} {ι'' M'' N'' : Type*} [CommRing H'']
    [HopfAlgebra R H''] [AddCommGroup M''] [AddCommGroup N''] {P'' : RootDatum ι'' M'' N''}
    {φ : H' →ₐc[R] H} {φ' : H'' →ₐc[R] H'} {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
    {π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')}
    {π'' : H'' →ₐc[R] MonoidAlgebra R (Multiplicative M'')} {b : P.Base} {b' : P'.Base}
    {b'' : P''.Base} {f : P'.Hom P} {f' : P''.Hom P'} (h : φ.IsBasedHom π π' b b' f)
    (h' : φ'.IsBasedHom π' π'' b' b'' f') :
    (φ.comp φ').IsBasedHom π π'' b b'' (f.comp f') where
  comp_eq := by
    have hf : (f.comp f').weightMap.toAddMonoidHom.toMultiplicative =
        f.weightMap.toAddMonoidHom.toMultiplicative.comp
          f'.weightMap.toAddMonoidHom.toMultiplicative := by
      ext
      simp
    rw [← BialgHom.comp_assoc, h.comp_eq, BialgHom.comp_assoc, h'.comp_eq, ← BialgHom.comp_assoc,
      ← MonoidAlgebra.mapDomainBialgHom_comp, hf]
  indexEquiv_mem_support i hi := by
    simpa using h.indexEquiv_mem_support _ (h'.indexEquiv_mem_support i hi)

/-- The composite of based tangent isomorphisms is a based tangent isomorphism. -/
theorem IsBasedTangentIso.comp {H'' : Type v} {ι'' M'' N'' : Type*} [CommRing H'']
    [HopfAlgebra R H''] [AddCommGroup M''] [AddCommGroup N''] {P'' : RootDatum ι'' M'' N''}
    {φ : H' →ₐc[R] H} {φ' : H'' →ₐc[R] H'} {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
    {π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')}
    {π'' : H'' →ₐc[R] MonoidAlgebra R (Multiplicative M'')} {b : P.Base} {b' : P'.Base}
    {b'' : P''.Base} {f : P'.Hom P} {f' : P''.Hom P'} (h : φ.IsBasedTangentIso π π' b b' f)
    (h' : φ'.IsBasedTangentIso π' π'' b' b'' f') :
    (φ.comp φ').IsBasedTangentIso π π'' b b'' (f.comp f') where
  toIsBasedHom := h.toIsBasedHom.comp h'.toIsBasedHom
  injective_weightMap _ _ hxy :=
    h'.injective_weightMap (h.injective_weightMap (by simpa using hxy))
  bijective_dualCotangentMap := by
    rw [dualCotangentMap_comp]
    exact h'.bijective_dualCotangentMap.comp h.bijective_dualCotangentMap

end Defs

namespace IsBasedHom

section GaugeGroup

variable {R : Type u} {H H' : Type v} {ι ι' M M' N N' : Type*} [CommRing R]
  [CommRing H] [HopfAlgebra R H] [CommRing H'] [HopfAlgebra R H']
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} {φ : H' →ₐc[R] H}
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')} {b : P.Base} {b' : P'.Base} {f : P'.Hom P}
  (h : φ.IsBasedHom π π' b b' f) {B : Type*} [CommRing B] [Algebra R B]
include h

/-- On points, the restriction of `G → G'` to the tori is the homomorphism `T(B) → T'(B)` given by
`f` on characters. -/
theorem mapDomain_mapDomain (t : WithConv (MonoidAlgebra R (Multiplicative M) →ₐ[R] B)) :
    BialgHom.mapDomain φ (BialgHom.mapDomain π t) = BialgHom.mapDomain π'
      (DiagonalizableGroup.pointsMap f.weightMap.toAddMonoidHom.toMultiplicative t) := by
  rw [DiagonalizableGroup.pointsMap, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp, ← BialgHom.mapDomain_comp, h.comp_eq]

variable [Finite ι] [Finite ι']

/-- **A based homomorphism carries the cocharacter `2ρ^∨` of `G` to the cocharacter `2ρ^∨` of
`G'`.** -/
theorem cocharacter_comp :
    (π.cocharacter (P.twoWeylCocharacter b)).comp φ =
      π'.cocharacter (P'.twoWeylCocharacter b') := by
  rw [cocharacter_comp_of_comp_eq π h.comp_eq,
    twoWeylCocharacter_comp_weightMap h.indexEquiv_mem_support]

/-- **A based homomorphism maps the gauge group `T(B) N(B)` of opers of `G` into that of `G'`.** -/
theorem mapDomain_mem_operGaugeGroup {g : WithConv (H →ₐ[R] B)} (hg : g ∈ π.operGaugeGroup b B) :
    BialgHom.mapDomain φ g ∈ π'.operGaugeGroup b' B := by
  obtain ⟨t, n, hn, rfl⟩ := mem_operGaugeGroup_iff.mp hg
  rw [map_mul, h.mapDomain_mapDomain]
  refine mem_operGaugeGroup_iff.mpr ⟨_, BialgHom.mapDomain φ n, ?_, rfl⟩
  rw [← h.cocharacter_comp]
  exact mapDomain_mem_unipotent φ _ hn

/-- **The elements of `T(B) N(B)` which become trivial in `G'(B)`** are the points of the kernel of
`T → T'`, if `T' → G'` is a closed immersion and `G → G'` is injective on `B`-valued tangent vectors
at the identity. -/
theorem operGaugeGroup_inf_ker_mapDomain (hφ : Function.Injective (derivationComp (B := B) φ))
    (hπ' : Function.Surjective π') :
    π.operGaugeGroup b B ⊓ (BialgHom.mapDomain φ).ker =
      (DiagonalizableGroup.pointsMap (R := R) (A := B)
        f.weightMap.toAddMonoidHom.toMultiplicative).ker.map (BialgHom.mapDomain π) := by
  ext g
  constructor
  · rintro ⟨hg, hg' : BialgHom.mapDomain φ g = 1⟩
    obtain ⟨t, u, hu, rfl⟩ := mem_operGaugeGroup_iff.mp hg
    rw [map_mul, h.mapDomain_mapDomain] at hg'
    have hu' : BialgHom.mapDomain φ u = 1 := by
      refine Subgroup.disjoint_def.mp (π'.disjoint_range_mapDomain_unipotent_cocharacter
        (P'.twoWeylCocharacter b')) ?_ (h.cocharacter_comp ▸ mapDomain_mem_unipotent φ _ hu)
      rw [eq_inv_of_mul_eq_one_right hg']
      exact inv_mem ⟨_, rfl⟩
    obtain rfl : u = 1 :=
      injOn_mapDomain_unipotent hφ _ hu (one_mem _) (by rw [hu', map_one])
    rw [hu', mul_one] at hg'
    exact ⟨t, mapDomain_injective_of_surjective π' hπ' (by rw [hg', map_one]), (mul_one _).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨BialgHom.mapDomain_mem_operGaugeGroup b t, MonoidHom.mem_ker.mpr <| by
      rw [h.mapDomain_mapDomain, MonoidHom.mem_ker.mp ht, map_one]⟩

end GaugeGroup

/-- **The unipotent radicals of the Borel subgroups do not change along a based homomorphism with
bijective differential** over a field of characteristic zero: `N(B) → N'(B)` is bijective. The
cotangent spaces of `G` and `G'` at the identity are finite-dimensional. -/
theorem bijOn_mapDomain_unipotent {k H H' : Type u} {ι ι' M M' N N' : Type*} [Field k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Module.Finite k (Bialgebra.CotangentSpace k H)]
    [CommRing H'] [HopfAlgebra k H'] [Module.Finite k (Bialgebra.CotangentSpace k H')]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] [Finite ι] [Finite ι']
    {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} {φ : H' →ₐc[k] H}
    {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)}
    {π' : H' →ₐc[k] MonoidAlgebra k (Multiplicative M')} {b : P.Base} {b' : P'.Base}
    {f : P'.Hom P} (h : φ.IsBasedHom π π' b b' f)
    (hφ : Function.Bijective (dualCotangentMap φ)) {B : Type*} [CommRing B] [Algebra k B] :
    Set.BijOn (BialgHom.mapDomain (A := B) φ)
      (Cocharacter.unipotent B (π.cocharacter (P.twoWeylCocharacter b)))
      (Cocharacter.unipotent B (π'.cocharacter (P'.twoWeylCocharacter b'))) :=
  h.cocharacter_comp ▸ BialgHom.bijOn_mapDomain_unipotent hφ _ B

end IsBasedHom

namespace IsBasedTangentIso

section Oper

variable {R H H' M M' : Type u} {ι : Type v} {ι' : Type v'} {N : Type w} {N' : Type w'}
  [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing H'] [HopfAlgebra R H']
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
  {P : RootDatum ι M N} {P' : RootDatum ι' M' N'} {φ : H' →ₐc[R] H}
  {π : H →ₐc[R] MonoidAlgebra R (Multiplicative M)}
  {π' : H' →ₐc[R] MonoidAlgebra R (Multiplicative M')} {b : P.Base} {b' : P'.Base} {f : P'.Hom P}
  (h : φ.IsBasedTangentIso π π' b b' f) {B : Type*} [CommRing B] [Algebra R B]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]
  [Module.Finite R (Bialgebra.CotangentSpace R H')]
  [Module.Projective R (Bialgebra.CotangentSpace R H')]
  (e : ∀ i : b.support,
    R ≃ₗ[R] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i))))
include h

omit [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] in
/-- The weight space of `G'` for the character `-αᵢ` of `T`, acting through `T → G → G'`, is the
weight space for the character `-α'ᵢ` of `T'`. -/
private theorem adjointWeightSpace_comp (i : b'.support) :
    adjointWeightSpace (π.comp φ)
        (Multiplicative.ofAdd (-(P.root (f.supportEquiv h.indexEquiv_mem_support i)))) =
      adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i))) := by
  have hq : Function.Injective f.weightMap.toAddMonoidHom.toMultiplicative :=
    (AddMonoidHom.toMultiplicative_injective_iff _).mpr h.injective_weightMap
  have hi : Multiplicative.ofAdd (-(P.root (f.supportEquiv h.indexEquiv_mem_support i))) =
      f.weightMap.toAddMonoidHom.toMultiplicative (Multiplicative.ofAdd (-(P'.root i))) := by
    simp [Hom.root_weightMap_apply]
  rw [h.comp_eq, hi, adjointWeightSpace_mapDomainBialgHom_comp_of_injective _ hq]

/-- **The images of the generators `fᵢ`** of the weight spaces `𝔤_{-αᵢ}` under a based tangent
isomorphism, as generators of the weight spaces `𝔤'_{-α'ᵢ}`. -/
noncomputable def mapNegSimpleFrame (i : b'.support) :
    R ≃ₗ[R] adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i))) :=
  (Derivation.mapNegSimpleFrame h.bijective_dualCotangentMap e
    (f.supportEquiv h.indexEquiv_mem_support i)).trans
      (LinearEquiv.ofEq _ _ (h.adjointWeightSpace_comp i))

/-- The generator of `𝔤'_{-α'ᵢ}` is the image of the corresponding generator of `𝔤_{-αᵢ}` under the
differential. -/
-- Match before `ofAdd_neg` rewrites the character in the type of the weight space.
@[simp↓]
theorem coe_mapNegSimpleFrame_apply (i : b'.support) (r : R) :
    (h.mapNegSimpleFrame e i r : Module.Dual R (Bialgebra.CotangentSpace R H')) =
      dualCotangentMap φ (e (f.supportEquiv h.indexEquiv_mem_support i) r) := by
  rw [mapNegSimpleFrame, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Derivation.coe_mapNegSimpleFrame_apply]

/-- The differential carries `∑ᵢ ψᵢ fᵢ` to the combination of the images of the `fᵢ` with the same
coefficients. -/
theorem derivationComp_negSimpleTangent (ψ : b.support → B) :
    derivationComp (B := B) φ (negSimpleTangent e ψ) = negSimpleTangent (h.mapNegSimpleFrame e)
      (ψ ∘ f.supportEquiv h.indexEquiv_mem_support) := by
  rw [Derivation.derivationComp_negSimpleTangent h.bijective_dualCotangentMap,
    negSimpleTangent_apply, negSimpleTangent_apply,
    ← (f.supportEquiv h.indexEquiv_mem_support).sum_comp]
  simp

variable {e} [Finite ι] [Finite ι'] {A : Derivation R H (Bialgebra.CounitAlgebra R H B)}

/-- **The symbol does not change along a based tangent isomorphism**: with respect to the images of
the generators `fᵢ`, the image of a connection has the symbol of the connection. -/
@[simp]
theorem hasOperSymbol_derivationComp_iff {ψ : b.support → B} :
    HasOperSymbol (h.mapNegSimpleFrame e) (derivationComp (B := B) φ A)
        (ψ ∘ f.supportEquiv h.indexEquiv_mem_support) ↔ HasOperSymbol e A ψ := by
  rw [← Derivation.hasOperSymbol_derivationComp_iff h.bijective_dualCotangentMap, hasOperSymbol_iff,
    hasOperSymbol_iff, ← h.derivationComp_negSimpleTangent,
    Derivation.derivationComp_negSimpleTangent h.bijective_dualCotangentMap, ← h.cocharacter_comp,
    BialgHom.cocharacter_comp]

/-- **The oper condition can be checked after a based tangent isomorphism** `G → G'`: a connection
on the trivial `G`-torsor is an oper exactly when its image on the trivial `G'`-torsor is one. The
generators `e'` of the weight spaces of `G'` need not be related to those of `G`. -/
theorem isOper_derivationComp_iff (e' : ∀ i : b'.support,
    R ≃ₗ[R] adjointWeightSpace π' (Multiplicative.ofAdd (-(P'.root i)))) :
    IsOper e' (derivationComp (B := B) φ A) ↔ IsOper e A := by
  rw [isOper_congr_frame e' (h.mapNegSimpleFrame e), isOper_iff, isOper_iff]
  let σ := f.supportEquiv h.indexEquiv_mem_support
  exact ⟨fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ σ.symm, h.hasOperSymbol_derivationComp_iff.mp <| by
    simpa [σ, Function.comp_def] using hψ⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ σ, h.hasOperSymbol_derivationComp_iff.mpr hψ⟩⟩

end Oper

end IsBasedTangentIso

end BialgHom
