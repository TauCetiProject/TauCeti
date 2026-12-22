/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.BaseChange
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Thom
public import TauCeti.Topology.VectorBundle.SphereBundle.Pullback

/-!
# The Thom isomorphism of the codisc bundle pulled back along a map

Let `M` be a Riemannian manifold of dimension `n`, with unit codisc bundle `D*M` and unit
cosphere bundle `S*M` (`TauCeti.CotangentBundle.codiscPair`), and let `f : Z → M` be a continuous
map from an arbitrary space. The pullback of `(D*M, S*M)` to `Z`,

`(f*D*M, f*S*M) = ({(z, ξ) | ξ ∈ D*_{f z} M}, {(z, ξ) | ξ ∈ S*_{f z} M})`,

is the disc-sphere pair of the pullback `f*T*M` of the cotangent bundle for the pulled-back norm
of covectors (`TauCeti.CotangentBundle.pullbackCodiscPair`). Its points are pairs of a point of
`Z` and a covector at its image, so it is the fibre product of `f` with the pair `(D*M, S*M)`
over `M`; it maps to `(D*M, S*M)` by forgetting the point of `Z`
(`TauCeti.CotangentBundle.pullbackCodiscPairMap`). This file computes its relative homology: for
a Thom class `u` of `T*M`, for instance the Thom class of an orientation of `M`, the pulled-back
Thom class gives

`Hₚ₊ₙ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)`

over every commutative ring `K` (`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso`),
compatibly with the Thom isomorphism `Hₚ₊ₙ(D*M, S*M; K) ≅ Hₚ(M; K)` of
`TauCeti.CotangentBundle.codiscPairSingularHomologyIso` under the push-forwards along
`f*D*M → D*M` and `f`
(`TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso_hom_comp_map`). It holds for
every manifold over a ring with `2 = 0`
(`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero`, in the
namespace `TauCeti.CotangentBundle`) and for every oriented manifold over every ring
(`nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation`, in the same
namespace).

## Coefficients in the DG local system of a map

In the cotangent criterion of Barraud, Damian, Humilière and Oancea (their Proposition 5.9) the
shriek map of the projection `π : D*Q → Q` of a closed manifold is the Thom isomorphism
`π_! : H_*(Q; 𝓕) ≅ H_{*+n}(D*Q, S*Q; π^*𝓕)` with coefficients in a DG local system `𝓕` on `Q`.
For the DG local system `𝓕 = C_*(F')` of a map `f : Z → Q` (`TauCeti.fibrationLocalSystem`),
Brown's theorem over a path-connected base
(`TauCeti.BrownModel.quasiIso_projFibrationComparisonCochainMap_of_pathConnectedSpace`)
identifies the source with the homology of `Z`. Composed with the Thom isomorphism of this file,
it identifies the homology of `Q` with coefficients in `C_*(F')`, computed by any Brown model,
with the relative homology of `(f*D*Q, f*S*Q)` shifted down by `n`
(`TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair`). This is the target of `π_!`
read on the total space of `f` pulled back to `D*Q`; the identification of the DG homology of the
pair `(D*Q, S*Q)` with coefficients in `π^*C_*(F')` with this relative homology is not made here.

## Main definitions

* `TauCeti.CotangentBundle.pullbackCodiscPair`: the pair `(f*D*M, f*S*M)`.
* `TauCeti.CotangentBundle.pullbackCodiscPairMap`: its map to `(D*M, S*M)`.
* `TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso`:
  `Hₘ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)` from a Thom class of `T*M`, for `n + p = m`.
* `TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair`: the homology of `M` with
  coefficients in the DG local system of `f`, in degree `p`, is `Hₚ₊ₙ(f*D*M, f*S*M; K)`.

## Main results

* `TauCeti.CotangentBundle.pullbackCodiscPairSingularHomologyIso_hom_comp_map`: compatibility
  with the Thom isomorphism of `(D*M, S*M)`.
* `TauCeti.CotangentBundle.fibrationHomologyIsoPullbackCodiscPair_inv`: the inverse of
  `fibrationHomologyIsoPullbackCodiscPair` is the pulled-back Thom isomorphism followed by Brown's
  identification.
* `nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero`,
  `nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation`, in the
  namespace `TauCeti.CotangentBundle`: the isomorphism in characteristic two and for oriented
  manifolds.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §5 (Proposition 5.9 and its proof).
* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 (the Thom isomorphism).
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Module
open scoped Manifold

universe u

namespace TauCeti

namespace CotangentBundle

section Pair

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  {Z : Type u} [TopologicalSpace Z]

variable (I) in
/-- The pair `(f*D*M, f*S*M)` of the pullbacks of the unit codisc and cosphere bundles of a
Riemannian manifold along a continuous map `f : Z → M`: the disc-sphere pair of the pullback
`f*T*M` of the cotangent bundle for the pulled-back norm of covectors. -/
abbrev pullbackCodiscPair (f : C(Z, M)) : TopPair.{u} :=
  gaugeDiscSpherePair ((fun z : CotangentBundle I M ↦ ‖z.snd‖) ∘
    Pullback.lift (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f)

variable (I) in
/-- The map `(f*D*M, f*S*M) ⟶ (D*M, S*M)` forgetting the point of `Z`: the map of disc-sphere pairs
of the pulled-back norm of covectors, followed by the identification of `(D*M, S*M)` with the
disc-sphere pair of the norm. -/
def pullbackCodiscPairMap (f : C(Z, M)) : pullbackCodiscPair I f ⟶ codiscPair I M :=
  pullbackGaugeDiscSpherePairMap (fun z : CotangentBundle I M ↦ ‖z.snd‖) f ≫
    eqToHom (codiscPair_eq_gaugeDiscSpherePair I M).symm

@[simp]
theorem pullbackCodiscPairMap_fst_apply (f : C(Z, M))
    (v : (pullbackCodiscPair I f).fst) :
    (TopPair.Hom.fst (pullbackCodiscPairMap I f) v).val = Pullback.lift f v.val := by
  simp only [pullbackCodiscPairMap, TopPair.Hom.fst_comp, MorphismProperty.Comma.eqToHom_right,
    TopCat.hom_comp, ContinuousMap.comp_apply]
  exact (coe_eqToHom_codiscPair_eq_gaugeDiscSpherePair_symm_apply _).trans
    (pullbackGaugeDiscSpherePairMap_fst_apply f v)

@[simp]
theorem pullbackCodiscPairMap_snd_apply (f : C(Z, M))
    (v : (pullbackCodiscPair I f).snd) :
    (TopPair.Hom.snd (pullbackCodiscPairMap I f) v).val = Pullback.lift f v.val :=
  (congrArg Subtype.val (TopPair.Hom.w_apply (pullbackCodiscPairMap I f) v)).trans
    (pullbackCodiscPairMap_fst_apply f _)

variable [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

/-- The map `(f*D*M, f*S*M) ⟶ (D*M, S*M)` followed by the inclusion into the Thom pair of `T*M` is
the inclusion into the Thom pair of `f*T*M` followed by the map of Thom pairs of the pullback. -/
@[reassoc]
theorem pullbackCodiscPairMap_comp_codiscPairMap (f : C(Z, M)) :
    pullbackCodiscPairMap I f ≫ codiscPairMap I M =
      gaugeDiscSpherePairMap ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f) ≫
        pullbackThomPairMap (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f := by
  rw [pullbackCodiscPairMap, codiscPairMap_eq_eqToHom_comp, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  exact pullbackGaugeDiscSpherePairMap_comp_gaugeDiscSpherePairMap isFiberGauge_norm_snd f

variable (I) in
/-- **The Thom isomorphism of the codisc bundle pulled back along a map.** For a continuous map
`f : Z → M` to a Riemannian manifold of dimension `n` and a Thom class `u` of the cotangent bundle
with coefficients in a commutative ring `K`, the relative homology of `(f*D*M, f*S*M)` is the
homology of `Z` shifted by `n`: `Hₘ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)` for `n + p = m`. It is the Thom
isomorphism of the disc-sphere pair of `f*T*M` for the pullback of `u`. -/
def pullbackCodiscPairSingularHomologyIso (f : C(Z, M)) (K : Type u) [CommRing K] (p m : ℕ)
    (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) m ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj (TopCat.of Z) :=
  gaugeDiscSpherePairSingularHomologyIso
    ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f) p m
    (by rw [ContinuousLinearMap.dual_finrank_eq, h]) _ (hu.pullback f)

/-- The pulled-back Thom isomorphism of the codisc bundle is the inclusion into the Thom pair of
`f*T*M` followed by the homology Thom map `x ↦ π_*(x ⌢ f*u)` of the pulled-back Thom class. -/
@[simp]
theorem pullbackCodiscPairSingularHomologyIso_hom (f : C(Z, M)) (K : Type u) [CommRing K]
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom =
      TopPair.singularHomologyMap
          (gaugeDiscSpherePairMap ((isFiberGauge_norm_snd (I := I) (M := M)).comp_pullbackLift f))
          (ModuleCat.of K K) m ≫
        homologyThomMap (E →L[ℝ] ℝ) ((⇑f) *ᵖ (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ))
          (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)) p m
          (by rw [ContinuousLinearMap.dual_finrank_eq, h])
          (TopPair.singularCohomologyMap
            (pullbackThomPairMap (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) f) _ u) :=
  gaugeDiscSpherePairSingularHomologyIso_hom _ _ _ _ _ _

/-- **The pulled-back Thom isomorphism is compatible with the Thom isomorphism of the codisc
bundle.** For `f : Z → M`, the Thom isomorphism `Hₘ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)` followed by `f_*`
is the push-forward along `(f*D*M, f*S*M) ⟶ (D*M, S*M)` followed by the Thom isomorphism
`Hₘ(D*M, S*M; K) ≅ Hₚ(M; K)`. -/
@[reassoc]
theorem pullbackCodiscPairSingularHomologyIso_hom_comp_map (f : C(Z, M)) (K : Type u) [CommRing K]
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).map
          (TopCat.ofHom f) =
      TopPair.singularHomologyMap (pullbackCodiscPairMap I f) (ModuleCat.of K K) m ≫
        (codiscPairSingularHomologyIso I M K p m h u hu).hom := by
  rw [pullbackCodiscPairSingularHomologyIso,
    gaugeDiscSpherePairSingularHomologyIso_hom_comp_map_pullback isFiberGauge_norm_snd f p m _ u hu]
  simp [pullbackCodiscPairMap, codiscPairMap_eq_eqToHom_comp, TopPair.singularHomologyMap_comp]

/-- **The pulled-back Thom isomorphism in characteristic two.** For a continuous map `f : Z → M`
to a Riemannian manifold of dimension `n`, orientable or not, and a commutative ring `K` in which
`2 = 0`, such as `ZMod 2`, `Hₚ₊ₙ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)` in every degree `p`. -/
theorem nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_two_eq_zero
    (f : C(Z, M)) (K : Type u) [CommRing K] (h2 : (2 : K) = 0) (p : ℕ) :
    Nonempty ((pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of Z)) :=
  let ⟨u, hu⟩ := exists_isThomClass_of_two_eq_zero
    (F := E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) K h2
  ⟨pullbackCodiscPairSingularHomologyIso I f K p _ rfl u hu⟩

/-- **The pulled-back Thom isomorphism of an oriented manifold.** For a continuous map `f : Z → M`
to an oriented Riemannian manifold of dimension `n` and every commutative ring `K`, `ℤ` included,
`Hₚ₊ₙ(f*D*M, f*S*M; K) ≅ Hₚ(Z; K)` in every degree `p`. -/
theorem nonempty_singularHomology_pullbackCodiscPair_iso_singularHomology_of_orientation
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ E)
    (o : VectorBundleOrientation E (TangentSpace I : M → Type u) ι) (f : C(Z, M)) (K : Type u)
    [CommRing K] (p : ℕ) :
    Nonempty ((pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) (finrank ℝ E + p) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) p).obj (ModuleCat.of K K)).obj
        (TopCat.of Z)) :=
  let ⟨u, hu⟩ := (orientation I hι o).exists_isThomClass
    (by rw [ContinuousLinearMap.dual_finrank_eq, hι]) K
  ⟨pullbackCodiscPairSingularHomologyIso I f K p _ rfl u hu⟩

end Pair

section Brown

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] [PathConnectedSpace M]
  {Z : Type} [TopologicalSpace Z] {b : M} {H' : Type*} {K : Type} [CommRing K] {P : Type}
  {ind : P → ℤ}

/-- **The homology with the coefficients of a map is the relative homology of the pulled-back
codisc pair.** Let
`M` be a path-connected Riemannian manifold of dimension `n`, `f : Z → M` a continuous map, `u` a
Thom class of `T*M` with coefficients in a commutative ring `K`, and `N` a Brown model of the chains
on the based path space of `M` at `b` (`TauCeti.BrownModel`). The homology in degree `-p` of the
twisted complex of `N` with coefficients in the DG local system `C_*(F'_b)` of `f`, the homology of
`M` with these coefficients, is the relative homology of `(f*D*M, f*S*M)` in degree `p + n`:
Brown's theorem (`TauCeti.BrownModel.fibrationHomologyIso`) identifies it with the cubical, hence
singular, homology of `Z`, and the pulled-back Thom isomorphism with the relative homology of
`(f*D*M, f*S*M)`. -/
def fibrationHomologyIsoPullbackCodiscPair (N : BrownModel M b H' K P ind) (f : C(Z, M))
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (N.cocycle.coefficientCochainComplex
        (cubicalChainModule_isDGRightModule (MooreReplacement.Fiber f b) (MooreLoopSpace M b)
          K)).homology (-p) ≅
      (pullbackCodiscPair I f).singularHomology (ModuleCat.of K K) m :=
  N.fibrationHomologyIso f p ≪≫ (singularCubicalHomologyIso K (TopCat.of Z) p).symm ≪≫
    (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).symm

/-- The inverse of the identification of the homology with the coefficients of `f` with the
relative homology of `(f*D*M, f*S*M)` is the pulled-back Thom isomorphism onto the singular homology
of `Z`, followed by the comparison with cubical homology and the inverse of Brown's isomorphism. -/
@[simp]
theorem fibrationHomologyIsoPullbackCodiscPair_inv (N : BrownModel M b H' K P ind) (f : C(Z, M))
    (p m : ℕ) (h : finrank ℝ E + p = m)
    (u : (thomPair (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (E →L[ℝ] ℝ)))
    (hu : IsThomClass (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) u) :
    (fibrationHomologyIsoPullbackCodiscPair N f p m h u hu).inv =
      (pullbackCodiscPairSingularHomologyIso I f K p m h u hu).hom ≫
        (singularCubicalHomologyIso K (TopCat.of Z) p).hom ≫ (N.fibrationHomologyIso f p).inv := by
  rfl

end Brown

end CotangentBundle

end TauCeti
