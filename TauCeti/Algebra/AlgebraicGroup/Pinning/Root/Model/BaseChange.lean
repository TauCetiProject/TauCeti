/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.BaseChange
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.LinearAlgebra.RootSystem.EquivComp

/-!
# Base change of root models and of pinned isomorphisms

Let `p` be a pinning of a smooth reductive group `G` over a ring `R` with connected spectrum, and
let the based root datum `(P, b)` be realized on the torus of `p` by a root model `M`
(`TauCeti.SplitMaximalTorus.RootModel`). For every map `R → S` to a ring with connected spectrum
this file realizes the same based root datum on the base change of `p`, with the same identification
of the character lattices. The map need not be injective or flat, so this includes the reduction of
a group over `ℤ` modulo a prime. The simple root vectors and the embedding of the torus on points
are those of `M` after extension of scalars.

It follows that the notions defined by means of root models are compatible with base change. If an
isomorphism of pinned groups is pinned over an equivalence `g` of root data, then so is its base
change, and a lift of an action on `(P, b)` to pinned automorphisms of `G` gives a lift to pinned
automorphisms of `G_S`.

The point which needs a proof is that the Weyl group of the torus does not change. An element of the
normalizer over `R` gives one over `S`, so the Weyl group can only grow. Over a residue field of `S`
it is the Weyl group of the root datum, because the fiber of `G` is connected, and this group is
already realized over `R`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.baseChange`: the base change of a root model.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.baseChange`: the base change of a lift of an
  action on the based root datum to pinned automorphisms.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.weylGroup_baseChange`: the Weyl group of a split maximal
  torus with a root model does not change under base change, for a group with connected fibers.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange_simpleRootVector`: the simple root vectors of the
  base change.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange_torusPoints`: the embedding of the torus of the
  base change on points.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.baseChange`: the base change of a pinned
  isomorphism is pinned over the same equivalence of root data.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 and §7.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 21.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section WeylGroup

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] [Algebra.Smooth R H] {r : ℕ} {T : SplitMaximalTorus R H r}
  {B : HopfIdeal R H} (M : T.RootModel B b)
  (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

omit [Algebra.Smooth R H] in
/-- The Weyl group of a split maximal torus can only grow under base change. -/
private theorem weylGroup_le_weylGroup_baseChange (T : SplitMaximalTorus R H r) :
    BialgHom.weylGroup T.coordinateMap.hom T.surjective ≤
      BialgHom.weylGroup (T.baseChange S).coordinateMap.hom (T.baseChange S).surjective :=
  fun _ hw ↦ BialgHom.conj_mem_weylGroup_of_baseChange T.surjective (T.baseChange S).surjective
    (.refl _) (fun x ↦ (T.baseChange_coordinateMap_hom_one_tmul S x).trans
      (DFunLike.congr_fun MonoidAlgebra.domCongr_refl _).symm) hw

include M in
/-- **The Weyl group of a split maximal torus with a root model does not change under base change.**
Here `G` is a smooth group with connected fibers over a base with connected spectrum, and `S` is any
algebra over the base with connected spectrum. -/
theorem weylGroup_baseChange
    (hG : ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] H))) :
    BialgHom.weylGroup (T.baseChange S).coordinateMap.hom (T.baseChange S).surjective =
      BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  refine le_antisymm ?_ (weylGroup_le_weylGroup_baseChange S T)
  -- The root datum of the model, on the character lattice of the torus.
  let Q := P.mapDual (.refl ι) M.characterEquiv
  have hrefl (i : ι) : MulDistribMulAction.toMulAut Q.Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (RootPairing.Equiv.reflection Q i) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
    obtain ⟨g, hg⟩ := M.exists_normalizerCharacterHom_apply_eq_reflection i
    refine (BialgHom.mem_weylGroup_iff_exists_normalizerCharacterHom_eq _ T.surjective).mpr
      ⟨g, MulEquiv.ext fun χ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
    refine (hg x).trans (congrArg Multiplicative.ofAdd ?_)
    refine Eq.trans ?_ (RootPairing.Equiv.reflection_smul Q i (M.characterEquiv x)).symm
    simp [Q, RootPairing.reflection_apply]
  have hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (Q.root i) := by
    simp only [← M.range_root_eq, Q, RootPairing.mapDual_root_apply, Equiv.refl_symm,
      Equiv.refl_apply]
  -- Over a residue field `K` of `S`, the Weyl group is that of the root datum.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let K := S ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  have hS := weylGroup_le_weylGroup_baseChange K (T.baseChange S)
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := K)
      (CommHopfAlgCat.baseChange (K := S) H))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.cancelBaseChange
      R S K K H).toRingEquiv).symm.connectedSpace_iff.mp (hG K)
  refine hS.trans ?_
  rw [BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) (P := Q)
    (b.map (P.equivMapDual (.refl ι) M.characterEquiv))
    (((T.baseChange S).nontrivialAdjointWeights_baseChange_of_preconnectedSpace K).trans
      ((T.nontrivialAdjointWeights_baseChange_of_preconnectedSpace S).trans hroots))
    fun i ↦ hS (weylGroup_le_weylGroup_baseChange S T (hrefl i))]
  exact BialgHom.map_weylGroup_le_weylGroup hrefl

end WeylGroup

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H H' : _root_.CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] [Algebra.FiniteType R H']
  [Algebra.Smooth R H] [Algebra.Smooth R H'] {r : ℕ} {p : Pinning R H r} {p' : Pinning R H' r}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')
  (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

include M in
/-- The Weyl group of the torus of a pinned group does not change under base change. -/
private theorem weylGroup_pinning_baseChange :
    BialgHom.weylGroup (p.baseChange S).torus.coordinateMap.hom (p.baseChange S).torus.surjective =
      BialgHom.weylGroup p.torus.coordinateMap.hom p.torus.surjective := by
  simp only [Pinning.baseChange_torus]
  exact M.weylGroup_baseChange S p.reductive.connectedSpace_baseChange

/-- **Base change of a root model of a pinned group** along any map `R → S` to a ring with connected
spectrum. It realizes the same based root datum, with the same identification of the character
lattices. -/
def baseChange : (p.baseChange S).torus.RootModel (p.baseChange S).borel b where
  characterEquiv := M.characterEquiv
  range_root_eq := by
    have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    rw [M.range_root_eq, Pinning.baseChange_torus,
      p.torus.nontrivialAdjointWeights_baseChange_of_preconnectedSpace S]
  isSimpleRoot_root_iff i :=
    (p.isSimpleRoot_baseChange_iff S _).trans (M.isSimpleRoot_root_iff i)
  weylGroupEquiv :=
    (MulEquiv.subgroupCongr (M.weylGroup_pinning_baseChange S)).trans M.weylGroupEquiv
  weylGroupEquiv_apply _ x := M.weylGroupEquiv_apply _ x

/-- The base change of a root model identifies the character lattices in the same way. -/
@[simp]
theorem baseChange_characterEquiv : (M.baseChange S).characterEquiv = M.characterEquiv := (rfl)

/-- The base change of a root model identifies the Weyl groups with the same action on the
characters. -/
theorem coe_baseChange_weylGroupEquiv_symm_apply (w : P.weylGroup) :
    ((M.baseChange S).weylGroupEquiv.symm w).val = (M.weylGroupEquiv.symm w).val := (rfl)

/-- Base change of root models commutes with transport along isomorphisms of based root data. -/
@[simp]
theorem baseChange_map (g : P.Equiv P') (h : b.map g = b') :
    (M.map g h).baseChange S = (M.baseChange S).map g h :=
  ext (by simp)

/-- **The simple root vectors of the base change** are the scalar extensions of the simple root
vectors. -/
@[simp]
theorem baseChange_simpleRootVector (i : b.support) :
    (M.baseChange S).simpleRootVector i =
      Derivation.cotangentDualBaseChangeEquiv R S H (1 ⊗ₜ M.simpleRootVector i) := by
  rw [simpleRootVector_eq_rootVector, simpleRootVector_eq_rootVector, Pinning.baseChange_rootVector]
  rfl

/-- **The embedding of the torus after base change.** For an `S`-algebra `A`, the point of the torus
of `G_S` given by a homomorphism `t` on the weights is the point of the torus of `G` given by `t`,
under the identification of the `A`-points of `G` and of `G_S`. -/
theorem baseChange_torusPoints {A : Type*} [CommRing A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (t : Multiplicative X →* Aˣ) :
    (M.baseChange S).torusPoints t =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (M.torusPoints t) := by
  -- On characters both sides are given by `t`.
  have h : (((M.baseChange S).torusPointsMulEquiv t).ofConv.restrictScalars R).comp
      (MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S)) = (M.torusPointsMulEquiv t).ofConv := by
    refine MonoidAlgebra.algHom_ext (fun χ ↦ ?_) (Subsingleton.elim _ _)
    obtain ⟨x, rfl⟩ := (M.characterEquiv.toEquiv.trans Multiplicative.ofAdd).surjective χ
    simp
  refine WithConv.ofConv_injective (Algebra.TensorProduct.ext_ring (AlgHom.ext fun f ↦ ?_))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    Algebra.TensorProduct.includeRight_apply]
  have hf : (p.baseChange S).torus.coordinateMap.hom (1 ⊗ₜ[R] f) =
      MonoidAlgebra.mapAlgHom _ (Algebra.ofId R S) (p.torus.coordinateMap.hom f) := by
    rw [Pinning.baseChange_torus, baseChange_coordinateMap_hom_one_tmul]
  rw [AlgHom.baseChangePointsMulEquiv_apply_tmul, one_smul, torusPoints_apply, torusPoints_apply,
    hf, ← h]
  rfl

/-- The isomorphism of the character lattices given by an equivalence of root data does not change
under base change. -/
@[simp]
theorem baseChange_characterCongr (g : P.Equiv P') :
    (M.baseChange S).characterCongr (M'.baseChange S) g = M.characterCongr M' g := by
  refine AddEquiv.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
  rw [characterCongr_characterEquiv, ← M.baseChange_characterEquiv S,
    characterCongr_characterEquiv, baseChange_characterEquiv]

variable {M M'} {g : P.Equiv P'} {e : H ≅ H'}

/-- **The base change of a pinned isomorphism is pinned**, over the same equivalence of root
data. -/
theorem IsPinnedIso.baseChange (h : M.IsPinnedIso M' g e) :
    (M.baseChange S).IsPinnedIso (M'.baseChange S) g
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e) := by
  rw [isPinnedIso_iff, ← Pinning.baseChange_comapOfIso, isPinnedIso_iff.mp h,
    Pinning.baseChange_reindex, baseChange_characterCongr]

variable {Q : Type*} [Monoid Q] {a : Q →* b.basedAut}

/-- **Base change of a pinned action**: a lift of an action on the based root datum to pinned
automorphisms of `G` gives a lift of the same action to pinned automorphisms of `G_S`. -/
def PinnedAction.baseChange (L : M.PinnedAction a) : (M.baseChange S).PinnedAction a :=
  .ofIsPinnedIso (CommHopfAlgCat.baseChangeAction S L.coordinate) fun q ↦
    (L.isPinnedIso_coordinate q).baseChange S

/-- The base change of a lift acts on the coordinate ring by scalar extension. -/
@[simp]
theorem PinnedAction.baseChange_coordinate (L : M.PinnedAction a) :
    (L.baseChange S).coordinate = CommHopfAlgCat.baseChangeAction S L.coordinate :=
  ofIsPinnedIso_coordinate _ _

end TauCeti.SplitMaximalTorus.RootModel
