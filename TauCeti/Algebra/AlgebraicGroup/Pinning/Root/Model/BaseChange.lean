/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Equivariance
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Homomorphism
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Normalizer.RootDatum
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.PointsHom
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.WeylGroup

/-!
# Base change of root models and of pinned isomorphisms

Let `p` be a pinning of a smooth reductive group `G` over a ring `R` with connected spectrum, and
let the based root datum `(P, b)` be realized on the torus of `p` by a root model `M`
(`TauCeti.SplitMaximalTorus.RootModel`). For every map `R → S` to a ring with connected spectrum
this file realizes the same based root datum on the base change of `p`, with the same identification
of the character lattices. The map need not be injective or flat, so this includes the reduction of
a group over `ℤ` modulo a prime. The simple root vectors and the embedding of the torus on points
are those of `M` after extension of scalars.

The construction does not need the root vectors of a pinning
(`TauCeti.SplitMaximalTorus.RootModel.baseChangeOfConnectedSpace`). It applies to a root model on a
split maximal torus of a smooth group with connected fibers, if the subgroup which determines the
base contains the torus and has projective cotangent space.

It follows that the notions defined by means of root models are compatible with base change. If an
isomorphism of pinned groups is pinned over an equivalence `g` of root data, then so is its base
change, and a lift of an action on `(P, b)` to pinned automorphisms of `G` gives a lift to pinned
automorphisms of `G_S`.

The point which needs a proof is that the Weyl group of the torus does not change. An element of the
normalizer over `R` gives one over `S`, so the Weyl group can only grow. Over a residue field of `S`
it is the Weyl group of the root datum, because the fiber of `G` is connected, and this group is
already realized over `R`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootModel.baseChangeOfConnectedSpace`: the base change of a root model
  on a split maximal torus of a smooth group with connected fibers, if the subgroup which determines
  the base contains the torus and has projective cotangent space.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange`: the base change of a root model of a pinned
  group, on the base change of the pinning.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.baseChange`: the base change of a lift of an
  action on the based root datum to pinned automorphisms.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.weylGroup_baseChange`: the Weyl group of a split maximal
  torus with a root model does not change under base change, for a smooth group with connected
  fibers.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange_simpleRootVector`: the simple root vectors of the
  base change.
* `TauCeti.SplitMaximalTorus.RootModel.baseChange_torusPoints`: the embedding of the torus of the
  base change on points.
* `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_baseChange_self` and
  `TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_baseChange_baseChange`: base change along the
  identity is trivial, and base change composes in stages.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedIso.baseChange`: the base change of a pinned
  isomorphism is pinned over the same equivalence of root data. Along an injective map the converse
  holds too (`TauCeti.SplitMaximalTorus.RootModel.isPinnedIso_baseChange_iff`).
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.baseChange`: the base change of a pinned
  homomorphism is pinned over the same morphism of root data.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.baseChange_trans`: pinned homomorphisms
  `G' → G_S` and `G'' → G'_{S'}` compose to a pinned homomorphism `G'' → G_{S'}`.
* `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom.baseChangeAction_coordinate_hom_comp`: a pinned
  homomorphism `G' → G_S` is equivariant for the lifts of corresponding actions to `G` and to `G'`.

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

section General

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)] {H : _root_.CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] {r : ℕ} {T : SplitMaximalTorus R H r} {B : HopfIdeal R H}
  (M : T.RootModel B b)
  (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

include M in
/-- **The Weyl group of a split maximal torus with a root model does not change under base change.**
Here `G` is a smooth group with connected fibers over a base with connected spectrum, and `S` is any
algebra over the base with connected spectrum. -/
theorem weylGroup_baseChange
    (hG : ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] H))) :
    BialgHom.weylGroup (T.baseChange S).coordinateMap.hom (T.baseChange S).surjective =
      BialgHom.weylGroup T.coordinateMap.hom T.surjective := by
  have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  refine le_antisymm ?_ (T.weylGroup_le_weylGroup_baseChange S)
  -- The root datum of the model, on the character lattice of the torus.
  let Q := P.mapDual (.refl ι) M.characterEquiv
  have := M.isReduced
  have : Q.IsReduced := (P.equivMapDual (.refl ι) M.characterEquiv).isReduced
  have hrefl (i : ι) : MulDistribMulAction.toMulAut Q.Aut
      (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (RootPairing.Equiv.reflection Q i) ∈
        BialgHom.weylGroup T.coordinateMap.hom T.surjective :=
    M.mem_weylGroup_of_apply_eq_reflection i fun x ↦ by
      rw [MulDistribMulAction.toMulAut_apply, MulDistribMulAction.toMulEquiv_apply,
        ← Multiplicative.ofAdd_smul, RootPairing.Equiv.reflection_smul]
      simp [Q, RootPairing.reflection_apply]
  have hroots : Derivation.nontrivialAdjointWeights T.coordinateMap.hom =
      Set.range fun i ↦ Multiplicative.ofAdd (Q.root i) := by
    simp only [← M.range_root_eq, Q, RootPairing.mapDual_root_apply, Equiv.refl_symm,
      Equiv.refl_apply]
  -- Over a residue field `K` of `S`, the Weyl group is that of the root datum.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal S
  let K := S ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  have hS := (T.baseChange S).weylGroup_le_weylGroup_baseChange K
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := K)
      (CommHopfAlgCat.baseChange (K := S) H))) :=
    (PrimeSpectrum.homeomorphOfRingEquiv (Algebra.TensorProduct.cancelBaseChange
      R S K K H).toRingEquiv).symm.connectedSpace_iff.mp (hG K)
  refine hS.trans ?_
  rw [BialgHom.weylGroup_eq_map_weylGroup (M := ULift.{u} (Fin r) →₀ ℤ) (P := Q)
    (((T.baseChange S).nontrivialAdjointWeights_baseChange_of_preconnectedSpace K).trans
      ((T.nontrivialAdjointWeights_baseChange_of_preconnectedSpace S).trans hroots))
    fun i ↦ hS (T.weylGroup_le_weylGroup_baseChange S (hrefl i))]
  exact BialgHom.map_weylGroup_le_weylGroup hrefl

variable [Module.Projective R (Bialgebra.CotangentSpace R (H ⧸ B.toIdeal))]
  (hBT : B ≤ T.definingIdeal)
  (hG : ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] H)))

/-- **Base change of a root model** along any map `R → S` to a ring with connected spectrum, for a
smooth group with connected fibers. The subgroup `B` which determines the base contains the torus
and has projective cotangent space, for instance because it is smooth. The base change realizes the
same based root datum, with the same identification of the character lattices. For the torus and the
Borel subgroup of a pinning see `TauCeti.SplitMaximalTorus.RootModel.baseChange`. -/
def baseChangeOfConnectedSpace : (T.baseChange S).RootModel
    (CommHopfAlgCat.baseChangeHopfIdeal (K := S) B) b where
  characterEquiv := M.characterEquiv
  range_root_eq := by
    have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    rw [M.range_root_eq, T.nontrivialAdjointWeights_baseChange_of_preconnectedSpace S]
  isSimpleRoot_root_iff i := by
    have : Nontrivial S := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
    exact (T.isSimpleRoot_baseChange_iff_of_preconnectedSpace S hBT _).trans
      (M.isSimpleRoot_root_iff i)
  weylGroupEquiv := (MulEquiv.subgroupCongr (M.weylGroup_baseChange S hG)).trans M.weylGroupEquiv
  -- `MulEquiv.subgroupCongr` does not change the underlying automorphism of the characters.
  weylGroupEquiv_apply _ x := M.weylGroupEquiv_apply _ x

/-- The base change of a root model identifies the character lattices in the same way. -/
@[simp]
theorem baseChangeOfConnectedSpace_characterEquiv :
    (M.baseChangeOfConnectedSpace S hBT hG).characterEquiv = M.characterEquiv := (rfl)

/-- The base change of a root model identifies the Weyl group of the torus, which does not change,
with that of the root datum in the same way. -/
@[simp]
theorem baseChangeOfConnectedSpace_weylGroupEquiv :
    (M.baseChangeOfConnectedSpace S hBT hG).weylGroupEquiv =
      (MulEquiv.subgroupCongr (M.weylGroup_baseChange S hG)).trans M.weylGroupEquiv := (rfl)

/-- Base change of root models commutes with transport along isomorphisms of based root data. -/
@[simp]
theorem baseChangeOfConnectedSpace_map {ι' X' Y' : Type*} [AddCommGroup X'] [AddCommGroup Y']
    {P' : RootDatum ι' X' Y'} {b' : P'.Base} (g : P.Equiv P') (h : b.map g = b') :
    (M.map g h).baseChangeOfConnectedSpace S hBT hG =
      (M.baseChangeOfConnectedSpace S hBT hG).map g h :=
  ext (by simp)

/-- **The embedding of the torus after base change.** For an `S`-algebra `A`, the point of the torus
of `G_S` given by a homomorphism `t` on the weights is the point of the torus of `G` given by `t`,
under the identification of the `A`-points of `G` and of `G_S`. -/
@[simp]
theorem baseChangeOfConnectedSpace_torusPoints {A : Type*} [CommSemiring A] [Algebra R A]
    [Algebra S A] [IsScalarTower R S A] (t : Multiplicative X →* Aˣ) :
    (M.baseChangeOfConnectedSpace S hBT hG).torusPoints t =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (M.torusPoints t) := by
  -- Both root models read `t` as the same homomorphism on the characters in split coordinates.
  have ht : (DiagonalizableGroup.pointsMulEquiv (R := S)).symm
      (DiagonalizableGroup.pointsMulEquiv (M.torusPointsMulEquiv (k := R) t)) =
        (M.baseChangeOfConnectedSpace S hBT hG).torusPointsMulEquiv t := by
    refine (MulEquiv.symm_apply_eq _).mpr (MonoidHom.ext fun χ ↦ ?_)
    obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective χ
    rw [pointsMulEquiv_torusPointsMulEquiv, pointsMulEquiv_torusPointsMulEquiv,
      baseChangeOfConnectedSpace_characterEquiv]
  have h := DiagonalizableGroup.pointsHomOfBaseChange_toAlgHom
    (T.coordinateMap.hom.monoidAlgebraBaseChange S) (M.torusPointsMulEquiv t)
  rw [DiagonalizableGroup.pointsHomOfBaseChange_monoidAlgebraBaseChange, ht,
    ← SplitMaximalTorus.hom_baseChange_coordinateMap] at h
  refine (MulEquiv.symm_apply_eq _).mp (WithConv.ofConv_injective (AlgHom.ext fun f ↦ ?_))
  have hf := DFunLike.congr_fun (congrArg WithConv.ofConv h) f
  rw [BialgHom.mapDomain_apply_apply, AlgHom.baseChangePointsMulEquiv_symm_apply,
    BialgHom.mapDomain_apply_apply] at hf
  rw [AlgHom.baseChangePointsMulEquiv_symm_apply, torusPoints_apply, torusPoints_apply, hf]

/-- The isomorphism of the character lattices given by an equivalence of root data does not change
under base change. -/
@[simp]
theorem baseChangeOfConnectedSpace_characterCongr {ι' X' Y' : Type*} [AddCommGroup X']
    [AddCommGroup Y'] {P' : RootDatum ι' X' Y'} {b' : P'.Base} {H' : _root_.CommHopfAlgCat.{u} R}
    [Algebra.Smooth R H'] {T' : SplitMaximalTorus R H' r} {B' : HopfIdeal R H'}
    (M' : T'.RootModel B' b')
    [Module.Projective R (Bialgebra.CotangentSpace R (H' ⧸ B'.toIdeal))]
    (hBT' : B' ≤ T'.definingIdeal)
    (hG' : ∀ (K : Type u) [Field K] [Algebra R K], ConnectedSpace (PrimeSpectrum (K ⊗[R] H')))
    (g : P.Equiv P') :
    (M.baseChangeOfConnectedSpace S hBT hG).characterCongr
        (M'.baseChangeOfConnectedSpace S hBT' hG') g = M.characterCongr M' g :=
  characterCongr_congr (M.baseChangeOfConnectedSpace_characterEquiv S hBT hG)
    (M'.baseChangeOfConnectedSpace_characterEquiv S hBT' hG') g

end General

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {P : RootDatum ι X Y} {P' : RootDatum ι' X' Y'} {b : P.Base} {b' : P'.Base}
  {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H H' : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H] [Algebra.Smooth R H'] {r : ℕ}
  {p : Pinning R H r} {p' : Pinning R H' r}
  (M : p.torus.RootModel p.borel b) (M' : p'.torus.RootModel p'.borel b')
  (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]

include M in
/-- The Weyl group of the torus of a pinned group with a root model does not change under base
change. -/
theorem weylGroup_torus_baseChange :
    BialgHom.weylGroup (p.baseChange S).torus.coordinateMap.hom (p.baseChange S).torus.surjective =
      BialgHom.weylGroup p.torus.coordinateMap.hom p.torus.surjective := by
  simp only [Pinning.baseChange_torus]
  exact M.weylGroup_baseChange S p.reductive.connectedSpace_baseChange

/-- **Base change of a root model of a pinned group** along any map `R → S` to a ring with connected
spectrum. It realizes the same based root datum, with the same identification of the character
lattices. -/
def baseChange : (p.baseChange S).torus.RootModel (p.baseChange S).borel b :=
  have : Algebra.Smooth R (H ⧸ p.borel.toIdeal) := p.isBorel.smooth
  (M.baseChangeOfConnectedSpace S p.borel_le_torus p.reductive.connectedSpace_baseChange).copy
    (p.baseChange_torus S) (p.baseChange_borel S)

/-- The base change of a root model identifies the character lattices in the same way. -/
@[simp]
theorem baseChange_characterEquiv : (M.baseChange S).characterEquiv = M.characterEquiv := by
  rw [baseChange, copy_characterEquiv, baseChangeOfConnectedSpace_characterEquiv]

/-- The base change of a root model identifies the Weyl group of the torus, which does not change,
with that of the root datum in the same way. -/
@[simp]
theorem baseChange_weylGroupEquiv :
    (M.baseChange S).weylGroupEquiv =
      (MulEquiv.subgroupCongr (M.weylGroup_torus_baseChange S)).trans M.weylGroupEquiv := by
  rw [baseChange, copy_weylGroupEquiv, baseChangeOfConnectedSpace_weylGroupEquiv]
  -- Composites of `MulEquiv.subgroupCongr` are equal because they do not change the element.
  rfl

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
  simp only [simpleRootVector_eq_rootVector, Pinning.baseChange_rootVector,
    baseChange_characterEquiv]

/-- **The embedding of the torus after base change.** For an `S`-algebra `A`, the point of the torus
of `G_S` given by a homomorphism `t` on the weights is the point of the torus of `G` given by `t`,
under the identification of the `A`-points of `G` and of `G_S`. -/
@[simp]
theorem baseChange_torusPoints {A : Type*} [CommSemiring A] [Algebra R A] [Algebra S A]
    [IsScalarTower R S A] (t : Multiplicative X →* Aˣ) :
    (M.baseChange S).torusPoints t =
      AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := H) (M.torusPoints t) := by
  rw [baseChange, copy_torusPoints, baseChangeOfConnectedSpace_torusPoints]

/-- The isomorphism of the character lattices given by an equivalence of root data does not change
under base change. -/
@[simp]
theorem baseChange_characterCongr (g : P.Equiv P') :
    (M.baseChange S).characterCongr (M'.baseChange S) g = M.characterCongr M' g :=
  characterCongr_congr (M.baseChange_characterEquiv S) (M'.baseChange_characterEquiv S) g

/-- **Base change of a root model along the identity is trivial**: under `H ≅ R ⊗[R] H` the base
change of `M` along `R → R` is `M`. -/
@[simp]
theorem isPinnedIso_baseChange_self :
    M.IsPinnedIso (M.baseChange R) (RootPairing.Equiv.id P)
      (CommHopfAlgCat.baseChangeSelfIso H).symm := by
  rw [isPinnedIso_iff, Pinning.comapOfIso_baseChange_self,
    characterCongr_congr rfl (M.baseChange_characterEquiv R), characterCongr_id,
    Pinning.reindex_refl]

/-- **Base change of root models composes in stages**: for a tower `R → S → S'`, the base change of
`M` to `S` and then to `S'` is its base change to `S'` under the tower identification
`S' ⊗[S] (S ⊗[R] H) ≅ S' ⊗[R] H`. -/
@[simp]
theorem isPinnedIso_baseChange_baseChange (S' : Type u) [CommRing S'] [Algebra R S'] [Algebra S S']
    [IsScalarTower R S S'] [ConnectedSpace (PrimeSpectrum S')] :
    ((M.baseChange S).baseChange S').IsPinnedIso (M.baseChange S') (RootPairing.Equiv.id P)
      (CommHopfAlgCat.baseChangeTowerIso R S' H) := by
  rw [isPinnedIso_iff, ← Pinning.baseChange_baseChange, characterCongr_congr rfl
    (M' := (M.baseChange S).baseChange S') (by simp only [baseChange_characterEquiv]),
    characterCongr_id, Pinning.reindex_refl]

variable {M M'} {g : P.Equiv P'} {e : H ≅ H'}

/-- **The base change of a pinned isomorphism is pinned**, over the same equivalence of root
data. -/
theorem IsPinnedIso.baseChange (h : M.IsPinnedIso M' g e) :
    (M.baseChange S).IsPinnedIso (M'.baseChange S) g
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e) := by
  rw [isPinnedIso_iff, ← Pinning.baseChange_comapOfIso, isPinnedIso_iff.mp h,
    Pinning.baseChange_reindex, baseChange_characterCongr]

/-- **An isomorphism is pinned if its base change along an injective map is pinned**, over the same
equivalence of root data, and conversely. -/
@[simp]
theorem isPinnedIso_baseChange_iff [FaithfulSMul R S] :
    (M.baseChange S).IsPinnedIso (M'.baseChange S) g
      ((CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso e) ↔ M.IsPinnedIso M' g e := by
  rw [isPinnedIso_iff, isPinnedIso_iff, ← Pinning.baseChange_comapOfIso, baseChange_characterCongr,
    ← Pinning.baseChange_reindex, (Pinning.baseChange_injective S).eq_iff]

omit M M' in
/-- **The base change of a pinned homomorphism is pinned**, over the same morphism of root data. The
ranks of the two pinnings may differ. -/
theorem IsPinnedHom.baseChange {r' : ℕ}
    {q : Pinning R H' r'} {M : p.torus.RootModel p.borel b} {N : q.torus.RootModel q.borel b'}
    {f : P.Hom P'} {φ : H ⟶ H'} (h : M.IsPinnedHom N f φ) :
    (M.baseChange S).IsPinnedHom (N.baseChange S) f (CommHopfAlgCat.baseChangeMap (K := S) φ) where
  indexEquiv_mem_support_iff := h.indexEquiv_mem_support_iff
  hom_comp_coordinateMap := by
    refine (M.baseChange S).comp_coordinateMap_eq_of_mapDomain_torusPoints (N.baseChange S) ?_
    rw [N.baseChange_torusPoints S, M.baseChange_torusPoints S, CommHopfAlgCat.hom_baseChangeMap,
      ← BialgHom.baseChangePointsMulEquiv_mapDomain, h.mapDomain_torusPoints]
  hom_mem_borel x hx := by
    rw [Pinning.baseChange_borel] at hx ⊢
    have hle := CommHopfAlgCat.baseChangeHopfIdeal_mono (K := S)
      (HopfIdeal.map_le_iff.mpr fun y hy ↦ h.hom_mem_borel y hy)
    rw [CommHopfAlgCat.baseChangeHopfIdeal_map] at hle
    exact HopfIdeal.map_le_iff.mp hle hx
  dualCotangentMap_simpleRootVector i j hij := by
    rw [baseChange_simpleRootVector, baseChange_simpleRootVector, CommHopfAlgCat.hom_baseChangeMap,
      Derivation.dualCotangentMap_map_cotangentDualBaseChangeEquiv_tmul,
      h.dualCotangentMap_simpleRootVector i j hij]

variable {S} in
/-- **Pinned homomorphisms over a tower of base rings compose.** Let `R → S → S'` be a tower. If
`G' → G_S` is pinned over `f` and `G'' → G'_{S'}` is pinned over `f'`, then the composite
`G'' → G'_{S'} → (G_S)_{S'} ≅ G_{S'}` is pinned over `f' ∘ f`. The ranks of the three pinnings may
differ. -/
theorem IsPinnedHom.baseChange_trans {S' : Type u} [CommRing S'] [Algebra R S'] [Algebra S S']
    [IsScalarTower R S S'] [ConnectedSpace (PrimeSpectrum S')] {ι'' X'' Y'' : Type*}
    [AddCommGroup X''] [AddCommGroup Y''] {P'' : RootDatum ι'' X'' Y''} {b'' : P''.Base}
    {H₁ : _root_.CommHopfAlgCat.{u} S} [Algebra.Smooth S H₁] {r₁ : ℕ} {p₁ : Pinning S H₁ r₁}
    {M₁ : p₁.torus.RootModel p₁.borel b'} {H₂ : _root_.CommHopfAlgCat.{u} S'}
    [Algebra.Smooth S' H₂] {r₂ : ℕ} {p₂ : Pinning S' H₂ r₂} {M₂ : p₂.torus.RootModel p₂.borel b''}
    {f : P.Hom P'} {f' : P'.Hom P''} {φ : CommHopfAlgCat.baseChange (K := S) H ⟶ H₁}
    {φ' : CommHopfAlgCat.baseChange (K := S') H₁ ⟶ H₂} (h : (M.baseChange S).IsPinnedHom M₁ f φ)
    (h' : (M₁.baseChange S').IsPinnedHom M₂ f' φ') :
    (M.baseChange S').IsPinnedHom M₂ (f'.comp f)
      ((CommHopfAlgCat.baseChangeTowerIso R S' H).inv ≫
        CommHopfAlgCat.baseChangeMap (K := S') φ ≫ φ') := by
  -- The morphism of root data underlying the identity equivalence is the identity by definition.
  have ht : (M.baseChange S').IsPinnedHom ((M.baseChange S).baseChange S') (.id P)
      (CommHopfAlgCat.baseChangeTowerIso R S' H).inv :=
    (M.isPinnedIso_baseChange_baseChange S S').symm_of_id.isPinnedHom
  have hc := (h'.comp (h.baseChange S')).comp ht
  rwa [RootPairing.Hom.id_comp] at hc

variable {Q : Type*} [Monoid Q] {a : Q →* b.basedAut}

/-- **Base change of a pinned action**: a lift of an action on the based root datum to pinned
automorphisms of `G` gives a lift of the same action to pinned automorphisms of `G_S`. -/
def PinnedAction.baseChange (L : M.PinnedAction a) : (M.baseChange S).PinnedAction a :=
  .ofIsPinnedIso (CommHopfAlgCat.baseChangeAction S L.coordinate) fun q ↦ by
    have h : (CommHopfAlgCat.baseChangeAction S L.coordinate q).asIso =
        (CommHopfAlgCat.baseChangeFunctor (K := S)).mapIso (L.coordinate q).asIso :=
      Iso.ext (by simp)
    exact h ▸ (L.isPinnedIso_coordinate q).baseChange S

/-- The base change of a lift acts on the coordinate ring by scalar extension. -/
@[simp]
theorem PinnedAction.baseChange_coordinate (L : M.PinnedAction a) :
    (L.baseChange S).coordinate = CommHopfAlgCat.baseChangeAction S L.coordinate :=
  ofIsPinnedIso_coordinate _ _

variable {S} in
/-- **A pinned homomorphism `G' → G_S` is equivariant** for the lifts to `G` and to `G'` of two
actions which are intertwined by the morphism of root data. The ranks of the two pinnings may
differ. -/
theorem IsPinnedHom.baseChangeAction_coordinate_hom_comp [IsDomain S] [CharZero S]
    {H₁ : _root_.CommHopfAlgCat.{u} S} [Algebra.Smooth S H₁] {r₁ : ℕ}
    {p₁ : Pinning S H₁ r₁} {M₁ : p₁.torus.RootModel p₁.borel b'} {f : P.Hom P'}
    {φ : CommHopfAlgCat.baseChange (K := S) H ⟶ H₁} (h : (M.baseChange S).IsPinnedHom M₁ f φ)
    (L : M.PinnedAction a) {a' : Q →* b'.basedAut} (L' : M₁.PinnedAction a') {q : Q}
    (ha : (a' q : P'.Aut).toHom.comp f = f.comp (a q : P.Aut).toHom) :
    (CommHopfAlgCat.baseChangeAction S L.coordinate q).asIso.hom ≫ φ =
      φ ≫ (L'.coordinate q).asIso.hom := by
  rw [← PinnedAction.baseChange_coordinate S L]
  exact h.coordinate_hom_comp (L.baseChange S) L' ha

end TauCeti.SplitMaximalTorus.RootModel
