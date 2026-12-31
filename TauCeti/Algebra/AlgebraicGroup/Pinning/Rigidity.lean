/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.LinearAlgebra.RootSystem.Indivisible

/-!
# Uniqueness of isomorphisms of pinned groups in every characteristic

Let `G` be a reductive group over a Noetherian ring `R` with connected spectrum, and let `P` be a
pinning of `G` whose split maximal torus `T` has a system of root groups
(`TauCeti.SplitMaximalTorus.RootGroups`), for a root datum with a base that consists of simple roots
of `P`. This file proves that an isomorphism from `G` to another
group is determined by the pinning to which it transports `P`. In particular an automorphism of `G`
which preserves `P` is the identity, and the group of pinned automorphisms acts faithfully on the
characters of `T`. There is no hypothesis on the characteristic of `R`. For a domain of
characteristic zero this is `TauCeti.Pinning.comapOfIso_injective`, which needs no root groups.
There an isomorphism is determined by its differential. Here the proof uses the root groups `x_α`.

Let `φ` and `ψ` be isomorphisms from `G` to `G'` which agree on `T` and whose differentials agree at
the root vectors of the simple roots. For a simple root `α` the homomorphisms `φ ∘ x_α` and
`ψ ∘ x_α` from `𝔾ₐ` to `G'` both have weight `α` and the same differential. Since `n α` is not a
root of `G'` for `n ≥ 2`, they are equal. So `φ` and `ψ` agree on `T` and on the simple root groups,
which determines them by `TauCeti.SplitMaximalTorus.RootGroups.bialgHom_ext_of_base`.

By [SGA 3, Exposé XXII, Théorème 1.1] every split reductive group has root groups. That theorem is
not proved here, so the root groups are a hypothesis. A base of the root datum whose members are
simple roots of `P` is a hypothesis too.

## Main results

* `TauCeti.Pinning.comapOfIso_injective_of_rootGroups`: **uniqueness of isomorphisms of pinned
  groups** in every characteristic.
* `TauCeti.Pinning.baseChange_comapOfIso_injective_of_rootGroups`: the same after base change to an
  arbitrary ring with connected spectrum.
* `TauCeti.Pinning.comapOfIso_eq_self_iff_of_rootGroups`: an automorphism which preserves a pinning
  is the identity.
* `TauCeti.Pinning.characterAction_injective_of_rootGroups`: a pinned automorphism is determined by
  its action on the characters of `T`.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXIII, Théorème 4.1
  (homomorphisms of pinned groups).
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 23.25.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.Pinning

variable {R : Type u} [CommRing R] {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {H L : CommHopfAlgCat.{u} R} [Algebra.Smooth R H] [Algebra.Smooth R L]
  [ConnectedSpace (PrimeSpectrum R)]

/-- Two isomorphisms which transport a pinning to the same pinning have the same differential at the
root vectors of a system of root groups for the simple roots. -/
private theorem dualCotangentMap_rootVector_eq_of_comapOfIso_eq {P : Pinning R L r}
    {T : SplitMaximalTorus R L r} (hT : P.torus = T) {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
    (D : T.RootGroups Q) {i : ι} (hi : P.torus.IsSimpleRoot P.borel (Q.root i)) {e f : H ≅ L}
    (h : P.comapOfIso e = P.comapOfIso f) :
    Derivation.dualCotangentMap e.hom.hom (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) =
      Derivation.dualCotangentMap f.hom.hom
        (Derivation.cotangentLinearEquiv.symm (D.rootVector i)) := by
  subst hT
  -- The root vector `X_i` of `D` is a multiple of the root vector of the pinning.
  obtain ⟨c, hc⟩ := (P.rootSpaceEquiv ⟨Q.root i, hi⟩).surjective
    ⟨_, D.cotangentLinearEquiv_symm_rootVector_mem i⟩
  have hc' : c • P.rootVector ⟨Q.root i, hi⟩ =
      Derivation.cotangentLinearEquiv.symm (D.rootVector i) := by
    rw [← coe_rootSpaceEquiv_apply, hc]
  have hv := rootVector_congr h (Q.root i) ((P.isSimpleRoot_comapOfIso_iff e _).mpr hi)
    ((P.isSimpleRoot_comapOfIso_iff f _).mpr hi)
  rw [comapOfIso_rootVector, comapOfIso_rootVector] at hv
  rw [← hc', map_smul, map_smul, hv]

variable [IsNoetherianRing R]

/-- **Uniqueness of isomorphisms of pinned groups, in every characteristic.** Let `P` be a pinning
of `Spec L` over a Noetherian ring with connected spectrum, such that the torus of `P` has a system
of root groups for a root datum with a base of simple roots of `P`. Then an isomorphism of a group
`Spec H` with `Spec L` is determined by the pinning of `Spec H` which it gives by transport. So for
every pinning `P'` of `Spec H` there is at most one isomorphism `e` with `P.comapOfIso e = P'`.

If the positive roots of `P` are those of the base `b`, then `hb` holds by
`TauCeti.SplitMaximalTorus.RootGroups.isSimpleRoot_root_iff`. -/
theorem comapOfIso_injective_of_rootGroups (P : Pinning R L r)
    {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : P.torus.RootGroups Q) (b : Q.Base)
    (hb : ∀ i ∈ b.support, P.torus.IsSimpleRoot P.borel (Q.root i)) :
    Function.Injective fun e : H ≅ L ↦ P.comapOfIso e := fun e f h ↦ by
  dsimp only at h
  have := Algebra.Smooth.flat R L
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  ext1
  refine CommHopfAlgCat.hom_ext (D.bialgHom_ext_of_rootVector b
    (fun E _ _ _ ↦ P.reductive.connectedSpace_baseChange E) ?_ (fun i hi ↦ ?_) fun i _ n hn ↦ ?_)
  · simpa only [comapOfIso_torus, SplitMaximalTorus.hom_comapOfIso_coordinateMap,
      CommHopfAlgCat.coe_ofIso] using
        congrArg (fun Q : Pinning R H r ↦ Q.torus.coordinateMap.hom) h
  · exact dualCotangentMap_rootVector_eq_of_comapOfIso_eq rfl D (hb i hi) h
  · rw [← CommHopfAlgCat.coe_ofIso, ← Derivation.map_dualCotangentMap_adjointWeightSpace,
      D.adjointWeightSpace_ofAdd_root_pow_eq_bot i hn, Submodule.map_bot]

omit [Algebra.Smooth R H] in
/-- **Uniqueness of isomorphisms of pinned groups after base change.** Let `P` be a pinning of
`Spec L` over the Noetherian ring `R` as in `TauCeti.Pinning.comapOfIso_injective_of_rootGroups`,
and let `S` be an `R`-algebra with connected spectrum. An isomorphism of a group over `S` with the
base change of `Spec L` is determined by the pinning which it gives by transport. The ring `S` need
not be Noetherian. -/
theorem baseChange_comapOfIso_injective_of_rootGroups (P : Pinning R L r)
    {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : P.torus.RootGroups Q) (b : Q.Base)
    (hb : ∀ i ∈ b.support, P.torus.IsSimpleRoot P.borel (Q.root i))
    (S : Type u) [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)]
    {H : CommHopfAlgCat.{u} S} [Algebra.Smooth S H] :
    Function.Injective fun e : H ≅ CommHopfAlgCat.baseChange (K := S) L ↦
      (P.baseChange S).comapOfIso e := fun e f h ↦ by
  dsimp only at h
  have := Algebra.Smooth.flat R L
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Finite ι := BialgHom.finite_index_of_range_root_subset_nontrivialAdjointWeights
    D.nontrivialAdjointWeights_eq_range_root.ge
  have := b.isReduced
  ext1
  refine CommHopfAlgCat.hom_ext (D.bialgHom_ext_baseChange_of_rootVector b
    (fun E _ _ _ ↦ P.reductive.connectedSpace_baseChange E) ?_ (fun i hi ↦ ?_) fun i _ n hn ↦ ?_)
  · simpa only [comapOfIso_torus, baseChange_torus, SplitMaximalTorus.comapOfIso_coordinateMap,
      CommHopfAlgCat.hom_comp] using
        congrArg (fun Q : Pinning S H r ↦ Q.torus.coordinateMap.hom) h
  · exact dualCotangentMap_rootVector_eq_of_comapOfIso_eq (P.baseChange_torus S) (D.baseChange S)
      ((P.isSimpleRoot_baseChange_iff S _).mpr (hb i hi)) h
  · refine (congrArg (Derivation.adjointWeightSpace · _) (congrArg _
      (CommHopfAlgCat.coe_ofIso e).symm)).trans ?_
    rw [← Derivation.map_dualCotangentMap_adjointWeightSpace,
      (D.baseChange S).adjointWeightSpace_ofAdd_root_pow_eq_bot i hn, Submodule.map_bot]

/-- **An automorphism of a reductive group which preserves a pinning is the identity**, in every
characteristic. The hypotheses are those of
`TauCeti.Pinning.comapOfIso_injective_of_rootGroups`. -/
theorem comapOfIso_eq_self_iff_of_rootGroups (P : Pinning R L r)
    {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : P.torus.RootGroups Q) (b : Q.Base)
    (hb : ∀ i ∈ b.support, P.torus.IsSimpleRoot P.borel (Q.root i)) {σ : L ≅ L} :
    P.comapOfIso σ = P ↔ σ = Iso.refl L :=
  (P.comapOfIso_injective_of_rootGroups D b hb).eq_iff' P.comapOfIso_refl

/-- **A pinned automorphism is determined by its action on the characters of the split maximal
torus**, in every characteristic. The hypotheses are those of
`TauCeti.Pinning.comapOfIso_injective_of_rootGroups`. -/
theorem characterAction_injective_of_rootGroups (P : Pinning R L r)
    {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : P.torus.RootGroups Q) (b : Q.Base)
    (hb : ∀ i ∈ b.support, P.torus.IsSimpleRoot P.borel (Q.root i)) :
    Function.Injective P.characterAction :=
  P.characterAction_injective_of_comapOfIso_injective
    (P.comapOfIso_injective_of_rootGroups D b hb)

end TauCeti.Pinning
