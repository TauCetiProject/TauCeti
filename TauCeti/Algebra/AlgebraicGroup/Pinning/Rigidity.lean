/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Automorphism
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Groups
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.BaseChange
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
* `TauCeti.Pinning.baseChange_characterAction_injective_of_rootGroups`: the same for the base change
  of a pinning to a Noetherian ring with connected spectrum.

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
  [ConnectedSpace (PrimeSpectrum R)] [IsNoetherianRing R]

omit [Algebra.Smooth R H] in
/-- **Uniqueness of isomorphisms of pinned groups after base change.** Let `P` be a pinning of
`Spec L` over a Noetherian ring `R` with connected spectrum, such that the torus of `P` has a system
of root groups for a root datum with a base of simple roots of `P`. Let `S` be an `R`-algebra with
connected spectrum. An isomorphism of a group over `S` with the base change of `Spec L` is
determined by the pinning which it gives by transport. The ring `S` need not be Noetherian. -/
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
  have := D.finite_index
  have := b.isReduced
  ext1
  refine CommHopfAlgCat.hom_ext (D.bialgHom_ext_baseChange_of_rootVector b
    (fun E _ _ _ ↦ P.reductive.connectedSpace_baseChange E) ?_ (fun i hi ↦ ?_) fun i _ n hn ↦ ?_)
  · simpa only [comapOfIso_torus, baseChange_torus, SplitMaximalTorus.comapOfIso_coordinateMap,
      CommHopfAlgCat.hom_comp] using
        congrArg (fun Q : Pinning S H r ↦ Q.torus.coordinateMap.hom) h
  · -- The root vector `X_i` of `D` is a unit multiple of the root vector of the pinning.
    obtain ⟨c, hc⟩ := D.exists_unit_baseChange_rootVector (hb i hi)
    have hS := (P.isSimpleRoot_baseChange_iff S _).mpr (hb i hi)
    have hv := rootVector_congr h (Q.root i)
      (((P.baseChange S).isSimpleRoot_comapOfIso_iff e _).mpr hS)
      (((P.baseChange S).isSimpleRoot_comapOfIso_iff f _).mpr hS)
    rw [comapOfIso_rootVector, comapOfIso_rootVector, hc S, map_smul, map_smul] at hv
    exact (c.isUnit.map (algebraMap R S)).smul_left_cancel.mp hv
  · have he : e.hom.hom = (_root_.CommHopfAlgCat.ofIso e).toBialgHom :=
      (CommHopfAlgCat.coe_ofIso e).symm
    rw [he, ← Derivation.map_dualCotangentMap_adjointWeightSpace,
      (D.baseChange S).adjointWeightSpace_ofAdd_root_pow_eq_bot i hn, Submodule.map_bot]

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
  -- This is the case `S = R` of the base-changed statement, read through `L ≅ R ⊗[R] L`.
  have key (g : H ≅ L) : (P.baseChange R).comapOfIso (g ≪≫ L.baseChangeSelfIso.symm) =
      P.comapOfIso g := by
    rw [← comapOfIso_comapOfIso, comapOfIso_baseChange_self]
  have := P.baseChange_comapOfIso_injective_of_rootGroups D b hb R
    ((key e).trans (h.trans (key f).symm))
  simpa using congrArg (· ≪≫ L.baseChangeSelfIso) this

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

omit [IsNoetherianRing R] in
/-- **A pinned automorphism of a base change is determined by its action on the characters**, in
every characteristic, if the base change is to a Noetherian ring with connected spectrum. The
root groups are only needed over the original base ring, which need not be Noetherian. -/
theorem baseChange_characterAction_injective_of_rootGroups (P : Pinning R L r)
    {Q : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : P.torus.RootGroups Q)
    (b : Q.Base) (hb : ∀ i ∈ b.support, P.torus.IsSimpleRoot P.borel (Q.root i)) (S : Type u)
    [CommRing S] [Algebra R S] [ConnectedSpace (PrimeSpectrum S)] [IsNoetherianRing S] :
    Function.Injective (P.baseChange S).characterAction :=
  (P.baseChange S).characterAction_injective_of_rootGroups
    ((P.baseChange_torus S).symm ▸ D.baseChange S) b
    fun i hi ↦ (P.isSimpleRoot_baseChange_iff S _).mpr (hb i hi)

end TauCeti.Pinning
