/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Isogeny
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Homomorphism
public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsogenyTheorem
import TauCeti.LinearAlgebra.RootSystem.Isogeny.Basic

/-!
# The homomorphism of dual groups

Let `G` and `G'` be reductive groups over a field `k` with absolute root data `D` and `D'` on tori
`T` and `T'`, and let `f` be a morphism from the root datum of `D` to that of `D'`. It is given for
example by the restriction of characters `X^*(T) → X^*(T')` along a central isogeny or a
`z`-extension `G' → G`. Let pinned groups `G^∨` and `G'^∨` over a field of characteristic zero
realize the dual based root data. This file constructs the homomorphism `G^∨ → G'^∨` in the other
direction. It is the only pinned homomorphism over the flip of the based morphism `D.basedHom D' f`,
so it depends on `f` only up to the Weyl group, and it is functorial.

* If `f` is injective on weights, as for a surjective homomorphism `G' → G`, then the kernel of
  `G^∨ → G'^∨` is the diagonalizable group with character group `X_*(T) ⧸ X_*(T')`. Here the image
  of `X_*(T')` is taken under `f`.
* If `f` is injective on coweights, as for `G' → G` with finite kernel, then `G^∨ → G'^∨` is
  dominant.
* If both hold, as for a central isogeny `G' → G`, then `G^∨ → G'^∨` is a central isogeny.
* If `f` is Galois equivariant, then `G^∨ → G'^∨` is equivariant for the actions of the Galois
  group on the dual groups.

Groups are written as coordinate Hopf algebras, so `G^∨ → G'^∨` is a morphism from the coordinate
ring of `G'^∨` to that of `G^∨`.

## Main definitions

* `TauCeti.AbsoluteRootData.dualGroupHom`: the homomorphism of dual groups.

## Main results

* `TauCeti.AbsoluteRootData.dualGroupHom_eq_iff`: the characterization of the homomorphism.
* `TauCeti.AbsoluteRootData.dualGroupHom_eq_dualGroupHom_iff`: two morphisms of root data give the
  same homomorphism exactly when they agree up to the Weyl group.
* `TauCeti.AbsoluteRootData.dualGroupHom_id` and `TauCeti.AbsoluteRootData.dualGroupHom_comp`:
  functoriality.
* `TauCeti.AbsoluteRootData.isCentralIsogeny_dualGroupHom`: the dual of a central isogeny is a
  central isogeny.
* `TauCeti.AbsoluteRootData.kernelHopfIdeal_dualGroupHom`: the kernel.
* `TauCeti.AbsoluteRootData.dualGroupAction_coordinate_hom_comp_dualGroupHom`: equivariance.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, §§4.1 and 5.3.
* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.16.
* A. Borel, *Automorphic L-functions*, §§1–2.
-/

public section

noncomputable section

open CategoryTheory TauCeti.SplitMaximalTorus TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.AbsoluteRootData

universe u v

variable {k : Type v} [Field k] {G G' G'' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData G' ι' X' Y'}
  {D'' : AbsoluteRootData G'' ι'' X'' Y''}
  {K : Type u} [Field K] [CharZero K] {H H' H'' : _root_.CommHopfAlgCat.{u} K}
  [Algebra.FiniteType K H] [Algebra.Smooth K H] [Algebra.FiniteType K H'] [Algebra.Smooth K H']
  [Algebra.FiniteType K H''] [Algebra.Smooth K H''] {r r' r'' : ℕ} {p : Pinning K H r}
  {p' : Pinning K H' r'} {p'' : Pinning K H'' r''} (N : p.torus.RootModel p.borel D.base.flip)
  (N' : p'.torus.RootModel p'.borel D'.base.flip)
  (N'' : p''.torus.RootModel p''.borel D''.base.flip)
  (f : D.rootDatum.Hom D'.rootDatum)

/-- **The homomorphism of dual groups** `G^∨ → G'^∨` given by a morphism `f` from the root datum of
`G` to that of `G'`, on coordinate rings: the only pinned homomorphism over the flip of the based
morphism of `f`. -/
def dualGroupHom : H' ⟶ H :=
  (N'.existsUnique_isPinnedHom N (D.basedHom D' f).flip fun _ ↦
    D.indexEquiv_flip_basedHom_mem_support D' f).choose

/-- The homomorphism of dual groups is pinned over the flip of the based morphism. -/
theorem isPinnedHom_dualGroupHom :
    N'.IsPinnedHom N (D.basedHom D' f).flip (dualGroupHom N N' f) :=
  (N'.existsUnique_isPinnedHom N (D.basedHom D' f).flip fun _ ↦
    D.indexEquiv_flip_basedHom_mem_support D' f).choose_spec.1

variable {N N' f}

/-- **The homomorphism of dual groups is the only pinned homomorphism** over the flip of the based
morphism. -/
theorem dualGroupHom_eq_iff {φ : H' ⟶ H} :
    dualGroupHom N N' f = φ ↔ N'.IsPinnedHom N (D.basedHom D' f).flip φ :=
  ⟨fun h ↦ h ▸ isPinnedHom_dualGroupHom N N' f, (isPinnedHom_dualGroupHom N N' f).eq⟩

/-- **Two morphisms of root data give the same homomorphism of dual groups exactly when they agree
up to the Weyl group** of the target. -/
theorem dualGroupHom_eq_dualGroupHom_iff {g : D.rootDatum.Hom D'.rootDatum} :
    dualGroupHom N N' f = dualGroupHom N N' g ↔
      ∃ w ∈ D'.rootDatum.weylGroup, w.toHom.comp f = g := by
  rw [← basedHom_eq_basedHom_iff]
  refine ⟨fun h ↦ RootPairing.Hom.flip_injective ?_, fun h ↦ dualGroupHom_eq_iff.mpr ?_⟩
  · exact (dualGroupHom_eq_iff.mp h).rootPairingHom_eq (isPinnedHom_dualGroupHom N N' g)
  · exact h ▸ isPinnedHom_dualGroupHom N N' g

variable (N N' f)

/-- The identity of root data gives the identity of the dual group. -/
@[simp]
theorem dualGroupHom_id : dualGroupHom N N (.id _) = 𝟙 H :=
  dualGroupHom_eq_iff.mpr (by rw [basedHom_id, RootPairing.Hom.flip_id]; exact .id N)

/-- **The homomorphisms of dual groups are functorial**: the homomorphism `G^∨ → G''^∨` of a
composite is the composite of `G^∨ → G'^∨` and `G'^∨ → G''^∨`. -/
theorem dualGroupHom_comp (g : D'.rootDatum.Hom D''.rootDatum) :
    dualGroupHom N N'' (g.comp f) = dualGroupHom N' N'' g ≫ dualGroupHom N N' f :=
  dualGroupHom_eq_iff.mpr <| by
    rw [basedHom_comp, RootPairing.Hom.flip_comp]
    exact (isPinnedHom_dualGroupHom N N' f).comp (isPinnedHom_dualGroupHom N' N'' g)

variable {f}

/-- If `f` is injective on coweights, then the homomorphism of dual groups is dominant: it is
injective on coordinate rings. -/
theorem injective_dualGroupHom (hf : Function.Injective f.coweightMap) :
    Function.Injective (dualGroupHom N N' f).hom :=
  (isPinnedHom_dualGroupHom N N' f).injective <| by
    rwa [RootPairing.Hom.flip_weightMap, coweightMap_basedHom_injective_iff]

/-- **The dual of a central isogeny.** If `f` is injective on weights and on coweights, as for the
restriction of characters along a central isogeny `G' → G`, then the homomorphism of dual groups
`G^∨ → G'^∨` is a central isogeny. -/
theorem isCentralIsogeny_dualGroupHom (hf : Function.Injective f.weightMap)
    (hf' : Function.Injective f.coweightMap) :
    CommHopfAlgCat.IsCentralIsogeny (dualGroupHom N N' f) :=
  (isPinnedHom_dualGroupHom N N' f).isCentralIsogeny
    (by rwa [RootPairing.Hom.flip_weightMap, coweightMap_basedHom_injective_iff])
    (by rwa [RootPairing.Hom.flip_coweightMap, weightMap_basedHom_injective_iff])

/-- If `f` is injective on weights, then the maximal torus of `G^∨` contains the kernel of the
homomorphism of dual groups. -/
theorem definingIdeal_le_kernelHopfIdeal_dualGroupHom (hf : Function.Injective f.weightMap) :
    p.torus.definingIdeal ≤ CommHopfAlgCat.kernelHopfIdeal (dualGroupHom N N' f) :=
  (isPinnedHom_dualGroupHom N N' f).definingIdeal_le_kernelHopfIdeal <| by
    rwa [RootPairing.Hom.flip_coweightMap, weightMap_basedHom_injective_iff]

/-- **The kernel of the homomorphism of dual groups.** If `f` is injective on weights, as for a
surjective homomorphism `G' → G`, then the kernel of `G^∨ → G'^∨` is the closed subgroup of the
maximal torus with character group `Y ⧸ f Y'`, for the cocharacter lattices `Y` and `Y'`. -/
theorem kernelHopfIdeal_dualGroupHom (hf : Function.Injective f.weightMap) :
    CommHopfAlgCat.kernelHopfIdeal (dualGroupHom N N' f) =
      HopfIdeal.kerOfSurjective (N.quotientCoordinateMap f.coweightMap.range)
        (N.quotientCoordinateMap_surjective _) := by
  have hrange := range_weightMap_flip_basedHom D D' f
  have h := kernelHopfIdeal_eq_kerOfSurjective
    (isPinnedHom_dualGroupHom N N' f).hom_comp_coordinateMap
    (definingIdeal_le_kernelHopfIdeal_dualGroupHom N N' hf)
  -- The target of `quotientCoordinateMap` depends on the submodule, so `rw` fails here.
  generalize (D.basedHom D' f).flip.weightMap.range = S at h hrange
  subst hrange
  exact h

/-! ### Equivariance -/

section Equivariance

variable {W : Type*} [Monoid W] (q : W →* Field.absoluteGaloisGroup k)

/-- The flip of the based morphism of a Galois equivariant morphism intertwines the actions on the
dual based root data. -/
theorem IsGaloisEquivariant.dualGaloisAction_toHom_comp_flip (hf : D.IsGaloisEquivariant D' f)
    (w : W) :
    (D.base.dualGaloisAction (D.basedGaloisAction.comp q) w : D.rootDatum.flip.Aut).toHom.comp
        (D.basedHom D' f).flip =
      (D.basedHom D' f).flip.comp (D'.base.dualGaloisAction (D'.basedGaloisAction.comp q) w :
        D'.rootDatum.flip.Aut).toHom :=
  D.base.dualGaloisAction_toHom_comp_flip _ <| by
    simpa using isGaloisEquivariant_iff.mp hf (q w)

/-- **The homomorphism of dual groups is equivariant** for the actions on the dual groups of a group
over the absolute Galois group, if `f` is Galois equivariant. -/
@[reassoc]
theorem dualGroupAction_coordinate_hom_comp_dualGroupHom (hf : D.IsGaloisEquivariant D' f) (w : W) :
    ((D'.dualGroupAction N' q).coordinate w).asIso.hom ≫ dualGroupHom N N' f =
      dualGroupHom N N' f ≫ ((D.dualGroupAction N q).coordinate w).asIso.hom :=
  (isPinnedHom_dualGroupHom N N' f).coordinate_hom_comp _ _
    (hf.dualGaloisAction_toHom_comp_flip q w)

end Equivariance

end TauCeti.AbsoluteRootData
