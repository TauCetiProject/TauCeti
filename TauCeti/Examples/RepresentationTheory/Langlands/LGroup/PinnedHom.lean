/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.Basic
import TauCeti.RepresentationTheory.Langlands.LGroup.PinnedHom

/-!
# Checks for the homomorphism of L-groups given by an isogeny

Let `D` and `D'` be absolute root data of reductive groups `G` and `G'` over a field `k`, and let
`f` be a Galois equivariant morphism of root data from that of `G'` to that of `G`, as given by the
restriction of characters along a central isogeny `G → G'`. Let pinned groups over `ℚ` realize the
duals.

* A pinned homomorphism over the flip of `f` gives a homomorphism `^L G' → ^L G` of the Galois forms
  of the L-groups, and also of the Weil forms.
* If `f` is injective on characters and on cocharacters, the kernel is the group of homomorphisms
  from the cokernel of `f` on cocharacters to `Kˣ`.
-/

namespace TauCeti.Langlands.LGroup.PinnedHomChecks

open CategoryTheory SplitMaximalTorus.RootModel

universe v

variable {k : Type v} [Field k] {G G' : FiniteTypeCommHopfAlgCat.{v, v} k}
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {D : AbsoluteRootData G ι X Y} {D' : AbsoluteRootData G' ι' X' Y'}
  {H H' : _root_.CommHopfAlgCat.{0} ℚ} [Algebra.FiniteType ℚ H] [Algebra.FiniteType ℚ H']
  [Algebra.Smooth ℚ H] [Algebra.Smooth ℚ H'] {r r' : ℕ} {p : Pinning ℚ H r} {p' : Pinning ℚ H' r'}
  {N : p.torus.RootModel p.borel D.base.flip} {N' : p'.torus.RootModel p'.borel D'.base.flip}
  {f : D'.rootDatum.Hom D.rootDatum} {φ : H ⟶ H'} (h : N.IsPinnedHom N' f.flip φ)
  (L : N.PinnedAction (D.base.dualGaloisAction D.basedGaloisAction))
  (L' : N'.PinnedAction (D'.base.dualGaloisAction D'.basedGaloisAction))
  (hf : ∀ γ, (D.basedGaloisAction γ : D.rootDatum.Aut).toHom.comp f =
    f.comp (D'.basedGaloisAction γ : D'.rootDatum.Aut).toHom)
  (K : Type*) [CommRing K] [Algebra ℚ K]

/-- The homomorphism of the Galois forms. -/
noncomputable example : LGroup L'.coordinate K →* LGroup L.coordinate K :=
  pinnedHom K h L L' fun γ ↦ D'.base.dualGaloisAction_toHom_comp_flip _ (hf γ)

/-- The homomorphism of the Weil forms. -/
noncomputable example {W : Type*} [Group W] (w : W →* Field.absoluteGaloisGroup k) :
    LGroup (L'.comp w).coordinate K →* LGroup (L.comp w).coordinate K :=
  pinnedHom K h (L.comp w) (L'.comp w) fun γ ↦
    D'.base.dualGaloisAction_toHom_comp_flip _ (hf (w γ))

/-- The kernel for an isogeny. The map of weights of `f.flip` is the map of cocharacters of `f`. -/
noncomputable example (hX : Function.Injective f.weightMap)
    (hY : Function.Injective f.coweightMap) :
    (Multiplicative (Y' ⧸ f.flip.weightMap.range) →* Kˣ) ≃*
      (pinnedHom K h L L' fun γ ↦ D'.base.dualGaloisAction_toHom_comp_flip _ (hf γ)).ker :=
  pinnedHomKerEquiv K h L L' _ (h.definingIdeal_le_kernelHopfIdeal
    (by rwa [RootPairing.Hom.flip_weightMap]) (by rwa [RootPairing.Hom.flip_coweightMap]))

end TauCeti.Langlands.LGroup.PinnedHomChecks
