/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Hom

/-!
# Inversions along a morphism of root pairings

Let `f : P.Hom Q` be a morphism of root pairings sending simple roots to simple roots, with `P`
finite and anisotropic over a domain of characteristic zero. The induced isomorphism of Weyl groups
(`RootPairing.Hom.weylGroupEquiv`) preserves inversion sets along the bijection of the root indices.
Hence the weight map carries the sum of the inversions of `w`, which measures the failure of `w` to
fix the Weyl vector, to the sum of the inversions of the image of `w`.

## Main results

Here `P` is as above.

* `RootPairing.Hom.mem_inversions_weylGroupEquiv_iff`: a morphism sending simple roots to simple
  roots preserves and reflects inversions.
* `RootPairing.Hom.weightMap_sum_root_inversionsFinset`: its weight map carries the sum of the
  inversions of `w` to that of the image of `w`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4–6, Ch. VI, §1, no. 6.
-/

public section

namespace RootPairing.Hom

open TauCeti

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [CharZero R] [IsDomain R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} [Fintype ι] [P.IsAnisotropic]
  {b : P.Base} {b' : Q.Base} (f : P.Hom Q)
  (hb : ∀ i ∈ b.support, f.indexEquiv i ∈ b'.support)

include hb

/-- **A morphism of root pairings sending simple roots to simple roots preserves and reflects
inversions**, for a finite anisotropic source over a domain of characteristic zero. -/
theorem mem_inversions_weylGroupEquiv_iff (w : P.weylGroup) (i : ι) :
    f.indexEquiv i ∈ inversions Q b' (f.weylGroupEquiv w) ↔ i ∈ inversions P b w := by
  rw [mem_inversions, mem_inversions, weylGroupToPerm_weylGroupEquiv_indexEquiv,
    f.isPos_indexEquiv_iff hb, f.isPos_indexEquiv_iff hb]

/-- **The weight map of a morphism sending simple roots to simple roots carries the sum of the
inversions of `w` to the sum of the inversions of the image of `w`**, for a finite anisotropic
source over a domain of characteristic zero. -/
theorem weightMap_sum_root_inversionsFinset [Finite ι₂] (w : P.weylGroup) :
    f.weightMap (∑ i ∈ inversionsFinset P b w, P.root i) =
      ∑ i ∈ inversionsFinset Q b' (f.weylGroupEquiv w), Q.root i := by
  rw [map_sum]
  refine Finset.sum_equiv f.indexEquiv (fun i ↦ ?_) fun i _ ↦ f.root_weightMap_apply P Q i
  rw [mem_inversionsFinset, mem_inversionsFinset, f.mem_inversions_weylGroupEquiv_iff hb]

end RootPairing.Hom
