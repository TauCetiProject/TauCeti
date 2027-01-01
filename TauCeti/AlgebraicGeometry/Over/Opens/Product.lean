/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Over.Opens
import Mathlib.CategoryTheory.Limits.Preorder
import TauCeti.AlgebraicGeometry.Sites.Big.Zariski.Comparison
import TauCeti.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Opens of finite products over a base

Let `P` be a product of finitely many schemes `Y i` over `S`, with projections `π i`, and let `U i`
be an open of `Y i` for every `i`. The open `⨅ i, (π i)⁻¹ (U i)` of `P` is the product of the `U i`
over `S`.

## Main definition

* `AlgebraicGeometry.Scheme.isLimitFanOverOpens`: the fan of the restricted projections from
  `⨅ i, (π i)⁻¹ (U i)` to the `U i` is a limit.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {ι : Type*} [Finite ι] {Y : ι → Over S} {c : Fan Y}

/-- **Products of opens.** Let `c` be a product over `S` of finitely many schemes `Y i`, and let
`U i` be an open of `Y i` for every `i`. The intersection of the inverse images of the `U i` in
`c.pt`, with the restrictions of the projections, is a product of the `U i` over `S`. -/
noncomputable def isLimitFanOverOpens (hc : IsLimit c) (U : ∀ i, (Y i).left.Opens) :
    IsLimit (Fan.mk (overOpens c.pt (⨅ i, (c.proj i).left ⁻¹ᵁ U i)) fun i ↦
      overOpensMap (c.proj i) (iInf_le _ i)) := by
  -- over `c.pt`, the intersection is the product `t` of the inverse images
  let t : Fan fun i ↦ Over.mk ((c.proj i).left ⁻¹ᵁ U i).ι :=
    Fan.mk (Over.mk (⨅ i, (c.proj i).left ⁻¹ᵁ U i).ι) fun i ↦
      Over.homMk (c.pt.left.homOfLE (iInf_le _ i))
  -- By definition `t` is the image of the intersection under the functor from the opens of `c.pt`
  -- to the schemes over `c.pt`, which preserves finite limits.
  have := preservesFiniteLimits_of_flat c.pt.left.restrictFunctor
  have ht : IsLimit t := isLimitFanMkObjOfIsLimit c.pt.left.restrictFunctor _ _
    (Preorder.isLimitIInf fun i ↦ (c.proj i).left ⁻¹ᵁ U i)
  refine (Over.isLimitFanOfIsPullback hc (fun i ↦ overOpensι (Y i) (U i)) ht
    (g := fun i ↦ (c.proj i).left ∣_ U i) fun i ↦ isPullback_morphismRestrict _ _).ofIsoLimit
      (Fan.ext (Iso.refl _) fun i ↦ ?_)
  rw [← cancel_mono (overOpensι (Y i) (U i))]
  ext1
  simp [t]

end AlgebraicGeometry.Scheme
