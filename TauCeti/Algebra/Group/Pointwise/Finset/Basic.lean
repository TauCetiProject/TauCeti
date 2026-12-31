/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# Pointwise operations on finite sets

`Finset.image_sub`: the image of a pointwise difference of finite sets under a homomorphism of
additive groups is the difference of the images. This is the additive form of Mathlib's
`Finset.image_div`, and the finite set version of `Set.image_sub`.
-/

public section

open scoped Pointwise

namespace Finset

/-- The image of the pointwise difference `s - t` under an additive homomorphism is the difference
of the images of `s` and `t`. -/
theorem image_sub {F α β : Type*} [AddGroup α] [SubtractionMonoid β] [DecidableEq α]
    [DecidableEq β] [FunLike F α β] [AddMonoidHomClass F α β] (f : F) {s t : Finset α} :
    (s - t).image f = s.image f - t.image f :=
  image_image₂_distrib (map_sub f)

end Finset
