/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Mirror
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Dual

/-!
# The mirror image of the figure eight

The figure eight has rotation `(0 1 2 3)` and edges `{0, 1}` and `{2, 3}`. Its mirror image has
rotation `(0 3 2 1)` and face permutation `(1 3)`. The dart `0` lies in a face of degree `2` of the
figure eight and in a face of degree `1` of the mirror image, which corresponds to the face of the
opposite dart `1`. So the bijection between the faces of a map and of its mirror image has to use
the opposite darts.
-/

public section

namespace TauCeti.Examples.MirrorMap

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.DualMap TauCeti.Examples.SmallMaps

-- The rotation of the mirror image is `(0 3 2 1)`.
example (d : Fin 4) : figureEight.mirror.σ d = d - 1 := by
  rw [mirror_σ, figureEight_σ, Perm.inv_eq_iff_eq]
  revert d
  decide

-- The face permutation of the mirror image is `(1 3)`.
example : figureEight.mirror.facePerm = swap 1 3 := by
  rw [facePerm_def, mirror_σ, mirror_α, figureEight_σ, figureEight_α]
  decide

-- The mirror face of the dart `0` has degree `1`, the degree of the face of the opposite dart `1`.
example : figureEight.mirror.faceDegree 0 = 1 ∧ figureEight.faceDegree 1 = 1 ∧
    figureEight.faceDegree 0 = 2 := by
  have h : figureEight.α 0 = 1 := by
    rw [figureEight_α]
    decide
  simp [h, faceDegree_figureEight]

example : figureEight.mirror.IsPlanar := by
  simp [isPlanar_figureEight]

end TauCeti.Examples.MirrorMap
