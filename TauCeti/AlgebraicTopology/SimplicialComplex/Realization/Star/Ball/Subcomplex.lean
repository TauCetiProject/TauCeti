/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Ball.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.Subcomplex

/-!
# Ball models of closed-star pairs

Let `P ≤ K` be a subcomplex, full at its vertex `v`, and let `W` be a linear subspace of a real
normed space `E`. A homeomorphism of the vertex link of `v` onto the unit sphere of `E`, carrying
the link points of `P` exactly onto the sphere points of `W`, is a homeomorphism of link pairs
onto the sphere pair `(S(E), S(E) ∩ W)`. Its radial extension
`AbstractSimplicialComplex.closedStarHomeomorphClosedBall` is then a homeomorphism of closed-star
pairs onto the cone pair, the ball pair `(B(E), B(E) ∩ W)`: it carries the closed-star points of
`P` exactly onto `W`. The same holds for the open star and the open ball.

For `E = F × F'` with its sup norm and `W = F × {0}`, the sphere pair is the standard pair
`(∂[-1, 1]^m, ∂[-1, 1]^n × {0})` when `F` and `F'` are coordinate spaces, and its cone is the
standard affine pair. This is the local model behind the PL criterion for local flatness.

Fullness is needed already for the link pair to determine the star pair: see
`AbstractSimplicialComplex.support_starLinkProjection_mem_iff`.

## References

* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Chapter 2, “Pseudo-Radial Projection”, pp. 20–21, and Chapter 4 (link pairs).
-/

public section

noncomputable section

open Set Metric PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

variable {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : AbstractSimplicialComplex ι} {P : PreAbstractSimplicialComplex ι} {v : ι}
  {W : Submodule ℝ E} (hK : IsCompact (closedStarRealization K {v}))
  {e : geometricLink K v ≃ₜ sphere (0 : E) 1}

/-- **Coned link pairs.** A homeomorphism of link pairs onto a sphere pair `(S(E), S(E) ∩ W)`
extends radially to a homeomorphism of closed-star pairs onto the ball pair: a closed-star point
lies in the subcomplex exactly when its image lies in `W`. -/
theorem closedStarHomeomorphClosedBall_mem_iff
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (he : ∀ y, (e y : E) ∈ W ↔ y.val.val.support ∈ P) (x : closedStarRealization K {v}) :
    (closedStarHomeomorphClosedBall hK e x : E) ∈ W ↔ x.val.val.support ∈ P := by
  by_cases hx : x.val.val v < 1
  · rw [closedStarHomeomorphClosedBall_apply_of_lt hK e x hx,
      W.smul_mem_iff (sub_pos.mpr hx).ne', he, support_starLinkProjection_mem_iff hfull hv]
  · rw [eq_starApex_of_not_lt K v hx, closedStarHomeomorphClosedBall_starApex]
    simp [vertex_val, hv, W.zero_mem]

/-- The ball model of a closed star carries the part of the closed star in the subcomplex onto
the part of the closed ball in `W`. -/
theorem closedStarHomeomorphClosedBall_image_eq
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (he : ∀ y, (e y : E) ∈ W ↔ y.val.val.support ∈ P) :
    closedStarHomeomorphClosedBall hK e '' {x | x.val.val.support ∈ P} =
      {z : closedBall (0 : E) 1 | (z : E) ∈ W} := by
  ext z
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_ofPred_eq, mem_ofPred_eq,
    ← closedStarHomeomorphClosedBall_mem_iff hK hfull hv he, Homeomorph.apply_symm_apply]

/-- The open-star ball model of a link pair homeomorphism is a homeomorphism of pairs onto the
open ball pair `(B(E), B(E) ∩ W)`. -/
theorem openStarHomeomorphBall_mem_iff
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (he : ∀ y, (e y : E) ∈ W ↔ y.val.val.support ∈ P) (x : openStarRealization K v) :
    (openStarHomeomorphBall hK e x : E) ∈ W ↔ x.val.val.support ∈ P := by
  rw [openStarHomeomorphBall_apply]
  exact closedStarHomeomorphClosedBall_mem_iff hK hfull hv he _

/-- The open-star ball model carries the part of the open star in the subcomplex onto the part
of the open ball in `W`. -/
theorem openStarHomeomorphBall_image_eq
    (hfull : P.IsFullAt K.toPreAbstractSimplicialComplex v) (hv : ({v} : Finset ι) ∈ P)
    (he : ∀ y, (e y : E) ∈ W ↔ y.val.val.support ∈ P) :
    openStarHomeomorphBall hK e '' {x | x.val.val.support ∈ P} =
      {z : ball (0 : E) 1 | (z : E) ∈ W} := by
  ext z
  rw [Homeomorph.image_eq_preimage_symm, mem_preimage, mem_ofPred_eq, mem_ofPred_eq,
    ← openStarHomeomorphBall_mem_iff hK hfull hv he, Homeomorph.apply_symm_apply]

end AbstractSimplicialComplex
