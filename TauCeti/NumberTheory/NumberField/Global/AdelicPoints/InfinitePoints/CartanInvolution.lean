/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CartanInvolution
public import TauCeti.Geometry.Lie.RealReductive.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.RealPoints
import TauCeti.Algebra.AlgebraicGroup.RealReductive.CartanInvolution
import TauCeti.Geometry.Lie.RealReductive.Conjugation

/-!
# Cartan involutions and the infinite adelic points

Let `K` be a number field and `G = Spec H` a smooth affine group over `K`. The infinite adelic
points `G(K_∞) = ∏_{w | ∞} G(K_w)` are the real points of the real algebraic group
`(Res_{K/ℚ} G)_ℝ`. Suppose that this group is connected, as it is for connected `G`
(`TauCeti.connectedSpace_tensorProduct_weilRestriction`), and let `θ` be a Cartan involution of it.
Then `θ` is a Cartan involution of the Lie group `G(K_∞)`, and `G(K_∞)` is a real reductive Lie
group. Here `G(K_∞)` is identified with the real points of `(Res_{K/ℚ} G)_ℝ` by
`TauCeti.Algebra.WeilRestriction.baseChangeRealPointsContinuousMulEquiv`.

## Main results

* `TauCeti.IsCartanInvolution.exists_lieCartanInvolution_infinitePoints`: a Cartan involution of
  `(Res_{K/ℚ} G)_ℝ` is a Cartan involution of the Lie group `G(K_∞)`.
* `TauCeti.IsCartanInvolution.isRealReductive_infinitePoints`,
  `TauCeti.IsCartanInvolution.isRealReductive_pi_infiniteLocalPoints`: the Lie group `G(K_∞)`, or
  `∏_w G(K_w)`, is real reductive.

## References

* A. Borel, J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. 48 (1973), §1.
* J. S. Milne, *Introduction to Shimura varieties*, notes, version of 16 September 2017, §1, p. 15.
-/

public section

noncomputable section

open CategoryTheory NumberField TensorProduct WithConv

open scoped ContDiff Manifold NumberField.InfinitePlace.Completion

namespace TauCeti

open AdelicPoints PointTopology TauCeti.Algebra

namespace IsCartanInvolution

variable {K H : Type*} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H] [Algebra.Smooth K H]
  [ConnectedSpace (PrimeSpectrum (ℝ ⊗[ℚ] WeilRestriction ℚ K H))]
  {θ : CommHopfAlgCat.of ℝ (ℝ ⊗[ℚ] WeilRestriction ℚ K H) ≅
    CommHopfAlgCat.of ℝ (ℝ ⊗[ℚ] WeilRestriction ℚ K H)}

/-- **A Cartan involution of `(Res_{K/ℚ} G)_ℝ` is a Cartan involution of the Lie group** `G(K_∞)`,
under the identification of `G(K_∞)` with the group of real points of `(Res_{K/ℚ} G)_ℝ`. -/
theorem exists_lieCartanInvolution_infinitePoints (hθ : IsCartanInvolution θ) :
    ∃ D : Lie.CartanInvolution (infinitePointsModel K H) (InfinitePoints K H), ∀ x,
      D.θ (WeilRestriction.baseChangeRealPointsContinuousMulEquiv K H x) =
        WeilRestriction.baseChangeRealPointsContinuousMulEquiv K H
          (BialgHom.mapDomain θ.hom.hom x) := by
  obtain ⟨D, hD⟩ := hθ.exists_lieCartanInvolution
    𝓘(ℝ, ModelSpace ℝ (ℝ ⊗[ℚ] WeilRestriction ℚ K H) ℝ)
  refine ⟨D.congr _ (WeilRestriction.baseChangeRealPointsContinuousMulEquiv K H), fun x ↦ ?_⟩
  rw [Lie.CartanInvolution.congr_θ_apply, ContinuousMulEquiv.symm_apply_apply]
  exact congrArg _ (hD x)

/-- **The infinite adelic points are a real reductive Lie group** if `(Res_{K/ℚ} G)_ℝ` is connected
and has a Cartan involution. -/
theorem isRealReductive_infinitePoints (hθ : IsCartanInvolution θ) :
    Lie.IsRealReductive (infinitePointsModel K H) (InfinitePoints K H) :=
  let ⟨D, _⟩ := hθ.exists_lieCartanInvolution_infinitePoints
  Lie.isRealReductive_iff_nonempty_cartanInvolution.2 ⟨D⟩

/-- The product over the infinite places `w` of the groups `G(K_w)` is a real reductive Lie group if
`(Res_{K/ℚ} G)_ℝ` is connected and has a Cartan involution. -/
theorem isRealReductive_pi_infiniteLocalPoints (hθ : IsCartanInvolution θ) :
    Lie.IsRealReductive (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w) :=
  let ⟨D, _⟩ := hθ.exists_lieCartanInvolution_infinitePoints
  Lie.isRealReductive_iff_nonempty_cartanInvolution.2
    ⟨D.congr _ (infinitePointsContinuousMulEquiv K H)⟩

end IsCartanInvolution

end TauCeti
