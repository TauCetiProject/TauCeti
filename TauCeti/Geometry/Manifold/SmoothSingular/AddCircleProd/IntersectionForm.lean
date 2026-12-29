/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.IntersectionForm
public import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Cohomology
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Product
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Duality
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
import TauCeti.Geometry.Sphere.Circle
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The de Rham intersection form of `(ℝ / pℤ) × Y`

Let `Y` be a closed manifold and `X = (ℝ / pℤ) × Y`. The Betti numbers of `X` are
`dim Hⁿ⁺¹_dR(X) = dim Hⁿ⁺¹_dR(Y) + dim Hⁿ_dR(Y)`. This is the decomposition of the real singular
cohomology of `S¹ × Y` (`TopCat.singularCohomologySphereProdSlantEquiv`), read through the de Rham
isomorphism.

Let now `Y` be oriented of dimension `2q + 1` with `q + 1` even, and orient `X` in any way. This
file computes the indices of inertia of the intersection form `Q([φ], [ψ]) = ∫_X φ ∧ ψ` on
`H^(q+1)_dR(X)`: both are `dim H^q_dR(Y)`. For a closed oriented three-manifold `Y` this is
`b₂⁺(X) = b₂⁻(X) = b₁(Y)`. By Poincaré duality on `Y` the space `H^(q+1)_dR(X)` has dimension
`2 dim H^q_dR(Y)`. The classes pulled back from `Y` form a subspace of dimension
`dim H^(q+1)_dR(Y) = dim H^q_dR(Y)`, on which `Q` vanishes because a form of degree `2q + 2` on `Y`
is zero. So `Q` is nondegenerate with a totally isotropic subspace of half the dimension, and its
two indices are equal.

The corresponding statement for the cup pairing on singular cohomology is
`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`.

## Main results

* `TauCeti.finrank_deRhamCohomology_add_one_addCircle_prod`:
  `dim Hⁿ⁺¹_dR(X) = dim Hⁿ⁺¹_dR(Y) + dim Hⁿ_dR(Y)`.
* `TauCeti.deRhamCohomology.sigPos_intersectionForm_addCircle_prod`,
  `TauCeti.deRhamCohomology.sigNeg_intersectionForm_addCircle_prod`: both indices of inertia of the
  intersection form of `X` are `dim H^q_dR(Y)`.

## References

* J. Milnor, D. Husemoller, *Symmetric bilinear forms*, Springer, 1973.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 3.15 (the Künneth
  formula).
-/

public section

noncomputable section

open CategoryTheory Module MonoidalCategory QuadraticMap
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [IsManifold I ∞ Y] {p : ℝ} [Fact (0 < p)]

/-- **The Betti numbers of `(ℝ / pℤ) × Y`**: for a compact manifold `Y` without boundary,
`dim Hⁿ⁺¹_dR((ℝ / pℤ) × Y) = dim Hⁿ⁺¹_dR(Y) + dim Hⁿ_dR(Y)`. -/
theorem finrank_deRhamCohomology_add_one_addCircle_prod (n : ℕ) :
    finrank ℝ (deRhamCohomology (𝓘(ℝ).prod I) (AddCircle p × Y) (n + 1)) =
      finrank ℝ (deRhamCohomology I Y (n + 1)) + finrank ℝ (deRhamCohomology I Y n) := by
  have := FiniteCWType.of_isManifold Y I
  -- The de Rham isomorphism has coefficients `ModuleCat.of ℝ ℝ`, and the cohomology of `S¹ × Y` is
  -- computed with coefficients `𝟙_ (ModuleCat ℝ)`, which is `ModuleCat.of ℝ ℝ` by definition.
  have (m : ℕ) : FiniteDimensional ℝ ((TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℝ)) ℝ
      (𝟙_ (ModuleCat.{0} ℝ)) m) := finite_singularCohomology_of_finiteCWType Y ℝ m
  let g : TopCat.sphere.{0} 1 ⊗ TopCat.of Y ≅ TopCat.of (AddCircle p) ⊗ TopCat.of Y :=
    (TopCat.isoOfHomeo (AddCircle.homeomorphSphere (Fact.out : 0 < p).ne')).symm ⊗ᵢ Iso.refl _
  let e := ((singularCohomologyFunctor (𝟙_ (ModuleCat.{0} ℝ)) ℝ (𝟙_ (ModuleCat.{0} ℝ))
    (n + 1)).mapIso g.op).toLinearEquiv.trans
      (TopCat.singularCohomologySphereProdSlantEquiv (𝟙_ (ModuleCat.{0} ℝ)) (TopCat.of Y)
        (sphereBasePoint 0) n)
  rw [(deRhamEquiv (𝓘(ℝ).prod I) (AddCircle p × Y) (n + 1)).finrank_eq,
    (deRhamEquiv I Y (n + 1)).finrank_eq, (deRhamEquiv I Y n).finrank_eq]
  -- Besides the coefficients, this identifies `TopCat.of (AddCircle p × Y)` with
  -- `TopCat.of (AddCircle p) ⊗ TopCat.of Y`, and the degree `n + (0 + 1)` with `n + 1`.
  exact e.finrank_eq.trans finrank_prod

namespace deRhamCohomology

variable {q : ℕ}

/-- Both indices of inertia of the intersection form of `(ℝ / pℤ) × Y` are `dim H^q_dR(Y)`. -/
private theorem sigPos_eq_and_sigNeg_eq (hq : Even (q + 1))
    (o : Manifold.Orientation I Y (Fin (q + (q + 1))))
    (oX : Manifold.Orientation (𝓘(ℝ).prod I) (AddCircle p × Y) (Fin ((q + 1) + (q + 1)))) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (intersectionForm oX)) =
        finrank ℝ (deRhamCohomology I Y q) ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap (intersectionForm oX)) =
        finrank ℝ (deRhamCohomology I Y q) := by
  have := oX.finiteDimensional_deRhamCohomology
  set Q := LinearMap.BilinMap.toQuadraticMap (intersectionForm oX)
  have hQ : Q.Nondegenerate := LinearMap.BilinForm.Nondegenerate.toQuadraticMap
    (intersectionForm_nondegenerate _)
    (LinearMap.BilinForm.isSymm_iff_flip.mp (isSymm_intersectionForm _ hq))
  have hdim := finrank_deRhamCohomology_add_one_addCircle_prod (I := I) (Y := Y) (p := p) q
  have hdual := o.finrank_deRhamCohomology_eq_finrank_deRhamCohomology
  have hE : finrank ℝ E = q + (q + 1) := o.card_eq.symm.trans (Fintype.card_fin _)
  let f := map (I := 𝓘(ℝ).prod I) (I' := I) (M := AddCircle p × Y) Prod.snd contMDiff_snd (q + 1)
  have hW : Q.IsTotallyIsotropic (LinearMap.range f) := by
    refine QuadraticMap.isTotallyIsotropic_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    exact intersectionForm_map_map_eq_zero_of_finrank_lt _ _ (by omega) x x
  have hf : finrank ℝ (LinearMap.range f) = finrank ℝ (deRhamCohomology I Y (q + 1)) :=
    LinearMap.finrank_range_of_inj (map_injective_of_rightInverse contMDiff_snd
      (contMDiff_const (c := (0 : AddCircle p)).prodMk contMDiff_id) (fun _ ↦ rfl) (q + 1))
  have heq := QuadraticForm.sigPos_eq_sigNeg_of_isTotallyIsotropic hQ hW (by omega)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
  omega

/-- **The positive index of inertia of the intersection form of `(ℝ / pℤ) × Y`.** Let `Y` be a
compact manifold without boundary of dimension `2q + 1`, with `q + 1` even and an orientation `o`,
and orient `X = (ℝ / pℤ) × Y` by any `oX`. The intersection form `Q([φ], [ψ]) = ∫_X φ ∧ ψ` on
`H^(q+1)_dR(X)` has positive index of inertia `dim H^q_dR(Y)`. For a three-manifold `Y` this is
`b₂⁺((ℝ / pℤ) × Y) = b₁(Y)`. -/
theorem sigPos_intersectionForm_addCircle_prod (hq : Even (q + 1))
    (o : Manifold.Orientation I Y (Fin (q + (q + 1))))
    (oX : Manifold.Orientation (𝓘(ℝ).prod I) (AddCircle p × Y) (Fin ((q + 1) + (q + 1)))) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (intersectionForm oX)) =
      finrank ℝ (deRhamCohomology I Y q) :=
  (sigPos_eq_and_sigNeg_eq hq o oX).1

/-- **The negative index of inertia of the intersection form of `(ℝ / pℤ) × Y`.** In the situation
of `TauCeti.deRhamCohomology.sigPos_intersectionForm_addCircle_prod`, the intersection form on
`H^(q+1)_dR((ℝ / pℤ) × Y)` has negative index of inertia `dim H^q_dR(Y)`. For a three-manifold `Y`
this is `b₂⁻((ℝ / pℤ) × Y) = b₁(Y)`. -/
theorem sigNeg_intersectionForm_addCircle_prod (hq : Even (q + 1))
    (o : Manifold.Orientation I Y (Fin (q + (q + 1))))
    (oX : Manifold.Orientation (𝓘(ℝ).prod I) (AddCircle p × Y) (Fin ((q + 1) + (q + 1)))) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (intersectionForm oX)) =
      finrank ℝ (deRhamCohomology I Y q) :=
  (sigPos_eq_and_sigNeg_eq hq o oX).2

end deRhamCohomology

end TauCeti
