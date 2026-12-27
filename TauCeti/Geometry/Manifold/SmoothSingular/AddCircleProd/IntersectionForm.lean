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
import TauCeti.AlgebraicTopology.Cohomology.AddCircle.IntersectionForm
import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Betti
import TauCeti.LinearAlgebra.QuadraticForm.Witt.Signature

/-!
# The de Rham intersection form of `(ℝ / pℤ) × Y`

Let `Y` be a closed connected oriented three-manifold and `X = (ℝ / pℤ) × Y`, oriented by the circle
direction followed by the orientation of `Y`. This file computes the indices of inertia of the
intersection form `Q([φ], [ψ]) = ∫_X φ ∧ ψ` on `H²_dR(X)`: `b₂⁺(X) = b₂⁻(X) = b₁(Y)`.

The corresponding statement for the cup pairing on `H²(X; ℝ)` is
`TauCeti.HomologicalOrientation.sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver`. It
gives `dim H²_dR(X) = 2 b₁(Y)` through the de Rham isomorphism. The classes pulled back from `Y`
form a subspace of dimension `b₂(Y) = b₁(Y)`, on which `Q` vanishes because a four-form on `Y` is
zero. So `Q` is nondegenerate with a totally isotropic subspace of half the dimension, and its two
indices are equal.

## Main results

All are in the namespace `TauCeti.deRhamCohomology`.

* `finrank_two_addCircle_prod`: `dim H²_dR(X) = 2 b₁(Y)`.
* `sigPos_intersectionForm_addCircle_prod`, `sigNeg_intersectionForm_addCircle_prod`:
  `b₂⁺(X) = b₁(Y)` and `b₂⁻(X) = b₁(Y)`.

## References

* J. Milnor, D. Husemoller, *Symmetric bilinear forms*, Springer, 1973.
-/

public section

noncomputable section

open CategoryTheory Module MonoidalCategory QuadraticMap
open scoped ContDiff Manifold

namespace TauCeti.deRhamCohomology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [CompactSpace Y]
  [ConnectedSpace Y] [IsManifold I ∞ Y] [ChartedSpace E Y]
  {p : ℝ} [Fact (0 < p)] [ChartedSpace (ℝ × E) (AddCircle p × Y)]

/-- `dim H²_dR((ℝ / pℤ) × Y) = 2 b₁(Y)` for a closed connected oriented three-manifold `Y`. -/
theorem finrank_two_addCircle_prod (o : Manifold.Orientation I Y (Fin 3)) :
    finrank ℝ (deRhamCohomology (𝓘(ℝ).prod I) (AddCircle p × Y) 2) =
      2 * finrank ℝ (deRhamCohomology I Y 1) := by
  have := FiniteCWType.of_isManifold Y I
  have hY : finrank ℝ E = 1 + 1 + 1 := o.card_eq.symm.trans (Fintype.card_fin 3)
  have hX : finrank ℝ (ℝ × E) = 1 + 1 + 1 + 1 := by rw [finrank_prod, finrank_self, hY]
  have (n : ℕ) : FiniteDimensional ℝ ((TopCat.of Y).singularCohomology (𝟙_ (ModuleCat.{0} ℝ)) ℝ
      (𝟙_ (ModuleCat.{0} ℝ)) n) := finite_singularCohomology_of_finiteCWType Y ℝ n
  let oX := ((AddCircle.orientation p).prod o).toHomologicalOrientation hX
  -- Both indices of inertia of the nondegenerate real cup pairing of the product are `b₁(Y)`.
  have hpos := (o.toHomologicalOrientation hY
    ).sigPos_singularCupPairing_addCircle_prod_fundamentalClassOver (k := ℝ) p hY oX hX even_two
  have hneg := (o.toHomologicalOrientation hY
    ).sigNeg_singularCupPairing_addCircle_prod_fundamentalClassOver (k := ℝ) p hY oX hX even_two
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (LinearMap.BilinForm.Nondegenerate.toQuadraticMap
      (oX.nondegenerate_singularCupPairing_fundamentalClassOver hX (k := ℝ) (p := 2) (q := 2) rfl)
      (LinearMap.isSymm_iff_eq_flip.1
        (TopCat.isSymm_singularCupPairing _ _ even_two rfl _)).symm)
  rw [(deRhamEquiv (𝓘(ℝ).prod I) (AddCircle p × Y) 2).finrank_eq, (deRhamEquiv I Y 1).finrank_eq]
  exact hsum.symm.trans ((congrArg₂ _ hpos hneg).trans (two_mul _).symm)

/-- Both indices of inertia of the intersection form of `(ℝ / pℤ) × Y` are `b₁(Y)`. -/
private theorem sigPos_eq_and_sigNeg_eq (o : Manifold.Orientation I Y (Fin 3)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
        (intersectionForm (k := 2) ((AddCircle.orientation p).prod o))) =
          finrank ℝ (deRhamCohomology I Y 1) ∧
      sigNeg (LinearMap.BilinMap.toQuadraticMap
        (intersectionForm (k := 2) ((AddCircle.orientation p).prod o))) =
          finrank ℝ (deRhamCohomology I Y 1) := by
  have := finiteDimensional_deRhamCohomology_of_compactSpace (I := 𝓘(ℝ).prod I)
    (M := AddCircle p × Y) 2
  set Q := LinearMap.BilinMap.toQuadraticMap
    (intersectionForm (k := 2) ((AddCircle.orientation p).prod o))
  have hQ : Q.Nondegenerate := LinearMap.BilinForm.Nondegenerate.toQuadraticMap
    (intersectionForm_nondegenerate _)
    (LinearMap.BilinForm.isSymm_iff_flip.mp (isSymm_intersectionForm _ even_two))
  have hdim := finrank_two_addCircle_prod (p := p) o
  have hE : finrank ℝ E = 3 := o.card_eq.symm.trans (Fintype.card_fin 3)
  let f := map (I := 𝓘(ℝ).prod I) (I' := I) (M := AddCircle p × Y) Prod.snd contMDiff_snd 2
  have hW : Q.IsTotallyIsotropic (LinearMap.range f) := by
    refine QuadraticMap.isTotallyIsotropic_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    exact intersectionForm_map_map_of_finrank_lt _ _ (by omega) x x
  have hf : finrank ℝ (LinearMap.range f) = finrank ℝ (deRhamCohomology I Y 1) :=
    (LinearMap.finrank_range_of_inj (map_injective_of_rightInverse contMDiff_snd
      (contMDiff_const (c := (0 : AddCircle p)).prodMk contMDiff_id) (fun _ ↦ rfl) 2)).trans
      (o.finrank_deRhamCohomology_eq_finrank_deRhamCohomology (k := 1) (l := 2)).symm
  have heq := QuadraticForm.sigPos_eq_sigNeg_of_isTotallyIsotropic hQ hW (by rw [hf, hdim])
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q hQ
  omega

/-- **`b₂⁺((ℝ / pℤ) × Y) = b₁(Y)`.** Let `Y` be a closed connected three-manifold oriented by `o`,
and orient `X = (ℝ / pℤ) × Y` by the circle direction followed by `o`. The intersection form
`Q([φ], [ψ]) = ∫_X φ ∧ ψ` on `H²_dR(X)` has positive index of inertia `dim H¹_dR(Y)`. -/
theorem sigPos_intersectionForm_addCircle_prod (o : Manifold.Orientation I Y (Fin 3)) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      (intersectionForm (k := 2) ((AddCircle.orientation p).prod o))) =
        finrank ℝ (deRhamCohomology I Y 1) :=
  (sigPos_eq_and_sigNeg_eq o).1

/-- **`b₂⁻((ℝ / pℤ) × Y) = b₁(Y)`.** In the situation of
`TauCeti.deRhamCohomology.sigPos_intersectionForm_addCircle_prod`, the intersection form on
`H²_dR((ℝ / pℤ) × Y)` has negative index of inertia `dim H¹_dR(Y)`. -/
theorem sigNeg_intersectionForm_addCircle_prod (o : Manifold.Orientation I Y (Fin 3)) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      (intersectionForm (k := 2) ((AddCircle.orientation p).prod o))) =
        finrank ℝ (deRhamCohomology I Y 1) :=
  (sigPos_eq_and_sigNeg_eq o).2

end TauCeti.deRhamCohomology
