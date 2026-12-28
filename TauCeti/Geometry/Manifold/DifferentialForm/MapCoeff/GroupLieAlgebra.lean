/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Coefficient maps along differentials of Lie group homomorphisms

A form with values in the Lie algebra of a Lie group `H` can be pushed along the differential at
the identity `dφ` of a homomorphism `φ : H →* H'` by applying `dφ` to its coefficients. For the
inversion of a commutative Lie group, whose differential is `-1`
(`MonoidHom.groupLieAlgebraMap_invMonoidHom`), this negates the form
(`TauCeti.SmoothForm.mapCoeff_groupLieAlgebraMap_invMonoidHom`).
-/

public section

namespace TauCeti.SmoothForm

variable {M EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM 1 M]
  {H EH HH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [TopologicalSpace HH]
  {IH : ModelWithCorners ℝ EH HH} [CommGroup H] [TopologicalSpace H] [ChartedSpace HH H]
  [LieGroup IH 1 H] {k : ℕ}

/-- **Applying the differential of inversion to the coefficients of a form negates it**: for a
form `α` with values in the Lie algebra of a commutative Lie group, `d(inv) ∘ α = -α`. This is not
a `simp` lemma: `simp` first rewrites the differential of inversion to `-1` by
`MonoidHom.groupLieAlgebraMap_invMonoidHom`. -/
theorem mapCoeff_groupLieAlgebraMap_invMonoidHom (α : SmoothForm IM M EH k) :
    mapCoeff (F := EH) (G := EH) ((invMonoidHom : H →* H).groupLieAlgebraMap IH IH) α = -α := by
  rw [MonoidHom.groupLieAlgebraMap_invMonoidHom]
  -- The Lie algebra of `H` is its model space `EH` by definition, so `-1` is retyped as a map of
  -- `EH`.
  exact (LinearMap.congr_fun (mapCoeff_neg_left (ContinuousLinearMap.id ℝ EH)) α).trans
    (congrArg Neg.neg (LinearMap.congr_fun mapCoeff_id α))

end TauCeti.SmoothForm
