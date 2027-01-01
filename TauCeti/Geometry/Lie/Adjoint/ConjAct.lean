/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Conjugation
public import TauCeti.Geometry.Lie.Tangent.Differential

/-!
# The Lie algebra of the conjugation-action copy of a Lie group

The conjugation-action copy `ConjAct G` of a Lie group `G` has the charts and the group law of `G`
(`TauCeti.Lie.instLieGroupConjAct`), so `ConjAct.ofConjAct : ConjAct G ≃* G` is a diffeomorphism.
Its differential at the identity identifies the Lie algebra of `ConjAct G` with that of `G`. For an
action of `ConjAct G` the fundamental vector fields are parametrized by the former, while the
adjoint action of `G` is on the latter.

## Main definitions

* `TauCeti.Lie.ofConjActDiffeomorph`: the identification of `ConjAct G` with `G` as a smooth
  diffeomorphism.
* `TauCeti.Lie.conjActLieAlgebraEquiv`: the identification of their Lie algebras.
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] {n : ℕ∞ω}

variable (I G n) in
/-- The identification `ConjAct.ofConjAct` of the conjugation-action copy of a Lie group with the
group, as a smooth diffeomorphism. -/
def ofConjActDiffeomorph : ConjAct G ≃ₘ^n⟮I, I⟯ G where
  toEquiv := (ConjAct.ofConjAct : ConjAct G ≃* G).toEquiv
  -- The charts of `ConjAct G` are those of `G`, and `ConjAct.ofConjAct` is the identity.
  contMDiff_toFun := contMDiff_id (I := I) (M := G)
  contMDiff_invFun := contMDiff_id (I := I) (M := G)

@[simp]
theorem coe_ofConjActDiffeomorph :
    ⇑(ofConjActDiffeomorph I G n) = (ConjAct.ofConjAct : ConjAct G → G) :=
  (rfl)

@[simp]
theorem coe_ofConjActDiffeomorph_symm :
    ⇑(ofConjActDiffeomorph I G n).symm = (ConjAct.toConjAct : G → ConjAct G) :=
  (rfl)

variable (I G) in
/-- The Lie algebra of the conjugation-action copy `ConjAct G` is that of `G`: the differential at
the identity of `ConjAct.ofConjAct`, as a continuous linear equivalence. -/
def conjActLieAlgebraEquiv : GroupLieAlgebra I (ConjAct G) ≃L[𝕜] GroupLieAlgebra I G :=
  (ConjAct.ofConjAct : ConjAct G ≃* G).toMonoidHom.groupLieAlgebraEquivOfIsLocalDiffeomorphAt
    (by simpa only [coe_ofConjActDiffeomorph, MulEquiv.coe_toMonoidHom] using
      (ofConjActDiffeomorph I G 1).isLocalDiffeomorph 1) one_ne_zero

/-- The identification of the Lie algebras of `ConjAct G` and `G` is the differential of
`ConjAct.ofConjAct`. -/
theorem conjActLieAlgebraEquiv_apply (X : GroupLieAlgebra I (ConjAct G)) :
    conjActLieAlgebraEquiv I G X = mfderiv I I (ConjAct.ofConjAct : ConjAct G → G) 1 X := by
  rw [conjActLieAlgebraEquiv, ← ContinuousLinearEquiv.coe_coe,
    MonoidHom.coe_groupLieAlgebraEquivOfIsLocalDiffeomorphAt, MonoidHom.groupLieAlgebraMap_apply,
    MulEquiv.coe_toMonoidHom]

end TauCeti.Lie
