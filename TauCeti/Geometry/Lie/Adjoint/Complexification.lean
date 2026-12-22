/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.BaseChange.Hom
public import TauCeti.Geometry.Lie.Adjoint.Basic
public import TauCeti.RepresentationTheory.LieHom
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The adjoint action on the complexified Lie algebra

For a real Lie group `G` with Lie algebra `𝔤₀`, the adjoint action extends complex-linearly to the
complexified Lie algebra `𝔤 = ℂ ⊗ 𝔤₀`. This is the action of `G`, and of its subgroups `K`, on `𝔤`
that appears in the definition of a `(𝔤, K)`-module (`TauCeti.GKModule`).

## Main definitions

* `TauCeti.Lie.complexAd I G`: the representation of `G` on `ℂ ⊗[ℝ] GroupLieAlgebra I G`, which is
  by Lie algebra endomorphisms (`TauCeti.Lie.instIsLieActionComplexAd`).
-/

public section

noncomputable section

namespace TauCeti.Lie

open scoped ContDiff Manifold TensorProduct

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The **complexified adjoint representation** of a real Lie group `G`, on `ℂ ⊗ Lie G`. -/
-- The module structure is written as that of the Lie algebra `ℂ ⊗ Lie G`, so that unification finds
-- the Lie algebra from the representation in `Representation.IsLieAction` and `GKModule`.
def complexAd : @Representation ℂ G (ℂ ⊗[ℝ] GroupLieAlgebra I G) _ _
    LieRing.toAddCommGroup.toAddCommMonoid LieAlgebra.toModule where
  toFun g := ((tangentAd (I := I) g).toLieHom.baseChange ℂ : _ →ₗ⁅ℂ⁆ _).toLinearMap
  map_one' := by
    ext Y
    simp
  map_mul' g h := by
    ext Y
    simp [-tangentAd_apply]

@[simp]
theorem complexAd_tmul (g : G) (c : ℂ) (Y : GroupLieAlgebra I G) :
    complexAd I G g (c ⊗ₜ Y) = c ⊗ₜ[ℝ] tangentAd (I := I) g Y :=
  LieHom.baseChange_tmul ..

/-- The complexified adjoint representation acts by Lie algebra endomorphisms. -/
instance instIsLieActionComplexAd : (complexAd I G).IsLieAction :=
  .of_lieHom (fun g ↦ (tangentAd (I := I) g).toLieHom.baseChange ℂ) fun _ _ ↦ (rfl)

end TauCeti.Lie
