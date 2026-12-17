/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Distribution.Preserving.LieSubalgebra
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent.Pullback
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph

/-!
# Vector fields preserving a distribution under diffeomorphisms

Let `h : M → N` be a smooth diffeomorphism whose differential carries a distribution `D` on `M`
onto a distribution `D'` on `N`: `v ∈ D x` exactly when `dh_x v ∈ D' (h x)`. For a contact
structure such an `h` is a contactomorphism. Pulling vector fields back along `h`,
`h^* X = (dh)⁻¹ ∘ X ∘ h`, preserves the property of preserving the distribution: a differentiable
vector field `X` on `N` preserves `D'` exactly when `h^* X` preserves `D`
(`TauCeti.PreservesDistribution.mpullback`, `Diffeomorph.preservesDistribution_mpullback_iff`).
The proof pushes a vector field `V` tangent to `D` on an open set `U` forward to the field
`(h⁻¹)^* V`, tangent to `D'` on `h(U)`, and uses the naturality of the Lie bracket,
`[h^* X, h^* V'] = h^* [X, V']`.

Consequently the isomorphism of Lie algebras `X ↦ h^* X` of smooth vector fields
(`Diffeomorph.vectorFieldPullbackLieEquiv`) maps the Lie algebra of smooth vector fields
preserving `D'` onto that of smooth vector fields preserving `D`
(`Diffeomorph.map_preservesDistributionLieSubalgebra`), and restricts to an isomorphism between
them (`Diffeomorph.preservesDistributionLieEquiv`). No defining one-form or coorientation of the
distributions is used, so for contact structures this transports contact vector fields along
contactomorphisms that need not preserve any contact form.

## Main definitions

* `Diffeomorph.preservesDistributionLieEquiv`: the pullback isomorphism between the Lie algebras of
  vector fields preserving `D'` and `D`.

## Main results

* `TauCeti.PreservesDistribution.mpullback`: the pullback of a vector field preserving `D'`
  preserves `D`.
* `Diffeomorph.preservesDistribution_mpullback_iff`: and conversely.
* `Diffeomorph.map_preservesDistributionLieSubalgebra`: the image of the Lie algebra of vector
  fields preserving `D'` under pullback.

## References

* P. Libermann, C.-M. Marle, *Symplectic Geometry and Analytical Mechanics*, D. Reidel, 1987,
  Chapter V, Section 13 (infinitesimal automorphisms of a contact structure).
-/

public section

noncomputable section

open Set VectorField
open scoped ContDiff Manifold

namespace TauCeti

section Field

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {D : Π x : M, Submodule 𝕜 (TangentSpace I x)} {D' : Π y : N, Submodule 𝕜 (TangentSpace J y)}

/-- **Pullback of a vector field preserving a distribution.** Let `h : M → N` be a diffeomorphism
whose differential carries `D` onto `D'`. If a differentiable vector field `X` on `N` preserves
`D'`, its pullback `h^* X` preserves `D`. -/
theorem PreservesDistribution.mpullback {X : Π y : N, TangentSpace J y}
    (hX : PreservesDistribution J D' X) (hXd : MDiff (T% X)) (h : M ≃ₘ⟮I, J⟯ N)
    (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x)) :
    PreservesDistribution I D (mpullback I J h X) := by
  rw [preservesDistribution_iff]
  intro U hU V hV hVD x hx
  have : IsManifold I (minSmoothness 𝕜 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness 𝕜 2) N := .of_le (n := ∞) (by simp)
  -- The pushforward `V' = (h⁻¹)^* V` of `V` is smooth and tangent to `D'` on `h(U)`.
  set V' := VectorField.mpullback J I h.symm V
  have hV' : CMDiff[h.symm ⁻¹' U] ∞ (T% V') :=
    hV.mpullback_vectorField_preimage h.symm.contMDiff
      (fun _ _ ↦ h.symm.isInvertible_mfderiv (by simp)) (by simp)
  have hV'D (y : N) (hy : y ∈ h.symm ⁻¹' U) : V' y ∈ D' y :=
    h.symm.inverse_mfderiv_apply_mem (by simp) (h.mem_iff_mfderiv_symm_apply_mem (by simp) hDD')
      (hVD _ hy)
  have hU' : IsOpen (h.symm ⁻¹' U) := hU.preimage h.symm.continuous
  have hxU : h x ∈ h.symm ⁻¹' U := by simpa using hx
  have hbr := (preservesDistribution_iff.1 hX) hU' hV' hV'D (h x) hxU
  -- Since `V = h^* V'`, the bracket `[h^* X, V]` is `h^* [X, V']`, which is tangent to `D`.
  have hV'x : MDiffAt (T% V') (h x) :=
    (hV'.contMDiffAt (hU'.mem_nhds hxU)).mdifferentiableAt (by simp)
  rw [← h.mpullback_mpullback_symm (by simp) V,
    ← mpullback_mlieBracket (hXd (h x)) hV'x h.contMDiff.contMDiffAt (by simp)]
  exact h.inverse_mfderiv_apply_mem (by simp) hDD' hbr

/-- **Vector fields preserving a distribution correspond under a diffeomorphism.** If the
differential of a diffeomorphism `h : M → N` carries `D` onto `D'`, a differentiable vector field
`X` on `N` preserves `D'` exactly when its pullback `h^* X` preserves `D`. -/
theorem _root_.Diffeomorph.preservesDistribution_mpullback_iff (h : M ≃ₘ⟮I, J⟯ N)
    (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x)) {X : Π y : N, TangentSpace J y}
    (hXd : MDiff (T% X)) :
    PreservesDistribution I D (VectorField.mpullback I J h X) ↔ PreservesDistribution J D' X := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX.mpullback hXd h hDD'⟩
  have : IsManifold J (minSmoothness 𝕜 2) N := .of_le (n := ∞) (by simp)
  have hX' := hX.mpullback
    (hXd.mpullback_vectorField h.contMDiff (fun _ ↦ h.isInvertible_mfderiv (by simp)) (by simp))
    h.symm (h.mem_iff_mfderiv_symm_apply_mem (by simp) hDD')
  rwa [h.mpullback_symm_mpullback (by simp)] at hX'

end Field

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace J y)}

/-- **The image of the Lie algebra of vector fields preserving a distribution.** If the
differential of a diffeomorphism `h : M → N` carries `D` onto `D'`, pulling smooth vector fields
back along `h` maps the vector fields preserving `D'` onto those preserving `D`. -/
theorem _root_.Diffeomorph.map_preservesDistributionLieSubalgebra (h : M ≃ₘ⟮I, J⟯ N)
    (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x)) :
    (preservesDistributionLieSubalgebra J D').map
        (h.vectorFieldPullbackLieEquiv : (LieAlgebroid.tangent J N).Sections →ₗ⁅ℝ⁆ _) =
      preservesDistributionLieSubalgebra I D := by
  ext X
  rw [LieSubalgebra.mem_map]
  refine ⟨fun ⟨Y, hY, hYX⟩ ↦ ?_, fun hX ↦ ⟨h.symm.vectorFieldPullbackLieEquiv X, ?_, by simp⟩⟩
  · subst hYX
    simpa [mem_preservesDistributionLieSubalgebra_iff,
      h.preservesDistribution_mpullback_iff hDD'
        ((LieAlgebroid.tangent J N).sectionsEquiv Y).mdifferentiable] using hY
  · rw [mem_preservesDistributionLieSubalgebra_iff, ← h.preservesDistribution_mpullback_iff hDD'
      ((LieAlgebroid.tangent J N).sectionsEquiv _).mdifferentiable]
    simpa [mem_preservesDistributionLieSubalgebra_iff] using hX

/-- **Transport of the vector fields preserving a distribution.** If the differential of a
diffeomorphism `h : M → N` carries `D` onto `D'`, the pullback `X ↦ h^* X` is an isomorphism from
the Lie algebra of smooth vector fields preserving `D'` onto that of smooth vector fields
preserving `D`. For contact structures, these are the contact vector fields. -/
def _root_.Diffeomorph.preservesDistributionLieEquiv (h : M ≃ₘ⟮I, J⟯ N)
    (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x)) :
    preservesDistributionLieSubalgebra J D' ≃ₗ⁅ℝ⁆ preservesDistributionLieSubalgebra I D :=
  h.vectorFieldPullbackLieEquiv.ofSubalgebras _ _ (h.map_preservesDistributionLieSubalgebra hDD')

/-- The transport of vector fields preserving a distribution is the pullback `X ↦ h^* X`. -/
@[simp]
theorem _root_.Diffeomorph.coe_sectionsEquiv_preservesDistributionLieEquiv (h : M ≃ₘ⟮I, J⟯ N)
    (hDD' : ∀ x v, v ∈ D x ↔ mfderiv I J h x v ∈ D' (h x))
    (X : preservesDistributionLieSubalgebra J D') :
    ⇑((LieAlgebroid.tangent I M).sectionsEquiv (h.preservesDistributionLieEquiv hDD' X)) =
      VectorField.mpullback I J h ((LieAlgebroid.tangent J N).sectionsEquiv X) := by
  simp [Diffeomorph.preservesDistributionLieEquiv]

end TauCeti
