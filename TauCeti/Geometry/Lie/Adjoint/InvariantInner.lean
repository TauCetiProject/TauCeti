/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.RepresentationTheory.Compact.Unitarizable
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Adjoint-invariant inner products on the Lie algebra of a Lie group

An *`Ad`-invariant inner product* on the Lie algebra `𝔤 = GroupLieAlgebra I G` of a real Lie group
`G` is a symmetric positive-definite bilinear form `B` on `𝔤` with
`B (Ad g X) (Ad g Y) = B X Y` for **every** `g : G`, not only for `g` in the identity component.
Such a form is the datum that defines the bi-invariant Riemannian metric of `G`, its Laplacian
`∑ᵢ R_{Xᵢ} ^ 2` and the Casimir element of the enveloping algebra; on a disconnected group,
invariance under the identity component alone does not make these invariant under right
translations.

The structure `TauCeti.AdInvariantInner` bundles such a form. Every compact Lie group carries one,
by averaging an inner product over the group (`TauCeti.nonempty_adInvariantInner`). More generally
so does every Lie group that is compact modulo a central subgroup
(`TauCeti.nonempty_adInvariantInner_of_compactSpace_quotient`).

## Main definitions

* `TauCeti.AdInvariantInner I G`: the `Ad`-invariant inner products on `GroupLieAlgebra I G`.

## Main results

* `TauCeti.AdInvariantInner.isSymm_toBilinForm`,
  `TauCeti.AdInvariantInner.nondegenerate_toBilinForm`: the underlying bilinear form is symmetric
  and nondegenerate.
* `TauCeti.nonempty_adInvariantInner_of_compactSpace_quotient`: a Lie group that is compact modulo a
  central subgroup has an `Ad`-invariant inner product.
* `TauCeti.nonempty_adInvariantInner`: a compact Lie group, connected or not, has an `Ad`-invariant
  inner product.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter II, § 1.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- An inner product on the Lie algebra `GroupLieAlgebra I G` that is invariant under `Ad g` for
**every** `g : G`, not only for `g` in the identity component. -/
@[ext]
structure AdInvariantInner where
  /-- The bilinear form. -/
  form : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ
  /-- The form is symmetric. -/
  symm : ∀ X Y, form X Y = form Y X
  /-- The form is positive definite. -/
  pos : ∀ X, X ≠ 0 → 0 < form X X
  /-- The form is invariant under the adjoint action of every element of `G`. -/
  ad_invariant : ∀ (g : G) (X Y : GroupLieAlgebra I G),
    form (Lie.adjointContinuousLinearMap (I := I) g X)
      (Lie.adjointContinuousLinearMap (I := I) g Y) = form X Y

namespace AdInvariantInner

variable (B : AdInvariantInner I G)

/-- The underlying bilinear form of an invariant inner product is symmetric. -/
theorem isSymm_toBilinForm : B.form.toBilinForm.IsSymm :=
  ContinuousLinearMap.isSymm_toBilinForm_iff.2 B.symm

/-- The underlying bilinear form of an invariant inner product is nondegenerate. -/
theorem nondegenerate_toBilinForm : B.form.toBilinForm.Nondegenerate :=
  B.form.toBilinForm.nondegenerate_of_anisotropic
    ((LinearMap.BilinForm.anisotropic_toQuadraticMap_iff _).2 fun X h ↦ by_contra fun hX ↦
      (B.pos X hX).ne' (by rwa [ContinuousLinearMap.toBilinForm_apply] at h))

end AdInvariantInner

attribute [local instance] ContMDiffMul.boundarylessManifold in
/-- **A Lie group that is compact modulo a central subgroup has an `Ad`-invariant inner product.**
The adjoint action factors through the compact quotient, and an inner product can be averaged over
it. Neither `G` nor the central subgroup `A` need be connected, and `A` need not be closed. -/
theorem nonempty_adInvariantInner_of_compactSpace_quotient [FiniteDimensional ℝ E]
    {A : Subgroup G} (hA : A ≤ Subgroup.center G) [CompactSpace (G ⧸ A)] :
    Nonempty (AdInvariantInner I G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : A.Normal := Subgroup.normal_of_le_center hA
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let π := Lie.continuousAdjointRepresentation (I := I) (G := G)
  have hπA (g : G) (hg : g ∈ A) : π.toMonoidHom g = 1 :=
    ContinuousLinearMap.ext fun X ↦ (Lie.continuousAdjointRepresentation_apply g X).trans
      (Lie.Ad_apply_eq_self_of_mem_center (hA hg) X)
  let ρ : ContRepresentation ℝ (G ⧸ A) (LeftInvariantDerivation I G) :=
    .ofMonoidHom (QuotientGroup.lift A π.toMonoidHom hπA)
  have hρ (g : G) (X) : ρ (g : G ⧸ A) X = Lie.Ad (I := I) g X :=
    Lie.continuousAdjointRepresentation_apply g X
  have hρc : Continuous ρ :=
    continuous_quot_lift _ Lie.contMDiff_continuousAdjointRepresentation.continuous
  obtain ⟨B, hsymm, hpos, hB⟩ := ρ.exists_isSymm_bilinForm_invariant hρc
  have he := (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).surjective
  refine ⟨⟨Lie.tangentBilinForm B, he.forall₂.2 fun X Y ↦ ?_, he.forall.2 fun X hX ↦ ?_,
    fun g ↦ he.forall₂.2 fun X Y ↦ ?_⟩⟩
  · simpa only [Lie.tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra] using hsymm.eq _ _
  · rw [Lie.tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra]
    exact hpos X fun h ↦ hX (by rw [h, map_zero])
  · rw [Lie.tangentBilinForm_adjointContinuousLinearMap,
      Lie.tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra]
    simpa only [ContRepresentation.toRepresentation_apply, hρ] using hB.apply (g : G ⧸ A) X Y

variable (I G) in
/-- **A compact Lie group has an `Ad`-invariant inner product.** The group need not be connected:
the form is invariant under `Ad g` for every `g : G`. -/
theorem nonempty_adInvariantInner [CompactSpace G] : Nonempty (AdInvariantInner I G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- A compact manifold is modelled on a finite-dimensional space.
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold G I
  exact nonempty_adInvariantInner_of_compactSpace_quotient (A := ⊥) bot_le

end TauCeti
