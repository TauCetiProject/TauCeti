/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Spectral
import TauCeti.Topology.Algebra.Module.BilinearForm
import Mathlib.FieldTheory.IsRealClosed.Real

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
by averaging an inner product over the group (`TauCeti.nonempty_adInvariantInner`).

## Main definitions

* `TauCeti.AdInvariantInner I G`: the `Ad`-invariant inner products on `GroupLieAlgebra I G`.

## Main results

* `TauCeti.AdInvariantInner.isSymm_toBilinForm`,
  `TauCeti.AdInvariantInner.nondegenerate_toBilinForm`: the underlying bilinear form is symmetric
  and nondegenerate.
* `TauCeti.AdInvariantInner.exists_basis_orthonormal`: a finite-dimensional Lie algebra has an
  orthonormal basis for every `Ad`-invariant inner product.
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

/-- **An invariant inner product has an orthonormal basis.** -/
theorem exists_basis_orthonormal [FiniteDimensional ℝ (GroupLieAlgebra I G)] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (GroupLieAlgebra I G))) ℝ (GroupLieAlgebra I G),
      ∀ i j, B.form (b i) (b j) = if i = j then 1 else 0 := by
  -- Every basis consists of eigenvectors of the zero endomorphism.
  obtain ⟨b, -, hb, -⟩ := LinearMap.IsSelfAdjoint.exists_orthonormal_eigenbasis
    (B := B.form.toBilinForm) (f := 0) (fun X Y ↦ by simp) B.isSymm_toBilinForm
    (fun X hX ↦ by simpa using B.pos X hX) (Fintype.card_fin _)
  exact ⟨b, fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j⟩

end AdInvariantInner

variable (I G) in
/-- **A compact Lie group has an `Ad`-invariant inner product.** The group need not be connected:
the form is invariant under `Ad g` for every `g : G`. -/
theorem nonempty_adInvariantInner [CompactSpace G] : Nonempty (AdInvariantInner I G) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- A compact manifold is modelled on a finite-dimensional space.
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold G I
  obtain ⟨b, hsymm, hpos, hinv⟩ :=
    Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  exact ⟨⟨b, hsymm, hpos, hinv⟩⟩

end TauCeti
