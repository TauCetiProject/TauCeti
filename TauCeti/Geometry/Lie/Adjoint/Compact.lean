/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.InvariantForm.Positive
public import TauCeti.Algebra.Lie.InvariantForm.RankOne
public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Center
public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Decomposition
public import TauCeti.Geometry.Lie.Adjoint.InvariantForm

/-!
# The Lie algebra of a compact Lie group

The Lie algebra of a compact finite-dimensional real smooth Lie group is the direct sum
of its centre and derived ideal. The derived algebra is centreless and semisimple, and
its Killing form is negative definite. On the whole Lie algebra the Killing form is
nonpositive, with diagonal zero exactly on the centre. Unless it is abelian, the Lie algebra
contains a copy of `so(3) ≅ 𝔰𝔲(2)`. The Lie algebra also has a root-plane decomposition, for a
separating invariant form, over an abelian subspace containing a regular element, and the subspace
of any root-plane decomposition with nonzero roots is the direct sum of the centre and its part in
the derived algebra. Connectedness is not required.

## Main results

* `TauCeti.Lie.exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace`:
  a symmetric positive invariant form exhibits the centre as the orthogonal complement of the
  derived ideal.
* `TauCeti.Lie.isCompl_center_derivedSeries_one_of_compactSpace`,
  `TauCeti.Lie.isCompl_center_derivedSeries_one_groupLieAlgebra`: the centre and derived ideal
  complement one another.
* `TauCeti.Lie.derivedSeries_one_eq_top_iff_center_eq_bot`: the Lie algebra is perfect exactly
  when its centre is trivial.
* `TauCeti.Lie.isSemisimple_derivedSeries_one_of_compactSpace`: the derived algebra is semisimple.
* `TauCeti.Lie.hasCentralRadical_of_compactSpace`: the radical equals the centre.
* `LeftInvariantDerivation.killingForm_self_nonpos`: the Killing form is nonpositive.
* `LeftInvariantDerivation.killingForm_self_eq_zero_iff`: the diagonal of the Killing form
  vanishes exactly on the centre.
* `LeftInvariantDerivation.killingForm_self_neg_of_center_eq_bot`: the Killing form is negative
  definite when the centre is trivial.
* `TauCeti.Lie.killingForm_derivedSeries_one_self_neg_of_compactSpace_of_ne_zero`:
  the derived algebra has negative-definite Killing form.
* `TauCeti.Lie.exists_injective_lieHom_soThree_of_compactSpace`: a non-abelian Lie algebra of a
  compact Lie group receives an injective homomorphism from `so(3) ≅ 𝔰𝔲(2)`.
* `TauCeti.exists_isRootPlaneDecomposition_groupLieAlgebra`: the Lie algebra carries a
  separating invariant form and a root-plane decomposition, with two-dimensional planes, over an
  abelian subspace containing a regular element.
* `TauCeti.IsRootPlaneDecomposition.isCompl_comap_center_comap_derivedSeries_of_compactSpace`:
  the subspace `t` of a root-plane decomposition with nonzero roots is the direct sum of the
  centre and of `t ∩ [𝔤, 𝔤]`.

## References

* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer (2012),
  Definition 12.1.1, Lemma 12.1.2, Proposition 12.1.4, and Remark 12.2.14.
-/

public section

open scoped ContDiff Manifold
open LieAlgebra

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  exact finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint

/-- The Lie algebra of a compact finite-dimensional real smooth Lie group admits a symmetric
positive-definite invariant form for which the centre is the orthogonal complement of
the derived ideal. -/
theorem exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace :
    ∃ (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
      (hinv : B.lieInvariant (LeftInvariantDerivation I G)),
      LinearMap.BilinForm.IsSymm B ∧ B.toQuadraticMap.PosDef ∧
        LieAlgebra.InvariantForm.orthogonal B hinv
          (derivedSeries ℝ (LeftInvariantDerivation I G) 1) =
          center ℝ (LeftInvariantDerivation I G) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨B, hsymm, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have hpos : B.toQuadraticMap.PosDef := B.posDef_toQuadraticMap_iff.mpr hpos
  have hinv := lieInvariant_of_isInvariantForm hAd
  exact ⟨B, hinv, hsymm, hpos,
    B.orthogonal_derivedSeries_one_eq_center (B.nondegenerate_of_anisotropic hpos.anisotropic).2
      hinv⟩

/-- The centre and derived ideal of the Lie algebra of a compact finite-dimensional real
smooth Lie group complement one another. -/
theorem isCompl_center_derivedSeries_one_of_compactSpace :
    IsCompl (center ℝ (LeftInvariantDerivation I G))
      (derivedSeries ℝ (LeftInvariantDerivation I G) 1) := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.isCompl_center_derivedSeries_one_of_anisotropic hsymm.isRefl hpos.anisotropic hinv

variable (I G) in
/-- The centre and derived ideal of the Lie algebra of a compact finite-dimensional real smooth
Lie group complement one another, read on the tangent space at the identity. -/
theorem isCompl_center_derivedSeries_one_groupLieAlgebra :
    IsCompl (center ℝ (GroupLieAlgebra I G)) (derivedSeries ℝ (GroupLieAlgebra I G) 1) :=
  (LieEquiv.isCompl_center_derivedSeries_iff
    (leftInvariantDerivationLieEquivGroupLieAlgebra BoundarylessManifold.isInteriorPoint)).mp
    isCompl_center_derivedSeries_one_of_compactSpace

/-- The Lie algebra of a compact finite-dimensional real smooth Lie group is perfect exactly when
its centre is trivial. -/
theorem derivedSeries_one_eq_top_iff_center_eq_bot :
    derivedSeries ℝ (LeftInvariantDerivation I G) 1 = ⊤ ↔
      center ℝ (LeftInvariantDerivation I G) = ⊥ := by
  have h := isCompl_center_derivedSeries_one_of_compactSpace (I := I) (G := G)
  refine ⟨fun hd ↦ ?_, fun hc ↦ eq_top_of_bot_isCompl (hc ▸ h)⟩
  have hinf := h.inf_eq_bot
  rwa [hd, inf_top_eq] at hinf

/-- The derived algebra of the Lie algebra of a compact finite-dimensional real smooth
Lie group is semisimple. -/
theorem isSemisimple_derivedSeries_one_of_compactSpace :
    LieAlgebra.IsSemisimple ℝ (derivedSeries ℝ (LeftInvariantDerivation I G) 1) := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.isSemisimple_derivedSeries_one_of_anisotropic hsymm.isRefl hpos.anisotropic hinv

/-- The radical of the Lie algebra of a compact finite-dimensional real smooth Lie group
is its centre. -/
theorem hasCentralRadical_of_compactSpace :
    LieAlgebra.HasCentralRadical ℝ (LeftInvariantDerivation I G) := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.hasCentralRadical_of_anisotropic hsymm.isRefl hpos.anisotropic hinv

/-- The Killing form of the Lie algebra of a compact finite-dimensional real smooth Lie
group is nonpositive on the diagonal. -/
theorem _root_.LeftInvariantDerivation.killingForm_self_nonpos
    (X : LeftInvariantDerivation I G) :
    killingForm ℝ (LeftInvariantDerivation I G) X X ≤ 0 := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.killingForm_self_nonpos_of_posDef hsymm hpos hinv X

/-- The diagonal of the Killing form of the Lie algebra of a compact finite-dimensional
real smooth Lie group vanishes exactly on its centre. -/
@[simp]
theorem _root_.LeftInvariantDerivation.killingForm_self_eq_zero_iff
    (X : LeftInvariantDerivation I G) :
    killingForm ℝ (LeftInvariantDerivation I G) X X = 0 ↔
      X ∈ center ℝ (LeftInvariantDerivation I G) := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.killingForm_self_eq_zero_iff_of_posDef hsymm hpos hinv X

omit [FiniteDimensional ℝ E] in
/-- The Killing form of the Lie algebra of a compact real smooth Lie group with centreless Lie
algebra, for instance a semisimple one (`LieAlgebra.center_eq_bot`), is negative definite. The
model space need not be assumed finite-dimensional, since this follows from compactness. -/
theorem _root_.LeftInvariantDerivation.killingForm_self_neg_of_center_eq_bot
    (X : LeftInvariantDerivation I G) (h : center ℝ (LeftInvariantDerivation I G) = ⊥)
    (hX : X ≠ 0) : killingForm ℝ (LeftInvariantDerivation I G) X X < 0 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold (𝕜 := ℝ) G I
  refine X.killingForm_self_nonpos.lt_of_ne fun h0 ↦ hX ?_
  rwa [LeftInvariantDerivation.killingForm_self_eq_zero_iff, h, LieSubmodule.mem_bot] at h0

/-- The Killing form of the derived algebra of the Lie algebra of a compact
finite-dimensional real smooth Lie group is strictly negative at every nonzero vector. -/
theorem killingForm_derivedSeries_one_self_neg_of_compactSpace_of_ne_zero
    (X : derivedSeries ℝ (LeftInvariantDerivation I G) 1) (hX : X ≠ 0) :
    killingForm ℝ (derivedSeries ℝ (LeftInvariantDerivation I G) 1) X X < 0 := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.killingForm_derivedSeries_one_self_neg_of_posDef_of_ne_zero hsymm hpos hinv X hX

/-- **A non-abelian Lie algebra of a compact Lie group contains `so(3) ≅ 𝔰𝔲(2)`.** If the Lie
algebra of a compact finite-dimensional real smooth Lie group is not abelian, it receives an
injective Lie algebra homomorphism from `so(3)`. -/
theorem exists_injective_lieHom_soThree_of_compactSpace
    (hG : ¬IsLieAbelian (LeftInvariantDerivation I G)) :
    ∃ f : Orthogonal.so (Fin 3) ℝ →ₗ⁅ℝ⁆ LeftInvariantDerivation I G, Function.Injective f := by
  obtain ⟨B, hinv, hsymm, hpos, _⟩ :=
    exists_posDef_orthogonal_derivedSeries_one_eq_center_of_compactSpace (I := I) (G := G)
  exact B.exists_injective_lieHom_soThree hsymm hpos hinv hG

/-- **A root-plane decomposition of the Lie algebra of a compact Lie group.** The Lie algebra `𝔤`
of a compact Lie group carries a separating invariant form `B` and a root-plane decomposition
`𝔤 = t + Σ F_k` for `B`, with planes of dimension two, over an abelian subspace `t` containing a
regular element, at which no root vanishes. -/
theorem _root_.TauCeti.exists_isRootPlaneDecomposition_groupLieAlgebra :
    ∃ (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (t : Submodule ℝ (GroupLieAlgebra I G))
      (r : ℕ) (α : Fin r → Module.Dual ℝ t) (F : Fin r → Submodule ℝ (GroupLieAlgebra I G))
      (J : (k : Fin r) → Module.End ℝ (F k)),
      IsRootPlaneDecomposition B t α F J ∧ (∀ k, Module.finrank ℝ (F k) = 2) ∧
        B.lieInvariant (GroupLieAlgebra I G) ∧ B.SeparatingLeft ∧ ∃ X : t, ∀ k, α k X ≠ 0 := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := inferInstanceAs (FiniteDimensional ℝ E)
  have : T2Space G := I.t2Space_of_lieGroup ∞
  -- An `Ad`-invariant inner product, and a maximal abelian subspace for it.
  obtain ⟨B, hBinv, hBs, hpos, hsep⟩ :=
    exists_bilinForm_isInvariantForm_adjointRepresentation (I := I) (G := G)
  have hB : B.lieInvariant (GroupLieAlgebra I G) :=
    lieInvariant_of_isInvariantForm_adjointRepresentation hBinv
  obtain ⟨t, r, α, F, J, hD, hF, hX⟩ := TauCeti.exists_isRootPlaneDecomposition hBs hpos hB
  exact ⟨B, t, r, α, F, J, hD, hF, hB, hsep, hX⟩

end TauCeti.Lie

namespace TauCeti.IsRootPlaneDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [CompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **The torus splits into the centre and a semisimple part.** In a root-plane decomposition with
nonzero roots over a subspace `t` of the Lie algebra `𝔤` of a compact Lie group, `t` is the direct
sum of the centre of `𝔤`, which lies in `t`, and its part `t ∩ [𝔤, 𝔤]` in the derived algebra. No
condition on the invariant form `B` of the decomposition is needed. -/
theorem isCompl_comap_center_comap_derivedSeries_of_compactSpace
    {ι : Type*} [Finite ι] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    {t : Submodule ℝ (GroupLieAlgebra I G)} {α : ι → Module.Dual ℝ t}
    {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → Module.End ℝ (F i)}
    (hD : IsRootPlaneDecomposition B t α F J) (hα : ∀ i, α i ≠ 0) :
    IsCompl ((center ℝ (GroupLieAlgebra I G)).toSubmodule.comap t.subtype)
      ((derivedSeries ℝ (GroupLieAlgebra I G) 1).toSubmodule.comap t.subtype) :=
  Submodule.isCompl_comap_subtype_of_isCompl_of_le
    (LieSubmodule.isCompl_toSubmodule.mpr
      (Lie.isCompl_center_derivedSeries_one_groupLieAlgebra I G))
    (hD.center_le hα)

end TauCeti.IsRootPlaneDecomposition
