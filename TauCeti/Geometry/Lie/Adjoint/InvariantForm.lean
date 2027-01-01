/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import TauCeti.Geometry.Lie.Adjoint.Derivation
public import TauCeti.Geometry.Lie.Adjoint.Infinitesimal
public import TauCeti.Geometry.Lie.Adjoint.Representation.Basic
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Compact.BilinearForm
public import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.RepresentationTheory.Compact.Unitarizable
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Invariant forms on the Lie algebra of a Lie group

The Lie algebra of a compact Lie group carries an inner product invariant under the adjoint
representation, obtained by averaging over the group. Differentiating the invariance along a
one-parameter subgroup shows that each `ad X` is skew for such a form. This is the form that
turns a critical point of an adjoint orbit into a vanishing bracket, the argument behind the
conjugacy of maximal tori.

The tangent-algebra API also characterizes Ad-invariance by infinitesimal invariance on
connected groups, without symmetry or positivity assumptions. This connects the inner products
defining bi-invariant metrics with their Levi-Civita connection and curvature calculations.
It uses `TauCeti.Lie.hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero` for `d Ad = ad`.

## Main results

* `TauCeti.Lie.lieInvariant_of_isInvariantForm`: a bilinear form invariant under `Ad` is invariant
  under `ad`, in the sense of Mathlib's `LinearMap.BilinForm.lieInvariant`.
* `TauCeti.Lie.exists_isSymm_bilinForm_Ad_invariant`: the Lie algebra of a compact Lie group has
  an `Ad`-invariant symmetric positive-definite bilinear form.
* `TauCeti.Lie.exists_posDef_forall_isIsometry_Ad`: the same form, with every `Ad g` an isometry.
* `TauCeti.Lie.abs_det_Ad`: on a compact Lie group, `|det (Ad g)| = 1`.
* `TauCeti.Lie.averageAdjointBilinForm`: the normalized Haar average of a given real form.
* `TauCeti.Lie.averageAdjointBilinForm_apply`: its inverse-adjoint integral formula.
* `TauCeti.Lie.averageAdjointBilinForm_idempotent`: averaging is a linear projection on forms.
* `TauCeti.Lie.isSymm_averageAdjointBilinForm` and `posDef_averageAdjointBilinForm`:
  preservation of symmetry and positive definiteness.
* `TauCeti.Lie.isInvariantForm_averageAdjointBilinForm` and
  `lieInvariant_averageAdjointBilinForm`: group and infinitesimal invariance.
* `TauCeti.Lie.averageAdjointBilinForm_eq_self` and `averageAdjointBilinForm_eq_self_iff`:
  fixed forms are exactly the adjoint-invariant forms.
* `TauCeti.Lie.exists_mem_apply_lie_Ad_self_eq_zero`: for a compact subgroup `K` and an
  `ad`-invariant form `B`, some `k ∈ K` makes `B Z Z = 0` for `Z = ⁅Ad k X, Y⁆` if the one-parameter
  subgroup of `Z` lies in `K`.
* `LeftInvariantDerivation.exists_Ad_lie_eq_zero`: **Hunt's lemma**, for `X Y : 𝔤` in the Lie
  algebra of a compact Lie group, some adjoint translate of `X` brackets to zero with `Y`.
* `TauCeti.Lie.lieInvariant_iff_adjoint_invariant`: on a connected group, tangent bilinear forms
  are infinitesimally invariant exactly when they are Ad-invariant.
* `TauCeti.Lie.lieInvariant_of_isInvariantForm_adjointRepresentation`: a bilinear form invariant
  under `TauCeti.Lie.adjointRepresentation` is invariant under the tangent Lie algebra.
* `TauCeti.Lie.apply_lie_apply_of_adjoint_invariant`: an Ad-invariant bilinear form satisfies
  `b([X, Y], Z) = b(X, [Y, Z])`.
* `TauCeti.Lie.apply_bracket_apply_of_adjoint_invariant`: the same with the bracket read as a
  continuous bilinear map `β` of the model space.
* `TauCeti.Lie.sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq`: for a symmetric
  nondegenerate Ad-invariant form `b`, a basis `e` with `b`-dual basis `e'` and `g ∈ G`,
  `Y = Σ_j b(Y, Ad(g) e'_j) Ad(g) e_j`.
* `TauCeti.Lie.coadjointRepresentation_apply_bilinForm`: through an invariant form `B`, the
  coadjoint action is the adjoint action, `Ad*_g (B a) = B (Ad_g a)`.
* `TauCeti.Lie.apply_coadjointRepresentation_of_bilinForm_apply_eq`: a right inverse
  `K : 𝔤* → 𝔤` of a separating invariant form is `Ad`-equivariant, `K (Ad*_g ν) = Ad_g (K ν)`.
* `TauCeti.Lie.orbitMap_coadjointRepresentation_bilinForm_mk`: through an invariant form `B`, the
  orbit map of the coadjoint orbit of `B (e μ)` sends `[g]` to `B (e (Ad_g μ))`.

* `TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant`:
  a continuous symmetric positive adjoint-invariant form on the tangent Lie algebra of a compact
  Lie group.
* `TauCeti.Lie.exists_isSymm_posDef_separatingLeft_adjoint_invariant`: the same form on the model
  space, with its nondegeneracy.
* `TauCeti.Lie.exists_bilinForm_isInvariantForm_adjointRepresentation`: the same form as a
  symmetric, positive, left-separating form invariant under `TauCeti.Lie.adjointRepresentation`.

## References

* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics (2012), Lemma 10.4.14, for averaging an arbitrary starting inner product.
* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 3.
* J. Milnor, *Curvatures of left invariant metrics on Lie groups*, Advances in Math. 21
  (1976), 293–329.
* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter II, § 1.
* G. A. Hunt, *A theorem of Élie Cartan*, Proc. Amer. Math. Soc. **7** (1956), 307–308.
-/

public section

noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- **A form invariant under `Ad` is invariant under `ad`**: if
`B (Ad g X) (Ad g Y) = B X Y` for all `g`, then `B ⁅Z, X⁆ Y = -B X ⁅Z, Y⁆`. -/
theorem lieInvariant_of_isInvariantForm
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hB : Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B) :
    B.lieInvariant (LeftInvariantDerivation I G) := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hAd : ∀ g X Y, B (Ad (I := I) g X) (Ad (I := I) g Y) = B X Y := fun g X Y ↦ by
    rw [← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
    exact hB.apply g X Y
  intro Z X Y
  -- Moving `Ad (exp (s • Z))` across the form inverts it; differentiate both sides at `s = 0`.
  have hleft := (LinearMap.toContinuousLinearMap (B.flip Y)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) Z X)
  have hright := (LinearMap.toContinuousLinearMap (B X)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) (-Z) Y)
  have hfun : (LinearMap.toContinuousLinearMap (B.flip Y)) ∘
        (fun s : ℝ ↦ Ad (I := I) (lieExp (I := I) (s • Z)) X) =
      (LinearMap.toContinuousLinearMap (B X)) ∘
        (fun s : ℝ ↦ Ad (I := I) (lieExp (I := I) (s • -Z)) Y) := by
    funext s
    have h := hAd (lieExp (I := I) (s • Z)) X (Ad (I := I) (lieExp (I := I) (s • -Z)) Y)
    rw [smul_neg, lieExp_neg, map_inv, LieEquiv.coe_inv, LieEquiv.apply_symm_apply] at h
    simpa [smul_neg, lieExp_neg] using h
  rw [hfun] at hleft
  have h := hleft.unique hright
  rw [neg_lie, map_neg] at h
  simpa only [LinearMap.coe_toContinuousLinearMap', LinearMap.BilinForm.flip_apply] using h

/-- **The Lie algebra of a compact Lie group has an `Ad`-invariant inner product**, presented as a
symmetric positive-definite bilinear form. -/
theorem exists_isSymm_bilinForm_Ad_invariant [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G), B.IsSymm ∧
      (∀ X, X ≠ 0 → 0 < B X X) ∧ Representation.IsInvariantForm
        (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ContRepresentation.exists_isSymm_bilinForm_invariant _
    (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous

variable (I G) in
omit [T2Space G] in
/-- The Lie algebra of a compact Lie group has a symmetric positive definite form of which every
`Ad g` is an isometry. -/
theorem exists_posDef_forall_isIsometry_Ad [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G), B.IsSymm ∧
      (∀ X, X ≠ 0 → 0 < B X X) ∧
        ∀ g : G, BilinForm.IsIsometry B (Ad (I := I) g).toLinearEquiv.toLinearMap := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨B, hsymm, hpos, hB⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  refine ⟨B, hsymm, hpos, fun g ↦ BilinForm.isIsometry_iff.2 fun X Y ↦ ?_⟩
  simpa only [ContRepresentation.toRepresentation_apply, continuousAdjointRepresentation_apply,
    LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv] using hB.apply g X Y

omit [T2Space G] in
/-- **The adjoint action of a compact Lie group has determinant `1` or `-1`.** For the tangent
adjoint action of a unimodular group, see
`TauCeti.Lie.abs_det_tangentAd_eq_one_of_isMulRightInvariant`. -/
theorem abs_det_Ad [CompactSpace G] (g : G) :
    |LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap| = 1 := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  obtain ⟨B, -, hpos, hB⟩ := exists_posDef_forall_isIsometry_Ad I G
  have hsep : B.SeparatingLeft := fun X hX ↦ by
    by_contra h
    exact (hpos X h).ne' (hX X)
  have h := (hB g).det_sq_eq_one (Module.finBasis ℝ _)
    (mem_nonZeroDivisors_of_ne_zero ((LinearMap.separatingLeft_iff_det_ne_zero _).1 hsep))
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 ((sq_abs _).trans h)

section AverageAdjoint

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The normalized Haar average of real bilinear forms on the Lie algebra, as a linear operator
using inverse-adjoint pullback. -/
def averageAdjointBilinForm :
    LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) →ₗ[ℝ]
      LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let e : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G) ≃ₗ[ℝ]
      (LeftInvariantDerivation I G →L[ℝ] LeftInvariantDerivation I G →L[ℝ] ℝ) :=
    ((LinearEquiv.refl ℝ (LeftInvariantDerivation I G)).arrowCongr
      (LinearMap.toContinuousLinearMap :
        (LeftInvariantDerivation I G →ₗ[ℝ] ℝ) ≃ₗ[ℝ]
          LeftInvariantDerivation I G →L[ℝ] ℝ)).trans LinearMap.toContinuousLinearMap
  exact ContinuousLinearMap.toLinearMap₁₂.comp
    (((continuousAdjointRepresentation (I := I) (G := G)).averageBilinearForm
      (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous).toLinearMap.comp
        e.toLinearMap)

/-- The adjoint average is the continuous averaging operator with its canonical Lie-group
and finite-dimensional instances. -/
private theorem averageAdjointBilinForm_eq
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    letI : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    averageAdjointBilinForm B₀ =
      ((continuousAdjointRepresentation (I := I) (G := G)).averageBilinearForm
        (contMDiff_continuousAdjointRepresentation (I := I) (G := G)).continuous
        B₀.toContinuousBilinearMap).toBilinForm := by
  rfl

/-- The adjoint average is the inverse-adjoint pullback integral of its starting form. -/
theorem averageAdjointBilinForm_apply
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) (X Y : LeftInvariantDerivation I G) :
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    averageAdjointBilinForm B₀ X Y =
      ∫ g : G, B₀ (Ad (I := I) g⁻¹ X) (Ad (I := I) g⁻¹ Y) ∂haarProb G := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [averageAdjointBilinForm_eq, ContinuousLinearMap.toBilinForm_apply,
    ContRepresentation.averageBilinearForm_apply]
  simp only [LinearMap.toContinuousBilinearMap_apply, continuousAdjointRepresentation_apply]

/-- Haar averaging under the adjoint action preserves symmetry. -/
theorem isSymm_averageAdjointBilinForm
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) (hsymm : B₀.IsSymm) :
    (averageAdjointBilinForm B₀).IsSymm := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [averageAdjointBilinForm_eq]
  exact ContRepresentation.isSymm_averageBilinearForm _ _ _ (by
    rwa [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap])

/-- Haar averaging under the adjoint action preserves positive definiteness. -/
theorem posDef_averageAdjointBilinForm
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (hpos : B₀.toQuadraticMap.PosDef) :
    (averageAdjointBilinForm B₀).toQuadraticMap.PosDef := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [averageAdjointBilinForm_eq]
  exact ContRepresentation.posDef_averageBilinearForm _ _ _ (by
    rwa [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap])

/-- The adjoint average is invariant under the group adjoint representation. -/
theorem isInvariantForm_averageAdjointBilinForm
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation
      (averageAdjointBilinForm B₀) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [averageAdjointBilinForm_eq]
  exact ContRepresentation.isInvariantForm_averageBilinearForm _ _ _

/-- The adjoint average is invariant under every infinitesimal adjoint operator. -/
theorem lieInvariant_averageAdjointBilinForm
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    (averageAdjointBilinForm B₀).lieInvariant (LeftInvariantDerivation I G) :=
  lieInvariant_of_isInvariantForm (isInvariantForm_averageAdjointBilinForm B₀)

/-- The adjoint average fixes every form invariant under the adjoint representation. -/
@[simp]
theorem averageAdjointBilinForm_eq_self
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G))
    (hB₀ : Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B₀) :
    averageAdjointBilinForm B₀ = B₀ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  rw [averageAdjointBilinForm_eq, ContRepresentation.averageBilinearForm_eq_self]
  · exact LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap B₀
  · rwa [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap]

/-- Adjoint Haar averaging is idempotent. -/
@[simp]
theorem averageAdjointBilinForm_idempotent
    (B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    averageAdjointBilinForm (averageAdjointBilinForm B) = averageAdjointBilinForm B :=
  averageAdjointBilinForm_eq_self _ (isInvariantForm_averageAdjointBilinForm B)

/-- A form is fixed by adjoint averaging exactly when it is adjoint-invariant. -/
theorem averageAdjointBilinForm_eq_self_iff
    (B₀ : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)) :
    averageAdjointBilinForm B₀ = B₀ ↔ Representation.IsInvariantForm
      (continuousAdjointRepresentation (I := I) (G := G)).toRepresentation B₀ := by
  refine ⟨fun h ↦ ?_, averageAdjointBilinForm_eq_self B₀⟩
  rw [← h]
  exact isInvariantForm_averageAdjointBilinForm B₀

end AverageAdjoint

/-- The tangent Lie algebra of a compact Lie group has a continuous symmetric positive form
invariant under the adjoint action. No connectedness or boundaryless-model hypothesis is needed. -/
theorem exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant [CompactSpace G] :
    ∃ b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ,
      (∀ a c, b a c = b c a) ∧ (∀ a, a ≠ 0 → 0 < b a a) ∧
        ∀ (g : G) (a c : GroupLieAlgebra I G),
          b (adjointContinuousLinearMap g a) (adjointContinuousLinearMap g c) = b a c := by
  obtain ⟨B, hsymm, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  have he := (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).surjective
  refine ⟨tangentBilinForm B, he.forall₂.2 fun X Y ↦ ?_, he.forall.2 fun X hX ↦ ?_,
    fun g ↦ he.forall₂.2 fun X Y ↦ ?_⟩
  · rw [tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra,
      tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra]
    exact hsymm.eq _ _
  · rw [tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra]
    exact hpos X fun h ↦ hX (by rw [h, map_zero])
  · rw [tangentBilinForm_adjointContinuousLinearMap,
      tangentBilinForm_leftInvariantDerivationEquivGroupLieAlgebra,
      ← continuousAdjointRepresentation_apply, ← continuousAdjointRepresentation_apply]
    exact hAd.apply g X Y

omit [T2Space G] in
/-- **An invariant inner product on the model space of a compact Lie group.** The model space `E`,
as the underlying space of the Lie algebra, has a continuous symmetric positive, hence
nondegenerate, bilinear form invariant under the adjoint action. This is
`TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant` stated on `E`, where the
coefficients of differential forms live. A Lie group is Hausdorff, so this is not assumed. -/
theorem exists_isSymm_posDef_separatingLeft_adjoint_invariant [CompactSpace G] :
    ∃ κ : E →L[ℝ] E →L[ℝ] ℝ,
      (∀ a c, κ a c = κ c a) ∧ (∀ a, a ≠ 0 → 0 < κ a a) ∧ (∀ a, (∀ c, κ a c = 0) → a = 0) ∧
        ∀ (g : G) (a c : E), κ (adjointContinuousLinearMap (I := I) g a)
          (adjointContinuousLinearMap (I := I) g c) = κ a c := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  obtain ⟨κ, hsymm, hpos, hinv⟩ :=
    exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  refine ⟨κ, hsymm, hpos, fun a ha ↦ ?_, hinv⟩
  by_contra hne
  exact (hpos a hne).ne' (ha a)

/-- **An invariant inner product on the Lie algebra of a compact Lie group.** The tangent Lie
algebra of a compact Lie group has a symmetric, positive and hence left-separating bilinear form
invariant under `TauCeti.Lie.adjointRepresentation`. This repackages
`TauCeti.Lie.exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant` for the
representation-theoretic API. -/
theorem exists_bilinForm_isInvariantForm_adjointRepresentation [CompactSpace G] :
    ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G),
      Representation.IsInvariantForm (adjointRepresentation ℝ I G) B ∧ B.IsSymm ∧
        (∀ a, a ≠ 0 → 0 < B a a) ∧ B.SeparatingLeft := by
  obtain ⟨b, hsymm, hpos, hinv⟩ :=
    exists_isSymm_posDef_continuousBilinearMap_adjoint_invariant (I := I) (G := G)
  refine ⟨b.toLinearMap₁₂, Representation.isInvariantForm_iff.2 fun g x y ↦ ?_, ⟨hsymm⟩, hpos,
    fun a ha ↦ ?_⟩
  · rw [adjointRepresentation_apply, adjointRepresentation_apply]
    exact hinv g x y
  · by_contra h
    exact (hpos a h).ne' (ha a)

/-- **Hunt's lemma for a compact subgroup** `K` and an `ad`-invariant form `B`. For `X` and `Y` in
the Lie algebra there is a `k ∈ K` such that `Z = ⁅Ad k X, Y⁆` satisfies `B Z Z = 0` if the
one-parameter subgroup of `Z` lies in `K`. In that case, if `B` is definite on a subspace containing
`Z`, then `Ad k X` commutes with `Y`. -/
theorem exists_mem_apply_lie_Ad_self_eq_zero
    {B : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}
    (hB : B.lieInvariant (LeftInvariantDerivation I G)) {K : Subgroup G}
    (hK : IsCompact (K : Set G)) (X Y : LeftInvariantDerivation I G) :
    ∃ k ∈ K, (∀ s : ℝ, lieExp (I := I) (s • ⁅Ad (I := I) k X, Y⁆) ∈ K) →
      B ⁅Ad (I := I) k X, Y⁆ ⁅Ad (I := I) k X, Y⁆ = 0 := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let φ := LinearMap.toContinuousLinearMap (B.flip Y)
  have hcont : Continuous fun g : G ↦ φ (Ad (I := I) g X) :=
    φ.continuous.comp ((contMDiff_Ad_apply (I := I) (G := G)).continuous.comp
      (continuous_id.prodMk continuous_const))
  -- Take `k` maximizing `B (Ad k X) Y` on `K`.
  obtain ⟨k, hk, hmax⟩ := hK.exists_isMaxOn ⟨1, one_mem K⟩ hcont.continuousOn
  refine ⟨k, hk, fun hexp ↦ ?_⟩
  set X' := Ad (I := I) k X with hX'
  set Z := ⁅X', Y⁆
  -- Along the one-parameter subgroup of `Z`, the value at `k` is still maximal.
  have hloc : IsLocalMax (fun s : ℝ ↦ φ (Ad (I := I) (lieExp (I := I) (s • Z)) X')) 0 := by
    refine Filter.Eventually.of_forall fun s ↦ ?_
    simpa [hX'] using hmax (mul_mem (hexp s) hk)
  have hzero : B ⁅Z, X'⁆ Y = 0 := by
    simpa [φ] using hloc.hasDerivAt_eq_zero (φ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_Ad_lieExp_smul_apply_zero (I := I) Z X'))
  -- By invariance the derivative at the maximum is `B Z Z`.
  have h := hB X' Z Y
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hzero, neg_zero] at h
  exact neg_eq_zero.mp h.symm

/-- **Hunt's lemma.** For `X` and `Y` in the Lie algebra of a compact Lie group, some adjoint
translate of `X` brackets to zero with `Y`. -/
theorem _root_.LeftInvariantDerivation.exists_Ad_lie_eq_zero [CompactSpace G]
    (X Y : LeftInvariantDerivation I G) :
    ∃ g : G, ⁅Ad (I := I) g X, Y⁆ = 0 := by
  obtain ⟨B, -, hpos, hAd⟩ := exists_isSymm_bilinForm_Ad_invariant (I := I) (G := G)
  obtain ⟨g, -, hg⟩ := exists_mem_apply_lie_Ad_self_eq_zero (lieInvariant_of_isInvariantForm hAd)
    (K := ⊤) (by simpa using isCompact_univ) X Y
  refine ⟨g, ?_⟩
  by_contra hne
  exact (hpos _ hne).ne' (hg fun _ ↦ Subgroup.mem_top _)

end TauCeti.Lie

public noncomputable section

open Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ}

/-- Along an exponential line, the derivative at zero of a bilinear form applied to two
adjoint orbits is the sum of its two Lie-bracket terms. -/
theorem _root_.ContinuousLinearMap.hasDerivAt_tangentAd_mulInvariantExp_smul_zero
    (b : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (X Y Z : GroupLieAlgebra I G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    HasDerivAt (fun t : ℝ ↦ b (tangentAd (mulInvariantExp (t • X)) Y)
      (tangentAd (mulInvariantExp (t • X)) Z)) (b Y ⁅X, Z⁆ + b ⁅X, Y⁆ Z) 0 := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  have hY := hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) X Y
  have hZ := hasDerivAt_tangentAd_mulInvariantExp_smul_apply_zero (I := I) X Z
  convert! ContinuousLinearMap.hasDerivAt_of_bilinear (B := b)
    (fun _ ↦ hY) (fun _ ↦ hZ) using 1
  simp only [zero_smul, mulInvariantExp_zero, map_one, one_apply_eq_self,
    LieAlgebra.ad_apply]
  -- The derivative theorem uses `show E from` for each tangent vector. Here the tangent Lie
  -- algebra has exactly the model's norm instances, so the remaining model/tangent casts reduce.
  rfl

/-- An Ad-invariant bilinear form is invariant under the tangent Lie algebra. The group may
be disconnected, and the form need not be symmetric or nondegenerate. -/
theorem lieInvariant_of_adjoint_invariant
    (hb : ∀ (g : G) (Y Z : GroupLieAlgebra I G),
      b (adjointContinuousLinearMap g Y) (adjointContinuousLinearMap g Z) = b Y Z) :
    b.toBilinForm.lieInvariant (GroupLieAlgebra I G) := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  intro X Y Z
  have h := b.hasDerivAt_tangentAd_mulInvariantExp_smul_zero X Y Z
  have heq : (fun t : ℝ ↦ b (tangentAd (mulInvariantExp (t • X)) Y)
      (tangentAd (mulInvariantExp (t • X)) Z)) = fun _ ↦ b Y Z := by
    funext t
    simpa only [tangentAd_apply] using hb (mulInvariantExp (t • X)) Y Z
  rw [heq] at h
  simp only [ContinuousLinearMap.toBilinForm_apply]
  linarith [h.unique (hasDerivAt_const 0 (b Y Z))]

/-- **An Ad-invariant bilinear form is associative**: `b([X, Y], Z) = b(X, [Y, Z])`. This is the
infinitesimal invariance of `TauCeti.Lie.lieInvariant_of_adjoint_invariant`, with the first bracket
reversed by skew-symmetry. -/
theorem apply_lie_apply_of_adjoint_invariant
    (hb : ∀ (g : G) (Y Z : GroupLieAlgebra I G),
      b (adjointContinuousLinearMap g Y) (adjointContinuousLinearMap g Z) = b Y Z)
    (X Y Z : GroupLieAlgebra I G) : b ⁅X, Y⁆ Z = b X ⁅Y, Z⁆ := by
  have h := lieInvariant_of_adjoint_invariant hb Y X Z
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply] at h
  rw [← lie_skew, map_neg, neg_apply, h, neg_neg]

/-- **An Ad-invariant bilinear form is associative for the bracket on the model space**:
`κ(β(u, v), w) = κ(u, β(v, w))` when the continuous bilinear map `β` is the Lie bracket. This is
`TauCeti.Lie.apply_lie_apply_of_adjoint_invariant` for forms and brackets on the model space, on
which Lie-algebra-valued differential forms take their values. -/
theorem apply_bracket_apply_of_adjoint_invariant {β : E →L[ℝ] E →L[ℝ] E}
    (hβ : ∀ X Y : GroupLieAlgebra I G, β X Y = ⁅X, Y⁆) {κ : E →L[ℝ] E →L[ℝ] ℝ}
    (hκ : ∀ (g : G) (u v : E), κ (adjointContinuousLinearMap (I := I) g u)
      (adjointContinuousLinearMap (I := I) g v) = κ u v) (u v w : E) :
    κ (β u v) w = κ u (β v w) := by
  have h (X Y Z : GroupLieAlgebra I G) : κ (β X Y) Z = κ X (β Y Z) := by
    rw [hβ, hβ]
    exact apply_lie_apply_of_adjoint_invariant (b := κ) hκ X Y Z
  exact h u v w

/-- **A form invariant under `adjointRepresentation` is invariant under the tangent Lie algebra.**
This is `TauCeti.Lie.lieInvariant_of_adjoint_invariant` for a bilinear form, read as a continuous
bilinear map; the group may be disconnected. -/
theorem lieInvariant_of_isInvariantForm_adjointRepresentation
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) :
    B.lieInvariant (GroupLieAlgebra I G) :=
  lieInvariant_of_adjoint_invariant (b := LinearMap.toContinuousBilinearMap B) fun g X Y ↦ by
    simpa only [LinearMap.toContinuousBilinearMap_apply, adjointRepresentation_apply] using
      hB.apply g X Y

/-- On a connected Lie group, an infinitesimally invariant bilinear form is Ad-invariant. -/
theorem adjoint_invariant_of_lieInvariant [PreconnectedSpace G]
    (hb : b.toBilinForm.lieInvariant (GroupLieAlgebra I G))
    (g : G) (Y Z : GroupLieAlgebra I G) :
    b (adjointContinuousLinearMap g Y) (adjointContinuousLinearMap g Z) = b Y Z := by
  let : T2Space G := I.t2Space_of_lieGroup ∞
  -- Use the model's normed-space structure for smoothness and bilinear precomposition.
  let : NormedAddCommGroup (GroupLieAlgebra I G) := inferInstanceAs (NormedAddCommGroup E)
  let : NormedSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (NormedSpace ℝ E)
  let : IsNormableSpace ℝ (GroupLieAlgebra I G) := inferInstanceAs (IsNormableSpace ℝ E)
  let f : G → ℝ := fun x ↦ b (tangentAd x Y) (tangentAd x Z)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f :=
    (b.contMDiff.comp (contMDiff_tangentAd_apply_const (I := I) (G := G) Y)).clm_apply
      (contMDiff_tangentAd_apply_const (I := I) (G := G) Z)
  have hzero (x : G) : mfderiv I 𝓘(ℝ) f x = 0 := by
    ext v
    obtain ⟨X, rfl⟩ := exists_mulInvariantVectorField_eq v
    have hpath := (hf.mdifferentiable (by simp) x).hasMFDerivAt
      |>.hasDerivAt_comp_mul_mulInvariantExp_smul_zero X
    let A : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G := adjointContinuousLinearMap (I := I) x
    have h : HasDerivAt (fun t : ℝ ↦ f (x * mulInvariantExp (t • X)))
        (b (tangentAd x Y) (tangentAd x ⁅X, Z⁆) +
          b (tangentAd x ⁅X, Y⁆) (tangentAd x Z)) 0 := by
      simpa only [ContinuousLinearMap.bilinearComp_apply, A, f, tangentAd_apply,
        adjointContinuousLinearMap_mul, ContinuousLinearMap.comp_apply] using
        (b.bilinearComp A A).hasDerivAt_tangentAd_mulInvariantExp_smul_zero X Y Z
    have hskew := hb (tangentAd x X) (tangentAd x Y) (tangentAd x Z)
    have hderiv : HasDerivAt (fun t : ℝ ↦ f (x * mulInvariantExp (t • X))) 0 0 := by
      apply h.congr_deriv
      simp only [LieEquiv.map_lie, ContinuousLinearMap.toBilinForm_apply] at hskew ⊢
      linarith
    exact hpath.unique hderiv
  have heq := (hf.mdifferentiable (by simp)).apply_eq_of_mfderiv_eq_zero hzero g 1
  simpa only [f, tangentAd_apply, adjointContinuousLinearMap_one,
    ContinuousLinearMap.id_apply] using heq

/-- On a connected Lie group, group-level and infinitesimal invariance of a bilinear form
are equivalent. -/
theorem lieInvariant_iff_adjoint_invariant [PreconnectedSpace G] :
    b.toBilinForm.lieInvariant (GroupLieAlgebra I G) ↔
      ∀ (g : G) (Y Z : GroupLieAlgebra I G),
        b (adjointContinuousLinearMap g Y) (adjointContinuousLinearMap g Z) = b Y Z :=
  ⟨adjoint_invariant_of_lieInvariant, lieInvariant_of_adjoint_invariant⟩

omit [FiniteDimensional ℝ E] in
/-- **Expansion in an adjoint frame.** Let `b` be a symmetric nondegenerate `Ad`-invariant bilinear
form, `e` a basis of the Lie algebra and `e'` its `b`-dual basis. For `g ∈ G`, every vector `Y`
expands in the frame `Ad(g) e_j` as `Y = Σ_j b(Y, Ad(g) e'_j) Ad(g) e_j`. -/
theorem sum_apply_adjointContinuousLinearMap_dualBasis_smul_eq
    (hb : ∀ (g : G) (Y Z : GroupLieAlgebra I G),
      b (adjointContinuousLinearMap g Y) (adjointContinuousLinearMap g Z) = b Y Z)
    (hbs : ∀ Y Z, b Y Z = b Z Y) (hN : b.toBilinForm.Nondegenerate) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (g : G) (Y : GroupLieAlgebra I G) :
    ∑ j, b Y (adjointContinuousLinearMap g (b.toBilinForm.dualBasis hN e j)) •
      adjointContinuousLinearMap g (e j) = Y := by
  set Y' := adjointContinuousLinearMap (I := I) g⁻¹ Y
  have hY : adjointContinuousLinearMap (I := I) g Y' = Y :=
    adjointContinuousLinearMap_adjointContinuousLinearMap_inv g Y
  -- The coefficients read off the coordinates of `Ad(g⁻¹) Y` in `e`.
  have hcoef (j : ι) : b Y (adjointContinuousLinearMap g (b.toBilinForm.dualBasis hN e j)) =
      b.toBilinForm (b.toBilinForm.dualBasis hN e j) Y' := by
    rw [← hY, hb, hbs, ContinuousLinearMap.toBilinForm_apply]
  simp_rw [hcoef]
  conv_rhs => rw [← hY, ← LinearMap.BilinForm.sum_apply_dualBasis_smul hN e Y']
  simp only [map_sum, map_smul]

end TauCeti.Lie

/-! ### The coadjoint action through an invariant form -/

namespace TauCeti.Lie

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The coadjoint action through an invariant form.** For an `Ad`-invariant form `B`, the
coadjoint action on covectors `B a` is the adjoint action: `Ad*_g (B a) = B (Ad_g a)`. This is
`TauCeti.Representation.IsInvariantForm.dual_apply` for the adjoint representation, whose dual is
the coadjoint representation. -/
theorem coadjointRepresentation_apply_bilinForm
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (g : G)
    (a : GroupLieAlgebra I G) :
    coadjointRepresentation ℝ I G g (B a) = B (adjointContinuousLinearMap (I := I) g a) := by
  rw [coadjointRepresentation_def, ← adjointRepresentation_apply]
  exact hB.dual_apply g a

/-- **The inverse of an invariant form is `Ad`-equivariant.** If `B` is an `Ad`-invariant,
left-separating form and `K : 𝔤* → 𝔤` is a right inverse of `B`, `B (K ν) = ν`, then `K` carries
the coadjoint action to the adjoint action: `K (Ad*_g ν) = Ad_g (K ν)`. This is
`TauCeti.Representation.IsInvariantForm.apply_dual_of_apply_eq` for the adjoint representation,
whose dual is the coadjoint representation. -/
theorem apply_coadjointRepresentation_of_bilinForm_apply_eq
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B) (hsep : B.SeparatingLeft)
    {K : Module.Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G} (hKB : ∀ ν, B (K ν) = ν)
    (g : G) (ν : Module.Dual ℝ (GroupLieAlgebra I G)) :
    K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν) := by
  rw [coadjointRepresentation_def]
  exact hB.apply_dual_of_apply_eq hsep.injective hKB g ν

/-- **The coadjoint orbit map through an invariant form.** For an invariant form `B` and a
left-invariant derivation `μ`, the orbit map of the coadjoint orbit of `B (e μ)` sends `[g]` to
`B (e (Ad_g μ))`, where `e` is evaluation at the identity. -/
theorem orbitMap_coadjointRepresentation_bilinForm_mk [FiniteDimensional ℝ E]
    [BoundarylessManifold I G]
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (μ : LeftInvariantDerivation I G) (g : G) :
    (coadjointRepresentation ℝ I G).orbitMap
        (B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint μ)) (g : G ⧸ _) =
      B (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint (Ad (I := I) g μ)) := by
  rw [Representation.orbitMap_mk, coadjointRepresentation_apply_bilinForm hB,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, tangentAd_apply]

end TauCeti.Lie
