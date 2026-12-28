/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Trace
public import TauCeti.Geometry.Lie.SymmetricPair
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair.Geodesic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Killing.Action
import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair

/-!
# Curvature of the homogeneous space of a symmetric pair

Let `(G, K, σ)` be a symmetric pair (`TauCeti.Lie.IsSymmetricPair`) with `𝔨 = ker (dσ - 1)` and
`𝔭 = ker (dσ + 1)`. For every smooth `G`-invariant Riemannian metric on `G ⧸ K`, under the
identification `𝔭 ≃ T_o(G ⧸ K)` of the tangent space at the base point:

* the curvature tensor is `R(Y, Z) W = -⁅⁅Y, Z⁆, W⁆`, with the convention
  `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`;
* the Ricci tensor is `-1/2` times the Killing form of the Lie algebra of `G`.

Neither depends on the metric. If the metric is on `𝔭` a form `β` on the Lie algebra which is
invariant under `ad`, then `⟪R(Y, Z) Z, Y⟫ = β (⁅Y, Z⁆, ⁅Y, Z⁆)`. Here `⁅Y, Z⁆ ∈ 𝔨`, so the
sectional curvature is nonpositive if `β` is negative semidefinite on `𝔨`, as for the Killing form
of a Cartan involution, and nonnegative if `β` is positive semidefinite there.

## Main results

* `TauCeti.Lie.IsSymmetricPair.curvatureTensor_tangentEquiv`: the curvature tensor at the base
  point.
* `TauCeti.Lie.IsSymmetricPair.ricciTensor_tangentEquiv`: the Ricci tensor at the base point.
* `TauCeti.Lie.IsSymmetricPair.mul_ricciTensor_eq_neg_inner_div_two`: the Einstein equation, for a
  metric which is a multiple of the Killing form on `𝔭`.
* `TauCeti.Lie.IsSymmetricPair.inner_curvatureTensor_tangentEquiv` and
  `TauCeti.Lie.IsSymmetricPair.sectionalCurvature_tangentEquiv_of_orthonormal`: the sectional
  curvature of a metric given by an invariant form.
* `TauCeti.Lie.IsSymmetricPair.sectionalCurvature_nonpos`: nonpositive sectional curvature at every
  point.
* `TauCeti.Lie.IsSymmetricPair.sectionalCurvature_tangentEquiv_eq_zero_iff`: if `β (A, A) ≠ 0`
  for all nonzero `A ∈ 𝔨`, the flat planes at the base point are those spanned by commuting vectors.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Chapter IV, §4 and
  Chapter V, §3.
-/

public section

noncomputable section

open Bundle CovariantDerivative Function Manifold TauCeti.Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie.IsSymmetricPair

attribute [local instance high] IsContMDiffRiemannianBundle.tangentOneOfInfty
  IsContMDiffRiemannianBundle.tangentTwoOfInfty

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {σ : G ≃ₜ* G} {K : Subgroup G} (h : IsSymmetricPair I σ K)

/-- The model with corners of `G ⧸ K`. -/
local notation "𝓘K" => 𝓘(ℝ, Subgroup.QuotientModelSpace I K)

/-- The value at the identity of a left-invariant derivation of `G`. -/
local notation "eG" => leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
  BoundarylessManifold.isInteriorPoint

/-- **The curvature tensor at the base point**: under `𝔭 ≃ T_o(G ⧸ K)`,
`R(X, Y) Z = -⁅⁅X, Y⁆, Z⁆` for every `G`-invariant metric on `G ⧸ K`. -/
theorem curvatureTensor_tangentEquiv (X Y Z : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (leviCivitaConnection 𝓘K (G ⧸ K)).curvatureTensor ((1 : G) : G ⧸ K) (h.tangentEquiv X)
          (h.tangentEquiv Y) (h.tangentEquiv Z) =
        -h.tangentEquiv ⟨⁅⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆,
          (Z : LeftInvariantDerivation I G)⁆,
          LieEquiv.lie_lie_mem_cartanP X.property Y.property Z.property⟩ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm
  have hlie (A B : LeftInvariantDerivation I G) : eG ⁅A, B⁆ = ⁅eG A, eG B⁆ := by
    simp only [leftInvariantDerivationEquivGroupLieAlgebra_apply,
      leftInvariantDerivationEquivGroupLieAlgebra_lie]
  rw [h.tangentEquiv_eq_fundamentalVectorField, h.tangentEquiv_eq_fundamentalVectorField,
    h.tangentEquiv_eq_fundamentalVectorField, h.tangentEquiv_eq_fundamentalVectorField,
    curvatureTensor_fundamentalVectorField hm
      (h.leviCivitaConnection_fundamentalVectorField_eq_zero X hm)
      (h.leviCivitaConnection_fundamentalVectorField_eq_zero Y hm)
      (h.leviCivitaConnection_fundamentalVectorField_eq_zero Z hm), hlie, hlie]

/-- **The Ricci tensor at the base point is `-1/2` times the Killing form**: under
`𝔭 ≃ T_o(G ⧸ K)`, `Ric(X, Y) = -B(X, Y) / 2` for every `G`-invariant metric on `G ⧸ K`, where `B` is
the Killing form of the Lie algebra of `G`. -/
theorem ricciTensor_tangentEquiv (X Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (leviCivitaConnection 𝓘K (G ⧸ K)).ricciTensor ((1 : G) : G ⧸ K) (h.tangentEquiv X)
          (h.tangentEquiv Y) =
        -(killingForm ℝ (LeftInvariantDerivation I G) X Y / 2) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm
  -- `W ↦ R(W, X) Y` is `-(ad Y ∘ ad X)` on `𝔭`.
  have htrace (X Y : (σ.lieEquiv I I).cartanP) :
      (leviCivitaConnection 𝓘K (G ⧸ K)).ricciTensor ((1 : G) : G ⧸ K) (h.tangentEquiv X)
        (h.tangentEquiv Y) = -LinearMap.trace ℝ _ ((σ.lieEquiv I I).adAdCartanP Y X) := by
    rw [ricciTensor_apply, ← map_neg,
      ← LinearMap.trace_conj' (-(σ.lieEquiv I I).adAdCartanP Y X) h.tangentEquiv]
    congr 1
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨W, rfl⟩ := h.tangentEquiv.surjective w
    rw [LinearMap.flip_apply, LinearMap.flip_apply, h.curvatureTensor_tangentEquiv W X Y hm,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.neg_apply, map_neg]
    congr 2
    refine Subtype.ext ?_
    rw [LieEquiv.coe_adAdCartanP_apply, Subtype.coe_mk, ← lie_skew,
      ← lie_skew (X : LeftInvariantDerivation I G), lie_neg]
  have hsymm := (isMetricCompatible_leviCivitaConnection 𝓘K (M := G ⧸ K)).ricciTensor_comm
    _ (torsion_leviCivitaConnection_eq_zero 𝓘K) ((1 : G) : G ⧸ K) (h.tangentEquiv X)
    (h.tangentEquiv Y)
  rw [htrace X Y, htrace Y X, neg_inj] at hsymm
  rw [htrace, neg_inj, eq_div_iff two_ne_zero, mul_two,
    ← LieEquiv.trace_adAdCartanP_add_trace_adAdCartanP two_ne_zero.isUnit
      (ContinuousMulEquiv.lieEquiv_involutive h.involutive) X Y, hsymm]

/-- **Invariant metrics given by the Killing form are Einstein**: if `c` times the Killing form is
the metric on `𝔭` at the base point, then `c * Ric` is `-1/2` times the metric at every point. So
`Ric` is `-1/2` times the metric for `c = 1`, as for the Killing metric of a Cartan involution, and
`1/2` times the metric for `c = -1`. -/
theorem mul_ricciTensor_eq_neg_inner_div_two {c : ℝ} :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (∀ X Y : (σ.lieEquiv I I).cartanP, inner ℝ (h.tangentEquiv X) (h.tangentEquiv Y) =
        c * killingForm ℝ (LeftInvariantDerivation I G) X Y) →
      ∀ (x : G ⧸ K) (u v : TangentSpace 𝓘K x),
        c * (leviCivitaConnection 𝓘K (G ⧸ K)).ricciTensor x u v = -(inner ℝ u v / 2) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := h.t2Space_quotient
  intro _ _ hm hc x u v
  obtain ⟨g, rfl, hg, hsurj⟩ := h.exists_isLocalRiemannianIsometry_smul_mk_one_eq x hm
  obtain ⟨X, rfl⟩ := hsurj u
  obtain ⟨Y, rfl⟩ := hsurj v
  rw [hg.ricciTensor_mfderiv, hg.inner_mfderiv, h.ricciTensor_tangentEquiv X Y hm, hc]
  ring

section InvariantForm

variable {β : LinearMap.BilinForm ℝ (LeftInvariantDerivation I G)}

/-- **The curvature numerator of a metric given by an invariant form**: if the metric at the base
point is on `𝔭` a form `β` invariant under `ad`, then `⟪R(X, Y) Y, X⟫ = β (⁅X, Y⁆, ⁅X, Y⁆)`. -/
theorem inner_curvatureTensor_tangentEquiv (hinv : β.lieInvariant (LeftInvariantDerivation I G))
    (X Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (∀ X Y : (σ.lieEquiv I I).cartanP,
        inner ℝ (h.tangentEquiv X) (h.tangentEquiv Y) = β X Y) →
      inner ℝ ((leviCivitaConnection 𝓘K (G ⧸ K)).curvatureTensor ((1 : G) : G ⧸ K)
          (h.tangentEquiv X) (h.tangentEquiv Y) (h.tangentEquiv Y)) (h.tangentEquiv X) =
        β ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆
          ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm hβ
  -- Move `ad Y` to the other side of `β`.
  have hXY (A B : LeftInvariantDerivation I G) : β ⁅⁅A, B⁆, B⁆ A = -β ⁅A, B⁆ ⁅A, B⁆ :=
    calc β ⁅⁅A, B⁆, B⁆ A = -β ⁅B, ⁅A, B⁆⁆ A := by
          rw [← lie_skew, map_neg, LinearMap.neg_apply]
      _ = β ⁅A, B⁆ ⁅B, A⁆ := by rw [hinv, neg_neg]
      _ = -β ⁅A, B⁆ ⁅A, B⁆ := by rw [← lie_skew B A, map_neg]
  rw [h.curvatureTensor_tangentEquiv X Y Y hm, inner_neg_left, hβ, hXY, neg_neg]

/-- **The sectional curvature of an orthonormal pair**: if the metric at the base point is on `𝔭` a
form `β` invariant under `ad`, then `X, Y ∈ 𝔭` orthonormal span a plane of sectional curvature
`β (⁅X, Y⁆, ⁅X, Y⁆)`. -/
theorem sectionalCurvature_tangentEquiv_of_orthonormal
    (hinv : β.lieInvariant (LeftInvariantDerivation I G)) (X Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (∀ X Y : (σ.lieEquiv I I).cartanP,
        inner ℝ (h.tangentEquiv X) (h.tangentEquiv Y) = β X Y) →
      Orthonormal ℝ ![h.tangentEquiv X, h.tangentEquiv Y] →
      (leviCivitaConnection 𝓘K (G ⧸ K)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘K) ((1 : G) : G ⧸ K) (h.tangentEquiv X)
          (h.tangentEquiv Y) =
        β ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆
          ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm hβ hXY
  rw [sectionalCurvature_eq_of_orthonormal _ _ _ _ _ hXY,
    h.inner_curvatureTensor_tangentEquiv hinv X Y hm hβ]

/-- **Nonpositive sectional curvature**: if the metric at the base point is on `𝔭` a form `β`
invariant under `ad` which is negative semidefinite on `𝔨 = ker (dσ - 1)`, then `G ⧸ K` has
nonpositive sectional curvature at every point. -/
theorem sectionalCurvature_nonpos (hinv : β.lieInvariant (LeftInvariantDerivation I G))
    (hneg : ∀ A ∈ (σ.lieEquiv I I).toLieHom.fixedSubalgebra, β A A ≤ 0) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (∀ X Y : (σ.lieEquiv I I).cartanP,
        inner ℝ (h.tangentEquiv X) (h.tangentEquiv Y) = β X Y) →
      ∀ (x : G ⧸ K) (u v : TangentSpace 𝓘K x),
        (leviCivitaConnection 𝓘K (G ⧸ K)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘K) x u v ≤ 0 := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm hβ x u v
  -- Translate the plane to the base point.
  obtain ⟨g, rfl, hg, hsurj⟩ := h.exists_isLocalRiemannianIsometry_smul_mk_one_eq x hm
  obtain ⟨X, rfl⟩ := hsurj u
  obtain ⟨Y, rfl⟩ := hsurj v
  rw [hg.sectionalCurvature_mfderiv, sectionalCurvature_apply,
    h.inner_curvatureTensor_tangentEquiv hinv X Y hm hβ]
  exact div_nonpos_of_nonpos_of_nonneg
    (hneg _ (LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP X.property Y.property))
    (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- **Flat planes**: if the metric at the base point is on `𝔭` a form `β` invariant under `ad` with
`β (A, A) ≠ 0` for all nonzero `A ∈ 𝔨 = ker (dσ - 1)`, for example a form which is definite on `𝔨`,
then `X, Y ∈ 𝔭` have sectional curvature `0` exactly when they commute. If `X` and `Y` are linearly
dependent, both sides hold, the first because sectional curvature is then `0` by convention. -/
theorem sectionalCurvature_tangentEquiv_eq_zero_iff
    (hinv : β.lieInvariant (LeftInvariantDerivation I G))
    (hβ0 : ∀ A ∈ (σ.lieEquiv I I).toLieHom.fixedSubalgebra, A ≠ 0 → β A A ≠ 0)
    (X Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    haveI := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
    haveI := h.t2Space_quotient
    ∀ [RiemannianBundle (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)]
      [IsContMDiffRiemannianBundle 𝓘K ∞ (Subgroup.QuotientModelSpace I K)
        (fun x : G ⧸ K ↦ TangentSpace 𝓘K x)],
      (∀ (g : G) (x : G ⧸ K) (v w : TangentSpace 𝓘K x),
        inner ℝ (mfderiv 𝓘K 𝓘K (g • ·) x v) (mfderiv 𝓘K 𝓘K (g • ·) x w) = inner ℝ v w) →
      (∀ X Y : (σ.lieEquiv I I).cartanP,
        inner ℝ (h.tangentEquiv X) (h.tangentEquiv Y) = β X Y) →
      ((leviCivitaConnection 𝓘K (G ⧸ K)).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection 𝓘K) ((1 : G) : G ⧸ K) (h.tangentEquiv X)
          (h.tangentEquiv Y) = 0 ↔
        ⁅(X : LeftInvariantDerivation I G), (Y : LeftInvariantDerivation I G)⁆ = 0) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  intro _ _ hm hβ
  rw [sectionalCurvature_apply, h.inner_curvatureTensor_tangentEquiv hinv X Y hm hβ]
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun h0 ↦ by simp [h0]⟩
  -- If `⁅X, Y⁆ ≠ 0`, then `X` and `Y` are linearly independent, so the denominator is not `0`.
  have hind : LinearIndependent ℝ ![h.tangentEquiv X, h.tangentEquiv Y] := by
    refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
    rw [← map_smul, ← map_smul, ← map_add, LinearEquiv.map_eq_zero_iff] at hab
    have hab' : a • (X : LeftInvariantDerivation I G) + b • (Y : LeftInvariantDerivation I G) = 0 :=
      congrArg Subtype.val hab
    have hY := congrArg (⁅·, (Y : LeftInvariantDerivation I G)⁆) hab'
    have hX := congrArg (⁅(X : LeftInvariantDerivation I G), ·⁆) hab'
    simp only [add_lie, smul_lie, lie_self, smul_zero, add_zero, zero_lie] at hY
    simp only [lie_add, lie_smul, lie_self, smul_zero, zero_add, lie_zero] at hX
    exact ⟨(smul_eq_zero.1 hY).resolve_right hne, (smul_eq_zero.1 hX).resolve_right hne⟩
  exact div_ne_zero
    (hβ0 _ (LieEquiv.lie_mem_fixedSubalgebra_of_mem_cartanP X.property Y.property) hne)
    (Matrix.det_gram_ne_zero_iff_linearIndependent.2 hind) h0

end InvariantForm

end TauCeti.Lie.IsSymmetricPair
