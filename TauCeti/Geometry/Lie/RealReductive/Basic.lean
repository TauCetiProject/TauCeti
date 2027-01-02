/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Model
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.Topology.Algebra.Group.Connected
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Analysis.InnerProductSpace.Spectral.Commuting
import TauCeti.Geometry.Lie.Adjoint.LieMap
import TauCeti.Geometry.Lie.Basic
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Cartan involutions of Lie groups and real reductive groups

A **Cartan involution datum** (`TauCeti.Lie.CartanInvolution I G`) of a real Lie group `G` is an
automorphism `θ` of `G` with a global matrix-cover model `π : G → H`
(`TauCeti.FiniteCartanMatrixModel`), such that `θ` lifts the transpose-inverse of `H` and fixes the
compact subgroup `π⁻¹(H ∩ O(N))` pointwise. A Lie group is **real reductive**
(`TauCeti.Lie.IsRealReductive I G`) when it has such a datum.

The other properties of a Cartan involution follow from these:

* `θ` is smooth (`TauCeti.Lie.CartanInvolution.contMDiff_θ`), as a continuous homomorphism of Lie
  groups, and involutive (`TauCeti.Lie.CartanInvolution.involutive`), since it is the Cartan
  automorphism of its model (`TauCeti.Lie.CartanInvolution.coe_θ`);
* its fixed subgroup `K` (`TauCeti.Lie.CartanInvolution.fixedSubgroup`) is `π⁻¹(H ∩ O(N))`, a
  maximal compact subgroup of `G`
  (`TauCeti.Lie.CartanInvolution.maximal_isCompact_fixedSubgroup`), it meets every connected
  component of `G`
  (`TauCeti.Lie.CartanInvolution.connectedComponentOfOne_sup_fixedSubgroup_eq_top`), and its
  identity component contains `exp X` for `X ∈ 𝔨`
  (`TauCeti.Lie.CartanInvolution.lieExp_mem_ambientConnectedComponentOfOne`);
* its differential `dθ` (`TauCeti.Lie.CartanInvolution.differential`) is a reductive Cartan
  involution of the Lie algebra
  (`TauCeti.Lie.CartanInvolution.isReductiveCartanInvolution_differential`), so the Lie algebra of
  `G` is the direct sum of its centre and a semisimple derived algebra
  (`TauCeti.Lie.CartanInvolution.isCompl_center_derivedSeries`,
  `TauCeti.Lie.CartanInvolution.isSemisimple_derivedSeries`). An abelian subspace of
  `𝔭 = ker (dθ + 1)` acts diagonally in some basis of the matrix model
  (`TauCeti.Lie.CartanInvolution.exists_basis_lieHom_mulVec_eq_smul`).

The splitting of the Lie algebra holds because the Lie algebra of `H` is closed under
transposition. A datum is determined by its model (`TauCeti.Lie.CartanInvolution.ext`), and every
global matrix-cover model of `G` gives a Cartan involution datum
(`TauCeti.Lie.CartanInvolution.ofModel`), so `G` is real reductive exactly when it has a model
(`TauCeti.Lie.isRealReductive_iff_nonempty_finiteCartanMatrixModel`).

Compactness of the fixed subgroup of an involution is not enough for reductivity: the Lie algebra
of a real reductive group is reductive (`TauCeti.Lie.IsRealReductive.hasCentralRadical`), which
excludes the Euclidean motion groups `ℝⁿ ⋊ O(n)` for `n ≥ 2`, with the involution
`(v, k) ↦ (-v, k)` whose fixed subgroup is `O(n)`, since the radical of their Lie algebra is not
central (`TauCeti.EuclideanMotionLieAlgebra.not_hasCentralRadical`).

The Cartan decomposition `K × 𝔭 ≃ G` is in `TauCeti.Geometry.Lie.RealReductive.Polar`, and the
homogeneous space `G ⧸ K` is studied in `TauCeti.Geometry.Lie.RealReductive.Quotient`, where
`(G, K, θ)` is shown to be a symmetric pair. So the Lie algebra of `K` is `𝔨 = ker (dθ - 1)`, and
`𝔤 = 𝔨 ⊕ 𝔭` for `𝔭 = ker (dθ + 1)`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 3, and Chapter VII.
-/

public section

noncomputable section

open scoped ContDiff Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] ContMDiffMul.boundarylessManifold

namespace TauCeti.Lie

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **A Cartan involution datum** of a real Lie group `G`: an automorphism `θ` of `G` and a global
matrix-cover model `π : G → H` such that `θ` lifts `h ↦ (hᵀ)⁻¹` and fixes the whole preimage of
`H ∩ O(N)` pointwise.

`θ` is then smooth and involutive with compact fixed subgroup, and the Lie algebra of `G` splits
into its centre and a semisimple derived algebra, see `TauCeti.Lie.CartanInvolution.contMDiff_θ`,
`TauCeti.Lie.CartanInvolution.involutive`, `TauCeti.Lie.CartanInvolution.isCompact_fixedSubgroup`,
`TauCeti.Lie.CartanInvolution.isCompl_center_derivedSeries` and
`TauCeti.Lie.CartanInvolution.isSemisimple_derivedSeries`. Every model gives such a datum:
`TauCeti.Lie.CartanInvolution.ofModel`. -/
structure CartanInvolution (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] where
  /-- The Cartan involution, an automorphism of the topological group `G`. -/
  θ : G ≃ₜ* G
  /-- The global matrix-cover model of `G`. -/
  model : FiniteCartanMatrixModel G
  /-- `θ` lifts the transpose-inverse `h ↦ (hᵀ)⁻¹` of `H`. -/
  map_θ : ∀ g, model.π (θ g) = model.H.restrictStarInv model.star_mem (model.π g)
  /-- `θ` fixes the whole preimage of `H ∩ O(N)` pointwise, including the kernel of `π`. -/
  θ_of_mem : ∀ k ∈ model.compactSubgroup, θ k = k

/-- **A real reductive Lie group**: a real Lie group with a Cartan involution datum. -/
def IsRealReductive (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G]
    [ChartedSpace H G] [Group G] [LieGroup I ∞ G] : Prop :=
  Nonempty (CartanInvolution I G)

variable {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]

/-- Unfolding `TauCeti.Lie.IsRealReductive`. -/
theorem isRealReductive_iff_nonempty_cartanInvolution :
    IsRealReductive I G ↔ Nonempty (CartanInvolution I G) :=
  Iff.rfl

namespace CartanInvolution

variable (D : CartanInvolution I G)

/-- The involution of a Cartan involution datum is the Cartan automorphism of its model. -/
theorem coe_θ [IsTopologicalGroup G] : ⇑D.θ = D.model.cartanInvolution :=
  D.model.eq_cartanInvolution D.θ.continuous D.map_θ D.θ_of_mem

/-- A Cartan involution of a Lie group is involutive. -/
theorem involutive : Function.Involutive D.θ := fun g ↦ by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [coe_θ, FiniteCartanMatrixModel.cartanInvolution_cartanInvolution]

@[simp]
theorem θ_θ (g : G) : D.θ (D.θ g) = g :=
  D.involutive g

/-- A Cartan involution datum is determined by its model. -/
@[ext]
theorem ext {D D' : CartanInvolution I G} (h : D.model = D'.model) : D = D' := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  have hθ : D.θ = D'.θ := ContinuousMulEquiv.ext fun g ↦ by rw [coe_θ, coe_θ, h]
  cases D
  cases D'
  cases h
  cases hθ
  rfl

/-! ### The fixed subgroup -/

/-- The fixed subgroup `K = G^θ` of a Cartan involution. -/
def fixedSubgroup : Subgroup G :=
  TauCeti.fixedSubgroup (D.θ : G →* G)

/-- The fixed subgroup of a Cartan involution `θ` is the subgroup of points fixed by the
endomorphism `θ`. -/
theorem fixedSubgroup_def : D.fixedSubgroup = TauCeti.fixedSubgroup (D.θ : G →* G) :=
  (rfl)

@[simp]
theorem mem_fixedSubgroup {g : G} : g ∈ D.fixedSubgroup ↔ D.θ g = g :=
  Iff.rfl

/-- The fixed subgroup of a Cartan involution is the preimage `π⁻¹(H ∩ O(N))` of its model. -/
theorem fixedSubgroup_eq_compactSubgroup : D.fixedSubgroup = D.model.compactSubgroup := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  ext g
  rw [mem_fixedSubgroup, coe_θ, FiniteCartanMatrixModel.cartanInvolution_eq_self_iff]

/-- The fixed subgroup of a Cartan involution is compact. -/
theorem isCompact_fixedSubgroup : IsCompact (D.fixedSubgroup : Set G) := by
  rw [fixedSubgroup_eq_compactSubgroup]
  exact D.model.isCompact_compactSubgroup

/-- The fixed subgroup of a Cartan involution is a compact space. -/
instance compactSpace_fixedSubgroup : CompactSpace D.fixedSubgroup :=
  isCompact_iff_compactSpace.1 D.isCompact_fixedSubgroup

/-- The fixed subgroup of a Cartan involution is closed. -/
theorem isClosed_fixedSubgroup : IsClosed (D.fixedSubgroup : Set G) :=
  have := I.t2Space_of_lieGroup (G := G) ∞
  D.isCompact_fixedSubgroup.isClosed

/-- **The fixed subgroup of a Cartan involution is a maximal compact subgroup.** -/
theorem maximal_isCompact_fixedSubgroup :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G)) D.fixedSubgroup := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [fixedSubgroup_eq_compactSubgroup]
  exact D.model.maximal_isCompact_compactSubgroup

/-- **The fixed subgroup `K` of a Cartan involution meets every connected component of `G`**: the
identity component and `K` generate `G`. -/
theorem connectedComponentOfOne_sup_fixedSubgroup_eq_top [IsTopologicalGroup G] :
    Subgroup.connectedComponentOfOne G ⊔ D.fixedSubgroup = ⊤ := by
  -- In the Cartan decomposition of the model, the second factor lies in the identity component.
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨⟨k, X⟩, rfl⟩ := D.model.cartanHomeomorph.surjective g
  rw [FiniteCartanMatrixModel.cartanHomeomorph_apply, fixedSubgroup_eq_compactSubgroup]
  refine mul_mem (Subgroup.mem_sup_right k.property) (Subgroup.mem_sup_left ?_)
  rw [Subgroup.mem_connectedComponentOfOne_iff, ← D.model.coverExp_zero]
  exact D.model.continuous_coverExp.mapsTo_connectedComponent 0 (by simp)

/-! ### The datum of a model -/

variable (I) in
/-- **Every global matrix-cover model gives a Cartan involution datum**, whose involution is the
Cartan automorphism of the model. -/
def ofModel [IsTopologicalGroup G] (M : FiniteCartanMatrixModel G) : CartanInvolution I G where
  θ :=
    { M.cartanInvolution with
      continuous_toFun := M.continuous_cartanInvolution
      continuous_invFun := by
        have := M.continuous_cartanInvolution
        rwa [← M.cartanInvolution_symm] at this }
  model := M
  map_θ := M.map_cartanInvolution
  θ_of_mem := fun _ ↦ M.cartanInvolution_of_mem

/-- The model of the datum of a model is the given one. -/
@[simp]
theorem ofModel_model [IsTopologicalGroup G] (M : FiniteCartanMatrixModel G) :
    (ofModel I M).model = M :=
  (rfl)

/-- The involution of the datum of a model is the Cartan automorphism of the model. -/
@[simp]
theorem ofModel_θ_apply [IsTopologicalGroup G] (M : FiniteCartanMatrixModel G) (g : G) :
    (ofModel I M).θ g = M.cartanInvolution g :=
  (rfl)

/-- The datum of the model of `D` is `D`. -/
@[simp]
theorem ofModel_model_self [IsTopologicalGroup G] : ofModel I D.model = D :=
  ext rfl

/-! ### Smoothness and the differential -/

variable [FiniteDimensional ℝ E]

/-- A Cartan involution of a Lie group is smooth. -/
theorem contMDiff_θ : ContMDiff I I ∞ D.θ :=
  contMDiff_of_continuous_monoidHom D.θ D.θ.continuous

/-- The differential `dθ` of a Cartan involution, an automorphism of the Lie algebra of `G`. -/
abbrev differential : LeftInvariantDerivation I G ≃ₗ⁅ℝ⁆ LeftInvariantDerivation I G :=
  D.θ.lieEquiv I I

/-- The differential of a Cartan involution is the Lie map of `θ` as a smooth homomorphism. -/
theorem differential_apply (X : LeftInvariantDerivation I G) :
    D.differential X =
      lieMap (⟨(D.θ : G →* G), D.contMDiff_θ⟩ : ContMDiffMonoidMorphism I I ∞ G G) X := by
  rw [ContinuousMulEquiv.lieEquiv_apply, ContinuousMonoidHom.lieMap_def]
  exact congrArg (fun φ : ContMDiffMonoidMorphism I I ∞ G G ↦ lieMap φ X)
    (DFunLike.coe_injective (ContinuousMonoidHom.coe_toContMDiffMonoidMorphism _))

/-- `θ (exp X) = exp (dθ X)`. -/
@[simp]
theorem θ_lieExp [T2Space G] [BoundarylessManifold I G] (X : LeftInvariantDerivation I G) :
    D.θ (lieExp X) = lieExp (D.differential X) :=
  D.θ.map_lieExp X

/-- For `X ∈ 𝔨`, `exp X` is fixed by the Cartan involution. -/
theorem lieExp_mem_fixedSubgroup [T2Space G] {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) : lieExp X ∈ D.fixedSubgroup := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom] at hX
  rw [mem_fixedSubgroup, θ_lieExp, hX]

/-- For `X ∈ 𝔨`, `exp X` lies in the identity component `K⁰` of the fixed subgroup `K` of the Cartan
involution. -/
theorem lieExp_mem_ambientConnectedComponentOfOne [IsTopologicalGroup G] [T2Space G]
    {X : LeftInvariantDerivation I G} (hX : X ∈ D.differential.toLieHom.fixedSubalgebra) :
    lieExp X ∈ D.fixedSubgroup.ambientConnectedComponentOfOne := by
  simpa only [one_smul] using Subgroup.mem_ambientConnectedComponentOfOne_of_continuous
    (continuous_lieExp_smul X) (fun t : ℝ ↦ D.lieExp_mem_fixedSubgroup (SMulMemClass.smul_mem t hX))
    (x₀ := 0) (by simp) 1

variable {D} in
/-- `Ad k`, for `k` fixed by the Cartan involution, commutes with its differential. -/
theorem conj_Ad_differential {k : G} (hk : k ∈ D.fixedSubgroup) :
    (Ad (I := I) k).conj D.differential = D.differential := by
  refine LieEquiv.ext fun X ↦ ?_
  have h := D.θ.lieEquiv_Ad (I := I) (I' := I) k ((Ad (I := I) k).symm X)
  rw [D.mem_fixedSubgroup.1 hk, LieEquiv.apply_symm_apply] at h
  rw [LieEquiv.conj_apply, ← h]

/-- A Cartan involution inverts `exp X` for `X ∈ 𝔭`. -/
theorem θ_lieExp_of_mem_cartanP [T2Space G] [BoundarylessManifold I G]
    {X : LeftInvariantDerivation I G}
    (hX : X ∈ D.differential.cartanP) : D.θ (lieExp X) = (lieExp X)⁻¹ := by
  rw [θ_lieExp, LieEquiv.mem_cartanP.1 hX, lieExp_neg]

/-- **The differential of a Cartan involution of a Lie group is a reductive Cartan involution** of
its Lie algebra. -/
theorem isReductiveCartanInvolution_differential :
    D.differential.IsReductiveCartanInvolution :=
  FiniteCartanMatrixModel.isReductiveCartanInvolution_lieEquiv D.map_θ

/-- The differential of a Cartan involution is an involution. -/
theorem involutive_differential : Function.Involutive D.differential :=
  D.isReductiveCartanInvolution_differential.involutive

@[simp]
theorem differential_differential (X : LeftInvariantDerivation I G) :
    D.differential (D.differential X) = X :=
  D.involutive_differential X

/-- **The differential of a Cartan involution of a Lie group with semisimple Lie algebra is a Cartan
involution** of the Lie algebra. -/
theorem isCartanInvolution_differential
    [LieAlgebra.IsSemisimple ℝ (LeftInvariantDerivation I G)] :
    D.differential.IsCartanInvolution :=
  D.isReductiveCartanInvolution_differential.isCartanInvolution_iff_center_eq_bot.2
    (LieAlgebra.center_eq_bot ℝ _)

include D in
/-- The Lie algebra of `G` is the direct sum of its centre and its derived algebra. -/
theorem isCompl_center_derivedSeries :
    IsCompl (LieAlgebra.center ℝ (LeftInvariantDerivation I G))
      (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1) :=
  D.isReductiveCartanInvolution_differential.isCompl_center_derivedSeries

include D in
/-- The derived algebra of the Lie algebra of `G` is semisimple. -/
theorem isSemisimple_derivedSeries :
    LieAlgebra.IsSemisimple ℝ (LieAlgebra.derivedSeries ℝ (LeftInvariantDerivation I G) 1) :=
  D.isReductiveCartanInvolution_differential.isSemisimple_derivedSeries

/-- `X` is in `𝔭 = ker (dθ + 1)` exactly when its matrix `dπ X` in the model is symmetric. -/
theorem mem_cartanP_differential_iff_isSelfAdjoint {X : LeftInvariantDerivation I G} :
    X ∈ D.differential.cartanP ↔ IsSelfAdjoint (D.model.lieHom I X) :=
  FiniteCartanMatrixModel.mem_cartanP_lieEquiv_iff_isSelfAdjoint D.map_θ

variable {D} in
/-- **An abelian subspace of `𝔭` is diagonalisable** in the matrix model: its elements are commuting
symmetric matrices, so they have a common basis of eigenvectors. -/
theorem exists_basis_lieHom_mulVec_eq_smul {𝔞 : Submodule ℝ (LeftInvariantDerivation I G)}
    (h𝔞 : 𝔞 ≤ D.differential.cartanP) (hab : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, ⁅X, Y⁆ = 0) :
    ∃ (c : Module.Basis (Fin D.model.N) ℝ (Fin D.model.N → ℝ)) (χ : Fin D.model.N → 𝔞 → ℝ),
      ∀ (X : 𝔞) i, (D.model.lieHom I X).mulVec (c i) = χ i X • c i := by
  have hS (X : 𝔞) : (Matrix.toEuclideanLin (D.model.lieHom I X)).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2
      (D.mem_cartanP_differential_iff_isSelfAdjoint.1 (h𝔞 X.property))
  have hC : Pairwise (Function.onFun Commute fun X : 𝔞 ↦
      Matrix.toEuclideanLin (D.model.lieHom I (X : LeftInvariantDerivation I G))) := by
    intro X Y _
    have h : Commute (D.model.lieHom I X) (D.model.lieHom I Y) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, hab X X.property Y Y.property, map_zero]
    simp only [Function.onFun, commute_iff_eq, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same,
      h.eq]
  obtain ⟨b, μ, hb⟩ :=
    LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
      (κ := Fin D.model.N) hS hC (by simp)
  refine ⟨b.toBasis.map (WithLp.linearEquiv 2 ℝ _), fun i X ↦ μ X i, fun X i ↦ ?_⟩
  simpa using congr(WithLp.linearEquiv 2 ℝ _ $(hb X i))

end CartanInvolution

/-- **A Lie group is real reductive exactly when it has a global matrix-cover model.** In
particular the property depends only on the topological group `G`. -/
theorem isRealReductive_iff_nonempty_finiteCartanMatrixModel :
    IsRealReductive I G ↔ Nonempty (FiniteCartanMatrixModel G) := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  exact ⟨fun ⟨D⟩ ↦ ⟨D.model⟩, fun ⟨M⟩ ↦ ⟨.ofModel I M⟩⟩

/-- **The Lie algebra of a real reductive group is reductive**: its radical is its centre. -/
theorem IsRealReductive.hasCentralRadical [FiniteDimensional ℝ E] (h : IsRealReductive I G) :
    LieAlgebra.HasCentralRadical ℝ (LeftInvariantDerivation I G) := by
  obtain ⟨D⟩ := h
  have := D.isSemisimple_derivedSeries
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries ℝ _

end TauCeti.Lie
