/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.RealReductive.Model
public import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.Algebra.Lie.Reductive.Basic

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
  (`TauCeti.Lie.CartanInvolution.maximal_isCompact_fixedSubgroup`);
* its differential `dθ` (`TauCeti.Lie.CartanInvolution.differential`) is a reductive Cartan
  involution of the Lie algebra
  (`TauCeti.Lie.CartanInvolution.isReductiveCartanInvolution_differential`), so the Lie algebra of
  `G` is the direct sum of its centre and a semisimple derived algebra
  (`TauCeti.Lie.CartanInvolution.isCompl_center_derivedSeries`,
  `TauCeti.Lie.CartanInvolution.isSemisimple_derivedSeries`); the Lie algebra of `K`
  is `𝔨 = ker (dθ - 1)` (`TauCeti.Lie.CartanInvolution.lieSubalgebraOfSubgroup_fixedSubgroup`), and
  `𝔤 = 𝔨 ⊕ 𝔭` for `𝔭 = ker (dθ + 1)`
  (`TauCeti.Lie.CartanInvolution.isCompl_lieSubalgebraOfSubgroup_fixedSubgroup_cartanP`).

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
homogeneous space `G ⧸ K` is studied in `TauCeti.Geometry.Lie.RealReductive.Quotient`.

## References

* Anthony W. Knapp, *Lie Groups Beyond an Introduction*, second edition, Progress in Mathematics
  140, Birkhäuser, 2002, Chapter VI, Section 3, and Chapter VII.
-/

public section

noncomputable section

open scoped ContDiff Manifold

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
  (D.θ : G →* G).eqLocus (MonoidHom.id G)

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

/-- **The fixed subgroup of a Cartan involution is a maximal compact subgroup.** -/
theorem maximal_isCompact_fixedSubgroup :
    Maximal (fun K : Subgroup G ↦ IsCompact (K : Set G)) D.fixedSubgroup := by
  have := topologicalGroup_of_lieGroup (G := G) I ∞
  rw [fixedSubgroup_eq_compactSubgroup]
  exact D.model.maximal_isCompact_compactSubgroup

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

/-- **The Lie algebra of `K = G^θ` is `𝔨 = ker (dθ - 1)`.** -/
theorem lieSubalgebraOfSubgroup_fixedSubgroup [T2Space G] [BoundarylessManifold I G] :
    lieSubalgebraOfSubgroup (I := I) D.fixedSubgroup =
      D.differential.toLieHom.fixedSubalgebra := by
  ext X
  rw [mem_lieSubalgebraOfSubgroup D.isCompact_fixedSubgroup.isClosed, LieHom.mem_fixedSubalgebra,
    LieEquiv.coe_toLieHom]
  refine ⟨fun h ↦ ?_, fun h t ↦ ?_⟩
  · apply oneParameterSubgroup_injective (I := I) (G := G)
    ext t
    rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
      ← θ_lieExp]
    exact h _
  · rw [mem_fixedSubgroup, θ_lieExp, map_smul, h]

/-- **`𝔤 = 𝔨 ⊕ 𝔭`** for the Lie algebra `𝔨` of `K = G^θ` and the `-1`-eigenspace `𝔭` of `dθ`. -/
theorem isCompl_lieSubalgebraOfSubgroup_fixedSubgroup_cartanP [T2Space G]
    [BoundarylessManifold I G] :
    IsCompl (lieSubalgebraOfSubgroup (I := I) D.fixedSubgroup).toSubmodule
      D.differential.cartanP := by
  rw [lieSubalgebraOfSubgroup_fixedSubgroup]
  exact D.differential.isCompl_fixedSubalgebra_cartanP two_ne_zero.isUnit
    D.isReductiveCartanInvolution_differential.involutive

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
