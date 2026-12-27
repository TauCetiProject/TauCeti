/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Geometry.Lie.Adjoint.CartanInvolution
public import TauCeti.Geometry.Lie.Subgroup.Quotient.LieAlgebra
public import TauCeti.Geometry.Lie.Subgroup.ReductiveComplement
public import TauCeti.GroupTheory.FixedSubgroup.Coset
public import Mathlib.Geometry.Manifold.Diffeomorph
import TauCeti.Geometry.Lie.Subgroup.Quotient.CosetMap
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# Symmetric pairs of Lie groups

Let `σ` be an involutive automorphism of a finite-dimensional Lie group `G` and `K` a closed
subgroup. The triple `(G, K, σ)` is a **symmetric pair** (`TauCeti.Lie.IsSymmetricPair`) if `σ`
fixes `K` pointwise and every `X` in the Lie algebra with `dσ X = X` is in the Lie algebra `𝔨` of
`K`. The second condition holds when `K` contains the identity component of the fixed subgroup
`G^σ` (`TauCeti.Lie.IsSymmetricPair.of_connectedComponentIn_subset`), so this includes
`(G^σ)⁰ ⊆ K ⊆ G^σ`, and in particular `K = G^σ`
(`TauCeti.Lie.isSymmetricPair_fixedSubgroup`).

For a symmetric pair, `𝔨 = ker (dσ - 1)`. Write `𝔭 = ker (dσ + 1)`
(`LieEquiv.cartanP`), `π : G → G ⧸ K` for the projection, and `o = [1]`.

* `𝔤 = 𝔨 ⊕ 𝔭`, and `𝔭` is stable under `Ad(K)`, so `𝔭` is a reductive complement of `𝔨`.
* `dπ_1` restricts to an isomorphism `𝔭 ≃ T_o(G ⧸ K)` that intertwines `Ad(k)` with the isotropy
  action of `k ∈ K` (`TauCeti.Lie.IsSymmetricPair.tangentEquiv`).
* `[g] ↦ [σ g]` is an involutive diffeomorphism of `G ⧸ K` that fixes `o`, with differential `-1`
  there (`TauCeti.Lie.IsSymmetricPair.symmetry`). For every `G`-invariant Riemannian metric on
  `G ⧸ K` it is an isometry, see
  `TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.SymmetricPair`.

## Main definitions

* `TauCeti.Lie.IsSymmetricPair`: symmetric pairs.
* `TauCeti.Lie.IsSymmetricPair.symmetry`: the symmetry `[g] ↦ [σ g]` of `G ⧸ K` at `o`.
* `TauCeti.Lie.IsSymmetricPair.tangentEquiv`: `𝔭 ≃ T_o(G ⧸ K)`.

## References

* S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Academic Press (1978),
  Chapter IV.
* J.-H. Eschenburg, *Lecture Notes on Symmetric Spaces*, §3, Theorem 3, p. 11.
-/

public section

noncomputable section

open Function Manifold
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
  ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  {σ : G ≃ₜ* G} {K : Subgroup G}

variable (I σ K) in
/-- **A symmetric pair**: a Lie group `G` with an involutive automorphism `σ`, and a closed subgroup
`K` which `σ` fixes pointwise and whose Lie algebra contains every fixed vector of `dσ`. -/
structure IsSymmetricPair : Prop where
  /-- The automorphism is an involution. -/
  involutive : Involutive σ
  /-- The subgroup is closed. -/
  isClosed : IsClosed (K : Set G)
  /-- The automorphism fixes the subgroup pointwise. -/
  apply_of_mem : ∀ k ∈ K, σ k = k
  /-- The fixed vectors of the differential are in the Lie algebra of the subgroup. -/
  mem_lieSubalgebraOfSubgroup : ∀ X : LeftInvariantDerivation I G,
    σ.lieEquiv I I X = X → X ∈ lieSubalgebraOfSubgroup (I := I) K

/-- An involution `σ` of `G` and a closed subgroup `K` with `(G^σ)⁰ ⊆ K ⊆ G^σ` form a symmetric
pair. -/
theorem IsSymmetricPair.of_connectedComponentIn_subset (hσ : Involutive σ)
    (hK : IsClosed (K : Set G)) (hKσ : ∀ k ∈ K, σ k = k)
    (hσK : connectedComponentIn {g | σ g = g} 1 ⊆ K) : IsSymmetricPair I σ K where
  involutive := hσ
  isClosed := hK
  apply_of_mem := hKσ
  mem_lieSubalgebraOfSubgroup X hX := by
    refine mem_lieSubalgebraOfSubgroup_of_forall fun t ↦ hσK ?_
    -- The curve `t ↦ exp (t X)` is connected, passes through `1` and is fixed by `σ`.
    refine (isPreconnected_range (continuous_lieExp_smul (I := I) X)).subset_connectedComponentIn
      ⟨0, by simp⟩ ?_ ⟨t, rfl⟩
    rintro _ ⟨s, rfl⟩
    rw [Set.mem_ofPred_eq, σ.map_lieExp (I := I) (I' := I), map_smul, hX]

/-- An involution `σ` of `G` and its fixed subgroup `G^σ` form a symmetric pair. -/
theorem isSymmetricPair_fixedSubgroup (hσ : Involutive σ) :
    IsSymmetricPair I σ (fixedSubgroup (σ : G →* G)) :=
  .of_connectedComponentIn_subset hσ (isClosed_eq σ.continuous continuous_id)
    (fun _ ↦ mem_fixedSubgroup.1)
    (connectedComponentIn_subset _ _)

namespace IsSymmetricPair

variable (h : IsSymmetricPair I σ K)

include h

/-- The homogeneous space of a symmetric pair is Hausdorff. -/
theorem t2Space_quotient : T2Space (G ⧸ K) :=
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  have : IsClosed (K : Set G) := h.isClosed
  inferInstance

/-! ### The Lie algebra -/

/-- For a symmetric pair, the Lie algebra of `K` is `𝔨 = ker (dσ - 1)`. -/
theorem lieSubalgebraOfSubgroup_eq :
    lieSubalgebraOfSubgroup (I := I) K = (σ.lieEquiv I I).toLieHom.fixedSubalgebra := by
  ext X
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom]
  refine ⟨fun hX ↦ oneParameterSubgroup_injective (I := I) (G := G) ?_,
    h.mem_lieSubalgebraOfSubgroup X⟩
  ext t
  rw [← ofAdd_toAdd t, oneParameterSubgroup_apply, oneParameterSubgroup_apply, ← map_smul,
    ← σ.map_lieExp]
  exact h.apply_of_mem _ (lieExp_smul_mem_of_mem_lieSubalgebraOfSubgroup h.isClosed hX _)

/-- For a symmetric pair, `𝔤 = 𝔨 ⊕ 𝔭` with `𝔭 = ker (dσ + 1)`. -/
theorem isCompl_lieSubalgebraOfSubgroup_cartanP :
    IsCompl (lieSubalgebraOfSubgroup (I := I) K).toSubmodule (σ.lieEquiv I I).cartanP := by
  rw [h.lieSubalgebraOfSubgroup_eq]
  exact LieEquiv.isCompl_fixedSubalgebra_cartanP _ (two_ne_zero (α := ℝ)).isUnit
    (ContinuousMulEquiv.lieEquiv_involutive h.involutive)

/-- For a symmetric pair, `Ad(K)` preserves `𝔭 = ker (dσ + 1)`. -/
theorem Ad_mem_cartanP {k : G} (hk : k ∈ K) {X : LeftInvariantDerivation I G}
    (hX : X ∈ (σ.lieEquiv I I).cartanP) : Ad (I := I) k X ∈ (σ.lieEquiv I I).cartanP :=
  ContinuousMulEquiv.Ad_mem_cartanP_lieEquiv (h.apply_of_mem k hk) hX

/-! ### The tangent space at the base point -/

variable [I.Boundaryless]

/-- In `T_1 G`, the space `𝔭 = ker (dσ + 1)` is a complement of the vertical space
`𝔨 = ker dπ_1` of the projection `π : G → G ⧸ K`. -/
theorem isCompl_map_cartanP_ker_mfderiv_quotientMk :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    IsCompl ((σ.lieEquiv I I).cartanP.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
      (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1).ker := by
  rw [Subgroup.ker_mfderiv_quotientMk_one h.isClosed]
  exact (h.isCompl_lieSubalgebraOfSubgroup_cartanP.symm).map (Submodule.orderIsoMapComap
    (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
      BoundarylessManifold.isInteriorPoint).toLinearEquiv)

omit [I.Boundaryless] in
/-- In `T_1 G`, `Ad(K)` preserves the complement `𝔭 = ker (dσ + 1)` of `𝔨`. -/
theorem adjointContinuousLinearMap_mem_map_cartanP {k : G} (hk : k ∈ K)
    {a : TangentSpace I (1 : G)} (ha : a ∈ (σ.lieEquiv I I).cartanP.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap) :
    adjointContinuousLinearMap (I := I) k a ∈ (σ.lieEquiv I I).cartanP.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap := by
  obtain ⟨X, hX, rfl⟩ := ha
  refine ⟨_, h.Ad_mem_cartanP hk hX, ?_⟩
  rw [LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, tangentAd_apply]

/-- **`𝔭` is the tangent space of `G ⧸ K` at the base point.** For a symmetric pair, the
differential `dπ_1` of the projection `π : G → G ⧸ K` restricts to a linear equivalence from
`𝔭 = ker (dσ + 1)` onto `T_o(G ⧸ K)`. -/
def tangentEquiv :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    (σ.lieEquiv I I).cartanP ≃ₗ[ℝ]
      TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ((1 : G) : G ⧸ K) :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).toLinearEquiv.submoduleMap _).trans
      (Subgroup.complementEquivOne I K h.isClosed h.isCompl_map_cartanP_ker_mfderiv_quotientMk)

/-- The equivalence `𝔭 ≃ T_o(G ⧸ K)` sends `X` to `dπ_1` of the value of `X` at the identity. -/
theorem tangentEquiv_apply :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ X : (σ.lieEquiv I I).cartanP, h.tangentEquiv X =
      mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint X) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  intro X
  rw [tangentEquiv, LinearEquiv.trans_apply, Subgroup.complementEquivOne_apply,
    LinearEquiv.submoduleMap_apply, LieEquiv.coe_toLinearEquiv,
    leftInvariantDerivationLieEquivGroupLieAlgebra_apply]

/-- Under `𝔭 ≃ T_o(G ⧸ K)`, the vector of `Y` is the value at `o` of the infinitesimal
transvection generated by `Y`. -/
theorem tangentEquiv_eq_fundamentalVectorField (Y : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.tangentEquiv Y = fundamentalVectorField 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint Y) ((1 : G) : G ⧸ K) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  rw [tangentEquiv_apply, Subgroup.mfderiv_quotientMk_one_eq_fundamentalVectorField h.isClosed]

/-- **The isotropy representation is `Ad(K)` on `𝔭`.** The equivalence `𝔭 ≃ T_o(G ⧸ K)` of a
symmetric pair intertwines `Ad k` with the differential at `o` of the translation by `k ∈ K`. -/
theorem mfderiv_smul_tangentEquiv {k : G} (hk : k ∈ K) (X : (σ.lieEquiv I I).cartanP) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        (fun y : G ⧸ K ↦ k • y) ((1 : G) : G ⧸ K) (h.tangentEquiv X) =
      h.tangentEquiv ⟨Ad (I := I) k X, h.Ad_mem_cartanP hk X.property⟩ := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  rw [tangentEquiv_apply, tangentEquiv_apply,
    Subgroup.mfderiv_smul_mfderiv_quotientMk_one h.isClosed hk,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply,
    leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, tangentAd_apply]

/-! ### The symmetry at the base point -/

omit [I.Boundaryless] in
/-- The involution of a symmetric pair maps `K` into itself. -/
theorem le_comap : K ≤ K.comap (σ : G →* G) := fun k hk ↦ by
  simpa [h.apply_of_mem k hk] using hk

/-- **The symmetry of `G ⧸ K` at the base point**, the diffeomorphism `[g] ↦ [σ g]`. -/
def symmetry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    Diffeomorph 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
      (G ⧸ K) (G ⧸ K) ∞ :=
  letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  { toEquiv := (MonoidHom.cosetMap_involutive h.involutive h.le_comap).toPerm
    contMDiff_toFun := Subgroup.contMDiff_cosetMap h.isClosed σ.continuous h.le_comap
    contMDiff_invFun := Subgroup.contMDiff_cosetMap h.isClosed σ.continuous h.le_comap }

/-- The symmetry of `G ⧸ K` at the base point is the map that `σ` induces on cosets. -/
theorem coe_symmetry :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ⇑h.symmetry = (σ : G →* G).cosetMap h.le_comap :=
  (rfl)

/-- The symmetry at the base point sends `[g]` to `[σ g]`. -/
@[simp]
theorem symmetry_mk (g : G) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.symmetry (g : G ⧸ K) = (σ g : G ⧸ K) := by
  rw [coe_symmetry]
  exact MonoidHom.cosetMap_mk _ _ g

/-- The symmetry at the base point intertwines translation by `g` with translation by `σ g`. -/
@[simp]
theorem symmetry_smul (g : G) (x : G ⧸ K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.symmetry (g • x) = σ g • h.symmetry x := by
  rw [coe_symmetry]
  exact MonoidHom.cosetMap_smul _ _ g x

/-- The symmetry at the base point is an involution. -/
theorem symmetry_involutive :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    Involutive h.symmetry := by
  rw [coe_symmetry]
  exact MonoidHom.cosetMap_involutive h.involutive h.le_comap

/-- Applying the symmetry at the base point twice gives the identity. -/
@[simp]
theorem symmetry_symmetry (x : G ⧸ K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.symmetry (h.symmetry x) = x :=
  h.symmetry_involutive x

/-- The symmetry at the base point is its own inverse. -/
@[simp]
theorem symmetry_symm :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.symmetry.symm = h.symmetry :=
  (rfl)

/-- The symmetry at the base point fixes the base point. -/
theorem symmetry_mk_one :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    h.symmetry ((1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by
  rw [symmetry_mk, map_one]

/-- **The symmetry at the base point has differential `-1` there**: `ds_o v = -v` for every
`v ∈ T_o(G ⧸ K)`. -/
@[simp]
theorem mfderiv_symmetry_mk_one :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    ∀ v : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ((1 : G) : G ⧸ K),
      mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        h.symmetry ((1 : G) : G ⧸ K) v =
          (-v : TangentSpace 𝓘(ℝ, Subgroup.QuotientModelSpace I K) ((1 : G) : G ⧸ K)) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  intro v
  -- Every tangent vector at `o` is `dπ_1 X` for some `X` in the Lie algebra.
  obtain ⟨a, rfl⟩ := (Subgroup.isSubmersion_quotientMk (I := I) h.isClosed).surjective_mfderiv
    (by simp) 1 v
  obtain ⟨X, rfl⟩ := (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint).surjective a
  have hσ : MDifferentiableAt I I σ 1 :=
    (contMDiff_of_continuous_monoidHom (I := I) (I' := I) (σ : G →* G)
      σ.continuous).mdifferentiableAt (by simp)
  have hs := h.symmetry.contMDiff.mdifferentiableAt (x := ((1 : G) : G ⧸ K)) (by simp)
  have hcomp : ⇑h.symmetry ∘ (QuotientGroup.mk : G → G ⧸ K) = QuotientGroup.mk ∘ σ :=
    funext h.symmetry_mk
  have hdσ := ContinuousMonoidHom.leftInvariantDerivationEquivGroupLieAlgebra_lieMap (I := I)
    (I' := I) BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (ContinuousMonoidHom.ofClass σ) X
  rw [← ContinuousMulEquiv.lieEquiv_apply, ContinuousMonoidHom.toMonoidHom_ofClass,
    MonoidHom.groupLieAlgebraMap_apply, MonoidHom.coe_ofClass] at hdσ
  -- `dπ_1 (dσ X) + dπ_1 X = 0`, because `dσ X + X` is fixed by `dσ`, hence in the Lie algebra of
  -- `K`.
  have hX := (Subgroup.mfderiv_quotientMk_one_eq_zero_iff h.isClosed).2
    (h.mem_lieSubalgebraOfSubgroup (σ.lieEquiv I I X + X)
      (by rw [map_add, ContinuousMulEquiv.lieEquiv_involutive h.involutive, add_comm]))
  rw [map_add, map_add, ← eq_neg_iff_add_eq_zero, hdσ] at hX
  -- The chain rule for `s ∘ π = π ∘ σ`, evaluated at `X`. The vector `dσ X` is in `T_{σ 1} G`, and
  -- `dπ_1` is applied to it because `T_{σ 1} G` and `T_1 G` are both the model space `E` by
  -- definition. So `ContinuousLinearMap.comp_apply` does not rewrite, and holds by unfolding.
  have hchain :
      mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1
          (mfderiv I I σ 1 (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint X)) =
        mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
          h.symmetry ((1 : G) : G ⧸ K)
          (mfderiv I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (QuotientGroup.mk : G → G ⧸ K) 1
            (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
              BoundarylessManifold.isInteriorPoint X)) :=
    DFunLike.congr_fun
      (Filter.EventuallyEq.mfderiv_comp_mfderiv_of_comp hcomp.symm.eventuallyEq (map_one σ) hσ hs) _
  exact hchain.symm.trans hX

/-- The symmetry at the base point reverses the infinitesimal transvections: `ds (Y*) = -Y* ∘ s` for
`Y ∈ 𝔭`, where `Y*` is the fundamental vector field of `Y` on `G ⧸ K`. -/
theorem mfderiv_symmetry_fundamentalVectorField (Y : (σ.lieEquiv I I).cartanP) (x : G ⧸ K) :
    letI := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
    mfderiv 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        h.symmetry x
        (fundamentalVectorField 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
          (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
            BoundarylessManifold.isInteriorPoint Y) x) =
      -fundamentalVectorField 𝓘(ℝ, Subgroup.QuotientModelSpace I K)
        (leftInvariantDerivationEquivGroupLieAlgebra (I := I) (G := G)
          BoundarylessManifold.isInteriorPoint Y) (h.symmetry x) := by
  let _ := Subgroup.quotientChartedSpaceOfIsClosed I h.isClosed
  have := Subgroup.isManifold_quotientOfIsClosed (I := I) h.isClosed
  have := Subgroup.contMDiffSMul_quotientOfIsClosed (I := I) h.isClosed
  have : ContMDiffSMul I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) 1 G (G ⧸ K) :=
    ContMDiffSMul.of_le (M := G ⧸ K) (by simp : (1 : ℕ∞ω) ≤ ∞)
  have horbit (y : G ⧸ K) :
      MDifferentiableAt I 𝓘(ℝ, Subgroup.QuotientModelSpace I K) (fun g : G ↦ g • y) 1 :=
    (ContMDiffSMul.contMDiff_smul_const (n := 1) y).mdifferentiableAt one_ne_zero
  have hσ : MDifferentiableAt I I (σ : G →* G) 1 :=
    (contMDiff_of_continuous_monoidHom (I := I) (I' := I) (σ : G →* G)
      σ.continuous).mdifferentiableAt (by simp)
  have hY := ContinuousMonoidHom.leftInvariantDerivationEquivGroupLieAlgebra_lieMap (I := I)
    (I' := I) BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
    (ContinuousMonoidHom.ofClass σ) Y
  rw [← ContinuousMulEquiv.lieEquiv_apply, LieEquiv.mem_cartanP.1 Y.property, map_neg,
    ContinuousMonoidHom.toMonoidHom_ofClass] at hY
  rw [mfderiv_fundamentalVectorField_of_map_smul_monoidHom (σ : G →* G)
    (h.symmetry.contMDiff.mdifferentiableAt (by simp)) (horbit x) (horbit _) hσ
    (fun g ↦ h.symmetry_smul g x), ← hY, fundamentalVectorField_neg, Pi.neg_apply]

end IsSymmetricPair

end TauCeti.Lie
