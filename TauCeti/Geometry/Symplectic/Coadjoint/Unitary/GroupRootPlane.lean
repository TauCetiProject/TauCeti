/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Unitary.UnitaryGroup
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.EulerCharacteristic
public import TauCeti.Geometry.Symplectic.Coadjoint.Unitary.RootPlane
public import TauCeti.RepresentationTheory.InvariantForm
import TauCeti.Algebra.Lie.Unitary.Adjoint

/-!
# The root-plane decomposition of the Lie algebra of the Lie group `U(n)`

The root-plane decomposition of `𝔲(n)` (`TauCeti.isRootPlaneDecomposition_unitaryLieAlgebra`) is
stated for the Lie algebra `𝔲(n)` of skew-Hermitian matrices. Bott's computations for compact Lie
groups, such as the Betti numbers of coadjoint orbits in
`TauCeti.Geometry.Symplectic.Coadjoint.Height.Poincare`, need it on the tangent Lie algebra of the
Lie group `U(n) = unitary (Matrix ι ι ℂ)`. This file carries it there along the identification
`TauCeti.unitaryLieAlgebraEquiv` (`TauCeti.IsRootPlaneDecomposition.map`).

The trace form `B(X, Y) = Re tr(X Yᴴ)`, read on the Lie algebra of `U(n)`
(`TauCeti.unitaryGroupTraceForm`), is invariant under the adjoint representation of `U(n)` and
has trivial left radical. The Lie algebra of the diagonal torus becomes
`TauCeti.unitaryGroupTorusLieSubspace`, with points `i diag(θ)`
(`TauCeti.unitaryGroupTorusPoint`), and the roots become
`α_(j k)(i diag(θ)) = θ_j - θ_k` (`TauCeti.unitaryGroupRoot`). The trace form identifies
`i diag(s)` with the covector `⟨diag(s), ·⟩`
(`TauCeti.unitaryGroupTraceForm_symm_unitaryTorusLieMap`).

The subspace `TauCeti.unitaryGroupTorusLieSubspace` is the Lie algebra of the diagonal torus
subgroup (`TauCeti.unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup`): the
`i diag(s)`, which lie in it (`TauCeti.unitaryTorusLieSubalgebraPoint`), span a space of the same
dimension `n` as the Lie algebra of the stabilizer of a regular `i diag(s)`, the torus. The Weyl
group element with coordinate permutation `σ` sends it to `i diag(s ∘ σ⁻¹)`
(`TauCeti.weylOrbitPoint_eq_unitaryGroupTorusPoint`).

## Main definitions

* `TauCeti.unitaryGroupTraceForm`: the trace form on the Lie algebra of `U(n)`.
* `TauCeti.unitaryGroupTorusLieSubspace`, `TauCeti.unitaryGroupTorusPoint`: the Lie algebra of the
  diagonal torus and its points `i diag(θ)`, identified with the Lie algebra of the diagonal torus
  of `𝔲(n)` by `TauCeti.unitaryGroupTorusLieSubspaceEquiv`.
* `TauCeti.unitaryGroupRoot`, `TauCeti.unitaryGroupRootPlane`, `TauCeti.unitaryGroupRootRotation`:
  the roots, root planes and rotations.

## Main results

* `TauCeti.isInvariantForm_unitaryGroupTraceForm`, `TauCeti.separatingLeft_unitaryGroupTraceForm`:
  the trace form is invariant and has trivial left radical.
* `TauCeti.unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup`: the Lie algebra of the
  diagonal torus is `𝔱 = {i diag(θ)}`.
* `TauCeti.isRootPlaneDecomposition_unitaryGroupTraceForm`: the root-plane decomposition of the
  Lie algebra of `U(n)`, with planes of dimension two
  (`TauCeti.finrank_unitaryGroupRootPlane`).
* `TauCeti.unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint`: the trace form identifies the
  left-invariant derivation `i diag(s)` with the covector `⟨diag(s), ·⟩`.
* `TauCeti.weylOrbitPoint_eq_unitaryGroupTorusPoint`: the Weyl group permutes the coordinates of
  `i diag(s)`, and its orbit through `i diag(s)` consists of all rearrangements
  (`TauCeti.range_weylOrbitPoint_unitaryTorusLieSubalgebraPoint`).
-/

public section

noncomputable section

open Manifold Module Matrix
open scoped Matrix.Norms.L2Operator Finset

attribute [local instance] Matrix.l2OpNormedAlgebraReal
  LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (ι) in
/-- The trace form `Re tr(X Yᴴ)` of `𝔲(n)`, read on the Lie algebra of the Lie group `U(n)`. -/
def unitaryGroupTraceForm :
    LinearMap.BilinForm ℝ
      (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryLieAlgebra ι).reTraceForm.compl₁₂
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap
    (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap

@[simp]
theorem unitaryGroupTraceForm_apply
    (x y : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :
    unitaryGroupTraceForm ι x y =
      (unitaryLieAlgebra ι).reTraceForm (unitaryLieAlgebraEquiv ι x) (unitaryLieAlgebraEquiv ι y) :=
  (rfl)

/-- **The trace form on the Lie algebra of `U(n)` is invariant** under the adjoint
representation of `U(n)`. -/
theorem isInvariantForm_unitaryGroupTraceForm :
    Representation.IsInvariantForm
      (Lie.adjointRepresentation ℝ (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ)))
      (unitaryGroupTraceForm ι) :=
  Representation.isInvariantForm_iff_isIsometry.mpr fun U ↦
    BilinForm.isIsometry_iff.mpr fun x y ↦ by
      simp only [unitaryGroupTraceForm_apply, unitaryLieAlgebraEquiv_adjointRepresentation]
      exact (isIsometry_reTraceForm_unitaryAdjointRepresentation U).apply _ _

/-- The trace form on the Lie algebra of `U(n)` has trivial left radical. -/
theorem separatingLeft_unitaryGroupTraceForm : (unitaryGroupTraceForm ι).SeparatingLeft := by
  intro x hx
  by_contra h
  have h' : unitaryLieAlgebraEquiv ι x ≠ 0 := by simpa using h
  exact ((unitaryLieAlgebra ι).posDef_reTraceForm _ h').ne' (by simpa using hx x)

/-- **The trace form identifies `i diag(s)` with the covector `⟨diag(s), ·⟩`**, read on the Lie
algebra of `U(n)`. -/
theorem unitaryGroupTraceForm_symm_unitaryTorusLieMap (s : ι → ℝ) :
    unitaryGroupTraceForm ι ((unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι s)) =
      unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  ext ξ
  simp [reTraceForm_unitaryTorusLieMap]

variable (ι) in
/-- The Lie algebra `{i diag(θ)}` of the diagonal torus, read on the Lie algebra of `U(n)`. -/
def unitaryGroupTorusLieSubspace :
    Submodule ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (unitaryTorusLieSubspace ι).map (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap

theorem mem_unitaryGroupTorusLieSubspace
    {x : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))} :
    x ∈ unitaryGroupTorusLieSubspace ι ↔
      ∃ θ : ι → ℝ, (unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ) = x := by
  rw [unitaryGroupTorusLieSubspace, Submodule.mem_map_equiv]
  exact exists_congr fun θ ↦ LinearEquiv.eq_symm_apply _

variable (ι) in
/-- The Lie algebra of the diagonal torus of `𝔲(n)` is identified with that of the Lie group
`U(n)` by `TauCeti.unitaryLieAlgebraEquiv`. -/
def unitaryGroupTorusLieSubspaceEquiv :
    unitaryTorusLieSubspace ι ≃ₗ[ℝ] unitaryGroupTorusLieSubspace ι :=
  (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap (unitaryTorusLieSubspace ι)

@[simp]
theorem coe_unitaryGroupTorusLieSubspaceEquiv_apply (x : unitaryTorusLieSubspace ι) :
    (unitaryGroupTorusLieSubspaceEquiv ι x :
        GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      (unitaryLieAlgebraEquiv ι).symm x :=
  (rfl)

/-- The point `i diag(θ)` of the Lie algebra of the diagonal torus of `U(n)`. -/
def unitaryGroupTorusPoint (θ : ι → ℝ) : unitaryGroupTorusLieSubspace ι :=
  ⟨(unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ),
    mem_unitaryGroupTorusLieSubspace.mpr ⟨θ, rfl⟩⟩

@[simp]
theorem coe_unitaryGroupTorusPoint (θ : ι → ℝ) :
    (unitaryGroupTorusPoint θ :
        GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      (unitaryLieAlgebraEquiv ι).symm (unitaryTorusLieMap ι θ) :=
  (rfl)

/-- **The trace form identifies `i diag(θ)` with the covector `⟨diag(θ), ·⟩`**, for the point
`i diag(θ)` of the Lie algebra of the diagonal torus of `U(n)`. -/
theorem unitaryGroupTraceForm_unitaryGroupTorusPoint (θ : ι → ℝ) :
    unitaryGroupTraceForm ι (unitaryGroupTorusPoint θ) =
      unitaryTorusDualInclusion ι θ ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  rw [coe_unitaryGroupTorusPoint, unitaryGroupTraceForm_symm_unitaryTorusLieMap]

theorem unitaryGroupTorusPoint_injective :
    Function.Injective (unitaryGroupTorusPoint (ι := ι)) := fun _ _ h ↦
  unitaryTorusLieMap_injective ((unitaryLieAlgebraEquiv ι).symm.injective (congrArg Subtype.val h))

/-- Every point of the Lie algebra of the diagonal torus of `U(n)` is `i diag(θ)` for some `θ`. -/
theorem unitaryGroupTorusPoint_surjective :
    Function.Surjective (unitaryGroupTorusPoint (ι := ι)) := fun x ↦
  let ⟨θ, hθ⟩ := mem_unitaryGroupTorusLieSubspace.mp x.property
  ⟨θ, Subtype.ext hθ⟩

/-- The **root** `α_(j k)` on the Lie algebra of the diagonal torus of `U(n)`,
`α_(j k)(i diag(θ)) = θ_j - θ_k` (`TauCeti.unitaryGroupRoot_unitaryGroupTorusPoint`). -/
def unitaryGroupRoot (j k : ι) : Dual ℝ (unitaryGroupTorusLieSubspace ι) :=
  unitaryRoot j k ∘ₗ (unitaryGroupTorusLieSubspaceEquiv ι).symm.toLinearMap

@[simp]
theorem unitaryGroupRoot_unitaryGroupTorusPoint (j k : ι) (θ : ι → ℝ) :
    unitaryGroupRoot j k (unitaryGroupTorusPoint θ) = θ j - θ k := by
  have : unitaryGroupTorusPoint θ =
      unitaryGroupTorusLieSubspaceEquiv ι ⟨unitaryTorusLieMap ι θ, LinearMap.mem_range_self _ θ⟩ :=
    Subtype.ext (by simp)
  rw [this, unitaryGroupRoot, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, unitaryRoot_mk]

/-- **The roots with a given sign pattern at two torus points.** The roots `α_(a b)`, `a < b`, with
`α(i diag(θ)) α(i diag(x)) > 0` are the pairs `a < b` with `(θ_a - θ_b) (x_a - x_b) > 0`. -/
theorem card_filter_unitaryGroupRoot_mul_pos [LinearOrder ι] (θ x : ι → ℝ) :
    #{p : {p : ι × ι // p.1 < p.2} |
        0 < unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint θ) *
          unitaryGroupRoot p.val.1 p.val.2 (unitaryGroupTorusPoint x)} =
      #{p : ι × ι | p.1 < p.2 ∧ 0 < (θ p.1 - θ p.2) * (x p.1 - x p.2)} := by
  refine Finset.card_bij' (fun q _ ↦ q.val) (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
    (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q _ ↦ rfl) (fun p _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      unitaryGroupRoot_unitaryGroupTorusPoint] at hq ⊢
    exact ⟨q.property, hq⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      unitaryGroupRoot_unitaryGroupTorusPoint] at hp ⊢
    exact hp.2

/-- The **root plane** of `(j, k)`, the root vectors `z E_(j k) - conj z E_(k j)`, read on the Lie
algebra of `U(n)`. -/
def unitaryGroupRootPlane (j k : ι) :
    Submodule ℝ (GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) :=
  (LinearMap.range (unitaryRootVector j k)).map
    (unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.toLinearMap

theorem mem_unitaryGroupRootPlane {j k : ι}
    {x : GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))} :
    x ∈ unitaryGroupRootPlane j k ↔
      unitaryLieAlgebraEquiv ι x ∈ LinearMap.range (unitaryRootVector j k) := by
  rw [unitaryGroupRootPlane, Submodule.mem_map_equiv]
  rfl

/-- The **rotation** `z ↦ i z` of the root plane of `(j, k)`, read on the Lie algebra of `U(n)`. -/
def unitaryGroupRootRotation (j k : ι) : Module.End ℝ (unitaryGroupRootPlane j k) :=
  ((unitaryLieAlgebraEquiv ι).symm.toLinearEquiv.submoduleMap
    (LinearMap.range (unitaryRootVector j k))).conj (unitaryRootRotation j k)

/-- The rotation of the root plane of `(j, k)` is the rotation `z ↦ i z` of `𝔲(n)`, read on the
Lie algebra of `U(n)`. -/
@[simp]
theorem coe_unitaryGroupRootRotation_apply (j k : ι) (x : unitaryGroupRootPlane j k) :
    (unitaryGroupRootRotation j k x :
        GroupLieAlgebra (Unitary.model (Matrix ι ι ℂ)) (unitary (Matrix ι ι ℂ))) =
      (unitaryLieAlgebraEquiv ι).symm
        (unitaryRootRotation j k ⟨_, mem_unitaryGroupRootPlane.mp x.property⟩) :=
  (rfl)

/-- The root plane of a pair `j ≠ k` is two-dimensional. -/
theorem finrank_unitaryGroupRootPlane {j k : ι} (hjk : j ≠ k) :
    finrank ℝ (unitaryGroupRootPlane j k) = 2 := by
  rw [unitaryGroupRootPlane, LinearEquiv.finrank_map_eq]
  exact finrank_range_unitaryRootVector hjk

/-- **The root-plane decomposition of the Lie algebra of `U(n)`.** For the trace form
`Re tr(X Yᴴ)` and a linear order of the indices, the Lie algebra of the diagonal torus and the
root planes of the pairs `j < k`, with roots `α_(j k)(i diag(θ)) = θ_j - θ_k` and rotations
`z ↦ i z`, form a root-plane decomposition of the Lie algebra of the Lie group `U(n)`. -/
theorem isRootPlaneDecomposition_unitaryGroupTraceForm [LinearOrder ι] :
    IsRootPlaneDecomposition (unitaryGroupTraceForm ι) (unitaryGroupTorusLieSubspace ι)
      (fun p : {p : ι × ι // p.1 < p.2} ↦ unitaryGroupRoot p.val.1 p.val.2)
      (fun p ↦ unitaryGroupRootPlane p.val.1 p.val.2)
      (fun p ↦ unitaryGroupRootRotation p.val.1 p.val.2) :=
  isRootPlaneDecomposition_unitaryLieAlgebra.map (unitaryLieAlgebraEquiv ι).symm
    fun x y ↦ by simp

/-! ### The Weyl group action on the Lie algebra of the torus -/

/-- **`TauCeti.unitaryGroupTorusLieSubspace` is the Lie algebra of the diagonal torus subgroup of
`U(n)`**, read in the tangent Lie algebra of `U(n)`: it consists exactly of the `i diag(θ)`. -/
theorem unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup :
    unitaryGroupTorusLieSubspace ι =
      (Lie.lieSubalgebraOfSubgroup (I := Unitary.model (Matrix ι ι ℂ))
        (unitaryTorus ι)).toSubmodule.map
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
          (G := unitary (Matrix ι ι ℂ))
          BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) ?_
  · obtain ⟨θ, rfl⟩ := mem_unitaryGroupTorusLieSubspace.mp hx
    exact ⟨_, (unitaryTorusLieSubalgebraPoint θ).property, by simp⟩
  · -- The torus is the stabilizer of `i diag(s)` for `s` with distinct entries, whose Lie algebra
    -- has dimension the number of pairs `(j, j)`.
    let s : ι → ℝ := fun j ↦ (Fintype.equivFin ι j : ℝ)
    have hs : Function.Injective s :=
      Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin ι).injective)
    have h := finrank_lieSubalgebraOfSubgroup_stabilizer_unitaryTorusDualInclusion_comp_eq_card s
    rw [stabilizer_coadjointRepresentation_unitaryTorusDualInclusion_comp_eq,
      stabilizer_adjointRepresentation_symm_unitaryTorusLieMap_eq_unitaryTorus hs] at h
    rw [unitaryGroupTorusLieSubspace, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq,
      LinearMap.finrank_range_of_inj unitaryTorusLieMap_injective,
      Module.finrank_fintype_fun_eq_card]
    exact (h.trans (Fintype.card_congr ⟨fun p ↦ p.val.1, fun j ↦ ⟨(j, j), rfl⟩,
      fun p ↦ Subtype.ext (Prod.ext rfl (hs p.property)), fun j ↦ rfl⟩)).symm

/-- **The trace form identifies the left-invariant derivation `i diag(s)` with the covector
`⟨diag(s), ·⟩`**, read on the Lie algebra of `U(n)`. -/
theorem unitaryGroupTraceForm_unitaryTorusLieSubalgebraPoint (s : ι → ℝ) :
    unitaryGroupTraceForm ι
        (leftInvariantDerivationLieEquivGroupLieAlgebra (I := Unitary.model (Matrix ι ι ℂ))
          (G := unitary (Matrix ι ι ℂ)) BoundarylessManifold.isInteriorPoint
          (unitaryTorusLieSubalgebraPoint s)) =
      unitaryTorusDualInclusion ι s ∘ₗ (unitaryLieAlgebraEquiv ι).toLinearEquiv.toLinearMap := by
  rw [coe_unitaryTorusLieSubalgebraPoint, LieEquiv.apply_symm_apply,
    unitaryGroupTraceForm_symm_unitaryTorusLieMap]

/-- The Weyl group class of a normalizer element `g` acts on `i diag(s)` by conjugation by `g`. -/
theorem coe_weylOrbitPoint_unitaryTorusLieSubalgebraPoint_normalizerQuotientMk (s : ι → ℝ)
    (g : Subgroup.normalizer (unitaryTorus ι : Set (unitaryGroup ι ℂ))) :
    (Lie.weylOrbitPoint unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup
        (unitaryTorusLieSubalgebraPoint s) (Subgroup.normalizerQuotientMk (unitaryTorus ι) g)).val =
      (unitaryLieAlgebraEquiv ι).symm
        (unitaryAdjointRepresentation ι g (unitaryTorusLieMap ι s)) := by
  -- The Weyl action is the adjoint action `Ad_g`, which is conjugation by `g` on `𝔲(n)`.
  rw [Subgroup.normalizerQuotientMk_apply, Lie.coe_weylOrbitPoint,
    Subgroup.coe_weylAdjointRepresentation_mk_apply,
    Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, coe_unitaryTorusLieSubalgebraPoint,
    LieEquiv.apply_symm_apply, Lie.tangentAd_apply, ← Lie.adjointRepresentation_apply (𝕜 := ℝ),
    LieEquiv.eq_symm_apply, unitaryLieAlgebraEquiv_adjointRepresentation, LieEquiv.apply_symm_apply]

/-- **The Weyl group permutes the coordinates of `i diag(s)`.** The Weyl group element with
coordinate permutation `σ` sends `i diag(s)` to `i diag(s ∘ σ⁻¹)`. -/
@[simp]
theorem weylOrbitPoint_eq_unitaryGroupTorusPoint {n : ℕ} (s : Fin n → ℝ)
    (w : (unitaryTorus (Fin n)).normalizerQuotient) :
    Lie.weylOrbitPoint unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup
        (unitaryTorusLieSubalgebraPoint s) w =
      unitaryGroupTorusPoint (s ∘ ⇑(unitaryTorusNormalizerQuotientMulEquivPerm w)⁻¹) := by
  obtain ⟨σ, rfl⟩ := unitaryTorusNormalizerQuotientMulEquivPerm.symm.surjective w
  rw [MulEquiv.apply_symm_apply, unitaryTorusNormalizerQuotientMulEquivPerm_symm_apply]
  exact Subtype.ext
    ((coe_weylOrbitPoint_unitaryTorusLieSubalgebraPoint_normalizerQuotientMk s _).trans (by simp))

/-- **The Weyl orbit of `i diag(s)` is the set of its rearrangements.** The Weyl group orbit
points of `i diag(s)` are exactly the points `i diag(s ∘ σ)` for permutations `σ`. -/
theorem range_weylOrbitPoint_unitaryTorusLieSubalgebraPoint {n : ℕ} (s : Fin n → ℝ) :
    Set.range (Lie.weylOrbitPoint unitaryGroupTorusLieSubspace_eq_map_lieSubalgebraOfSubgroup
        (unitaryTorusLieSubalgebraPoint s)) =
      Set.range fun σ : Equiv.Perm (Fin n) ↦ unitaryGroupTorusPoint (s ∘ σ) := by
  rw [funext (weylOrbitPoint_eq_unitaryGroupTorusPoint s)]
  exact (inv_surjective.comp unitaryTorusNormalizerQuotientMulEquivPerm.surjective).range_comp
    fun σ : Equiv.Perm (Fin n) ↦ unitaryGroupTorusPoint (s ∘ σ)

end TauCeti
