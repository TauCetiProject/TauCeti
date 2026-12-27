/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubBall.Frame
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.Topology.LocalAtTarget
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MulVec
import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The restriction homomorphism of the stabilizer of a sub-ball

Let `W` be a subspace of `Fin 1 ⊕ q → 𝕜`, over `𝕜 = ℝ` or `ℂ`, on which the form of signature
`(1, q)` has signature `(1, m)`, and let `H` be the stabilizer of its sub-ball in `PU(1, q)`. An
element of `H` is the class of some `g ∈ U(1, q)` with `g W = W`, and the restriction of `g` to `W`
is an isometry of `W`. In a frame `F` of `W` (`TauCeti.SubBallFrame`), it is given by a matrix in
`U(1, r)`, where `r` has `m` elements, and the class of this matrix in `PU(1, r)` depends only on
the class of `g`. This defines the restriction homomorphism `H → PU(1, r)`. In terms of the action
on the ball, it is the action of `H` on `subBall W`, read on the unit ball of `EuclideanSpace 𝕜 r`
through the homeomorphism of the frame.

The restriction homomorphism is continuous and surjective. Its kernel, the pointwise stabilizer of
the sub-ball, is the image of `U(1) × U(Wᗮ)`, and it is compact. For `g ∈ U(1, q)`, the restriction
of `[g] h [g]⁻¹` in the image of the frame under `g` is the restriction of `h` in the original
frame, and a change of frame of `W` changes the restriction homomorphism by a conjugation.

## Main definitions

* `TauCeti.SubBallFrame.isometryGroupEquiv`: the isomorphism of the isometry group of `W` with
  `U(1, r)` given by a frame.
* `TauCeti.SubBallFrame.restriction`: the restriction homomorphism.

## Main results

* `TauCeti.SubBallFrame.restriction_eq_mk_of_mulVec`: its value on the class of `g`, by the matrix
  of `g` on `W` in the frame.
* `TauCeti.SubBallFrame.exists_restriction_eq_mk`: every element of the stabilizer and its
  restriction are represented by such a pair of matrices.
* `TauCeti.SubBallFrame.coe_homeomorphSubBall_restriction_smul`: it is the action on the sub-ball.
* `TauCeti.SubBallFrame.continuous_restriction`, `TauCeti.SubBallFrame.restriction_surjective`.
* `TauCeti.SubBallFrame.mem_ker_restriction_iff`: the kernel is the pointwise stabilizer.
* `TauCeti.SubBallFrame.map_ker_restriction`: the kernel is the image of `U(1) × U(Wᗮ)`.
* `TauCeti.SubBallFrame.isCompact_ker_restriction`: the kernel is compact.
* `TauCeti.SubBallFrame.restriction_smul_conj`: compatibility with conjugation.
* `TauCeti.SubBallFrame.exists_restriction_eq_conj`: the effect of a change of frame.
* `TauCeti.IsSubBall.exists_continuous_surjective_isCompact_ker`: the restriction homomorphism of a
  sub-ball, without a chosen frame.

## References

* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  arXiv:2005.03524.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Module Set Topology
open Matrix.GeneralLinearGroup TauCeti.Matrix
open scoped Pointwise

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {q r : Type*} [Fintype q] [DecidableEq q] [Fintype r]
  [DecidableEq r] {W : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)}

namespace SubBallFrame

/-! ### Matrices of isometries of `W` -/

private theorem domRestrict₁₂_toLinearEquiv (F : SubBallFrame r W) (x y : Fin 1 ⊕ r → 𝕜) :
    (indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W (F.toLinearEquiv x) (F.toLinearEquiv y) =
      indefiniteForm (Fin 1) r 𝕜 x y := by
  rw [LinearMap.domRestrict₁₂_apply, F.indefiniteForm_toLinearEquiv]

/-- **The isometry group of `W` in a frame**: the isomorphism of the isometry group of the form of
signature `(1, q)` on `W` with `U(1, r)`, sending an isometry to its matrix in the frame. -/
noncomputable def isometryGroupEquiv (F : SubBallFrame r W) :
    ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup ≃*
      indefiniteUnitaryGroup (Fin 1) r 𝕜 :=
  (LinearMap.isometryGroupCongr F.toLinearEquiv F.domRestrict₁₂_toLinearEquiv).symm.trans
    (unitaryGroupOf.equivIsometryGroup (indefiniteDiagonal (Fin 1) r 𝕜)).symm

/-- The matrix of an isometry `e` of `W` in a frame corresponds to `e` under the frame. -/
@[simp]
theorem toLinearEquiv_isometryGroupEquiv_mulVec (F : SubBallFrame r W)
    (e : ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup)
    (x : Fin 1 ⊕ r → 𝕜) :
    F.toLinearEquiv ((F.isometryGroupEquiv e : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) =
      (e : W ≃ₗ[𝕜] W) (F.toLinearEquiv x) := by
  rw [← unitaryGroupOf.equivIsometryGroup_apply, isometryGroupEquiv, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply, LinearMap.coe_isometryGroupCongr_symm_apply,
    LinearEquiv.apply_symm_apply]

/-- The isometry of `W` with matrix `h` in a frame corresponds to `h` under the frame. -/
@[simp]
theorem coe_isometryGroupEquiv_symm_apply_toLinearEquiv (F : SubBallFrame r W)
    (h : indefiniteUnitaryGroup (Fin 1) r 𝕜) (x : Fin 1 ⊕ r → 𝕜) :
    (F.isometryGroupEquiv.symm h : W ≃ₗ[𝕜] W) (F.toLinearEquiv x) =
      F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
  rw [← toLinearEquiv_isometryGroupEquiv_mulVec, MulEquiv.apply_symm_apply]

/-- A pair `(e, e')` of isometries of `W` and `Wᗮ` acts on `W` by the matrix of `e` in a frame. -/
theorem unitaryProdHom_mulVec_toLinearEquiv (F : SubBallFrame r W)
    (p : ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup ×
      ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))).isometryGroup)
    (x : Fin 1 ⊕ r → 𝕜) :
    (unitaryProdHom F.subBall_nonempty p : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ
        (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      F.toLinearEquiv ((F.isometryGroupEquiv p.1 : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
  rw [unitaryProdHom_mulVec_left, toLinearEquiv_isometryGroupEquiv_mulVec]

/-- An element of `U(1, r)` is determined by its action on `W` in a frame. -/
private theorem mk_eq_mk_of_mulVec (F : SubBallFrame r W)
    {g g' : indefiniteUnitaryGroup (Fin 1) q 𝕜} {h h' : indefiniteUnitaryGroup (Fin 1) r 𝕜}
    (hgh : ∀ x, (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x))
    (hgh' : ∀ x, (g' : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      F.toLinearEquiv ((h' : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x))
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = g') :
    (h : ProjectiveIndefiniteUnitaryGroup (Fin 1) r 𝕜) = h' := by
  -- `g' = u g` for a unit scalar `u`, so `h' = u h`
  rw [eq_comm, QuotientGroup.eq_iff_div_mem, indefiniteUnitaryGroup.center_eq_range_scalarHom] at hg
  obtain ⟨u, hu⟩ := hg
  rw [eq_div_iff_mul_eq'] at hu
  rw [eq_comm, QuotientGroup.eq_iff_div_mem, indefiniteUnitaryGroup.center_eq_range_scalarHom]
  refine ⟨u, ?_⟩
  rw [eq_div_iff_mul_eq']
  refine unitaryGroupOf.ext (Matrix.mulVec_injective (funext fun x ↦ ?_))
  refine F.toLinearEquiv.injective (Subtype.ext ?_)
  rw [← hgh', ← hu, unitaryGroupOf.val_scalarHom_mul, unitaryGroupOf.val_scalarHom_mul,
    smul_mulVec, smul_mulVec, map_smul, Submodule.coe_smul, hgh]

private theorem exists_restriction (F : SubBallFrame r W)
    (γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)) :
    ∃ (h : indefiniteUnitaryGroup (Fin 1) r 𝕜) (g : indefiniteUnitaryGroup (Fin 1) q 𝕜),
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = γ ∧
        ∀ x, (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
          F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (stabilizer_subBall_eq_map F.subBall_nonempty).le γ.property
  exact ⟨_, _, hp, F.unitaryProdHom_mulVec_toLinearEquiv p⟩

/-! ### The restriction homomorphism -/

/-- **The restriction homomorphism** from the stabilizer of the sub-ball of `W` in `PU(1, q)` to
`PU(1, r)`, for a frame `F` of `W` indexed by `r`. It sends the class of `g ∈ U(1, q)`, where
`g W = W`, to the class of the matrix of the restriction of `g` to `W` in the frame
(`TauCeti.SubBallFrame.restriction_eq_mk_of_mulVec`). -/
noncomputable def restriction (F : SubBallFrame r W) :
    MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W) →*
      ProjectiveIndefiniteUnitaryGroup (Fin 1) r 𝕜 :=
  MonoidHom.mk' (fun γ ↦ ((F.exists_restriction γ).choose : indefiniteUnitaryGroup (Fin 1) r 𝕜))
    fun γ δ ↦ by
      obtain ⟨g, hg, h⟩ := (F.exists_restriction γ).choose_spec
      obtain ⟨g', hg', h'⟩ := (F.exists_restriction δ).choose_spec
      obtain ⟨g'', hg'', h''⟩ := (F.exists_restriction (γ * δ)).choose_spec
      rw [← QuotientGroup.mk_mul]
      refine F.mk_eq_mk_of_mulVec h'' (g' := g * g') (fun x ↦ ?_) ?_
      · rw [coe_subgroup_mul_mulVec, h', h, coe_subgroup_mul_mulVec]
      · rw [hg'', QuotientGroup.mk_mul, hg, hg', Subgroup.coe_mul]

/-- **The value of the restriction homomorphism**: if `h ∈ U(1, r)` is the matrix of the action of
`g ∈ U(1, q)` on `W` in the frame, the restriction of the class of `g` is the class of `h`. -/
theorem restriction_eq_mk_of_mulVec (F : SubBallFrame r W)
    {γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)}
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} {h : indefiniteUnitaryGroup (Fin 1) r 𝕜}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = γ)
    (hgh : ∀ x, (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x)) :
    F.restriction γ = h := by
  obtain ⟨g', hg', h'⟩ := (F.exists_restriction γ).choose_spec
  exact F.mk_eq_mk_of_mulVec h' hgh (hg'.trans hg.symm)

/-- **Representatives of an element of the stabilizer and of its restriction**: every `γ` in the
stabilizer of the sub-ball is the class of some `g ∈ U(1, q)` which acts on `W` in the frame by a
matrix `h ∈ U(1, r)`, and the restriction of `γ` is the class of `h`. -/
theorem exists_restriction_eq_mk (F : SubBallFrame r W)
    (γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)) :
    ∃ (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) (h : indefiniteUnitaryGroup (Fin 1) r 𝕜),
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = γ ∧ F.restriction γ = h ∧
        ∀ x, (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
          F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
  obtain ⟨h, g, hg, hgh⟩ := F.exists_restriction γ
  exact ⟨g, h, hg, F.restriction_eq_mk_of_mulVec hg hgh, hgh⟩

/-- The restriction of the class of a pair `(e, e')` of isometries of `W` and `Wᗮ` is the class of
the matrix of `e` in the frame. -/
@[simp]
theorem restriction_mk_unitaryProdHom (F : SubBallFrame r W)
    (p : ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W).isometryGroup ×
      ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))
        (W.orthogonalBilin (indefiniteForm (Fin 1) q 𝕜))).isometryGroup)
    (hp : (unitaryProdHom F.subBall_nonempty p :
      ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ MulAction.stabilizer _ (subBall W)) :
    F.restriction ⟨_, hp⟩ = F.isometryGroupEquiv p.1 :=
  F.restriction_eq_mk_of_mulVec rfl (F.unitaryProdHom_mulVec_toLinearEquiv p)

/-- **The restriction homomorphism is surjective.** -/
theorem restriction_surjective (F : SubBallFrame r W) : Function.Surjective F.restriction := by
  intro η
  induction η using QuotientGroup.induction_on with
  | H h =>
    have hmem : (unitaryProdHom F.subBall_nonempty (F.isometryGroupEquiv.symm h, 1) :
        ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ MulAction.stabilizer _ (subBall W) := by
      rw [stabilizer_subBall_eq_map F.subBall_nonempty]
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    exact ⟨⟨_, hmem⟩, by rw [restriction_mk_unitaryProdHom, MulEquiv.apply_symm_apply]⟩

/-- **The restriction homomorphism is the action on the sub-ball**, read on the unit ball of
`EuclideanSpace 𝕜 r` through the homeomorphism given by the frame. -/
@[simp]
theorem coe_homeomorphSubBall_restriction_smul (F : SubBallFrame r W)
    (γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W))
    (w : ball (0 : EuclideanSpace 𝕜 r) 1) :
    (F.homeomorphSubBall (F.restriction γ • w) : ball (0 : EuclideanSpace 𝕜 q) 1) =
      (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) •
        (F.homeomorphSubBall w : ball (0 : EuclideanSpace 𝕜 q) 1) := by
  obtain ⟨g, h, hg, hγ, hgh⟩ := F.exists_restriction_eq_mk γ
  rw [hγ, ← hg]
  exact F.coe_homeomorphSubBall_mk_smul_of_mulVec F hgh w

/-! ### Continuity -/

/-- **The restriction homomorphism is continuous.** -/
theorem continuous_restriction (F : SubBallFrame r W) : Continuous F.restriction := by
  let H : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :=
    MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)
  let π : indefiniteUnitaryGroup (Fin 1) q 𝕜 → ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 :=
    QuotientGroup.mk
  -- it suffices to prove continuity on the preimage of the stabilizer in `U(1, q)`
  have hπ : IsOpenQuotientMap (H.restrictPreimage π) :=
    QuotientGroup.isOpenQuotientMap_mk.restrictPreimage H
  refine hπ.isQuotientMap.continuous_iff.2 ?_
  have hex (g : π ⁻¹' H) : ∃ h : indefiniteUnitaryGroup (Fin 1) r 𝕜,
      ∀ x, (g.val : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
        F.toLinearEquiv ((h : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
    have hg := (mk_mem_stabilizer_subBall_iff F.subBall_nonempty).1 g.property
    rw [← mem_range_unitaryProdHom_iff F.subBall_nonempty] at hg
    obtain ⟨p, hp⟩ := hg
    exact ⟨F.isometryGroupEquiv p.1, hp ▸ F.unitaryProdHom_mulVec_toLinearEquiv p⟩
  choose h hh using hex
  have hr : F.restriction ∘ H.restrictPreimage π = QuotientGroup.mk ∘ h :=
    funext fun g ↦ F.restriction_eq_mk_of_mulVec rfl (hh g)
  rw [hr]
  refine QuotientGroup.continuous_mk.comp ?_
  -- the matrix of `g` on `W` is a continuous function of the matrix of `g`
  obtain ⟨ℓ, hℓ⟩ := (W.subtype ∘ₗ F.toLinearEquiv.toLinearMap).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp F.toLinearEquiv.injective))
  have hℓ' (x : Fin 1 ⊕ r → 𝕜) : ℓ (F.toLinearEquiv x) = x := LinearMap.congr_fun hℓ x
  rw [(unitaryGroupOf.isClosedEmbedding_val
    (isUnit_indefiniteDiagonal (p := Fin 1) (q := r) (R := 𝕜))).isInducing.continuous_iff]
  refine continuous_matrix fun i j ↦ ?_
  have hij (g : π ⁻¹' H) : (h g : GL (Fin 1 ⊕ r) 𝕜).val i j =
      ℓ ((g.val : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ
        (F.toLinearEquiv (Pi.single j 1) : Fin 1 ⊕ q → 𝕜)) i := by
    rw [hh, hℓ', mulVec_single_one, col_apply]
  refine ((continuous_apply i).comp (ℓ.continuous_of_finiteDimensional.comp ?_)).congr
    fun g ↦ (hij g).symm
  exact ((Units.continuous_val.comp continuous_subtypeVal).comp continuous_subtypeVal).matrix_mulVec
    continuous_const

/-! ### The kernel -/

/-- **The kernel of the restriction homomorphism is the pointwise stabilizer** of the sub-ball. -/
theorem mem_ker_restriction_iff (F : SubBallFrame r W)
    {γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)} :
    γ ∈ F.restriction.ker ↔
      ∀ v ∈ subBall W, (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • v = v := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h v hv
    obtain ⟨w, hw⟩ := F.homeomorphSubBall.surjective ⟨v, hv⟩
    have := F.coe_homeomorphSubBall_restriction_smul γ w
    rwa [h, one_smul, hw, eq_comm] at this
  · intro h
    refine FaithfulSMul.eq_of_smul_eq_smul (α := ball (0 : EuclideanSpace 𝕜 r) 1) fun w ↦ ?_
    rw [one_smul]
    refine F.homeomorphSubBall.injective (Subtype.ext ?_)
    rw [coe_homeomorphSubBall_restriction_smul, h _ (Subtype.property _)]

/-- **The kernel of the restriction homomorphism is the image of `U(1) × U(Wᗮ)`** in `PU(1, q)`,
where `U(1)`, the group of scalars of modulus `1`, acts on `W` by multiplication. -/
theorem map_ker_restriction (F : SubBallFrame r W) :
    F.restriction.ker.map (Subgroup.subtype _) =
      ((unitaryProdHom F.subBall_nonempty).comp
        ((LinearMap.normOneSubgroupToIsometryGroup
          ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W)).prodMap (MonoidHom.id _))).range.map
        (QuotientGroup.mk' _) := by
  ext γ
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := (stabilizer_subBall_eq_map F.subBall_nonempty).le γ.property
    have h := F.restriction_eq_mk_of_mulVec hp (F.unitaryProdHom_mulVec_toLinearEquiv p)
    rw [MonoidHom.mem_ker.1 hγ, eq_comm, QuotientGroup.eq_one_iff,
      indefiniteUnitaryGroup.center_eq_range_scalarHom] at h
    obtain ⟨u, hu⟩ := h
    have hc : Unitary.toUnits u ∈ normOneSubgroup (starRingEnd 𝕜) :=
      mem_normOneSubgroup.2 (Unitary.star_mul_self_of_mem u.property)
    refine ⟨_, ⟨(⟨_, hc⟩, p.2), rfl⟩, ?_⟩
    have hp1 : LinearMap.normOneSubgroupToIsometryGroup
        ((indefiniteForm (Fin 1) q 𝕜).domRestrict₁₂ W W) ⟨_, hc⟩ = p.1 := by
      refine Subtype.ext (LinearEquiv.ext fun x ↦ ?_)
      obtain ⟨x, rfl⟩ := F.toLinearEquiv.surjective x
      rw [← F.toLinearEquiv_isometryGroupEquiv_mulVec p.1, ← hu, unitaryGroupOf.val_scalarHom]
      simp
    rw [Subgroup.subtype_apply, ← hp]
    exact congrArg (fun e ↦ QuotientGroup.mk' _ (unitaryProdHom F.subBall_nonempty (e, p.2))) hp1
  · rintro ⟨_, ⟨⟨⟨c, hc⟩, e'⟩, rfl⟩, rfl⟩
    have hmem : (unitaryProdHom F.subBall_nonempty
        (LinearMap.normOneSubgroupToIsometryGroup _ ⟨c, hc⟩, e') :
          ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ MulAction.stabilizer _ (subBall W) :=
      (stabilizer_subBall_eq_map F.subBall_nonempty).ge ⟨_, ⟨_, rfl⟩, rfl⟩
    refine ⟨⟨_, hmem⟩, MonoidHom.mem_ker.2 ?_, rfl⟩
    -- a scalar on `W` has a scalar matrix in the frame
    rw [restriction_mk_unitaryProdHom, QuotientGroup.eq_one_iff,
      indefiniteUnitaryGroup.center_eq_range_scalarHom]
    refine ⟨⟨c, Unitary.mem_iff_star_mul_self.2 (mem_normOneSubgroup.1 hc)⟩,
      unitaryGroupOf.ext (Matrix.mulVec_injective (funext fun x ↦ F.toLinearEquiv.injective ?_))⟩
    rw [toLinearEquiv_isometryGroupEquiv_mulVec, unitaryGroupOf.val_scalarHom]
    simp

/-- **The kernel of the restriction homomorphism is compact.** -/
theorem isCompact_ker_restriction (F : SubBallFrame r W) :
    IsCompact (F.restriction.ker : Set (MulAction.stabilizer
      (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W))) := by
  rw [Subtype.isCompact_iff]
  obtain ⟨v₀, hv₀⟩ := F.subBall_nonempty
  have h : ((↑) : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W) →
      ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) '' F.restriction.ker =
        fixingSubgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W) := by
    ext γ
    rw [SetLike.mem_coe, mem_fixingSubgroup_iff]
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact F.mem_ker_restriction_iff.1 hγ
    · intro hγ
      exact ⟨⟨γ, MulAction.fixingSubgroup_le_stabilizer _ _ ((mem_fixingSubgroup_iff _).2 hγ)⟩,
        F.mem_ker_restriction_iff.2 hγ, rfl⟩
  rw [h]
  exact (ProjectiveIndefiniteUnitaryGroup.isCompact_stabilizer_ball v₀).of_isClosed_subset
    (isClosed_fixingSubgroup_of_isClosed_stabilizer fun v _ ↦
      (ProjectiveIndefiniteUnitaryGroup.isCompact_stabilizer_ball v).isClosed)
    fun _ hγ ↦ (mem_fixingSubgroup_iff _).1 hγ v₀ hv₀

/-- For a subspace of dimension `1`, with sub-ball a point, the restriction homomorphism is
trivial. -/
theorem ker_restriction_eq_top [IsEmpty r] (F : SubBallFrame r W) : F.restriction.ker = ⊤ := by
  refine (eq_top_iff).2 fun γ _ ↦ MonoidHom.mem_ker.2 ?_
  exact FaithfulSMul.eq_of_smul_eq_smul (α := ball (0 : EuclideanSpace 𝕜 r) 1)
    fun w ↦ Subtype.ext (Subsingleton.elim _ _)

/-! ### Conjugation and change of frame -/

/-- **Restriction and conjugation**: let `F` be a frame of `W` and `F'` a frame of `W'`, and suppose
that `g ∈ U(1, q)` acts from `W` to `W'` by the matrix `a ∈ U(1, r)` in these frames. If `γ'` is the
conjugate of `γ` by the class of `g`, the restriction of `γ'` is the conjugate by the class of `a`
of the restriction of `γ`. -/
theorem restriction_eq_conj_of_mulVec {W' : Submodule 𝕜 (Fin 1 ⊕ q → 𝕜)} (F : SubBallFrame r W)
    (F' : SubBallFrame r W') {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    {a : indefiniteUnitaryGroup (Fin 1) r 𝕜}
    (hga : ∀ x, (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ (F.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
      F'.toLinearEquiv ((a : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x))
    {γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W)}
    {γ' : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W')}
    (hγ : (γ' : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      g * γ * (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)⁻¹) :
    F'.restriction γ' = a * F.restriction γ *
      (a : ProjectiveIndefiniteUnitaryGroup (Fin 1) r 𝕜)⁻¹ := by
  obtain ⟨k, h, hk, hγh, hkh⟩ := F.exists_restriction_eq_mk γ
  rw [hγh, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]
  refine F'.restriction_eq_mk_of_mulVec (g := g * k * g⁻¹) ?_ fun x ↦ ?_
  · rw [hγ, ← hk, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  -- `g⁻¹` acts from `W'` to `W` by the matrix `a⁻¹`
  have hga' : ((g⁻¹ : indefiniteUnitaryGroup (Fin 1) q 𝕜) : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ
      (F'.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) =
        F.toLinearEquiv (((a⁻¹ : indefiniteUnitaryGroup (Fin 1) r 𝕜) :
          GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) := by
    have h1 : (F'.toLinearEquiv x : Fin 1 ⊕ q → 𝕜) = (g : GL (Fin 1 ⊕ q) 𝕜).val *ᵥ
        (F.toLinearEquiv (((a⁻¹ : indefiniteUnitaryGroup (Fin 1) r 𝕜) :
          GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) : Fin 1 ⊕ q → 𝕜) := by
      rw [hga, Subgroup.coe_inv, mulVec_inv_mulVec]
    rw [h1, Subgroup.coe_inv, inv_mulVec_mulVec]
  simp only [coe_subgroup_mul_mulVec, hga', hkh, hga]

/-- **Compatibility of restriction with conjugation**: for `g ∈ U(1, q)`, the restriction of
`[g] γ [g]⁻¹` to the sub-ball of `g W`, in the image under `g` of a frame of `W`, is the restriction
of `γ` to the sub-ball of `W`. -/
theorem restriction_smul_conj (F : SubBallFrame r W) (g : indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (γ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (subBall W))
    (hγ : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) * γ *
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)⁻¹ ∈
        MulAction.stabilizer _ (subBall ((g : GL (Fin 1 ⊕ q) 𝕜) • W))) :
    (F.smul g).restriction ⟨_, hγ⟩ = F.restriction γ := by
  have h := F.restriction_eq_conj_of_mulVec (F.smul g) (g := g) (a := 1)
    (fun x ↦ by simp) (γ := γ) (γ' := ⟨_, hγ⟩) rfl
  simpa using h

/-- **Change of frame**: the restriction homomorphisms of two frames of `W` are conjugate in
`PU(1, r)`. -/
theorem exists_restriction_eq_conj (F F' : SubBallFrame r W) :
    ∃ α : ProjectiveIndefiniteUnitaryGroup (Fin 1) r 𝕜,
      ∀ γ, F'.restriction γ = α * F.restriction γ * α⁻¹ := by
  let a : indefiniteUnitaryGroup (Fin 1) r 𝕜 :=
    (unitaryGroupOf.equivIsometryGroup (indefiniteDiagonal (Fin 1) r 𝕜)).symm
      ⟨F.toLinearEquiv.trans F'.toLinearEquiv.symm, LinearMap.mem_isometryGroup_iff.2 fun x y ↦ by
        rw [← F'.indefiniteForm_toLinearEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          F.indefiniteForm_toLinearEquiv]⟩
  have ha (x : Fin 1 ⊕ r → 𝕜) : F'.toLinearEquiv ((a : GL (Fin 1 ⊕ r) 𝕜).val *ᵥ x) =
      F.toLinearEquiv x := by
    rw [← unitaryGroupOf.equivIsometryGroup_apply, MulEquiv.apply_symm_apply,
      LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact ⟨a, fun γ ↦ F.restriction_eq_conj_of_mulVec F' (g := 1) (fun x ↦ by simp [ha]) (by simp)⟩

end SubBallFrame

/-- **The stabilizer of a sub-ball `S` of dimension `m` maps onto `PU(1, m)`** by a continuous
homomorphism `ρ` with compact kernel, the pointwise stabilizer of the sub-ball. This `ρ` is the
restriction homomorphism: for a homeomorphism `e` of the unit ball of dimension `m` with `S`, it is
the action of the stabilizer on `S`. -/
theorem IsSubBall.exists_continuous_surjective_isCompact_ker {m : ℕ}
    {S : Set (ball (0 : EuclideanSpace 𝕜 q) 1)} (hS : IsSubBall m S) :
    ∃ (ρ : MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) S →*
        ProjectiveIndefiniteUnitaryGroup (Fin 1) (Fin m) 𝕜)
      (e : ball (0 : EuclideanSpace 𝕜 (Fin m)) 1 ≃ₜ S),
      (∀ γ w, (e (ρ γ • w) : ball (0 : EuclideanSpace 𝕜 q) 1) =
        (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) •
          (e w : ball (0 : EuclideanSpace 𝕜 q) 1)) ∧
      Continuous ρ ∧ Function.Surjective ρ ∧
        IsCompact (ρ.ker : Set (MulAction.stabilizer
          (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) S)) ∧
        ∀ γ, γ ∈ ρ.ker ↔
          ∀ v ∈ S, (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • v = v := by
  obtain ⟨hne, W, hW, rfl⟩ := isSubBall_iff.1 hS
  obtain ⟨F⟩ := nonempty_subBallFrame_iff.2
    (hasSignature_domRestrict₁₂_indefiniteForm_one_iff.2 ⟨hne, hW⟩)
  exact ⟨F.restriction, F.homeomorphSubBall, F.coe_homeomorphSubBall_restriction_smul,
    F.continuous_restriction, F.restriction_surjective, F.isCompact_ker_restriction,
    fun _ ↦ F.mem_ker_restriction_iff⟩

end TauCeti
