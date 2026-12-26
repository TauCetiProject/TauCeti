/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Boost
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Projective
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The unit ball as a homogeneous space of `U(1, q)` and `PU(1, q)`

Over `ℝ` or `ℂ` (any `RCLike` field `𝕜`), the group `U(1, q)` acts on the unit ball of
`EuclideanSpace 𝕜 q` by the fractional linear maps `ballMap`, transitively on the open ball and
with the block-diagonal subgroup `U(1) × U(q)` as the stabilizer of the centre
(`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball`), and the action is jointly continuous
(`TauCeti.Matrix.indefiniteUnitaryGroup.continuous_ballHomeomorph_uncurry`). This file proves that
the orbit map of the centre is a homeomorphism of
`U(1, q) ⧸ (U(1) × U(q))` with the open ball: its inverse is the class of the continuous section
`w ↦ boost ((1 - ‖w‖²)^(-1/2) • w)` (`TauCeti.Matrix.indefiniteUnitaryGroup.ballSection`).

It then passes to `G = PU(1, q)`, which acts faithfully on the open ball
(`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.instMulActionBall`). The stabilizer `K` of the
centre is compact and isomorphic to `U(q)` by `D ↦ [diag(1, D)]`, acting on the ball by the
standard representation; the orbit map is a homeomorphism `G ⧸ K ≃ₜ ball`; and for a unit vector `v`
every element of `G` is a product `k₁ * [exp (t Y_v)] * k₂` with `k₁, k₂ ∈ K` and `t ≥ 0`, where
`tanh t` is the norm of the image of the centre.

## Main definitions

* `TauCeti.Matrix.indefiniteUnitaryGroup.origin`: the centre of the open unit ball.
* `TauCeti.Matrix.indefiniteUnitaryGroup.ballSection`: the section `w ↦ g_w` of the orbit map
  `g ↦ g · 0` of `U(1, q)` on the open unit ball.
* `TauCeti.Matrix.indefiniteUnitaryGroup.quotientHomeomorphBall`: the homeomorphism of
  `U(1, q) ⧸ (U(1) × U(q))` with the open unit ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.originStabilizer`: the stabilizer `K` of the
  centre.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.unitaryGroupEquivOriginStabilizer`: the
  isomorphism of topological groups `U(q) ≃ₜ* K`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.quotientHomeomorphBall`: the homeomorphism of
  `PU(1, q) ⧸ K` with the open unit ball.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.continuous_ballSection` and
  `TauCeti.Matrix.indefiniteUnitaryGroup.ballHomeomorph_ballSection`: `w ↦ g_w` is continuous and
  `g_w · 0 = w`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.isCompact_stabilizer_ball`: the stabilizers of
  the points of the ball in `PU(1, q)` are compact.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.exists_eq_mul_boost_mul` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.norm_smul_origin_eq_tanh_abs`: the
  Cartan decomposition of `PU(1, q)` and its parameter.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric Set Topology
open Matrix.GeneralLinearGroup

namespace TauCeti.Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

namespace indefiniteUnitaryGroup

/-! ### `U(1, q) / (U(1) × U(q))` -/

omit [DecidableEq q] in
/-- The centre of the open unit ball. -/
def origin : ball (0 : EuclideanSpace 𝕜 q) 1 := ⟨0, mem_ball_self one_pos⟩

omit [DecidableEq q] in
/-- The centre of the open unit ball is the zero vector. -/
@[simp]
theorem coe_origin : ((origin : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q) = 0 :=
  (rfl)

/-- **The section `w ↦ g_w` of the orbit map** `g ↦ g · 0` of `U(1, q)` on the open unit ball:
`g_w` is the boost of parameter `(1 - ‖w‖²)^(-1/2) • w`. It is continuous
(`continuous_ballSection`) and `g_w · 0 = w` (`ballHomeomorph_ballSection`). -/
noncomputable def ballSection (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    indefiniteUnitaryGroup (Fin 1) q 𝕜 :=
  boost (((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))⁻¹ : 𝕜) • (w : EuclideanSpace 𝕜 q))

/-- The section of the orbit map as a boost. -/
theorem ballSection_def (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballSection w =
      boost (((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))⁻¹ : 𝕜) • (w : EuclideanSpace 𝕜 q)) :=
  (rfl)

/-- The section of the orbit map takes the value `1` at the centre. -/
@[simp]
theorem ballSection_origin :
    ballSection (origin : ball (0 : EuclideanSpace 𝕜 q) 1) = 1 := by
  rw [ballSection_def, coe_origin, smul_zero, boost_zero]

/-- The section of the orbit map is continuous. -/
@[fun_prop, continuity]
theorem continuous_ballSection :
    Continuous (ballSection : ball (0 : EuclideanSpace 𝕜 q) 1 → _) := by
  have h : Continuous fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      ((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2) : ℝ) : 𝕜)⁻¹ := by
    refine (RCLike.continuous_ofReal.comp (by fun_prop : Continuous
      fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦ √(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))).inv₀
        fun w ↦ RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
    nlinarith [norm_nonneg (w : EuclideanSpace 𝕜 q), mem_ball_zero_iff.1 w.property]
  exact continuous_boost.comp (h.smul continuous_subtypeVal)

/-- The matrix `g_w` moves the origin to `w`. -/
@[simp]
theorem ballMap_ballSection_zero (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballMap (ballSection w : GL (Fin 1 ⊕ q) 𝕜) 0 = w :=
  ballMap_boost_smul_zero (mem_ball_zero_iff.1 w.property)

/-- `ballSection` is a section of the orbit map of the centre: `g_w · 0 = w`. -/
@[simp]
theorem ballHomeomorph_ballSection (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballHomeomorph 𝕜 q (ballSection w) origin = w :=
  Subtype.ext ((coe_ballHomeomorph_apply _ _).trans (ballMap_ballSection_zero w))

private theorem ballHomeomorph_origin_eq_origin_iff {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    ballHomeomorph 𝕜 q g origin = origin ↔ g ∈ (fromBlocksHom (Fin 1) q 𝕜).range := by
  rw [← ballMap_zero_eq_zero_iff, Subtype.ext_iff, coe_ballHomeomorph_apply, coe_origin]

private theorem ballHomeomorph_origin_eq_iff (g h : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ballHomeomorph 𝕜 q h origin = ballHomeomorph 𝕜 q g origin ↔
      g⁻¹ * h ∈ (fromBlocksHom (Fin 1) q 𝕜).range := by
  rw [← ballHomeomorph_origin_eq_origin_iff, map_mul, map_inv, Homeomorph.mul_apply,
    Homeomorph.inv_apply, Homeomorph.symm_apply_eq]

private theorem isQuotientMap_ballHomeomorph_origin :
    IsQuotientMap fun g : indefiniteUnitaryGroup (Fin 1) q 𝕜 ↦ ballHomeomorph 𝕜 q g origin :=
  .of_inverse continuous_ballSection
    (continuous_ballHomeomorph_uncurry.comp (continuous_id.prodMk continuous_const))
    ballHomeomorph_ballSection

variable (𝕜 q) in
/-- **The unit ball is `U(1, q) / (U(1) × U(q))`**: the orbit map `g ↦ g · 0` induces a
homeomorphism from the quotient of `U(1, q)` by the block-diagonal subgroup onto the open unit
ball of `EuclideanSpace 𝕜 q`. -/
noncomputable def quotientHomeomorphBall :
    indefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ (fromBlocksHom (Fin 1) q 𝕜).range ≃ₜ
      ball (0 : EuclideanSpace 𝕜 q) 1 :=
  isQuotientMap_ballHomeomorph_origin.quotientGroupHomeomorph ballHomeomorph_origin_eq_iff

/-- The homeomorphism `quotientHomeomorphBall` is induced by the orbit map of the origin. -/
@[simp]
theorem quotientHomeomorphBall_mk (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    quotientHomeomorphBall 𝕜 q g = ballHomeomorph 𝕜 q g origin :=
  isQuotientMap_ballHomeomorph_origin.quotientGroupHomeomorph_mk _ g

/-- The inverse of `quotientHomeomorphBall` is the class of the section `ballSection`. -/
@[simp]
theorem quotientHomeomorphBall_symm_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (quotientHomeomorphBall 𝕜 q).symm w = (ballSection w : indefiniteUnitaryGroup (Fin 1) q 𝕜) := by
  rw [Homeomorph.symm_apply_eq, quotientHomeomorphBall_mk, ballHomeomorph_ballSection]

/-- `quotientHomeomorphBall` is equivariant for the action of `U(1, q)`. -/
theorem quotientHomeomorphBall_smul (g : indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (x : indefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ (fromBlocksHom (Fin 1) q 𝕜).range) :
    quotientHomeomorphBall 𝕜 q (g • x) = ballHomeomorph 𝕜 q g (quotientHomeomorphBall 𝕜 q x) := by
  induction x using QuotientGroup.induction_on with
  | H h =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientHomeomorphBall_mk,
      quotientHomeomorphBall_mk, map_mul, Homeomorph.mul_apply]

end indefiniteUnitaryGroup

namespace ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup

/-! ### The stabilizer of the origin -/

variable (𝕜 q) in
/-- **The stabilizer `K` of the centre of the ball** in `PU(1, q)`. It is an abbreviation, so that
the lemmas about `MulAction.stabilizer` apply to it. It is the image of `U(1) × U(q)`
(`originStabilizer_eq_map`) and compact (`isCompact_originStabilizer`). -/
noncomputable abbrev originStabilizer : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :=
  MulAction.stabilizer _ (origin : ball (0 : EuclideanSpace 𝕜 q) 1)

/-- The class of `g ∈ U(1, q)` fixes the centre of the ball exactly when `g` is block diagonal. -/
@[simp]
theorem mk_smul_origin_eq_origin_iff {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) •
      (origin : ball (0 : EuclideanSpace 𝕜 q) 1) = origin ↔
        g ∈ (fromBlocksHom (Fin 1) q 𝕜).range := by
  rw [smul_ball_def, ballHomeomorph_mk, ballHomeomorph_origin_eq_origin_iff]

/-- The class of `g ∈ U(1, q)` lies in `K` exactly when `g` is block diagonal. -/
theorem mk_mem_originStabilizer_iff {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ originStabilizer 𝕜 q ↔
      g ∈ (fromBlocksHom (Fin 1) q 𝕜).range :=
  MulAction.mem_stabilizer_iff.trans mk_smul_origin_eq_origin_iff

/-- `K` is the image of the block-diagonal subgroup `U(1) × U(q)` of `U(1, q)`. -/
theorem originStabilizer_eq_map :
    originStabilizer 𝕜 q = (fromBlocksHom (Fin 1) q 𝕜).range.map (QuotientGroup.mk' _) := by
  ext γ
  induction γ using QuotientGroup.induction_on with
  | H g =>
    refine ⟨fun h ↦ ⟨g, mk_mem_originStabilizer_iff.1 h, rfl⟩, ?_⟩
    rintro ⟨h, hh, hgh⟩
    rw [← hgh]
    exact mk_mem_originStabilizer_iff.2 hh

/-- `K` is compact. -/
theorem isCompact_originStabilizer :
    IsCompact (originStabilizer 𝕜 q : Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) := by
  rw [originStabilizer_eq_map, Subgroup.coe_map]
  exact (isCompact_range_fromBlocksHom).image QuotientGroup.continuous_mk

/-- **The stabilizers of the points of the open unit ball are compact.** -/
theorem isCompact_stabilizer_ball (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    IsCompact (MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) w :
      Set (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) := by
  obtain ⟨σ, rfl⟩ :=
    MulAction.exists_smul_eq (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) origin w
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.coe_map]
  exact (isCompact_originStabilizer (𝕜 := 𝕜) (q := q)).image
    ((IsTopologicalGroup.continuous_conj σ).congr fun τ ↦ (MulAut.conj_apply σ τ).symm)

/-- The class of `diag(a, D)` in `PU(1, q)` is the class of `diag(1, a⁻¹ D)`. -/
theorem mk_fromBlocksHom (a : unitaryGroup (Fin 1) 𝕜) (D : unitaryGroup q 𝕜) :
    (fromBlocksHom (Fin 1) q 𝕜 (a, D) : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      fromBlocksHom (Fin 1) q 𝕜 (1, UnitaryGroup.starSMulHom q 𝕜
        (⟨(a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0, UnitaryGroup.apply_zero_zero_mem_unitary a⟩, D)) := by
  have hu := UnitaryGroup.apply_zero_zero_mem_unitary a
  have ha := Unitary.star_mul_self_of_mem hu
  let u : unitary 𝕜 := ⟨(a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0, hu⟩
  refine Eq.symm (QuotientGroup.eq.2 ?_)
  rw [center_eq_range_scalarHom]
  refine ⟨u, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  refine unitaryGroupOf.ext ?_
  rw [val_mul, val_fromBlocksHom, val_fromBlocksHom, unitaryGroupOf.val_scalarHom]
  ext (i | i) (j | j)
  · simp [u, Fin.fin_one_eq_zero]
  · simp [u]
  · simp [u]
  · simp only [scalar_apply, mul_diagonal, fromBlocks_apply₂₂, UnitaryGroup.starSMulHom_apply,
      Submonoid.coe_mul, UnitaryGroup.coe_scalarHom, diagonal_mul, Unitary.coe_star, u]
    linear_combination (D : Matrix q q 𝕜) i j * ha

variable (𝕜 q) in
/-- The homomorphism `D ↦ [diag(1, D)]` from `U(q)` to `K`. -/
private noncomputable def unitaryGroupHom : unitaryGroup q 𝕜 →* originStabilizer 𝕜 q :=
  ((QuotientGroup.mk' _).comp ((fromBlocksHom (Fin 1) q 𝕜).comp (.inr _ _))).codRestrict _
    fun D ↦ mk_mem_originStabilizer_iff.2 ⟨(1, D), rfl⟩

private theorem coe_unitaryGroupHom (D : unitaryGroup q 𝕜) :
    (unitaryGroupHom 𝕜 q D : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      fromBlocksHom (Fin 1) q 𝕜 (1, D) :=
  rfl

private theorem bijective_unitaryGroupHom : Function.Bijective (unitaryGroupHom 𝕜 q) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro D hD
    have h : (fromBlocksHom (Fin 1) q 𝕜 (1, D) :
        ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = 1 :=
      (coe_unitaryGroupHom D).symm.trans (congrArg Subtype.val hD)
    rw [QuotientGroup.eq_one_iff, center_eq_range_scalarHom] at h
    obtain ⟨u, hu⟩ := h
    have h' := congrArg (fun g : indefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
      ((g : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜)) hu
    simp only [unitaryGroupOf.val_scalarHom, val_fromBlocksHom] at h'
    have h0 : (u : 𝕜) = 1 := by simpa using congrFun (congrFun h' (.inl 0)) (.inl 0)
    refine UnitaryGroup.ext _ _ fun i j ↦ ?_
    simpa [h0, Matrix.one_apply] using (congrFun (congrFun h' (.inr i)) (.inr j)).symm
  · rintro ⟨γ, hγ⟩
    induction γ using QuotientGroup.induction_on with
    | H g =>
      obtain ⟨⟨a, D⟩, rfl⟩ := mk_mem_originStabilizer_iff.1 hγ
      exact ⟨_, Subtype.ext ((coe_unitaryGroupHom _).trans (mk_fromBlocksHom a D).symm)⟩

private theorem continuous_unitaryGroupHom : Continuous (unitaryGroupHom 𝕜 q) :=
  continuous_induced_rng.2 ((QuotientGroup.continuous_mk.comp ((continuous_fromBlocksHom).comp
    (continuous_const.prodMk continuous_id))).congr fun D ↦ (coe_unitaryGroupHom D).symm)

variable (𝕜 q) in
/-- **`K` is isomorphic to `U(q)`** as a topological group, by `D ↦ [diag(1, D)]`; the class
`[diag(1, D)]` acts on the ball by the unitary map `D`. -/
noncomputable def unitaryGroupEquivOriginStabilizer :
    unitaryGroup q 𝕜 ≃ₜ* originStabilizer 𝕜 q :=
  .ofBijectiveOfCompact (unitaryGroupHom 𝕜 q) continuous_unitaryGroupHom bijective_unitaryGroupHom

/-- The isomorphism `U(q) ≃ K` sends `D` to the class of `diag(1, D)`. -/
@[simp]
theorem coe_unitaryGroupEquivOriginStabilizer (D : unitaryGroup q 𝕜) :
    (unitaryGroupEquivOriginStabilizer 𝕜 q D :
      ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = fromBlocksHom (Fin 1) q 𝕜 (1, D) := by
  rw [unitaryGroupEquivOriginStabilizer, ContinuousMulEquiv.coe_ofBijectiveOfCompact,
    coe_unitaryGroupHom]

/-- The inverse of the isomorphism `U(q) ≃ K` sends the class of `diag(a, D)` to `a⁻¹ D`. -/
@[simp]
theorem unitaryGroupEquivOriginStabilizer_symm_mk_fromBlocksHom
    (a : unitaryGroup (Fin 1) 𝕜) (D : unitaryGroup q 𝕜)
    (h : (fromBlocksHom (Fin 1) q 𝕜 (a, D) : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈
      originStabilizer 𝕜 q) :
    (unitaryGroupEquivOriginStabilizer 𝕜 q).symm ⟨_, h⟩ = UnitaryGroup.starSMulHom q 𝕜
      (⟨(a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0, UnitaryGroup.apply_zero_zero_mem_unitary a⟩, D) := by
  rw [ContinuousMulEquiv.symm_apply_eq]
  exact Subtype.ext ((mk_fromBlocksHom a D).trans (coe_unitaryGroupEquivOriginStabilizer _).symm)

/-- `K` acts on the ball through `U(q)` by its standard representation. -/
@[simp]
theorem coe_unitaryGroupEquivOriginStabilizer_smul (D : unitaryGroup q 𝕜)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ((unitaryGroupEquivOriginStabilizer 𝕜 q D • w : ball (0 : EuclideanSpace 𝕜 q) 1) :
      EuclideanSpace 𝕜 q) =
        WithLp.toLp 2 ((D : Matrix q q 𝕜) *ᵥ (w : EuclideanSpace 𝕜 q).ofLp) := by
  rw [Subgroup.smul_def, coe_unitaryGroupEquivOriginStabilizer, coe_mk_smul_ball,
    ballMap_fromBlocksHom]
  simp

/-! ### `PU(1, q) / K` and the Cartan decomposition -/

/-- The class of `g_w` moves the centre of the ball to `w`. -/
@[simp]
theorem mk_ballSection_smul_origin (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (ballSection w : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • origin = w := by
  rw [smul_ball_def, ballHomeomorph_mk, ballHomeomorph_ballSection]

private theorem isQuotientMap_smul_origin :
    IsQuotientMap fun γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ↦
      γ • (origin : ball (0 : EuclideanSpace 𝕜 q) 1) :=
  .of_inverse (QuotientGroup.continuous_mk.comp continuous_ballSection)
    (continuous_id.smul continuous_const) mk_ballSection_smul_origin

variable (𝕜 q) in
/-- **The unit ball is `PU(1, q) / K`**: the orbit map `γ ↦ γ · 0` induces a homeomorphism from the
quotient of `PU(1, q)` by the stabilizer `K` of the centre onto the open unit ball. -/
noncomputable def quotientHomeomorphBall :
    ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ originStabilizer 𝕜 q ≃ₜ
      ball (0 : EuclideanSpace 𝕜 q) 1 :=
  isQuotientMap_smul_origin.quotientGroupHomeomorph fun γ δ ↦ by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

/-- The homeomorphism `quotientHomeomorphBall` is induced by the orbit map of the origin. -/
@[simp]
theorem quotientHomeomorphBall_mk (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    quotientHomeomorphBall 𝕜 q γ = γ • origin :=
  isQuotientMap_smul_origin.quotientGroupHomeomorph_mk _ γ

/-- The inverse of `quotientHomeomorphBall` is the class of the section `ballSection`. -/
@[simp]
theorem quotientHomeomorphBall_symm_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (quotientHomeomorphBall 𝕜 q).symm w =
      (ballSection w : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) := by
  rw [Homeomorph.symm_apply_eq, quotientHomeomorphBall_mk, mk_ballSection_smul_origin]

/-- `quotientHomeomorphBall` is equivariant for the action of `PU(1, q)`. -/
theorem quotientHomeomorphBall_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (x : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ originStabilizer 𝕜 q) :
    quotientHomeomorphBall 𝕜 q (γ • x) = γ • quotientHomeomorphBall 𝕜 q x := by
  induction x using QuotientGroup.induction_on with
  | H δ =>
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, quotientHomeomorphBall_mk,
      quotientHomeomorphBall_mk, mul_smul]

/-- **The Cartan decomposition of `PU(1, q)`.** Let `v` be a unit vector. Every element of
`PU(1, q)` is a product `k₁ * [exp (t Y_v)] * k₂` with `k₁, k₂ ∈ K` and `t ≥ 0`, where `exp (t Y_v)`
is the boost of parameter `sinh t • v`. -/
theorem exists_eq_mul_boost_mul {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1)
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ∃ k₁ ∈ originStabilizer 𝕜 q, ∃ k₂ ∈ originStabilizer 𝕜 q, ∃ t : ℝ, 0 ≤ t ∧
      γ = k₁ * (boost ((Real.sinh t : 𝕜) • v) : indefiniteUnitaryGroup (Fin 1) q 𝕜) * k₂ := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨k₁, k₂, t, ht, rfl⟩ := exists_eq_fromBlocksHom_mul_boost_mul hv g
    exact ⟨_, mk_mem_originStabilizer_iff.2 ⟨k₁, rfl⟩, _, mk_mem_originStabilizer_iff.2 ⟨k₂, rfl⟩,
      t, ht, rfl⟩

/-- **The parameter of the Cartan decomposition of `PU(1, q)`**: if `γ = k₁ * [exp (t Y_v)] * k₂`
with `k₁, k₂ ∈ K`, then `tanh |t| = ‖γ · 0‖`. In particular `|t|` is determined by `γ`. -/
theorem norm_smul_origin_eq_tanh_abs {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1)
    {k₁ k₂ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} (hk₁ : k₁ ∈ originStabilizer 𝕜 q)
    (hk₂ : k₂ ∈ originStabilizer 𝕜 q) (t : ℝ) :
    ‖(((k₁ * (boost ((Real.sinh t : 𝕜) • v) : indefiniteUnitaryGroup (Fin 1) q 𝕜) * k₂) •
        origin : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q)‖ = Real.tanh |t| := by
  induction k₁ using QuotientGroup.induction_on with
  | H g₁ =>
  induction k₂ using QuotientGroup.induction_on with
  | H g₂ =>
  obtain ⟨x₁, rfl⟩ := mk_mem_originStabilizer_iff.1 hk₁
  obtain ⟨x₂, rfl⟩ := mk_mem_originStabilizer_iff.1 hk₂
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, coe_mk_smul_ball, coe_origin]
  exact norm_ballMap_zero_eq_tanh_abs hv rfl

end ProjectiveIndefiniteUnitaryGroup

end TauCeti.Matrix
