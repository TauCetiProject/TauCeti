/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Boost
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Projective

/-!
# The unit ball as a homogeneous space of `U(1, q)` and `PU(1, q)`

Over `ℝ` or `ℂ` (any `RCLike` field `𝕜`), the group `U(1, q)` acts on the unit ball of
`EuclideanSpace 𝕜 q` by the fractional linear maps `ballMap`, transitively on the open ball and
with the block-diagonal subgroup `U(1) × U(q)` as the stabilizer of the centre
(`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball`). This file proves that the action is jointly
continuous and that the orbit map of the centre is a homeomorphism of
`U(1, q) ⧸ (U(1) × U(q))` with the open ball: its inverse is the class of the continuous section
`w ↦ boost ((1 - ‖w‖²)^(-1/2) • w)`.

It then passes to `G = PU(1, q)`, which acts faithfully on the ball. The stabilizer `K` of the
centre is compact and isomorphic to `U(q)` by `D ↦ [diag(1, D)]`, acting on the ball by the
standard representation; the orbit map is a homeomorphism `G ⧸ K ≃ₜ ball`; and for a unit vector `v`
every element of `G` is a product `k₁ * [exp (t Y_v)] * k₂` with `k₁, k₂ ∈ K` and `t ≥ 0`, where
`tanh t` is the norm of the image of the centre.

## Main definitions

* `TauCeti.Matrix.indefiniteUnitaryGroup.quotientHomeomorphBall`: the homeomorphism of
  `U(1, q) ⧸ (U(1) × U(q))` with the open unit ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.ballHomeomorph`: the action of `PU(1, q)` on the
  open unit ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.originStabilizer`: the stabilizer `K` of the
  centre.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.unitaryGroupEquivOriginStabilizer`: the
  isomorphism of topological groups `U(q) ≃ₜ* K`.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.quotientHomeomorphBall`: the homeomorphism of
  `PU(1, q) ⧸ K` with the open unit ball.

## Main results

* `TauCeti.Matrix.indefiniteUnitaryGroup.continuous_ballMap_uncurry_closedBall`: the action on the
  closed ball is jointly continuous.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.ballHomeomorph_injective`: the action of
  `PU(1, q)` is faithful.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.exists_eq_mul_boost_mul` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.norm_ballHomeomorph_zero_eq_tanh_abs`: the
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

/-- If `K` is the subgroup of a topological group `G` whose left cosets are the fibres of a
continuous map `f : G → X`, and `f` has a continuous section `s`, then `f` induces a homeomorphism
of `G ⧸ K` with `X`. -/
private def quotientHomeomorph {G X : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] (K : Subgroup G) (f : G → X) (hf : Continuous f)
    (hK : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ K) (s : X → G) (hs : Continuous s) (hfs : ∀ x, f (s x) = x) :
    G ⧸ K ≃ₜ X where
  toFun := Quotient.lift f fun g h hgh ↦ (hK g h).2 (QuotientGroup.leftRel_apply.1 hgh)
  invFun x := (s x : G ⧸ K)
  left_inv x := by
    induction x using QuotientGroup.induction_on with
    | H g => exact QuotientGroup.eq.2 ((hK _ _).1 (hfs (f g)))
  right_inv := hfs
  continuous_toFun := hf.quotient_lift _
  continuous_invFun := QuotientGroup.continuous_mk.comp hs

namespace indefiniteUnitaryGroup

/-! ### Joint continuity of the action -/

/-- **The action of `U(1, q)` on the closed unit ball is jointly continuous.** -/
theorem continuous_ballMap_uncurry_closedBall :
    Continuous fun p : indefiniteUnitaryGroup (Fin 1) q 𝕜 ×
      closedBall (0 : EuclideanSpace 𝕜 q) 1 ↦ ballMap (p.1 : GL (Fin 1 ⊕ q) 𝕜) p.2 := by
  have hg : Continuous fun p : indefiniteUnitaryGroup (Fin 1) q 𝕜 ×
      closedBall (0 : EuclideanSpace 𝕜 q) 1 ↦
        ((p.1 : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) :=
    (Units.continuous_val.comp continuous_subtypeVal).comp continuous_fst
  have hw : Continuous fun p : indefiniteUnitaryGroup (Fin 1) q 𝕜 ×
      closedBall (0 : EuclideanSpace 𝕜 q) 1 ↦
        (Sum.elim 1 (p.2 : EuclideanSpace 𝕜 q).ofLp : Fin 1 ⊕ q → 𝕜) := by
    refine continuous_pi fun i ↦ ?_
    rcases i with i | i
    · exact continuous_const
    · exact (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp continuous_snd)
  have hm := hg.matrix_mulVec hw
  have h (i : q) : Continuous fun p : indefiniteUnitaryGroup (Fin 1) q 𝕜 ×
      closedBall (0 : EuclideanSpace 𝕜 q) 1 ↦ ballMap (p.1 : GL (Fin 1 ⊕ q) 𝕜) p.2 i := by
    simp only [ballMap_apply, ballMapDenom_def]
    refine ((continuous_apply _).comp hm).div ((continuous_apply _).comp hm) fun p ↦ ?_
    rw [← ballMapDenom_def]
    exact ballMapDenom_ne_zero p.1.property (mem_closedBall_zero_iff.1 p.2.property)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi h)

/-- **The action of `U(1, q)` on the open unit ball is jointly continuous.** -/
theorem continuous_ballHomeomorph_uncurry :
    Continuous fun p : indefiniteUnitaryGroup (Fin 1) q 𝕜 × ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      ballHomeomorph 𝕜 q p.1 p.2 := by
  rw [continuous_induced_rng]
  refine (continuous_ballMap_uncurry_closedBall.comp (continuous_fst.prodMk
    ((continuous_inclusion ball_subset_closedBall).comp continuous_snd))).congr fun p ↦ ?_
  exact (coe_ballHomeomorph_apply _ _).symm

/-! ### `U(1, q) / (U(1) × U(q))` -/

/-- The centre of the open unit ball. -/
private def origin : ball (0 : EuclideanSpace 𝕜 q) 1 := ⟨0, mem_ball_self one_pos⟩

/-- The section `w ↦ boost ((1 - ‖w‖²)^(-1/2) • w)` of the orbit map of the origin. -/
private noncomputable def ballSection (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    indefiniteUnitaryGroup (Fin 1) q 𝕜 :=
  boost (((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))⁻¹ : 𝕜) • (w : EuclideanSpace 𝕜 q))

private theorem continuous_ballSection :
    Continuous (ballSection : ball (0 : EuclideanSpace 𝕜 q) 1 → _) := by
  have h : Continuous fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦
      ((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2) : ℝ) : 𝕜)⁻¹ := by
    refine (RCLike.continuous_ofReal.comp (by fun_prop : Continuous
      fun w : ball (0 : EuclideanSpace 𝕜 q) 1 ↦ √(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))).inv₀
        fun w ↦ RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne'
    nlinarith [norm_nonneg (w : EuclideanSpace 𝕜 q), mem_ball_zero_iff.1 w.property]
  exact continuous_boost.comp (h.smul continuous_subtypeVal)

private theorem ballHomeomorph_ballSection (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballHomeomorph 𝕜 q (ballSection w) origin = w :=
  Subtype.ext ((coe_ballHomeomorph_apply _ _).trans
    (ballMap_boost_smul_zero (mem_ball_zero_iff.1 w.property)))

private theorem ballHomeomorph_origin_eq_iff (g h : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ballHomeomorph 𝕜 q g origin = ballHomeomorph 𝕜 q h origin ↔
      g⁻¹ * h ∈ (fromBlocksHom (Fin 1) q 𝕜).range := by
  rw [← ballMap_zero_eq_zero_iff]
  have key : (ballHomeomorph 𝕜 q (g⁻¹ * h) origin : EuclideanSpace 𝕜 q) =
      ballMap ((g⁻¹ * h : indefiniteUnitaryGroup (Fin 1) q 𝕜) : GL (Fin 1 ⊕ q) 𝕜) 0 :=
    coe_ballHomeomorph_apply _ _
  rw [← key, map_mul, map_inv]
  change _ ↔ (((ballHomeomorph 𝕜 q g).symm (ballHomeomorph 𝕜 q h origin) :
    ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q) =
      ((origin : ball (0 : EuclideanSpace 𝕜 q) 1) : EuclideanSpace 𝕜 q)
  rw [Subtype.coe_inj, Homeomorph.symm_apply_eq, eq_comm]

variable (𝕜 q) in
/-- **The unit ball is `U(1, q) / (U(1) × U(q))`**: the orbit map `g ↦ g · 0` induces a
homeomorphism from the quotient of `U(1, q)` by the block-diagonal subgroup onto the open unit
ball of `EuclideanSpace 𝕜 q`. -/
noncomputable def quotientHomeomorphBall :
    indefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ (fromBlocksHom (Fin 1) q 𝕜).range ≃ₜ
      ball (0 : EuclideanSpace 𝕜 q) 1 :=
  quotientHomeomorph _ (fun g ↦ ballHomeomorph 𝕜 q g origin)
    (continuous_ballHomeomorph_uncurry.comp (continuous_id.prodMk continuous_const))
    ballHomeomorph_origin_eq_iff ballSection continuous_ballSection ballHomeomorph_ballSection

/-- The homeomorphism `quotientHomeomorphBall` is induced by the orbit map of the origin. -/
@[simp]
theorem coe_quotientHomeomorphBall_mk (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    (quotientHomeomorphBall 𝕜 q g : EuclideanSpace 𝕜 q) = ballMap (g : GL (Fin 1 ⊕ q) 𝕜) 0 :=
  coe_ballHomeomorph_apply g origin

/-- The inverse of `quotientHomeomorphBall` is the class of a boost. -/
theorem quotientHomeomorphBall_symm_apply (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (quotientHomeomorphBall 𝕜 q).symm w =
      (boost (((√(1 - ‖(w : EuclideanSpace 𝕜 q)‖ ^ 2))⁻¹ : 𝕜) • (w : EuclideanSpace 𝕜 q)) :
        indefiniteUnitaryGroup (Fin 1) q 𝕜) :=
  (rfl)

/-- `quotientHomeomorphBall` is equivariant for the action of `U(1, q)`. -/
theorem quotientHomeomorphBall_smul (g : indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (x : indefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ (fromBlocksHom (Fin 1) q 𝕜).range) :
    quotientHomeomorphBall 𝕜 q (g • x) = ballHomeomorph 𝕜 q g (quotientHomeomorphBall 𝕜 q x) := by
  induction x using QuotientGroup.induction_on with
  | H h => exact DFunLike.congr_fun (map_mul (ballHomeomorph 𝕜 q) g h) origin

end indefiniteUnitaryGroup

namespace ProjectiveIndefiniteUnitaryGroup

open indefiniteUnitaryGroup

/-! ### The action of `PU(1, q)` -/

variable (𝕜 q) in
/-- **The faithful action of `PU(1, q)` on the open unit ball**, induced by the action of `U(1, q)`
by fractional linear maps. -/
noncomputable def ballHomeomorph :
    ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 →*
      (ball (0 : EuclideanSpace 𝕜 q) 1 ≃ₜ ball (0 : EuclideanSpace 𝕜 q) 1) :=
  QuotientGroup.lift _ (indefiniteUnitaryGroup.ballHomeomorph 𝕜 q)
    (indefiniteUnitaryGroup.ker_ballHomeomorph (𝕜 := 𝕜) (q := q)).ge

/-- The class of `g ∈ U(1, q)` acts on the ball as `g`. -/
@[simp]
theorem ballHomeomorph_mk (g : indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ballHomeomorph 𝕜 q g = indefiniteUnitaryGroup.ballHomeomorph 𝕜 q g :=
  (rfl)

/-- The action of `PU(1, q)` on the open unit ball is faithful. -/
theorem ballHomeomorph_injective : Function.Injective (ballHomeomorph 𝕜 q) :=
  (QuotientGroup.injective_lift_iff _ _ _).2 indefiniteUnitaryGroup.ker_ballHomeomorph.symm

/-- **The action of `PU(1, q)` on the open unit ball is jointly continuous.** -/
theorem continuous_ballHomeomorph_uncurry :
    Continuous fun p : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ×
      ball (0 : EuclideanSpace 𝕜 q) 1 ↦ ballHomeomorph 𝕜 q p.1 p.2 :=
  ((QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff).2
    indefiniteUnitaryGroup.continuous_ballHomeomorph_uncurry

/-! ### The stabilizer of the origin -/

variable (𝕜 q) in
/-- **The maximal compact subgroup `K` of `PU(1, q)`**: the stabilizer of the centre of the ball,
which is the image of `U(1) × U(q)` (`mk_mem_originStabilizer_iff`). -/
def originStabilizer : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) where
  carrier := {γ | (ballHomeomorph 𝕜 q γ ⟨0, mem_ball_self one_pos⟩ : EuclideanSpace 𝕜 q) = 0}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ := by
    have hδ' : ballHomeomorph 𝕜 q δ ⟨0, mem_ball_self one_pos⟩ = ⟨0, mem_ball_self one_pos⟩ :=
      Subtype.ext hδ
    simp only [mem_ofPred_eq, map_mul, Homeomorph.mul_apply] at hγ ⊢
    rw [hδ', hγ]
  inv_mem' {γ} hγ := by
    have hγ' : ballHomeomorph 𝕜 q γ ⟨0, mem_ball_self one_pos⟩ = ⟨0, mem_ball_self one_pos⟩ :=
      Subtype.ext hγ
    rw [mem_ofPred_eq, map_inv]
    exact congrArg Subtype.val ((Homeomorph.symm_apply_eq _).2 hγ'.symm)

/-- The elements of `K` are those fixing the centre of the ball. -/
theorem mem_originStabilizer_iff {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} :
    γ ∈ originStabilizer 𝕜 q ↔
      ballHomeomorph 𝕜 q γ ⟨0, mem_ball_self one_pos⟩ = ⟨0, mem_ball_self one_pos⟩ := by
  rw [Subtype.ext_iff]
  rfl

/-- The class of `g ∈ U(1, q)` lies in `K` exactly when `g` is block diagonal. -/
theorem mk_mem_originStabilizer_iff {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ originStabilizer 𝕜 q ↔
      g ∈ (fromBlocksHom (Fin 1) q 𝕜).range := by
  rw [← ballMap_zero_eq_zero_iff, mem_originStabilizer_iff, ballHomeomorph_mk, Subtype.ext_iff,
    coe_ballHomeomorph_apply]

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

/-- The class of `diag(a, D)` is the class of `diag(1, a⁻¹ D)`. -/
private theorem exists_mk_fromBlocksHom_eq (a : unitaryGroup (Fin 1) 𝕜) (D : unitaryGroup q 𝕜) :
    ∃ D' : unitaryGroup q 𝕜,
      (fromBlocksHom (Fin 1) q 𝕜 (1, D') : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
        fromBlocksHom (Fin 1) q 𝕜 (a, D) := by
  have ha : star ((a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) * (a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun (UnitaryGroup.star_mul_self a) 0) 0
  let u : unitary 𝕜 := ⟨(a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0, Unitary.mem_iff_star_mul_self.2 ha⟩
  have hD : (star ((a : Matrix (Fin 1) (Fin 1) 𝕜) 0 0) • (D : Matrix q q 𝕜)) ∈
      unitaryGroup q 𝕜 := by
    rw [mem_unitaryGroup_iff', star_smul, star_star, smul_mul_smul_comm, mul_comm, ha, one_smul]
    exact UnitaryGroup.star_mul_self D
  refine ⟨⟨_, hD⟩, QuotientGroup.eq.2 ?_⟩
  rw [center_eq_range_scalarHom]
  refine ⟨u, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  refine unitaryGroupOf.ext ?_
  rw [val_mul, val_fromBlocksHom, val_fromBlocksHom, unitaryGroupOf.val_scalarHom]
  ext (i | i) (j | j)
  · simp [u, Fin.fin_one_eq_zero]
  · simp [u]
  · simp [u]
  · simp only [scalar_apply, mul_diagonal, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, u]
    linear_combination (D : Matrix q q 𝕜) i j * ha

variable (𝕜 q) in
/-- The homomorphism `D ↦ [diag(1, D)]` from `U(q)` to `K`. -/
private def unitaryGroupHom : unitaryGroup q 𝕜 →* originStabilizer 𝕜 q :=
  ((QuotientGroup.mk' _).comp ((fromBlocksHom (Fin 1) q 𝕜).comp (.inr _ _))).codRestrict _
    fun D ↦ mk_mem_originStabilizer_iff.2 ⟨(1, D), rfl⟩

private theorem bijective_unitaryGroupHom : Function.Bijective (unitaryGroupHom 𝕜 q) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro D hD
    have h : (fromBlocksHom (Fin 1) q 𝕜 (1, D) :
        ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = 1 := congrArg Subtype.val hD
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
      obtain ⟨D', hD'⟩ := exists_mk_fromBlocksHom_eq a D
      exact ⟨D', Subtype.ext hD'⟩

private theorem continuous_unitaryGroupHom : Continuous (unitaryGroupHom 𝕜 q) :=
  (QuotientGroup.continuous_mk.comp ((continuous_fromBlocksHom).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

variable (𝕜 q) in
/-- **`K` is isomorphic to `U(q)`** as a topological group, by `D ↦ [diag(1, D)]`; the class
`[diag(1, D)]` acts on the ball by the unitary map `D`. -/
noncomputable def unitaryGroupEquivOriginStabilizer :
    unitaryGroup q 𝕜 ≃ₜ* originStabilizer 𝕜 q where
  __ := MulEquiv.ofBijective (unitaryGroupHom 𝕜 q) bijective_unitaryGroupHom
  continuous_toFun := continuous_unitaryGroupHom
  continuous_invFun :=
    have : CompactSpace (unitaryGroup q 𝕜) :=
      isCompact_iff_compactSpace.1 Matrix.isCompact_unitaryGroup
    Continuous.continuous_symm_of_equiv_compact_to_t2
      (f := Equiv.ofBijective _ bijective_unitaryGroupHom) continuous_unitaryGroupHom

/-- The isomorphism `U(q) ≃ K` sends `D` to the class of `diag(1, D)`. -/
@[simp]
theorem coe_unitaryGroupEquivOriginStabilizer (D : unitaryGroup q 𝕜) :
    (unitaryGroupEquivOriginStabilizer 𝕜 q D :
      ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = fromBlocksHom (Fin 1) q 𝕜 (1, D) :=
  (rfl)

/-- `K` acts on the ball through `U(q)` by its standard representation. -/
theorem ballHomeomorph_unitaryGroupEquivOriginStabilizer (D : unitaryGroup q 𝕜)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    (ballHomeomorph 𝕜 q (unitaryGroupEquivOriginStabilizer 𝕜 q D) w : EuclideanSpace 𝕜 q) =
      WithLp.toLp 2 ((D : Matrix q q 𝕜) *ᵥ (w : EuclideanSpace 𝕜 q).ofLp) := by
  rw [coe_unitaryGroupEquivOriginStabilizer, ballHomeomorph_mk, coe_ballHomeomorph_apply,
    ballMap_fromBlocksHom]
  simp

/-! ### `PU(1, q) / K` and the Cartan decomposition -/

variable (𝕜 q) in
/-- **The unit ball is `PU(1, q) / K`**: the orbit map `γ ↦ γ · 0` induces a homeomorphism from the
quotient of `PU(1, q)` by the stabilizer `K` of the centre onto the open unit ball. -/
noncomputable def quotientHomeomorphBall :
    ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ originStabilizer 𝕜 q ≃ₜ
      ball (0 : EuclideanSpace 𝕜 q) 1 :=
  quotientHomeomorph _ (fun γ ↦ ballHomeomorph 𝕜 q γ ⟨0, mem_ball_self one_pos⟩)
    (continuous_ballHomeomorph_uncurry.comp (continuous_id.prodMk continuous_const))
    (fun γ δ ↦ by
      rw [mem_originStabilizer_iff, map_mul, map_inv, eq_comm]
      exact (Homeomorph.symm_apply_eq _).symm)
    (fun w ↦ (ballSection w : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))
    (QuotientGroup.continuous_mk.comp continuous_ballSection) ballHomeomorph_ballSection

/-- The homeomorphism `quotientHomeomorphBall` is induced by the orbit map of the origin. -/
@[simp]
theorem quotientHomeomorphBall_mk (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    quotientHomeomorphBall 𝕜 q γ = ballHomeomorph 𝕜 q γ ⟨0, mem_ball_self one_pos⟩ :=
  (rfl)

/-- `quotientHomeomorphBall` is equivariant for the action of `PU(1, q)`. -/
theorem quotientHomeomorphBall_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (x : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ originStabilizer 𝕜 q) :
    quotientHomeomorphBall 𝕜 q (γ • x) = ballHomeomorph 𝕜 q γ (quotientHomeomorphBall 𝕜 q x) := by
  induction x using QuotientGroup.induction_on with
  | H δ => exact DFunLike.congr_fun (map_mul (ballHomeomorph 𝕜 q) γ δ) _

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
theorem norm_ballHomeomorph_zero_eq_tanh_abs {v : EuclideanSpace 𝕜 q} (hv : ‖v‖ = 1)
    {k₁ k₂ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} (hk₁ : k₁ ∈ originStabilizer 𝕜 q)
    (hk₂ : k₂ ∈ originStabilizer 𝕜 q) (t : ℝ) :
    ‖(ballHomeomorph 𝕜 q
      (k₁ * (boost ((Real.sinh t : 𝕜) • v) : indefiniteUnitaryGroup (Fin 1) q 𝕜) * k₂)
        ⟨0, mem_ball_self one_pos⟩ : EuclideanSpace 𝕜 q)‖ = Real.tanh |t| := by
  induction k₁ using QuotientGroup.induction_on with
  | H g₁ =>
  induction k₂ using QuotientGroup.induction_on with
  | H g₂ =>
  obtain ⟨x₁, rfl⟩ := mk_mem_originStabilizer_iff.1 hk₁
  obtain ⟨x₂, rfl⟩ := mk_mem_originStabilizer_iff.1 hk₂
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ballHomeomorph_mk, coe_ballHomeomorph_apply]
  exact norm_ballMap_zero_eq_tanh_abs hv rfl

end ProjectiveIndefiniteUnitaryGroup

end TauCeti.Matrix
