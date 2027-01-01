/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Discrete
public import TauCeti.GroupTheory.GroupAction.ConjAct
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Displacement.Ray
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Powers
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Displacement

/-!
# Cusp points of a subgroup of the projective unitary group

A cusp point is a point of the boundary sphere fixed by a parabolic element. Cusp points
are invariant under the subgroup and unchanged on passing to a commensurable subgroup.
The finite-index proof adapts the positive-power argument from
`TauCeti/Analysis/Complex/Fuchsian/Cusp/FiniteIndex.lean` at
`38ecd6e11b535a4ee1ec5b05e4ee2c1908dacd99`, itself based on `IsCusp.of_isFiniteRelIndex` in
`Mathlib/NumberTheory/ModularForms/Cusps.lean` at `3b556f815b813d7d43e156c4ffc2c07abb413ce0`.

For a discrete subgroup, points moved by arbitrarily little by fixed-point-free elements
must leave every compact part of the quotient. In particular a radius towards a cusp
escapes in the quotient, so a cocompact discrete subgroup has no cusp points. The argument
allows torsion, since small displacement over a compact set only forces a fixed point.

The cusp classes of `Γ` are the `Γ`-orbits of its cusp points. Translation by `g` carries the cusp
points and cusp classes of `Γ` onto those of `g Γ g⁻¹`, as for Fuchsian groups in
`TauCeti/Analysis/Complex/Fuchsian/Cusp/Conj.lean`.

For a discrete subgroup, no loxodromic element fixes a cusp point `b`. So the stabilizer of `b`
consists of products of Heisenberg translations and rotations, in the coordinates of the Siegel
domain with `b` at infinity.

## Main definitions

* `Subgroup.IsBallCuspPoint`, `Subgroup.ballCuspPoints`: the cusp points.
* `Subgroup.BallCuspClass`: the cusp classes.
* `Subgroup.ballCuspClassConjEquiv`: the bijection of cusp classes of conjugate subgroups.

## Main results

* `Subgroup.isBallCuspPoint_smul_iff_of_conjAct_smul_eq`
* `Subgroup.isBallCuspPoint_iff_of_isFiniteRelIndex`
* `Subgroup.IsBallCuspPoint.not_isLoxodromic_of_smul_eq`
* `Subgroup.IsBallCuspPoint.exists_conj_eq_toProjective_mul`
* `Subgroup.IsBallCuspPoint.tendsto_quotientMk_cocompact`
* `Subgroup.not_isBallCuspPoint_of_compactSpace_quotient`

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open Filter Matrix Metric MulAction Real Set Topology
open Matrix.GeneralLinearGroup TauCeti TauCeti.Matrix
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
open scoped Pointwise

namespace Subgroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {Γ Δ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)}
  {b : sphere (0 : EuclideanSpace 𝕜 q) 1}

/-- A **cusp point** of a subgroup of `PU(1, q)` is a boundary fixed point of a parabolic
element of the subgroup. -/
def IsBallCuspPoint (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜))
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) : Prop :=
  ∃ γ ∈ Γ, IsParabolic γ ∧ γ • b = b

theorem isBallCuspPoint_iff :
    Γ.IsBallCuspPoint b ↔ ∃ γ ∈ Γ, IsParabolic γ ∧ γ • b = b :=
  Iff.rfl

/-- The cusp criterion in terms of a lift to the indefinite unitary group.
`isParabolic_mk_iff` expresses the type of the lift entirely in terms of `ballMap`. -/
theorem isBallCuspPoint_iff_exists_ballMap :
    Γ.IsBallCuspPoint b ↔ ∃ g : indefiniteUnitaryGroup (Fin 1) q 𝕜,
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ Γ ∧
      IsParabolic (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∧
      ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b := by
  rw [isBallCuspPoint_iff]
  constructor
  · rintro ⟨γ, hγ, hp, hb⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective γ
    exact ⟨g, hγ, hp, mem_fixedBy_sphere_mk.mp (mem_fixedBy.mpr hb)⟩
  · rintro ⟨g, hg, hp, hb⟩
    exact ⟨_, hg, hp, mem_fixedBy.mp (mem_fixedBy_sphere_mk.mpr hb)⟩

/-- Cusp points persist under enlargement of the group. -/
theorem IsBallCuspPoint.mono (hb : Γ.IsBallCuspPoint b) (h : Γ ≤ Δ) : Δ.IsBallCuspPoint b := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  exact ⟨γ, h hγ, hp, hfix⟩

/-- The cusp set is invariant under the subgroup. -/
theorem IsBallCuspPoint.smul (hb : Γ.IsBallCuspPoint b) (g : Γ) : Γ.IsBallCuspPoint (g • b) := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  refine ⟨g.val * γ * g.val⁻¹, Γ.mul_mem (Γ.mul_mem g.property hγ) (Γ.inv_mem g.property),
    isParabolic_conj_iff.mpr hp, ?_⟩
  rw [Subgroup.smul_def, mul_smul, inv_smul_smul, mul_smul, hfix]

@[simp]
theorem isBallCuspPoint_smul_iff (g : Γ) :
    Γ.IsBallCuspPoint (g • b) ↔ Γ.IsBallCuspPoint b :=
  ⟨fun hb ↦ by simpa using hb.smul g⁻¹, fun hb ↦ hb.smul g⟩

/-- The cusp points of `Γ`, as an invariant subset of the unit sphere. -/
def ballCuspPoints (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) :
    SubMulAction Γ (sphere (0 : EuclideanSpace 𝕜 q) 1) where
  carrier := {b | Γ.IsBallCuspPoint b}
  smul_mem' g _ hb := hb.smul g

@[simp]
theorem mem_ballCuspPoints : b ∈ Γ.ballCuspPoints ↔ Γ.IsBallCuspPoint b :=
  Iff.rfl

/-- The **cusp classes** of `Γ`: the `Γ`-orbits of its cusp points. -/
abbrev BallCuspClass (Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)) :=
  orbitRel.Quotient Γ Γ.ballCuspPoints

/-! ### Conjugate subgroups -/

section Conj

variable {Γ' : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)}
  {g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜}

/-- **Cusp points of conjugate subgroups correspond.** If `Γ' = g Γ g⁻¹`, then `g • b` is a cusp
point of `Γ'` exactly when `b` is a cusp point of `Γ`. -/
theorem isBallCuspPoint_smul_iff_of_conjAct_smul_eq (h : ConjAct.toConjAct g • Γ = Γ')
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    Γ'.IsBallCuspPoint (g • b) ↔ Γ.IsBallCuspPoint b := by
  have hmem := eq_conjAct_smul_iff.1 h.symm
  constructor
  · rintro ⟨γ, hγ, hp, hfix⟩
    have hconj : g * (g⁻¹ * γ * g⁻¹⁻¹) * g⁻¹ = γ := by group
    refine ⟨g⁻¹ * γ * g⁻¹⁻¹, (hmem _).1 (by rwa [hconj]), isParabolic_conj_iff.2 hp, ?_⟩
    rw [inv_inv, mul_smul, mul_smul, hfix, inv_smul_smul]
  · rintro ⟨γ, hγ, hp, hfix⟩
    refine ⟨g * γ * g⁻¹, (hmem γ).2 hγ, isParabolic_conj_iff.2 hp, ?_⟩
    rw [mul_smul, mul_smul, inv_smul_smul, hfix]

/-- **The cusp classes of conjugate subgroups correspond**: if `Γ' = g Γ g⁻¹`, translation by `g`
sends the class of `b` under `Γ` to the class of `g • b` under `Γ'`. -/
noncomputable def ballCuspClassConjEquiv (h : ConjAct.toConjAct g • Γ = Γ') :
    Γ.BallCuspClass ≃ Γ'.BallCuspClass :=
  Quotient.congr ((toPerm g).subtypeEquiv fun b ↦
    (isBallCuspPoint_smul_iff_of_conjAct_smul_eq h b).symm) fun b c ↦ by
      rw [SubMulAction.orbitRel_of_subMul, SubMulAction.orbitRel_of_subMul]
      exact (TauCeti.MulAction.orbitRel_smul_smul_iff_of_conjAct_smul_eq h b.val c.val).symm

@[simp]
theorem ballCuspClassConjEquiv_mk (h : ConjAct.toConjAct g • Γ = Γ') (b : Γ.ballCuspPoints) :
    ballCuspClassConjEquiv h (Quotient.mk'' b) =
      Quotient.mk'' ⟨g • b.val, mem_ballCuspPoints.2
        ((isBallCuspPoint_smul_iff_of_conjAct_smul_eq h b.val).2
          (mem_ballCuspPoints.1 b.property))⟩ :=
  (rfl)

@[simp]
theorem ballCuspClassConjEquiv_symm_mk (h : ConjAct.toConjAct g • Γ = Γ')
    (b : Γ'.ballCuspPoints) :
    (ballCuspClassConjEquiv h).symm (Quotient.mk'' b) =
      Quotient.mk'' ⟨g⁻¹ • b.val, mem_ballCuspPoints.2
        ((isBallCuspPoint_smul_iff_of_conjAct_smul_eq h _).1 (by
          rw [smul_inv_smul]
          exact mem_ballCuspPoints.1 b.property))⟩ := by
  rw [Equiv.symm_apply_eq, ballCuspClassConjEquiv_mk]
  simp

end Conj

/-! ### Finite index -/

/-- Finite relative index suffices to transfer a cusp, even without inclusion. -/
theorem IsBallCuspPoint.of_isFiniteRelIndex [Δ.IsFiniteRelIndex Γ] (hb : Γ.IsBallCuspPoint b) :
    Δ.IsBallCuspPoint b := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  obtain ⟨n, hn, -, hpow⟩ := exists_pow_mem_of_relIndex_ne_zero Δ.relIndex_ne_zero hγ
  refine ⟨γ ^ n, hpow.1, (isParabolic_pow_iff hn.ne').mpr hp, mem_fixedBy.mp ?_⟩
  rw [fixedBy_sphere_pow_eq hp.fixedBy_ball_eq_empty hn.ne']
  exact mem_fixedBy.mpr hfix

/-- A finite-index subgroup and its ambient group have the same cusp points. -/
theorem isBallCuspPoint_iff_of_isFiniteRelIndex [Δ.IsFiniteRelIndex Γ] (h : Δ ≤ Γ) :
    Δ.IsBallCuspPoint b ↔ Γ.IsBallCuspPoint b :=
  ⟨fun hb ↦ hb.mono h, IsBallCuspPoint.of_isFiniteRelIndex⟩

/-- Commensurable subgroups have the same cusp points. -/
theorem Commensurable.isBallCuspPoint_iff (h : Γ.Commensurable Δ) :
    Γ.IsBallCuspPoint b ↔ Δ.IsBallCuspPoint b := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨IsBallCuspPoint.of_isFiniteRelIndex, IsBallCuspPoint.of_isFiniteRelIndex⟩

/-! ### Discrete subgroups -/

variable [DiscreteTopology Γ]

/-- **No loxodromic element of a discrete subgroup fixes a cusp point.** -/
theorem IsBallCuspPoint.not_isLoxodromic_of_smul_eq (hb : Γ.IsBallCuspPoint b)
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} (hγ : γ ∈ Γ) (h : γ • b = b) :
    ¬IsLoxodromic γ := by
  obtain ⟨p, hp, hpar, hpb⟩ := hb
  exact hpar.not_isLoxodromic_of_smul_eq hp hγ hpb h

/-- **The stabilizer of a cusp point of a discrete subgroup lies in `M ⬝ N`**: let `σ` carry the
cusp point `b` to the pole of the Siegel domain. For every `γ ∈ Γ` fixing `b`, the conjugate
`σ * γ * σ⁻¹` is the product of a Heisenberg translation and a rotation. -/
theorem IsBallCuspPoint.exists_conj_eq_toProjective_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))
    {Γ : Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ)} [DiscreteTopology Γ]
    {b : sphere (0 : EuclideanSpace ℂ q) 1} (hb : Γ.IsBallCuspPoint b)
    {σ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ}
    (hσ : σ • b = siegelPole e) (hγ : γ ∈ Γ) (h : γ • b = b) :
    ∃ (n : SiegelHeisenberg E) (U : E ≃ₗᵢ[ℂ] E), σ * γ * σ⁻¹ =
      SiegelHeisenberg.toProjective e n * SiegelParabolic.toProjective e (.inr (U, 1)) := by
  obtain ⟨p, hp, hpar, hpb⟩ := hb
  exact hpar.exists_conj_eq_toProjective_mul e hp hpb hσ hγ h

/-- The projection of the radius towards a cusp point leaves every compact subset of
the orbit space. The parameter is chosen so that the distance from the origin is `√2 |t|`. -/
theorem IsBallCuspPoint.tendsto_quotientMk_cocompact (hb : Γ.IsBallCuspPoint b) :
    Tendsto (fun t : ℝ ↦ Quotient.mk (orbitRel Γ (ball (0 : EuclideanSpace 𝕜 q) 1))
      ⟨(tanh t : 𝕜) • b.val, mem_ball_zero_iff.mpr (by
        rw [norm_smul, RCLike.norm_ofReal, mem_sphere_zero_iff_norm.mp b.property, mul_one]
        exact abs_tanh_lt_one t)⟩) atTop (cocompact _) := by
  obtain ⟨γ, hγ, hp, hfix⟩ := hb
  refine Γ.tendsto_quotientMk_cocompact_of_tendsto_ballDist_smul
    (γ := fun _ ↦ γ) (Eventually.of_forall fun _ ↦ ⟨hγ, hp.fixedBy_ball_eq_empty⟩) ?_
  have hlim := tendsto_dist_smul_radialLine hfix
  rw [hp.translationLength_eq_zero] at hlim
  have ht : Tendsto (fun t : ℝ ↦ t * √2) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  refine (hlim.comp ht).congr fun t ↦ ?_
  rw [Function.comp_apply, HyperbolicBall.dist_def, HyperbolicBall.toBall_smul]
  refine congrArg (fun x : ball (0 : EuclideanSpace 𝕜 q) 1 ↦ ballDist (γ • x).val x.val)
    (Subtype.ext ?_)
  rw [HyperbolicBall.coe_toBall_radialLine, mul_div_cancel_right₀ _ (by positivity)]

variable (Γ) [CompactSpace (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 ⧸ Γ)]

/-- A cocompact discrete subgroup has no cusp points, even if it has torsion. -/
theorem not_isBallCuspPoint_of_compactSpace_quotient
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) : ¬ Γ.IsBallCuspPoint b := by
  intro hb
  have := (compactSpace_quotient_iff_compactSpace_orbitRelQuotient_ball Γ).mp inferInstance
  exact hb.tendsto_quotientMk_cocompact.neBot.ne cocompact_eq_bot

/-- A cocompact discrete subgroup of the projective unitary group contains no
parabolic elements. -/
theorem not_isParabolic_of_mem_of_compactSpace_quotient
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} (hγ : γ ∈ Γ) : ¬ IsParabolic γ := by
  intro hp
  obtain ⟨b, hb⟩ := nonempty_fixedBy_sphere hp.fixedBy_ball_eq_empty
  exact Γ.not_isBallCuspPoint_of_compactSpace_quotient b ⟨γ, hγ, hp, mem_fixedBy.mp hb⟩

end Subgroup
