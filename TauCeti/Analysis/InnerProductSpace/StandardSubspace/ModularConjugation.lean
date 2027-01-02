/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Projection
public import TauCeti.Analysis.InnerProductSpace.Polar.Antilinear
public import TauCeti.Analysis.InnerProductSpace.ConjOperator
public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Uniqueness
import TauCeti.Analysis.InnerProductSpace.Projection.Inner

/-!
# Modular conjugation of a standard real subspace

For a standard real subspace `K`, let `p` and `q` be the real orthogonal projections onto
`K` and `iK`. The involutive antiunitary `J = StandardSubspace.modularConjugation` gives the
polar decomposition `p - q = JT = TJ` with `T = |p - q|`. It satisfies `Jp = (1 - q)J`,
`Jq = (1 - p)J` and `JRJ = 2 - R` for `R = p + q`.

The signed characterization `StandardSubspace.eq_modularConjugation_iff` and
`StandardSubspace.existsUnique_modularConjugation` identify `J` as the unique involutive
antiunitary mapping `K` onto its symplectic complement with `Re ⟪x, J x⟫ ≥ 0` for `x ∈ K`.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, Propositions 2.2, 2.3 and 3.1.
-/

namespace StandardSubspace

open ClosedSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (S : StandardSubspace H)

open Complex

-- Keep the projection identities in the notation of the polar decomposition.
local notation "K" => S.toClosedSubmodule
local notation "p" => S.toClosedSubmodule.toSubmodule.starProjection
local notation "q" => S.toClosedSubmodule.mulI.toSubmodule.starProjection
local notation "R" => S.toClosedSubmodule.projectionSum
local notation "D" => S.toClosedSubmodule.projectionSub
local notation "T" => S.toClosedSubmodule.projectionSubModulus

/-- The modular conjugation of a standard subspace, given by the real polar factor of
the difference between the projections onto the subspace and its imaginary translate. -/
public noncomputable def modularConjugation : H ≃ₗᵢ⋆[ℂ] H :=
  (p - q).polarConjugation
    ((isSelfAdjoint_starProjection _).sub (isSelfAdjoint_starProjection _))
    S.injective_starProjection_sub_starProjection_mulI (by
      intro x
      simpa only [sub_apply, projectionSub_apply, conj_I, neg_smul] using
        map_smulₛₗ D I x)

local notation "J" => S.modularConjugation

/-- The underlying map of `J` is the polar factor over the reals. -/
public theorem coe_modularConjugation : ⇑J = (p - q).polarFactor := by
  rw [modularConjugation, ContinuousLinearMap.coe_polarConjugation]

/-- Modular conjugation is an involution. -/
public theorem involutive_modularConjugation : Function.Involutive J := by
  rw [modularConjugation]
  apply ContinuousLinearMap.involutive_polarConjugation

@[simp↓]
public theorem modularConjugation_modularConjugation (x : H) : J (J x) = x :=
  S.involutive_modularConjugation x

@[simp]
public theorem modularConjugation_symm : (J).symm = J := by
  rw [modularConjugation, ContinuousLinearMap.polarConjugation_symm]

/-- The projection difference factors as the conjugation after the modulus. -/
@[simp]
public theorem modularConjugation_projectionSubModulus_apply (x : H) : J (T x) = D x := by
  rw [modularConjugation, projectionSubModulus_apply,
    ContinuousLinearMap.polarConjugation_modulus_apply, sub_apply, projectionSub_apply]

/-- The projection difference also factors as the modulus after the conjugation. -/
@[simp]
public theorem projectionSubModulus_modularConjugation_apply (x : H) : T (J x) = D x := by
  have e := (p - q).modulus_adjoint_apply_polarFactor_apply x
  rw [((isSelfAdjoint_starProjection _).sub
    (isSelfAdjoint_starProjection _)).adjoint_eq,
    ← (K).restrictScalars_projectionSubModulus,
    ContinuousLinearMap.coe_restrictScalars', ← S.coe_modularConjugation,
    sub_apply] at e
  rwa [projectionSub_apply]

/-- The conjugation intertwines the projection sum with its reflection about the identity. -/
public theorem modularConjugation_projectionSum_apply (x : H) : J (R x) = (2 - R) (J x) := by
  apply S.injective_projectionSubModulus
  have c : Commute T (2 - R) :=
    (Commute.ofNat_right _ 2).sub_right (K).commute_projectionSum_projectionSubModulus.symm
  rw [← mul_apply_eq_comp T, c.eq, mul_apply_eq_comp,
    S.projectionSubModulus_modularConjugation_apply,
    S.projectionSubModulus_modularConjugation_apply,
    projectionSub_projectionSum_apply]

-- Match before `projectionSum_apply` expands the sum into two projections.
/-- Conjugating the projection sum `R` by `J` gives `2 - R`. -/
@[simp↓]
public theorem modularConjugation_projectionSum_modularConjugation (x : H) :
    J (R (J x)) = (2 - R) x := by
  rw [S.modularConjugation_projectionSum_apply, S.modularConjugation_modularConjugation]

/-- Conjugating the sum of the real projections by the modular conjugation gives `2 - R`. -/
@[simp]
public theorem conjOperator_modularConjugation_projectionSum : (J).conjOperator R = 2 - R := by
  ext x
  rw [LinearIsometryEquiv.conjOperator_apply, S.modularConjugation_symm,
    S.modularConjugation_projectionSum_modularConjugation]

/-- Conjugating the average of the real projections by the modular conjugation
reflects it about `1 / 2`. -/
@[simp]
public theorem conjOperator_modularConjugation_complexLinearPart_starProjection :
    (J).conjOperator (ContinuousLinearMap.complexLinearPart p) =
      1 - ContinuousLinearMap.complexLinearPart p := by
  have e := S.conjOperator_modularConjugation_projectionSum
  rw [projectionSum_def, map_real_smul (J).conjOperator (J).conjOperator.continuous] at e
  apply smul_right_injective (H →L[ℂ] H) (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [e, smul_sub, two_smul ℝ (1 : H →L[ℂ] H), one_add_one_eq_two]

-- Match before `projectionSubModulus_modularConjugation_apply` replaces `T (J x)` by `D x`.
/-- The modulus of the projection difference is invariant under conjugation by `J`. -/
@[simp↓]
public theorem modularConjugation_projectionSubModulus_modularConjugation (x : H) :
    J (T (J x)) = T x := by
  rw [S.modularConjugation_projectionSubModulus_apply,
    ← S.projectionSubModulus_modularConjugation_apply, S.modularConjugation_modularConjugation]

/-- Conjugation by `J` fixes the modulus of the projection difference. -/
@[simp]
public theorem conjOperator_modularConjugation_projectionSubModulus :
    (J).conjOperator T = T := by
  ext x
  rw [LinearIsometryEquiv.conjOperator_apply, S.modularConjugation_symm,
    S.modularConjugation_projectionSubModulus_modularConjugation]

/-- Applying `J` after projection onto `K` projects `J x` onto the real orthogonal
complement of `iK`, the symplectic complement of `K`. -/
@[simp]
public theorem modularConjugation_starProjection_apply (x : H) : J (p x) = J x - q (J x) := by
  have jr := S.modularConjugation_projectionSum_apply x
  have jd : J (D x) = D (J x) := by
    rw [← S.projectionSubModulus_modularConjugation_apply x,
      S.modularConjugation_projectionSubModulus_apply]
  simp only [projectionSum_apply, map_add, sub_apply, ContinuousLinearMap.ofNat_apply,
    two_smul] at jr
  simp only [projectionSub_apply, map_sub] at jd
  -- Adding the sum and difference identities eliminates the image of the second projection.
  apply (smul_right_injective H (two_ne_zero : (2 : ℝ) ≠ 0))
  dsimp only
  rw [two_smul, two_smul, show J (p x) + J (p x) = (J (p x) + J (q x)) +
    (J (p x) - J (q x)) by abel, jr, jd]
  abel

/-- Applying `J` after projection onto `iK` projects `J x` onto the real orthogonal
complement of `K`. The projection onto `iK` is written in the simp normal form of
`K.mulI.toSubmodule` given by `ClosedSubmodule.mapEquiv_apply`. -/
@[simp]
public theorem modularConjugation_starProjection_mulI_apply (x : H) :
    J (((K).toSubmodule.map (scalarSMulCLE H UnitI).toLinearMap).starProjection x) =
      J x - p (J x) := by
  -- Since `ClosedSubmodule.mapEquiv_apply` is rfl, the projection onto the map above is
  -- definitionally the one onto `K.mulI.toSubmodule`, including the projection instance.
  change J (q x) = _
  apply (J).injective
  simp only [map_sub, S.modularConjugation_starProjection_apply,
    S.modularConjugation_modularConjugation, sub_sub_cancel]

/-- Membership of the conjugate in the symplectic complement detects membership in `K`. -/
@[simp↓]
public theorem modularConjugation_mem_symplComp_iff (x : H) :
    J x ∈ (K).symplComp ↔ x ∈ K := by
  calc
    J x ∈ (K).symplComp ↔ q (J x) = 0 :=
      ((K).mulI.mem_orthogonal_toSubmodule_iff _).symm.trans
        (Submodule.starProjection_apply_eq_zero_iff (K).mulI.toSubmodule).symm
    _ ↔ J (p x) = J x := by rw [S.modularConjugation_starProjection_apply, sub_eq_self]
    _ ↔ p x = x := (J).injective.eq_iff
    _ ↔ x ∈ K := Submodule.starProjection_eq_self_iff.trans (mem_toSubmodule_iff x _)

/-- Membership of the conjugate in `K` detects membership in its symplectic complement. -/
@[simp]
public theorem modularConjugation_mem_iff (x : H) :
    J x ∈ K ↔ x ∈ (K).symplComp := by
  rw [← S.modularConjugation_mem_symplComp_iff, S.modularConjugation_modularConjugation]

/-- The modular conjugation maps the standard subspace onto its symplectic complement. -/
@[simp]
public theorem image_modularConjugation : J '' (K : Set H) = ((K).symplComp : Set H) := by
  rw [S.involutive_modularConjugation.image_eq_preimage_symm]
  exact Set.ext S.modularConjugation_mem_iff

/-- The modular conjugation maps the symplectic complement back onto the standard subspace. -/
@[simp]
public theorem image_modularConjugation_symplComp :
    J '' ((K).symplComp : Set H) = (K : Set H) := by
  rw [S.involutive_modularConjugation.image_eq_preimage_symm]
  exact Set.ext S.modularConjugation_mem_symplComp_iff

/-- A standard subspace and its symplectic complement have the same modular conjugation. -/
@[simp]
public theorem modularConjugation_symplComp : S.symplComp.modularConjugation = J := by
  apply DFunLike.coe_injective
  rw [coe_modularConjugation, coe_modularConjugation, toClosedSubmodule_symplComp]
  exact congrArg (fun A : H →L[ℝ] H => ⇑A.polarFactor)
    (K).starProjection_sub_starProjection_mulI_symplComp

/-- The polar factor has nonnegative real quadratic form on the standard subspace. -/
public theorem re_inner_modularConjugation_nonneg {x : H} (hx : x ∈ K) :
    0 ≤ (inner ℂ x (J x)).re := by
  have hj := (S.modularConjugation_mem_symplComp_iff x).mpr hx
  have h := S.projectionSubModulus_modularConjugation_apply (J x)
  rw [S.modularConjugation_modularConjugation, projectionSub_apply,
    (Submodule.starProjection_apply_eq_zero_iff (K).mulI.toSubmodule).mpr
      (((K).mulI.mem_orthogonal_toSubmodule_iff _).mpr hj), sub_zero] at h
  rw [← inner_real_eq_re_inner, ← Submodule.inner_starProjection_right_of_mem
    ((mem_toSubmodule_iff x _).mpr hx) (J x), ← h, inner_real_eq_re_inner]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (K).projectionSubModulus_nonneg).re_inner_nonneg_right x

/-- The modular conjugation fixes vectors common to `K` and its symplectic complement. -/
public theorem modularConjugation_eq_self_of_mem_symplComp {x : H} (hx : x ∈ K)
    (hy : x ∈ (K).symplComp) : J x = x := by
  have hj := (S.modularConjugation_mem_iff x).mpr hy
  -- The difference lies in K and is negated by J, so the sign forces it to vanish.
  have h := S.re_inner_modularConjugation_nonneg ((K).sub_mem hj hx)
  rw [map_sub, S.modularConjugation_modularConjugation, ← neg_sub (J x) x,
    inner_neg_right, Complex.neg_re, neg_nonneg] at h
  exact sub_eq_zero.mp ((re_inner_self_nonpos (𝕜 := ℂ)).mp h)

/-- An antiunitary `j` equals the modular conjugation exactly when it is involutive,
carries `K` onto its symplectic complement, and satisfies `Re ⟪x, j x⟫ ≥ 0` for every `x ∈ K`. -/
public theorem eq_modularConjugation_iff {j : H ≃ₗᵢ⋆[ℂ] H} :
    j = J ↔ Function.Involutive j ∧
      (∀ x, x ∈ K ↔ j x ∈ (K).symplComp) ∧ (∀ x ∈ K, 0 ≤ (inner ℂ x (j x)).re) := by
  constructor
  · rintro rfl
    exact ⟨S.involutive_modularConjugation,
      fun x => (S.modularConjugation_mem_symplComp_iff x).symm,
      fun _ hx => S.re_inner_modularConjugation_nonneg hx⟩
  · rintro ⟨hj, hm, hs⟩
    apply LinearIsometryEquiv.toLinearIsometry_injective
    exact (K).eq_of_involutive_of_mem_symplComp_iff_of_re_inner_nonneg S.IsCyclic
      j.toLinearIsometry (J).toLinearIsometry hj S.involutive_modularConjugation hm
      (fun x => (S.modularConjugation_mem_symplComp_iff x).symm) hs
      (fun _ hx => S.re_inner_modularConjugation_nonneg hx)

/-- There is a unique involutive antiunitary `J` carrying `K` onto its symplectic
complement with `Re ⟪x, J x⟫ ≥ 0` for every `x ∈ K`. -/
public theorem existsUnique_modularConjugation :
    ∃! j : H ≃ₗᵢ⋆[ℂ] H, Function.Involutive j ∧
      (∀ x, x ∈ K ↔ j x ∈ (K).symplComp) ∧ (∀ x ∈ K, 0 ≤ (inner ℂ x (j x)).re) :=
  ⟨J, S.eq_modularConjugation_iff.mp rfl, fun _ h => S.eq_modularConjugation_iff.mpr h⟩

end StandardSubspace
