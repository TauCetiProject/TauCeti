/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.StandardSubspace.Data
import TauCeti.Analysis.InnerProductSpace.Modular.Symmetry

/-!
# Invariance of a standard subspace under its modular group

Let `K` be a standard real subspace with modular conjugation `J` and modular group `U`.
Write `p` and `q` for the real orthogonal projections onto `K` and `iK`, `R = p + q` and
`T = |p - q|`, so that `p - q = J T`.

The conjugation satisfies `J R J = 2 - R`, and the modular phase `((1 - s) / s)^(it)` is
unchanged by `s ↦ 1 - s` followed by complex conjugation. Hence `J U_t = U_t J`.
The unitaries `U_t` are functions of `R`, so they commute with `R` and `T`, and therefore
with `2 p = R + J T` and `2 q = R - J T`. It follows that `U_t (K) = K`.

Passing to the symplectic complement replaces `R` by `2 - R`, which reverses time:
the modular group of `K.symplComp` at time `t` is that of `K` at time `-t`, and `U_t`
also preserves the symplectic complement.

## Main results

* `StandardSubspace.modularConjugation_modularGroup_apply`: `J U_t = U_t J`.
* `StandardSubspace.starProjection_modularGroup_apply`,
  `StandardSubspace.starProjection_mulI_modularGroup_apply`: `U_t` commutes with `p` and `q`.
* `StandardSubspace.modularGroup_mem_iff`, `StandardSubspace.image_modularGroup`:
  `U_t (K) = K`.
* `StandardSubspace.modularGroup_symplComp`: the modular group of the symplectic complement
  is the time-reversed modular group, and `StandardSubspace.modularGroup_mem_symplComp_iff`
  and `StandardSubspace.image_modularGroup_symplComp` show that `U_t` preserves the
  symplectic complement.

## References

* M. A. Rieffel and A. van Daele, *A bounded operator approach to Tomita–Takesaki theory*,
  Pacific J. Math. 69 (1977), 187–221, §3.
-/

open ClosedSubmodule

namespace StandardSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S : StandardSubspace H)

local notation "K" => S.toClosedSubmodule
local notation "p" => S.toClosedSubmodule.toSubmodule.starProjection
local notation "q" => S.toClosedSubmodule.mulI.toSubmodule.starProjection
local notation "P" => S.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart
local notation "J" => S.modularConjugation

/-- The modular conjugation commutes with the modular group. -/
public theorem modularConjugation_modularGroup_apply (t : ℝ) (x : H) :
    J (S.modularGroup t x) = S.modularGroup t (J x) :=
  (S.hasBorelPhase_modularGroup.apply_comm_of_conjOperator_eq_one_sub J
    S.conjOperator_modularConjugation_complexLinearPart_starProjection t x).symm

/-- The modular group commutes with the conjugate-linear projection difference `p - q`. -/
public theorem projectionSub_modularGroup_apply (t : ℝ) (x : H) :
    (K).projectionSub (S.modularGroup t x) = S.modularGroup t ((K).projectionSub x) := by
  have hc : Commute (K).projectionSubModulus P := by
    rw [← inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0) P, ← projectionSum_def]
    exact (K).commute_projectionSum_projectionSubModulus.symm.smul_right _
  rw [← S.modularConjugation_projectionSubModulus_apply,
    ← S.hasBorelPhase_modularGroup.apply_comm_of_commute hc,
    S.modularConjugation_modularGroup_apply, S.modularConjugation_projectionSubModulus_apply]

/-- The modular group commutes with the projection sum `p + q`. -/
public theorem projectionSum_modularGroup_apply (t : ℝ) (x : H) :
    (K).projectionSum (S.modularGroup t x) = S.modularGroup t ((K).projectionSum x) := by
  rw [projectionSum_def]
  exact (S.hasBorelPhase_modularGroup.apply_comm_of_commute
    ((Commute.refl P).smul_left (2 : ℝ)) t x).symm

/-- The modular group commutes with the real orthogonal projection onto the subspace. -/
public theorem starProjection_modularGroup_apply (t : ℝ) (x : H) :
    p (S.modularGroup t x) = S.modularGroup t (p x) := by
  have h (y : H) : (2 : ℝ) • p y = (K).projectionSum y + (K).projectionSub y := by
    rw [projectionSum_apply, projectionSub_apply, two_smul]
    abel
  apply smul_right_injective H (two_ne_zero : (2 : ℝ) ≠ 0)
  dsimp only
  rw [h, S.projectionSum_modularGroup_apply, S.projectionSub_modularGroup_apply, ← map_add, ← h,
    map_real_smul _ (S.modularGroup t).continuous]

/-- The modular group commutes with the real orthogonal projection onto `iK`. -/
public theorem starProjection_mulI_modularGroup_apply (t : ℝ) (x : H) :
    q (S.modularGroup t x) = S.modularGroup t (q x) := by
  have h (y : H) : q y = (K).projectionSum y - p y := by
    rw [projectionSum_apply, add_sub_cancel_left]
  rw [h, h, map_sub, S.projectionSum_modularGroup_apply, S.starProjection_modularGroup_apply]

/-- The modular unitaries preserve membership in the standard subspace. -/
@[simp]
public theorem modularGroup_mem_iff (t : ℝ) (x : H) : S.modularGroup t x ∈ K ↔ x ∈ K := by
  have h (y : H) : y ∈ K ↔ p y = y :=
    (mem_toSubmodule_iff y _).symm.trans Submodule.starProjection_eq_self_iff.symm
  rw [h, h, S.starProjection_modularGroup_apply, (S.modularGroup t).injective.eq_iff]

/-- Each modular unitary maps the standard subspace onto itself. -/
@[simp]
public theorem image_modularGroup (t : ℝ) : S.modularGroup t '' (K : Set H) = (K : Set H) := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm, modularGroup_symm]
  exact Set.ext fun x => S.modularGroup_mem_iff (-t) x

/-- The modular group of the symplectic complement is the time-reversed modular group. -/
@[simp]
public theorem modularGroup_symplComp (t : ℝ) :
    S.symplComp.modularGroup t = S.modularGroup (-t) := by
  have e : S.symplComp.toClosedSubmodule.toSubmodule.starProjection.complexLinearPart = 1 - P := by
    rw [toClosedSubmodule_symplComp]
    exact (K).complexLinearPart_starProjection_symplComp
  have h' : (1 - P).HasBorelPhase S.symplComp.modularGroup := by
    convert S.symplComp.hasBorelPhase_modularGroup using 1
    exact e.symm
  exact congrFun (h'.unique S.hasBorelPhase_modularGroup.one_sub) t

/-- The modular unitaries preserve membership in the symplectic complement. -/
@[simp↓]
public theorem modularGroup_mem_symplComp_iff (t : ℝ) (x : H) :
    S.modularGroup t x ∈ (K).symplComp ↔ x ∈ (K).symplComp := by
  simpa only [modularGroup_symplComp, neg_neg, toClosedSubmodule_symplComp] using
    S.symplComp.modularGroup_mem_iff (-t) x

/-- Each modular unitary maps the symplectic complement onto itself. -/
@[simp]
public theorem image_modularGroup_symplComp (t : ℝ) :
    S.modularGroup t '' ((K).symplComp : Set H) = ((K).symplComp : Set H) := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm, modularGroup_symm]
  exact Set.ext fun x => S.modularGroup_mem_symplComp_iff (-t) x

end StandardSubspace
