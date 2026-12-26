/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.Lift.Through
public import TauCeti.GroupTheory.CrossedCocycle.NormalCoefficients

/-!
# Lifts of a homomorphism are crossed cocycles

Let `π : E →* G` be a homomorphism with kernel `K`, and let `φ₀ : Γ →* E` be one lift of
`φ : Γ →* G`. Then each lift of `φ` is `γ ↦ c γ * φ₀ γ` for a unique crossed cocycle `c` of `Γ` with
values in `K`, where `Γ` acts on `K` by conjugation through `φ₀`. Conjugation of a lift by an
element of `K` is the gauge action on its crossed cocycle.

This is `Subgroup.liftEquiv` for the subtype `MonoidHom.LiftThrough`, and it is the version without
topology of `MonoidHom.continuousLiftEquiv`. The kernel is a subgroup `K` with a proof of
`K = π.ker`, so that the result applies to a named kernel such as `TauCeti.tangentKer`.

## Main declarations

* `MonoidHom.LiftThrough.crossedCocycleEquiv`: crossed cocycles with values in the kernel are lifts.
* `MonoidHom.LiftThrough.crossedCocycleEquiv_smul`: the gauge action is conjugation of lifts.
-/

public section

open TauCeti

namespace MonoidHom.LiftThrough

variable {Γ G E : Type*} [Monoid Γ] [MulOneClass G] [Group E] {π : E →* G} {φ : Γ →* G}
  {φ₀ : Γ →* E} {K : Subgroup E} [K.Normal]

/-- **Lifts are crossed cocycles.** For a lift `φ₀` of `φ` through `π`, the crossed cocycles `c`
with values in the kernel `K` of `π`, for conjugation through `φ₀`, correspond to the lifts
`γ ↦ c γ * φ₀ γ` of `φ`. -/
def crossedCocycleEquiv (hK : K = π.ker) (h : π.comp φ₀ = φ) :
    CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ₀) ≃ LiftThrough π φ :=
  (K.liftEquiv φ₀).trans <| Equiv.subtypeEquivRight fun ψ ↦ by
    subst hK
    rw [mk'_ker_comp_eq_iff, h]

/-- The lift of a crossed cocycle `c` has the value `c γ * φ₀ γ` at `γ`. -/
@[simp]
theorem coe_crossedCocycleEquiv_apply (hK : K = π.ker) (h : π.comp φ₀ = φ)
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ₀)) (γ : Γ) :
    (crossedCocycleEquiv hK h c).val γ = (c γ : E) * φ₀ γ :=
  K.coe_liftEquiv_apply φ₀ c γ

/-- The crossed cocycle of a lift `σ` has the value `σ γ * (φ₀ γ)⁻¹` at `γ`. -/
@[simp]
theorem coe_crossedCocycleEquiv_symm_apply (hK : K = π.ker) (h : π.comp φ₀ = φ)
    (σ : LiftThrough π φ) (γ : Γ) :
    ((crossedCocycleEquiv hK h).symm σ γ : E) = σ.val γ * (φ₀ γ)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← coe_crossedCocycleEquiv_apply hK h, Equiv.apply_symm_apply]

/-- The unit crossed cocycle corresponds to the chosen lift `φ₀`. -/
@[simp]
theorem crossedCocycleEquiv_one (hK : K = π.ker) (h : π.comp φ₀ = φ) :
    crossedCocycleEquiv hK h 1 = ⟨φ₀, h⟩ :=
  LiftThrough.ext fun γ ↦ by simp

/-- Gauge of a crossed cocycle by `k` is conjugation of its lift by `k`. -/
theorem crossedCocycleEquiv_smul (hK : K = π.ker) (h : π.comp φ₀ = φ) (k : K)
    (c : CrossedCocycle ((MulAut.conjNormal : E →* MulAut K).comp φ₀)) :
    letI := conjugation (φ := φ) hK.le
    crossedCocycleEquiv hK h (k • c) = k • crossedCocycleEquiv hK h c := by
  refine LiftThrough.ext fun γ ↦ ?_
  rw [conjugation_coe_smul_apply]
  exact DFunLike.congr_fun (K.coe_liftEquiv_smul φ₀ k c) γ

/-- Conjugation of a lift by `k` is gauge of its crossed cocycle by `k`. -/
theorem crossedCocycleEquiv_symm_smul (hK : K = π.ker) (h : π.comp φ₀ = φ) (k : K)
    (σ : LiftThrough π φ) :
    letI := conjugation (φ := φ) hK.le
    (crossedCocycleEquiv hK h).symm (k • σ) = k • (crossedCocycleEquiv hK h).symm σ := by
  rw [Equiv.symm_apply_eq, crossedCocycleEquiv_smul, Equiv.apply_symm_apply]

end MonoidHom.LiftThrough
