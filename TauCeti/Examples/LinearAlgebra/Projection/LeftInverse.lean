/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Inductions
public import TauCeti.LinearAlgebra.Projection.LeftInverse
import Mathlib.Algebra.Polynomial.Coeff

/-!
# A left inverse for which `id - φ` does not reach the kernel

On the polynomial ring `R[X]`, multiplication by `X` has the left inverse `Polynomial.divX`,
which drops the constant coefficient and lowers the other degrees by one. The kernel of `divX`
consists of the constants, while the only polynomial fixed by `divX` is `0`: its coefficients
would all be equal, and all but finitely many of them vanish. So when `R` is nontrivial, the map
`id - φ` from the `ψ`-fixed vectors to `ker ψ`, for `φ = X * ·` and `ψ = divX`, is not surjective.
This is the shift example showing that surjectivity of that map is not a formal consequence of
`ψ ∘ₗ φ = id` (`LinearMap.ker_restrict_id_sub_of_comp_eq_id` computes only its kernel).
-/

public section

open Polynomial

namespace TauCeti.DivXLeftInverse

variable (R : Type*) [CommRing R]

/-- `Polynomial.divX` as an `R`-linear endomorphism of `R[X]`. -/
noncomputable def divXLinear : Module.End R R[X] where
  __ := divX_hom
  map_smul' a p := by simp [smul_eq_C_mul]

@[simp]
theorem divXLinear_apply (p : R[X]) : divXLinear R p = divX p :=
  divX_hom_toFun

/-- `divX` is a left inverse of multiplication by `X`. -/
theorem divXLinear_comp_mulLeft_X : divXLinear R ∘ₗ LinearMap.mulLeft R (X : R[X]) = .id :=
  LinearMap.ext fun p ↦ by
    ext n
    simp [coeff_divX, coeff_X_mul]

/-- The only polynomial fixed by `divX` is `0`. -/
theorem fixedSubmodule_divXLinear : (divXLinear R).fixedSubmodule = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
  have hp : ∀ n, p.coeff (n + 1) = p.coeff n := fun n ↦ by
    simpa [coeff_divX] using
      congr_arg (fun q : R[X] ↦ q.coeff n) ((LinearMap.mem_fixedSubmodule_iff).1 hp)
  have hc : ∀ n, p.coeff n = p.coeff 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [hp, ih]
  ext n
  rw [coeff_zero, hc, ← hc (p.natDegree + 1), coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]

/-- For `φ = X * ·` and `ψ = divX`, the map `id - φ` from the `ψ`-fixed vectors to `ker ψ` is not
surjective. -/
theorem not_surjective_restrict_id_sub [Nontrivial R] :
    ¬ Function.Surjective ((LinearMap.id - LinearMap.mulLeft R (X : R[X])).restrict
      fun _ ↦ LinearMap.id_sub_apply_mem_ker_of_mem_fixedSubmodule
        (divXLinear_comp_mulLeft_X R)) := by
  intro h
  obtain ⟨⟨p, hp⟩, hpc⟩ := h ⟨C 1, by simp⟩
  rw [fixedSubmodule_divXLinear, Submodule.mem_bot] at hp
  subst hp
  have := congr(Subtype.val $hpc)
  simp only [LinearMap.coe_restrict_apply, map_zero] at this
  exact one_ne_zero (C_injective (this.symm.trans C_0.symm))

end TauCeti.DivXLeftInverse
