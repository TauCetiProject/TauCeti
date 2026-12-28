/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A dimension bound for nilpotence

A nilpotent endomorphism of a finite-dimensional vector space is killed by every power at least
the dimension of the space. The bound is uniform in the endomorphism, so it can be used when
studying families of nilpotent operators. It also includes the zero-dimensional space, where
the zeroth power is already zero.

Nilpotence also pulls back along an injective map intertwining two endomorphisms
(`Module.End.isNilpotent_of_comp_eq_comp`), and a nilpotent endomorphism whose kernels stop
growing at the `ℓ`-th power is already killed by that power
(`Module.End.pow_eq_zero_of_ker_pow_succ_le`). A nilpotent endomorphism with
finitely generated kernel acts on a finitely generated module over a Noetherian ring
(`Module.End.finite_of_pow_eq_zero_of_finite_ker`).
-/

public section

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- A nilpotent endomorphism vanishes to every power at least the dimension of its space. -/
theorem pow_eq_zero_of_finrank_le (f : End K V) (hf : IsNilpotent f) {n : ℕ}
    (hn : finrank K V ≤ n) : f ^ n = 0 := by
  apply LinearMap.ker_eq_top.mp
  obtain ⟨k, hk⟩ := hf
  apply top_unique
  calc
    ⊤ = LinearMap.ker (f ^ k) := by rw [hk, LinearMap.ker_zero]
    _ ≤ LinearMap.ker (f ^ finrank K V) := ker_pow_le_ker_pow_finrank f k
    _ = LinearMap.ker (f ^ n) := (ker_pow_eq_ker_pow_finrank_of_le hn).symm

end Module.End

namespace Module.End

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N]

/-- **Nilpotence pulls back along an injective intertwining map.** If `j : M → N` is injective
and `j ∘ f = g ∘ j`, then `f` is nilpotent whenever `g` is: `j ∘ f ^ m = g ^ m ∘ j`. -/
theorem isNilpotent_of_comp_eq_comp {f : End R M} {g : End R N} {j : M →ₗ[R] N}
    (hj : Function.Injective j) (h : j ∘ₗ f = g ∘ₗ j) (hg : IsNilpotent g) : IsNilpotent f := by
  obtain ⟨m, hm⟩ := hg
  refine ⟨m, LinearMap.ext fun x ↦ hj ?_⟩
  simpa [hm] using (LinearMap.congr_fun (commute_pow_left_of_commute h.symm m) x).symm

/-- **The kernels of the powers of a nilpotent endomorphism grow until they exhaust the module.**
If `f` is nilpotent and `ker (f ^ (ℓ + 1)) ≤ ker (f ^ ℓ)`, then `f ^ ℓ = 0`. -/
theorem pow_eq_zero_of_ker_pow_succ_le {f : End R M} (hf : IsNilpotent f) {ℓ : ℕ}
    (h : LinearMap.ker (f ^ (ℓ + 1)) ≤ LinearMap.ker (f ^ ℓ)) : f ^ ℓ = 0 := by
  obtain ⟨k, hk⟩ := hf
  -- `ker (f ^ (ℓ + j)) ≤ ker (f ^ ℓ)` for every `j`, by applying `h` to `f ^ j x`.
  have hle (j : ℕ) : LinearMap.ker (f ^ (ℓ + j)) ≤ LinearMap.ker (f ^ ℓ) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      intro x hx
      have := @h ((f ^ j) x) (by
        simpa [← mul_apply_eq_comp, ← pow_add, add_assoc, add_comm, add_left_comm] using hx)
      exact ih (by simpa [← mul_apply_eq_comp, ← pow_add, add_comm] using this)
  ext x
  exact hle k (by simp [pow_add, hk])

end Module.End

namespace Module.End

variable {K V : Type*} [Ring K] [IsNoetherianRing K] [AddCommGroup V] [Module K V]

/-- Over a Noetherian ring, a nilpotent endomorphism with finitely generated kernel acts on a
finitely generated module. -/
theorem finite_of_pow_eq_zero_of_finite_ker {f : Module.End K V} {n : ℕ} (hn : f ^ n = 0)
    (hfin : Module.Finite K (LinearMap.ker f)) : Module.Finite K V := by
  have hfg : ∀ k : ℕ, (LinearMap.ker (f ^ k)).FG := by
    intro k
    induction k with
    | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]; exact Submodule.fg_bot
    | succ k ih =>
      refine Submodule.fg_of_fg_map_of_fg_inf_ker f (s := LinearMap.ker (f ^ (k + 1))) ?_ ?_
      · refine Submodule.FG.of_le ih ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, pow_succ, Module.End.mul_eq_comp,
          LinearMap.comp_apply] at hv
        exact hv
      · exact Submodule.FG.of_le (Module.Finite.iff_fg.1 hfin) inf_le_right
  have h := hfg n
  rw [hn, LinearMap.ker_zero] at h
  exact Module.finite_def.2 h

end Module.End
