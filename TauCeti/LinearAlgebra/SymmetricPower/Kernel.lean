/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricPower.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The kernel of a symmetric power

Over a field, two linear maps induce the same positive-degree symmetric power exactly
when they differ by a root of unity of order dividing the degree. Testing pure powers
against linear forms detects proportionality at each vector. A mixed tensor then fixes
the same scalar for all vectors, without division by the factorial of the degree.
-/

public section

open scoped TensorProduct

namespace SymmetricPower

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ} {f g : V →ₗ[K] W}

private theorem pow_apply_eq_of_map_eq (h : map (ι := Fin d) f = map g)
    (v : V) (ℓ : Module.Dual K W) : ℓ (f v) ^ d = ℓ (g v) ^ d := by
  have he := LinearMap.congr_fun h (⨂ₛ[K] (_ : Fin d), v)
  rw [map_tprod, map_tprod] at he
  simpa using congrArg (fun x ↦ SymmetricAlgebra.lift ℓ (toSymmetricAlgebra K W d x)) he

/-- Two linear maps inducing the same positive symmetric power differ by a scalar
whose order divides the degree. -/
theorem map_eq_map_iff (hd : d ≠ 0) :
    map (ι := Fin d) f = map g ↔ ∃ a : K, a ^ d = 1 ∧ f = a • g := by
  have hscale (a : K) (ha : a ^ d = 1) : map (ι := Fin d) (a • g) = map g := by
    simp [ha]
  constructor
  · intro h
    have hspan (v : V) : f v ∈ Submodule.span K {g v} := by
      by_contra hout
      obtain ⟨ℓ, hne, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hout inferInstance
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_eq_bot] at hzero
      exact pow_ne_zero d hne ((pow_apply_eq_of_map_eq h v ℓ).trans (by rw [hzero, zero_pow hd]))
    by_cases hg : ∀ v, g v = 0
    · refine ⟨1, one_pow _, LinearMap.ext fun v ↦ ?_⟩
      simpa [hg] using hspan v
    obtain ⟨v, hv⟩ := not_forall.mp hg
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan v)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one K hv
    have ha' : a ^ d = 1 := by
      simpa [← ha, hℓ] using pow_apply_eq_of_map_eq h v ℓ
    refine ⟨a, ha', ?_⟩
    have he := h.trans (hscale a ha').symm
    have hne : f v ≠ 0 := by
      rw [← ha]
      exact smul_ne_zero ((pow_ne_zero_iff hd).mp (by rw [ha']; exact one_ne_zero)) hv
    -- Cancel the common factors contributed by v in the symmetric algebra.
    obtain _ | n := d
    · contradiction
    refine LinearMap.ext fun x ↦ SymmetricAlgebra.ι_injective K W ?_
    have hinj := SymmetricAlgebra.ι_injective K W
    apply mul_right_cancel₀ (pow_ne_zero n ((map_ne_zero_iff _ hinj).mpr hne))
    let m : Fin (n + 1) → V := Fin.cons x (fun _ ↦ v)
    have ht := LinearMap.congr_fun he (⨂ₛ[K] i, m i)
    rw [map_tprod, map_tprod] at ht
    simpa [m, Fin.prod_univ_succ, ← ha] using congrArg (toSymmetricAlgebra K W (n + 1)) ht
  · rintro ⟨a, ha, rfl⟩
    exact hscale a ha

end SymmetricPower
