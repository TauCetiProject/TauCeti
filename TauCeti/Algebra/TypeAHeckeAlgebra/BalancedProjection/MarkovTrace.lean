/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.Complement

/-!
# Markov traces on the balanced projection algebra

A Markov trace with projection parameter `η : R` on `BalancedProjectionAlgebra R τ` is a
normalized tracial `R`-linear functional `μ` satisfying `μ (w * e n) = η * μ w` for every
`w ∈ stage R τ (n + 1)`.

Precomposing with `complementEquiv` sends `η` to `1 - η`. Comparison with Hecke Markov traces
along `heckeEquiv` is in
`TauCeti.Algebra.TypeAHeckeAlgebra.BalancedProjection.HeckeComparison.MarkovTrace`.

## Main definitions and results

* `TauCeti.BalancedProjectionAlgebra.IsMarkovTrace`: Markov trace predicate on
  `BalancedProjectionAlgebra R τ`.
* `TauCeti.BalancedProjectionAlgebra.IsMarkovTrace.unique`: uniqueness of Markov traces.
* `TauCeti.BalancedProjectionAlgebra.isMarkovTrace_character`: every scalar character is a Markov
  trace.
* `TauCeti.BalancedProjectionAlgebra.IsMarkovTrace.comp_complementEquiv`,
  `isMarkovTrace_comp_complementEquiv_iff`: complement symmetry of Markov traces.
* `TauCeti.BalancedProjectionAlgebra.isIdempotentElem_of_markov_of_map_e_eq`,
  `TauCeti.BalancedProjectionAlgebra.apply_map_eq_character_of_markov_of_map_e_eq`: Markov
  functionals through constant-generator representations are scalar characters.

## References

* H. Wenzl, *Hecke algebras of type A_n and subfactors*, Invent. Math. 92 (1988), 349–383, §§2–3.
* V. F. R. Jones, *Hecke algebra representations of braid groups and link polynomials*,
  Ann. of Math. 126 (1987), 335–388, §§5, 11.
-/

public section

namespace TauCeti.BalancedProjectionAlgebra

variable {R : Type*} [CommRing R] {τ : R}

/-- A Markov trace with projection parameter `η : R` on `BalancedProjectionAlgebra R τ`: a
normalized tracial `R`-linear functional satisfying `μ (w * e n) = η * μ w` on
`stage R τ (n + 1)`. -/
structure IsMarkovTrace (η : R) (μ : BalancedProjectionAlgebra R τ →ₗ[R] R) : Prop where
  /-- A Markov trace is normalized at `1`. -/
  map_one : μ 1 = 1
  /-- A Markov trace is tracial. -/
  map_mul_comm (x y : BalancedProjectionAlgebra R τ) : μ (x * y) = μ (y * x)
  /-- Appending `e n` to an element of `stage R τ (n + 1)` multiplies the trace by `η`. -/
  map_mul_e {n : ℕ} {w : BalancedProjectionAlgebra R τ} (hw : w ∈ stage R τ (n + 1)) :
    μ (w * e τ n) = η * μ w

namespace IsMarkovTrace

variable {η : R} {μ : BalancedProjectionAlgebra R τ →ₗ[R] R}

/-- A Markov trace recovers scalars along `algebraMap`. -/
theorem map_algebraMap (hμ : IsMarkovTrace η μ) (r : R) : μ (algebraMap R _ r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hμ.map_one, smul_eq_mul, mul_one]

/-- Every generator has trace equal to the projection parameter `η`. -/
theorem map_e (hμ : IsMarkovTrace η μ) (i : ℕ) : μ (e τ i) = η := by
  simpa [hμ.map_one] using hμ.map_mul_e (n := i) (Subalgebra.one_mem _)

/-- **Uniqueness of Markov traces.** Two Markov traces on `BalancedProjectionAlgebra R τ` with the
same parameter `η` are equal: by `toSubmodule_stage_add_two_le_iff`, the values
`μ (a * e n * b) = μ (b * a * e n) = η * μ (b * a)` determine them stage by stage. -/
theorem unique {μ' : BalancedProjectionAlgebra R τ →ₗ[R] R}
    (hμ : IsMarkovTrace η μ) (hμ' : IsMarkovTrace η μ') : μ = μ' := by
  have key (n : ℕ) : Subalgebra.toSubmodule (stage R τ (n + 1)) ≤ LinearMap.eqLocus μ μ' := by
    induction n with
    | zero =>
      intro x hx
      rw [Subalgebra.mem_toSubmodule, stage_eq_bot_of_le_one le_rfl, Algebra.mem_bot] at hx
      obtain ⟨r, rfl⟩ := hx
      rw [LinearMap.mem_eqLocus, hμ.map_algebraMap, hμ'.map_algebraMap]
    | succ n ih =>
      refine toSubmodule_stage_add_two_le_iff.2 ⟨ih, fun a ha b hb ↦ LinearMap.mem_eqLocus.2 ?_⟩
      rw [hμ.map_mul_comm, hμ'.map_mul_comm, ← mul_assoc, hμ.map_mul_e (mul_mem hb ha),
        hμ'.map_mul_e (mul_mem hb ha),
        LinearMap.mem_eqLocus.1 (ih ((Subalgebra.mem_toSubmodule _).2 (mul_mem hb ha)))]
  ext x
  obtain ⟨n, hn⟩ := exists_mem_stage x
  exact LinearMap.mem_eqLocus.1 (key n (stage_mono n.le_succ hn))

/-- Precomposing a Markov trace of parameter `η` with `complementEquiv` produces a Markov trace of
parameter `1 - η`. -/
theorem comp_complementEquiv (hμ : IsMarkovTrace η μ) :
    IsMarkovTrace (1 - η) (μ.comp (complementEquiv τ).toLinearMap) where
  map_one := by simpa using hμ.map_one
  map_mul_comm x y := by simpa using hμ.map_mul_comm (complementEquiv τ x) (complementEquiv τ y)
  map_mul_e hw := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul, complementEquiv_e,
      mul_sub, mul_one, map_sub]
    rw [hμ.map_mul_e ((complementEquiv_mem_stage_iff τ).2 hw)]
    ring

end IsMarkovTrace

/-- Each scalar character `e i ↦ c` is a Markov trace with projection parameter `c`. -/
theorem isMarkovTrace_character (c : R) (hc : IsIdempotentElem c) :
    IsMarkovTrace c (character (τ := τ) c hc).toLinearMap where
  map_one := map_one (character (τ := τ) c hc)
  map_mul_comm x y := by simp [mul_comm]
  map_mul_e _ := by simp [mul_comm]

@[simp]
theorem isMarkovTrace_comp_complementEquiv_iff {η : R}
    {μ : BalancedProjectionAlgebra R τ →ₗ[R] R} :
    IsMarkovTrace (1 - η) (μ.comp (complementEquiv τ).toLinearMap) ↔ IsMarkovTrace η μ :=
  ⟨fun h ↦ by
    have hc :
        (μ.comp (complementEquiv τ).toLinearMap).comp (complementEquiv τ).toLinearMap = μ := by
      ext x; simp
    simpa only [hc, sub_sub_cancel] using h.comp_complementEquiv,
    IsMarkovTrace.comp_complementEquiv⟩

section ConstantGenerator

variable {A F M : Type*} [Ring A] [Algebra R A] [FunLike F (BalancedProjectionAlgebra R τ) A]
  [AlgHomClass F R (BalancedProjectionAlgebra R τ) A] (φ : F) [FunLike M A R] {μ : M} {η : R}

/-- Let `φ` be a representation of the balanced projection algebra sending every generator to the
same element, and `μ` a functional with `μ 1 = 1` such that `x ↦ μ (φ x)` obeys the Markov rule
with parameter `η`. Then `η` is idempotent. -/
theorem isIdempotentElem_of_markov_of_map_e_eq (hφ : ∀ i, φ (e τ i) = φ (e τ 0)) (h1 : μ 1 = 1)
    (hmarkov : ∀ n w, w ∈ stage R τ (n + 1) → μ (φ (w * e τ n)) = η * μ (φ w)) :
    IsIdempotentElem η := by
  have hη : μ (φ (e τ 0)) = η := by
    simpa [h1] using hmarkov 0 1 (Subalgebra.one_mem _)
  have h01 := hmarkov 1 (e τ 0) (e_mem_stage (by omega))
  rw [map_mul, hφ 1, ((isIdempotentElem_e 0).map φ).eq, hη] at h01
  exact h01.symm

/-- Under the hypotheses of
`TauCeti.BalancedProjectionAlgebra.isIdempotentElem_of_markov_of_map_e_eq`, the functional
`x ↦ μ (φ x)` is the scalar character sending every generator to `η`. -/
theorem apply_map_eq_character_of_markov_of_map_e_eq [LinearMapClass M R A R]
    (hφ : ∀ i, φ (e τ i) = φ (e τ 0)) (h1 : μ 1 = 1)
    (hmarkov : ∀ n w, w ∈ stage R τ (n + 1) → μ (φ (w * e τ n)) = η * μ (φ w))
    (x : BalancedProjectionAlgebra R τ) :
    μ (φ x) = character η (isIdempotentElem_of_markov_of_map_e_eq φ hφ h1 hmarkov) x := by
  have hη : μ (φ (e τ 0)) = η := by
    simpa [h1] using hmarkov 0 1 (Subalgebra.one_mem _)
  have hη' := isIdempotentElem_of_markov_of_map_e_eq φ hφ h1 hmarkov
  rw [map_eq_character_smul_add_character_smul_of_map_e_eq φ hφ x,
    map_eq_character_smul_add_character_smul_of_map_e_eq (character η hη') (fun i ↦ by simp) x,
    map_add, map_smul, map_smul, map_sub, h1, hη, character_e]

end ConstantGenerator

end TauCeti.BalancedProjectionAlgebra
