/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Square-zero endomorphisms and square-zero displacements

An endomorphism `ψ` of a module with `ψ ∘ ψ = 0` defines the automorphism `1 + ψ`, with inverse
`1 - ψ` (`LinearMap.idAddEquiv`).

A linear endomorphism which is the identity on a submodule and on the quotient can still
be a nontrivial shear. If its order is invertible in the coefficient division ring, however, it
is the identity. This is the linear rigidity argument for finite actions preserving
normal coordinates: an element fixing the tangent space of a face cannot shear the
normal directions into that tangent space.

On a two-dimensional space, a square-zero endomorphism `f` has a basis `v, u` with `f u = 0` and
`f v` a multiple of `u` (`Module.End.exists_linearIndependent_of_mul_self_eq_zero`).

Square-zero displacement is invariant under an intertwining semilinear equivalence
(`LinearEquiv.sub_one_sq_eq_zero_congr_iff`).
-/

public section

namespace LinearMap

variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] (ψ : M →ₗ[R] M)
  (hψ : ψ ∘ₗ ψ = 0)

/-- For an endomorphism `ψ` with `ψ ∘ ψ = 0`, the automorphism `1 + ψ`, with inverse `1 - ψ`. -/
def idAddEquiv : M ≃ₗ[R] M :=
  .ofLinearMap (.id + ψ) (.id - ψ) (by simp [add_comp, comp_sub, hψ])
    (by simp [sub_comp, comp_add, hψ])

/-- The automorphism `ψ.idAddEquiv hψ` sends `x` to `x + ψ x`. -/
@[simp]
theorem idAddEquiv_apply (x : M) : ψ.idAddEquiv hψ x = x + ψ x :=
  (rfl)

/-- The inverse of `ψ.idAddEquiv hψ` sends `x` to `x - ψ x`. -/
@[simp]
theorem idAddEquiv_symm_apply (x : M) : (ψ.idAddEquiv hψ).symm x = x - ψ x :=
  (rfl)

end LinearMap

namespace LinearEquiv

open Module

-- Not a simp lemma: the target endomorphism is not determined by the left-hand side.
/-- Intertwining semilinear equivalences preserve square-zero displacement: if `e` intertwines `u`
with `v`, then `(u - 1) ^ 2 = 0` if and only if `(v - 1) ^ 2 = 0`. -/
theorem sub_one_sq_eq_zero_congr_iff {R S M N : Type*} [Semiring R] [Semiring S] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ']
    [RingHomInvPair σ' σ] {u : End R M} {v : End S N} (e : M ≃ₛₗ[σ] N)
    (h : e.toLinearMap ∘ₛₗ u = v ∘ₛₗ e.toLinearMap) : (u - 1) ^ 2 = 0 ↔ (v - 1) ^ 2 = 0 := by
  simp only [pow_two, End.mul_eq_comp]
  refine (e.comp_self_eq_zero_iff_of_comp_eq ?_).symm
  simpa only [LinearMap.comp_sub, LinearMap.sub_comp, End.one_eq_id, LinearMap.comp_id,
    LinearMap.id_comp] using congrArg (fun f ↦ f - e.toLinearMap) h

end LinearEquiv

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- A finite-order endomorphism whose displacement from the identity has square zero is
the identity, provided the order is nonzero in the coefficient division ring.
No finite-dimensionality hypothesis is needed. -/
theorem eq_one_of_pow_eq_one_of_sub_one_sq_eq_zero (f : Module.End K V) {n : ℕ}
    (hn : (n : K) ≠ 0) (hpow : f ^ n = 1) (hsq : (f - 1) ^ 2 = 0) : f = 1 := by
  have hfix (v : V) : f (f v - v) = f v - v := by
    have h := LinearMap.congr_fun hsq v
    simpa [pow_two, mul_apply_eq_comp, sub_eq_zero] using h
  have hiter (m : ℕ) (v : V) : (f ^ m) v = v + (m : K) • (f v - v) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, hfix, Nat.cast_succ,
        add_smul, one_smul]
      abel
  ext v
  have h : (n : K) • (f v - v) = 0 := by
    simpa [hpow] using (hiter n v).symm
  exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hn)

/-- A finite-order endomorphism acting trivially on both a submodule and the quotient is
the identity, when its order is nonzero in the coefficient division ring. The quotient condition
is expressed without choosing a quotient carrier, as containment of the displacement range. -/
theorem eq_one_of_pow_eq_one_of_range_sub_one_le (f : Module.End K V) (W : Submodule K V)
    {n : ℕ} (hn : (n : K) ≠ 0) (hpow : f ^ n = 1)
    (hfixed : W ≤ LinearMap.ker (f - 1)) (hrange : LinearMap.range (f - 1) ≤ W) : f = 1 := by
  apply f.eq_one_of_pow_eq_one_of_sub_one_sq_eq_zero hn hpow
  rw [pow_two, Module.End.mul_eq_comp, ← LinearMap.range_le_ker_iff]
  exact hrange.trans hfixed

/-- A finite-order endomorphism `f` with `q ∘ f = q` that fixes `ker q` pointwise is the identity,
when its order is nonzero in the coefficient division ring. -/
theorem eq_one_of_pow_eq_one_of_comp_ker_subtype_eq {W : Type*} [AddCommGroup W] [Module K W]
    (f : Module.End K V) (q : V →ₗ[K] W) {n : ℕ} (hn : (n : K) ≠ 0) (hpow : f ^ n = 1)
    (hnormal : q ∘ₗ f = q) (hface : f ∘ₗ (LinearMap.ker q).subtype = (LinearMap.ker q).subtype) :
    f = 1 := by
  refine f.eq_one_of_pow_eq_one_of_range_sub_one_le (LinearMap.ker q) hn hpow ?_ ?_
  · rw [LinearMap.le_ker_iff_comp_subtype_eq_zero, Module.End.one_eq_id,
      LinearMap.sub_comp, LinearMap.id_comp, sub_eq_zero]
    exact hface
  · rw [LinearMap.range_le_ker_iff, Module.End.one_eq_id, LinearMap.comp_sub, LinearMap.comp_id,
      sub_eq_zero]
    exact hnormal

/-- On a two-dimensional space, an endomorphism `f` with `f * f = 0` has a basis `v, u` with
`f u = 0` and `f v` a multiple of `u`. -/
theorem exists_linearIndependent_of_mul_self_eq_zero (f : Module.End K V)
    (hV : Module.finrank K V = 2) (hf : f * f = 0) :
    ∃ v u : V, LinearIndependent K ![v, u] ∧ f u = 0 ∧ ∃ s : K, f v = s • u := by
  by_cases h : f = 0
  · have : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq K V hV
    refine ⟨b 0, b 1, ?_, by simp [h], 0, by simp [h]⟩
    convert b.linearIndependent using 1
    ext i
    fin_cases i <;> rfl
  · obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra! h'
      exact h (LinearMap.ext h')
    refine ⟨v, f v, LinearIndependent.pair_iff.2 fun s t hst ↦ ?_, ?_, 1, (one_smul _ _).symm⟩
    · have hs : s • f v = 0 := by
        simpa [← mul_apply_eq_comp, hf] using congrArg f hst
      have hs0 : s = 0 := (smul_eq_zero.1 hs).resolve_right hv
      subst hs0
      exact ⟨rfl, (smul_eq_zero.1 (by simpa using hst)).resolve_right hv⟩
    · rw [← mul_apply_eq_comp, hf, LinearMap.zero_apply]

end Module.End
