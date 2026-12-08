/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring

import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Root symmetry for spherical Hecke eigenvectors of `GL_N`

Let `O : ValuationSubring F` be a valuation subring of a field `F`, `K₀ = integralGL O F (Fin N)`,
and `ϖ ∈ Fˣ`.

* `TauCeti.map_eigenvalue_mul_eq_of_doubleCosetOperator`: for any commutative semiring `A`, ring
  endomorphism `σ : A →+* A`, representation `ρ` of `GL_N(F)` on an `A`-module `W` preserving a
  `σ`-sesquilinear form `B : W →ₛₗ[σ] W →ₗ[A] A`, and `K₀`-fixed eigenvector `x` of `[K₀ η_d K₀]`
  and `[K₀ η_{N - d} K₀]` with eigenvalues `t_d` and `t_rev`, assuming `K₀ η_d K₀` is a finite
  union of `K₀` cosets, Gelfand's trick with minuscule inversion gives
  `σ t_d * B x x = t_rev * B (ρ η_N x) x`.
* `TauCeti.isRoot_glnHeckePolynomial_of_doubleCosetOperator`: specializing to `A = ℂ` and
  `σ = starRingEnd ℂ`, when `B x x ≠ 0`, `q ≠ 0`, and each `K₀ η_d K₀` is a finite union of `K₀`
  cosets, the roots of `P = glnHeckePolynomial N (q : ℂ) t` (where `t d` is the
  `[K₀ η_d K₀]`-eigenvalue of `x`) are symmetric under `y ↦ q ^ (N - 1) / star y`.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, LNM 1041, Springer, 1984, pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382.

## Provenance

Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean> at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/LocalGL/SphericalChainLemma.lean`
(`New.Patching.star_heckeEigenvalue_mul_eq`, `New.Patching.isRoot_of_star_mul_mul_eq`), generalized
to arbitrary valuation subrings, commutative semirings, and sesquilinear forms with `B x x ≠ 0`.
-/

public section

open DoubleCoset HeckeRing.GLn Matrix

namespace TauCeti

section EigenvalueDuality

variable {F A W : Type*} [Field F] [CommSemiring A] [AddCommMonoid W] [Module A W] {N : ℕ}
  (O : ValuationSubring F) {σ : A →+* A} {ρ : Representation A (GL (Fin N) F) W}
  (B : W →ₛₗ[σ] W →ₗ[A] A)
  (hB : ∀ (g : GL (Fin N) F) (u v : W), B (ρ g u) (ρ g v) = B u v)
  (ϖ : Fˣ) {x : W}
  (hx : x ∈ Representation.weightSpace (ρ.comp (integralGL O F (Fin N)).subtype) 1)

include hB hx in
/-- **Sesquilinear duality of minuscule Hecke eigenvalues.** For a representation `ρ` of `GL_N(F)`
over a commutative semiring `A` preserving a `σ`-sesquilinear form `B : W →ₛₗ[σ] W →ₗ[A] A` and a
`GL_N(O)`-fixed eigenvector `x` of `[K₀ η_d K₀]` and `[K₀ η_{N - d} K₀]` with eigenvalues `t_d`
and `t_rev`, assuming `K₀ η_d K₀` is a finite union of `K₀` cosets, we have
`σ t_d * B x x = t_rev * B (ρ η_N x) x`. -/
theorem map_eigenvalue_mul_eq_of_doubleCosetOperator
    {d : Fin (N + 1)} {t_d t_rev : A}
    (hf : (integralGL O F (Fin N)).IsHeckeFunction
      ((doubleCoset (minusculeDiag ϖ N d) (integralGL O F (Fin N))
        (integralGL O F (Fin N))).indicator (1 : GL (Fin N) F → A)))
    (hd : ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d) x = t_d • x)
    (hrev : ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d.rev) x =
      t_rev • x) :
    σ t_d * B x x = t_rev * B (ρ (minusculeDiag ϖ N N) x) x := by
  set K₀ := integralGL O F (Fin N)
  set f : GL (Fin N) F → A := (doubleCoset (minusculeDiag ϖ N d) (K₀ : Set _) K₀).indicator 1
  have hxk : ∀ k ∈ K₀, ρ k x = x :=
    Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mp hx
  have hf_inv : (fun g ↦ σ (f g⁻¹)) =
      (doubleCoset (minusculeDiag ϖ N d)⁻¹ (K₀ : Set _) K₀).indicator 1 := by
    funext g
    by_cases hg : g ∈ doubleCoset (minusculeDiag ϖ N d)⁻¹ (K₀ : Set _) K₀
    · have hg' : g⁻¹ ∈ doubleCoset (minusculeDiag ϖ N d) (K₀ : Set _) K₀ := by
        rwa [← DoubleCoset.doubleCoset_inv] at hg
      simp [f, Set.indicator_of_mem hg, Set.indicator_of_mem hg']
    · have hg' : g⁻¹ ∉ doubleCoset (minusculeDiag ϖ N d) (K₀ : Set _) K₀ := by
        rwa [← DoubleCoset.doubleCoset_inv] at hg
      simp [f, Set.indicator_of_notMem hg, Set.indicator_of_notMem hg']
  have h_adj := hf.heckeOp_adjoint_integralGL O B hxk hxk hB
  rw [← ρ.heckeOperator_apply_eq_heckeOp hf.finite_support,
    ← ρ.heckeOperator_apply_eq_heckeOp (hf.dual_integralGL O σ).finite_support, hf_inv,
    ← Representation.doubleCosetOperator_def, ← Representation.doubleCosetOperator_def] at h_adj
  have h_inv := ρ.doubleCosetOperator_inv_minusculeDiag (R := O) ϖ d hx
  have hrev_val : N - (d : ℕ) = (d.rev : ℕ) := by simp [Fin.val_rev]
  rw [hrev_val] at h_inv
  rw [hd, h_inv, hrev] at h_adj
  have h_move : B x (ρ (minusculeDiag ϖ N N)⁻¹ (t_rev • x)) =
      B (ρ (minusculeDiag ϖ N N) x) (t_rev • x) := by
    rw [← hB (minusculeDiag ϖ N N) x (ρ (minusculeDiag ϖ N N)⁻¹ (t_rev • x)), ρ.self_inv_apply]
  rw [h_move] at h_adj
  simpa [map_smulₛₗ, map_smul] using h_adj

end EigenvalueDuality

section SphericalRootSymmetry

variable {F W : Type*} [Field F] [AddCommMonoid W] [Module ℂ W] {N : ℕ}
  (O : ValuationSubring F) {ρ : Representation ℂ (GL (Fin N) F) W}
  (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ)
  (hB : ∀ (g : GL (Fin N) F) (u v : W), B (ρ g u) (ρ g v) = B u v)
  (ϖ : Fˣ) {x : W}
  (hx : x ∈ Representation.weightSpace (ρ.comp (integralGL O F (Fin N)).subtype) 1)

include hB hx in
/-- **Root symmetry for spherical Hecke eigenvectors of `GL_N(F)`.** Let `x` be a `GL_N(O)`-fixed
Hecke eigenvector in a complex representation `ρ` of `GL_N(F)` preserving `B` with `B x x ≠ 0`,
and let `P = glnHeckePolynomial N (q : ℂ) t`, where `t d` is the `[K₀ η_d K₀]`-eigenvalue of `x`.
Assuming each minuscule double coset `K₀ η_d K₀` is a finite union of `K₀` cosets, for `q ≠ 0`,
`star y * y' * q = q ^ N` and `P.IsRoot y'` imply `P.IsRoot y`. -/
theorem isRoot_glnHeckePolynomial_of_doubleCosetOperator
    (hxB : B x x ≠ 0) {q : ℝ} (hq : q ≠ 0) {t : Fin (N + 1) → ℂ}
    (hf : ∀ d : Fin (N + 1), (integralGL O F (Fin N)).IsHeckeFunction
      ((doubleCoset (minusculeDiag ϖ N d) (integralGL O F (Fin N))
        (integralGL O F (Fin N))).indicator (1 : GL (Fin N) F → ℂ)))
    (ht : ∀ d : Fin (N + 1),
      ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d) x = t d • x)
    {y y' : ℂ} (hy : star y * y' * (q : ℂ) = (q : ℂ) ^ N)
    (hy' : (glnHeckePolynomial N (q : ℂ) t).IsRoot y') :
    (glnHeckePolynomial N (q : ℂ) t).IsRoot y :=
  isRoot_glnHeckePolynomial_of_star_mul_eq hq hxB
    (fun d ↦ by
      simpa [Complex.star_def] using
        map_eigenvalue_mul_eq_of_doubleCosetOperator O B hB ϖ hx (hf d) (ht d) (ht d.rev))
    hy hy'

end SphericalRootSymmetry

end TauCeti
