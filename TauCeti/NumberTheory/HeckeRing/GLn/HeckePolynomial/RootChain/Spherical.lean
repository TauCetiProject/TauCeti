/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.Basic

/-!
# Root symmetry for spherical Hecke eigenvectors of `GL_N`

Let `R` be a commutative ring, `K` a field that is an `R`-algebra, `K₀ = integralGL R K (Fin N)`
the image of `GL_N(R)` in `GL_N(K)`, and `ϖ ∈ Kˣ`.

* `TauCeti.map_eigenvalue_mul_eq_of_doubleCosetOperator`: for any commutative semiring `A`, ring
  endomorphism `σ : A →+* A`, representation `ρ` of `GL_N(K)` on an `A`-module `W` preserving a
  `σ`-sesquilinear form `B : W →ₛₗ[σ] W →ₗ[A] A`, and `K₀`-fixed eigenvector `x` of `[K₀ η_d K₀]`
  and `[K₀ η_{N - d} K₀]` with eigenvalues `t_d` and `t_rev`, the adjointness of `[K₀ η_d K₀]` and
  `[K₀ η_d⁻¹ K₀]` with minuscule inversion gives
  `σ t_d * B x x = t_rev * B (ρ η_N x) x`.
* `TauCeti.isRoot_glnHeckePolynomial_of_doubleCosetOperator`: specializing to `A = ℂ` and
  `σ = starRingEnd ℂ`, when `B x x ≠ 0` and `q ≠ 0`, the roots of
  `P = glnHeckePolynomial N (q : ℂ) t` (where `t d` is the `[K₀ η_d K₀]`-eigenvalue of `x`) are
  symmetric under `y ↦ q ^ (N - 1) / star y`.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, LNM 1041, Springer, 1984, pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382.

## Provenance

Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean> at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/LocalGL/SphericalChainLemma.lean`
(`New.Patching.star_heckeEigenvalue_mul_eq`, `New.Patching.isRoot_of_star_mul_mul_eq`), generalized
to arbitrary commutative rings `R`, commutative semirings, and sesquilinear forms with `B x x ≠ 0`.
-/

public section

open HeckeRing.GLn Matrix

namespace TauCeti

section EigenvalueDuality

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K] [CommSemiring A]
  [AddCommMonoid W] [Module A W] {N : ℕ} {σ : A →+* A} {ρ : Representation A (GL (Fin N) K) W}
  (B : W →ₛₗ[σ] W →ₗ[A] A)
  (hB : ∀ (g : GL (Fin N) K) (u v : W), B (ρ g u) (ρ g v) = B u v)
  (ϖ : Kˣ) {x : W}
  (hx : x ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin N)).subtype) 1)

open scoped Pointwise in
include hB hx in
/-- **Sesquilinear duality of minuscule Hecke eigenvalues.** For a representation `ρ` of `GL_N(K)`
over a commutative semiring `A` preserving a `σ`-sesquilinear form `B : W →ₛₗ[σ] W →ₗ[A] A` and a
`GL_N(R)`-fixed eigenvector `x` of `[K₀ η_d K₀]` and `[K₀ η_{N - d} K₀]` with eigenvalues `t_d`
and `t_rev`, we have `σ t_d * B x x = t_rev * B (ρ η_N x) x`. -/
theorem map_eigenvalue_mul_eq_of_doubleCosetOperator {d : Fin (N + 1)} {t_d t_rev : A}
    (hd : ρ.doubleCosetOperator (integralGL R K (Fin N)) (minusculeDiag ϖ N d) x = t_d • x)
    (hrev : ρ.doubleCosetOperator (integralGL R K (Fin N)) (minusculeDiag ϖ N d.rev) x =
      t_rev • x) :
    σ t_d * B x x = t_rev * B (ρ (minusculeDiag ϖ N N) x) x := by
  have hxk := Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mp hx
  -- both sides of the adjointness are the degree of the double coset times `B (ρ η_d x) x`
  have hleft := ρ.map_doubleCosetOperator_apply (B.flip x).toAddMonoidHom
    (g := minusculeDiag ϖ N d) (fun k hk ↦ by simpa [hxk k hk] using hB k (ρ _ x) x) hx
  have hright := ρ.map_doubleCosetOperator_apply (B x).toAddMonoidHom
    (g := (minusculeDiag ϖ N d)⁻¹) (fun k hk ↦ by simpa [hxk k hk] using hB k x (ρ _ x)) hx
  have hdeg : (ConjAct.toConjAct (minusculeDiag ϖ N d)⁻¹ • integralGL R K (Fin N)).relIndex
      (integralGL R K (Fin N)) = (ConjAct.toConjAct (minusculeDiag ϖ N d) •
        integralGL R K (Fin N)).relIndex (integralGL R K (Fin N)) := by
    rw [minusculeDiag_def]
    exact relIndex_conjAct_inv_integralGL_eq _
  have hadj : B (ρ.doubleCosetOperator (integralGL R K (Fin N)) (minusculeDiag ϖ N d) x) x =
      B x (ρ.doubleCosetOperator (integralGL R K (Fin N)) (minusculeDiag ϖ N d)⁻¹ x) := by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.flip_apply] at hleft hright
    rw [hleft, hright, hdeg, ← hB (minusculeDiag ϖ N d) x, ρ.self_inv_apply]
  rw [ρ.doubleCosetOperator_inv_minusculeDiag_apply ϖ d hx,
    show N - (d : ℕ) = (d.rev : ℕ) by simp [Fin.val_rev], hd, hrev,
    ← hB (minusculeDiag ϖ N N) x, ρ.self_inv_apply] at hadj
  simpa [map_smulₛₗ, map_smul] using hadj

end EigenvalueDuality

section SphericalRootSymmetry

variable {R K W : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommMonoid W] [Module ℂ W]
  {N : ℕ} {ρ : Representation ℂ (GL (Fin N) K) W}
  (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ)
  (hB : ∀ (g : GL (Fin N) K) (u v : W), B (ρ g u) (ρ g v) = B u v)
  (ϖ : Kˣ) {x : W}
  (hx : x ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin N)).subtype) 1)

include hB hx in
/-- **Root symmetry for spherical Hecke eigenvectors of `GL_N(K)`.** Let `x` be a `GL_N(R)`-fixed
Hecke eigenvector in a complex representation `ρ` of `GL_N(K)` preserving `B` with `B x x ≠ 0`,
and let `P = glnHeckePolynomial N (q : ℂ) t`, where `t d` is the `[K₀ η_d K₀]`-eigenvalue of `x`.
For `q ≠ 0`, `star y * y' * q = q ^ N` and `P.IsRoot y'` imply `P.IsRoot y`. -/
theorem isRoot_glnHeckePolynomial_of_doubleCosetOperator
    (hxB : B x x ≠ 0) {q : ℝ} (hq : q ≠ 0) {t : Fin (N + 1) → ℂ}
    (ht : ∀ d : Fin (N + 1),
      ρ.doubleCosetOperator (integralGL R K (Fin N)) (minusculeDiag ϖ N d) x = t d • x)
    {y y' : ℂ} (hy : star y * y' * (q : ℂ) = (q : ℂ) ^ N)
    (hy' : (glnHeckePolynomial N (q : ℂ) t).IsRoot y') :
    (glnHeckePolynomial N (q : ℂ) t).IsRoot y :=
  isRoot_glnHeckePolynomial_of_star_mul_eq hq hxB
    (fun d ↦ by
      simpa [Complex.star_def] using
        map_eigenvalue_mul_eq_of_doubleCosetOperator B hB ϖ hx (ht d) (ht d.rev))
    hy hy'

end SphericalRootSymmetry

end TauCeti
