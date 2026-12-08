/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
public import TauCeti.RepresentationTheory.HeckeOperator

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Root symmetry and root chains for spherical Hecke eigenvectors of `GL_N`

Let `O : ValuationSubring F` be a valuation subring of a field `F`, `K₀ = integralGL O F (Fin N)`,
and `ϖ ∈ Fˣ`. For a complex representation `ρ` of `GL_N(F)` carrying a `ρ`-invariant sesquilinear
form `B` (conjugate-linear in the first variable) and a `K₀`-fixed eigenvector `x` of the minuscule
double coset operators `T_d = [K₀ η_d K₀]` with eigenvalues `t_d`:

* `HeckeRing.GLn.doubleCosetOperator_inv_minusculeDiag`: on `K₀`-fixed vectors, `[K₀ η_j⁻¹ K₀]`
  acts as `ρ(η_n⁻¹) ∘ [K₀ η_{n - j} K₀]`.
* `HeckeRing.GLn.star_eigenvalue_mul_eq_of_doubleCosetOperator`: Gelfand's trick with minuscule
  inversion gives `star t_d * B x x = t_{N - d} * B (ρ η_N x) x`.
* `HeckeRing.GLn.isRoot_glnHeckePolynomial_of_doubleCosetOperator`: when `B x x ≠ 0` and `q ≠ 0`,
  the roots of `P = glnHeckePolynomial N (q : ℂ) t` are symmetric under `y ↦ q ^ (N - 1) / star y`.
* `HeckeRing.GLn.isRoot_glnHeckePolynomial_mul_pow_of_doubleCosetOperator`: combining root
  symmetry with any top-root lower bound `q ^ N / q ^ 2 ≤ ‖r‖ ^ 2`, any root `c` of `P` with
  `‖c‖ ^ 2 * q ^ k = q ^ N` generates the root chain `c, c * q, …, c * q ^ (k - 1)`.

## References

* J. Bernstein, *P-invariant distributions on GL(N) and the classification of unitary
  representations of GL(N) (non-Archimedean case)*, LNM 1041, Springer, 1984, pp. 50–102.
* M. Tadić, *Classification of unitary representations in irreducible representations of general
  linear group (non-Archimedean case)*, Ann. Sci. Éc. Norm. Supér. (4) 19 (1986), 335–382.

## Provenance

Adapted from `grh-lean` (<https://github.com/lsernau/grh-lean> at commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), `src/Lib/Weil/Unramified/HeckeGL.lean` (`New.heckeGL_dual`) and
`src/Lib/LocalGL/SphericalChainLemma.lean` (`New.Patching.star_heckeEigenvalue_mul_eq`,
`New.Patching.isRoot_of_star_mul_mul_eq`, `New.Patching.isRoot_chain_of_norm`), generalized to
arbitrary valuation subrings and arbitrary sesquilinear forms with `B x x ≠ 0`.
-/

public section

open DoubleCoset Matrix TauCeti

namespace HeckeRing.GLn

section InversionOperator

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- **Inversion duality for minuscule double coset operators on representations.** On any
`GL_n(R)`-fixed vector `v`, the inverse minuscule double coset operator `[K₀ η_j⁻¹ K₀]` equals
`ρ(η_n⁻¹)` applied to `[K₀ η_{n - j} K₀]`. -/
theorem doubleCosetOperator_inv_minusculeDiag
    (ρ : Representation A (GL (Fin n) K) W) (π : Kˣ) (j : ℕ) {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n j)⁻¹ v =
      ρ (minusculeDiag π n n)⁻¹
        (ρ.doubleCosetOperator (integralGL R K (Fin n)) (minusculeDiag π n (n - j)) v) := by
  classical
  set K₀ := integralGL R K (Fin n)
  have hsub : n - min j n = n - j := by omega
  have hmem (g : GL (Fin n) K) :
      g ∈ doubleCoset (minusculeDiag π n j)⁻¹ K₀ K₀ ↔
        (minusculeDiag π n n)⁻¹⁻¹ * g ∈ doubleCoset (minusculeDiag π n (n - j)) K₀ K₀ := by
    rw [inv_inv, ← minusculeDiag_min π n j, ← hsub, ← DoubleCoset.doubleCoset_eq_of_mem
        (minusculeDiag_self_mul_inv_mem_doubleCoset (R := R) π (min_le_right j n)),
      DoubleCoset.mul_mem_doubleCoset_mul_iff_of_mem_center (minusculeDiag_self_mem_center π n)]
  have hfun :
      (doubleCoset (minusculeDiag π n j)⁻¹ K₀ K₀).indicator (1 : GL (Fin n) K → A) =
        fun g ↦ (doubleCoset (minusculeDiag π n (n - j)) K₀ K₀).indicator 1
          ((minusculeDiag π n n)⁻¹⁻¹ * g) := by
    funext g
    by_cases hg : g ∈ doubleCoset (minusculeDiag π n j)⁻¹ K₀ K₀
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem ((hmem g).mp hg)]; rfl
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem (mt (hmem g).mpr hg)]
  rw [Representation.doubleCosetOperator_def, hfun, Representation.heckeOperator_apply_comp_inv_mul
    (fun g k hk ↦ DoubleCoset.indicator_doubleCoset_mul_right _ g hk) hv,
    Representation.doubleCosetOperator_def]

end InversionOperator

section SphericalRootChain

variable {F W : Type*} [Field F] [AddCommMonoid W] [Module ℂ W] {N : ℕ}
  (O : ValuationSubring F) {ρ : Representation ℂ (GL (Fin N) F) W}
  (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ)
  (hB : ∀ (g : GL (Fin N) F) (u v : W), B (ρ g u) (ρ g v) = B u v)
  (ϖ : Fˣ) {x : W}
  (hx : x ∈ Representation.weightSpace (ρ.comp (integralGL O F (Fin N)).subtype) 1)

include hB hx in
/-- **Hermitian duality of minuscule Hecke eigenvalues.** For a complex representation `ρ` of
`GL_N(F)` preserving a sesquilinear form `B` (conjugate-linear in the first variable) and a
`GL_N(O)`-fixed eigenvector `x` of `[K₀ η_d K₀]` and `[K₀ η_{N - d} K₀]` with eigenvalues `t_d`
and `t_rev`, we have `star t_d * B x x = t_rev * B (ρ η_N x) x`. -/
theorem star_eigenvalue_mul_eq_of_doubleCosetOperator
    {d : Fin (N + 1)} {t_d t_rev : ℂ}
    (hf : (integralGL O F (Fin N)).IsHeckeFunction
      ((doubleCoset (minusculeDiag ϖ N d) (integralGL O F (Fin N))
        (integralGL O F (Fin N))).indicator (1 : GL (Fin N) F → ℂ)))
    (hd : ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d) x = t_d • x)
    (hrev : ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d.rev) x =
      t_rev • x) :
    star t_d * B x x = t_rev * B (ρ (minusculeDiag ϖ N N) x) x := by
  set K₀ := integralGL O F (Fin N)
  set f : GL (Fin N) F → ℂ := (doubleCoset (minusculeDiag ϖ N d) (K₀ : Set _) K₀).indicator 1
  have hxk : ∀ k ∈ K₀, ρ k x = x :=
    Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.mp hx
  have hOp_eq {g : GL (Fin N) F → ℂ} (hg : K₀.IsHeckeFunction g) :
      ρ.heckeOperator K₀ g x = ρ.heckeOp K₀ g x := by
    have hfin : (Function.support fun q : GL (Fin N) F ⧸ K₀ ↦ g q.out).Finite := hg.finite_support
    rw [Representation.heckeOperator_eq_sum hfin, LinearMap.sum_apply,
      Representation.heckeOp_def, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)]
    · simp only [LinearMap.smul_apply]
    · exact fun q hq ↦ hfin.mem_toFinset.mpr fun h0 ↦ hq (by simp [h0])
  have hf_inv : (fun g ↦ (starRingEnd ℂ) (f g⁻¹)) =
      (doubleCoset (minusculeDiag ϖ N d)⁻¹ (K₀ : Set _) K₀).indicator 1 :=
    DoubleCoset.indicator_doubleCoset_star_inv K₀ K₀ (minusculeDiag ϖ N d)
  have h_adj := hf.heckeOp_adjoint_integralGL O B hxk hxk hB
  rw [← hOp_eq hf, ← hOp_eq (hf.dual_integralGL O (starRingEnd ℂ)), hf_inv,
    ← Representation.doubleCosetOperator_def, ← Representation.doubleCosetOperator_def] at h_adj
  have h_inv := doubleCosetOperator_inv_minusculeDiag (R := O) ρ ϖ d hx
  have hrev_val : N - (d : ℕ) = (d.rev : ℕ) := by simp [Fin.val_rev]
  rw [hrev_val] at h_inv
  rwa [hd, h_inv, hrev, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, ← Complex.star_def,
    ← hB (minusculeDiag ϖ N N) x (ρ (minusculeDiag ϖ N N)⁻¹ (t_rev • x)), ρ.self_inv_apply,
    map_smul, smul_eq_mul] at h_adj

include hB hx in
/-- **Root symmetry for spherical Hecke eigenvectors of `GL_N(F)`.** Let `x` be a `GL_N(O)`-fixed
Hecke eigenvector in a complex representation `ρ` of `GL_N(F)` preserving `B` with `B x x ≠ 0`.
For `q ≠ 0`, `star y * y' * q = q ^ N` and `P.IsRoot y'` imply `P.IsRoot y`. -/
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
  TauCeti.isRoot_glnHeckePolynomial_of_star_mul_eq hq hxB
    (fun d ↦ star_eigenvalue_mul_eq_of_doubleCosetOperator O B hB ϖ hx (hf d) (ht d) (ht d.rev))
    hy hy'

include hB hx in
/-- **Root-chain propagation for spherical Hecke eigenvectors of `GL_N(F)`.** Under the hypotheses
of `HeckeRing.GLn.isRoot_glnHeckePolynomial_of_doubleCosetOperator` with `1 < q`, if every top
root `r` satisfies `q ^ N / q ^ 2 ≤ ‖r‖ ^ 2`, then any root `c` of `P` with
`‖c‖ ^ 2 * q ^ k = q ^ N` generates the root chain `c, c * q, …, c * q ^ (k - 1)`. -/
theorem isRoot_glnHeckePolynomial_mul_pow_of_doubleCosetOperator
    (hxB : B x x ≠ 0) {q : ℝ} (hq : 1 < q) {t : Fin (N + 1) → ℂ}
    (hf : ∀ d : Fin (N + 1), (integralGL O F (Fin N)).IsHeckeFunction
      ((doubleCoset (minusculeDiag ϖ N d) (integralGL O F (Fin N))
        (integralGL O F (Fin N))).indicator (1 : GL (Fin N) F → ℂ)))
    (ht : ∀ d : Fin (N + 1),
      ρ.doubleCosetOperator (integralGL O F (Fin N)) (minusculeDiag ϖ N d) x = t d • x)
    (h_top : ∀ r : ℂ, (glnHeckePolynomial N (q : ℂ) t).IsRoot r →
      ¬ (glnHeckePolynomial N (q : ℂ) t).IsRoot ((q : ℂ) * r) → q ^ N / q ^ 2 ≤ ‖r‖ ^ 2)
    {c : ℂ} {k : ℕ} (hc : (glnHeckePolynomial N (q : ℂ) t).IsRoot c)
    (h_norm : ‖c‖ ^ 2 * q ^ k = q ^ N) {i : ℕ} (hi : i < k) :
    (glnHeckePolynomial N (q : ℂ) t).IsRoot (c * (q : ℂ) ^ i) :=
  TauCeti.isRoot_glnHeckePolynomial_mul_pow_of_norm_sq_mul_pow_eq hq hxB
    (fun d ↦ star_eigenvalue_mul_eq_of_doubleCosetOperator O B hB ϖ hx (hf d) (ht d) (ht d.rev))
    h_top hc h_norm hi

end SphericalRootChain
end HeckeRing.GLn
