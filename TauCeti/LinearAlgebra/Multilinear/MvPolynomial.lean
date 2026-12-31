/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multilinear forms evaluated along homogeneous polynomial families

Let `F` be an `R`-multilinear form in `m` arguments on a module `M`, let `v₁, …, v_k` be vectors in
`M` and let `q₁, …, q_k` be homogeneous polynomials of degree `d` in variables `(nₛ)_{s ∈ σ}`.
Feeding the vector `∑ⱼ qⱼ(n) vⱼ` into every argument of `F` gives a homogeneous polynomial
function of degree `d m` of `n`: expanding by multilinearity,

`F(∑ⱼ qⱼ(n) vⱼ, …, ∑ⱼ qⱼ(n) vⱼ) = ∑_{r : Fin m → Fin k} (∏ᵢ q_{r i}(n)) F(v_{r 1}, …, v_{r m})`.

This is the algebraic step showing that a top intersection number of a class depending
quadratically on integer parameters, such as the pullback of an ample class along a combination
`∑ᵢ nᵢ eᵢ` of homomorphisms of abelian varieties, is a homogeneous polynomial in those parameters.

## Main results

* `MultilinearMap.exists_isHomogeneous_eval_eq`: `n ↦ F(∑ⱼ qⱼ(n) vⱼ, …, ∑ⱼ qⱼ(n) vⱼ)` is a
  homogeneous polynomial function of degree `d m`, with coefficients in `R`.
-/

public section

open MvPolynomial

namespace MultilinearMap

/-- **A multilinear form along a homogeneous polynomial family.** Let `F` be an `R`-multilinear
form in the arguments indexed by `ι`, and `v : κ → M` a finite family of vectors. If each `q j` is
a homogeneous polynomial of degree `d`, then `n ↦ F(∑ⱼ qⱼ(n) vⱼ, …, ∑ⱼ qⱼ(n) vⱼ)` is the
evaluation of a homogeneous polynomial of degree `d |ι|` with coefficients in `R`. -/
theorem exists_isHomogeneous_eval_eq {R M ι κ σ : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [Fintype ι] [Fintype κ] (F : (ι → M) →ₘₗ[R] R) {d : ℕ}
    (q : κ → MvPolynomial σ R) (hq : ∀ j, (q j).IsHomogeneous d) (v : κ → M) :
    ∃ Q : MvPolynomial σ R, Q.IsHomogeneous (d * Fintype.card ι) ∧
      ∀ n : σ → R, Q.eval n = F fun _ ↦ ∑ j, (q j).eval n • v j := by
  classical
  refine ⟨∑ r : ι → κ, C (F fun i ↦ v (r i)) * ∏ i, q (r i), ?_, fun n ↦ ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun r _ ↦ ?_
    simpa [mul_comm d] using (isHomogeneous_C σ (F fun i ↦ v (r i))).mul
      (IsHomogeneous.prod Finset.univ (fun i ↦ q (r i)) (fun _ ↦ d) fun i _ ↦ hq (r i))
  · rw [F.map_sum, _root_.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [F.map_smul_univ (fun i ↦ (q (r i)).eval n) (fun i ↦ v (r i)), smul_eq_mul, eval_mul,
      eval_C, eval_prod, mul_comm]
    -- `map_smul_univ` is stated for semilinear maps; here the ring map is `RingHom.id R`.
    rfl

end MultilinearMap
