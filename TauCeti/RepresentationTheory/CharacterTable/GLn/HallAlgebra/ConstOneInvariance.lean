/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau

/-!
# Invariance of Hall-algebra pairings under multiplication by `𝟙` and `μ`

When a cuspidal function `f` supported in rank `d` satisfies `∂_{d, f} B = 0` in `HallAlgebra k`,
the Leibniz rule for `∂_{d, f}` and Hall-algebra adjunction yield
`⟨∏_{i ∈ s} f_i, A * B⟩_r = B o * ⟨∏_{i ∈ s} f_i, A⟩_r` for any rank-`0` class `o`.
Specializing to `B = 𝟙` (`constOne`) gives invariance under right multiplication by `𝟙` and
`μ = moebius`, orthogonality to `𝟙` for any product with a fixed-rank factor orthogonal to `𝟙`,
and the specialization to Green's cuspidal functions `τ_P` with `P(0) ≠ 0` and `P(1) ≠ 0`.

## Main results

* `TauCeti.HallAlgebra.rankInner_prod_mul_of_mulAdjoint_eq_zero`:
  `⟨∏_{i ∈ s} f_i, A * B⟩_r = B o * ⟨∏_{i ∈ s} f_i, A⟩_r` when each `∂_{d_i, f_i} B = 0`.
* `TauCeti.HallAlgebra.rankInner_prod_mul_constOne` and
  `TauCeti.HallAlgebra.rankInner_prod_mul_moebius`: invariance under right multiplication by `𝟙`
  and `μ` when each `⟨f_i, 𝟙⟩_{d_i} = 0`.
* `TauCeti.HallAlgebra.rankInner_mul_constOne_eq_zero`: `⟨f * F, 𝟙⟩_r = 0` whenever `f` is
  supported in rank `d` with `⟨f, 𝟙⟩_d = 0`.
* `TauCeti.HallAlgebra.rankInner_prod_greenTau_mul_constOne`: invariance
  `⟨∏_{P ∈ s} τ_P, A * 𝟙⟩_r = ⟨∏_{P ∈ s} τ_P, A⟩_r` for irreducible `P ∈ s` with `P(0) ≠ 0`,
  `P(1) ≠ 0`, and a root in `K`.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean at commit 647eeedb4f0aad9f7b0068b7d46818b5e505f4fe,
  Apache 2.0, Copyright 2026 Anthropic PBC): `New.rankInner_labelChar_mul_constOne`, generalized
  to arbitrary multisets of cuspidal functions and irreducible polynomials over an extension `K`.
-/

public section

open Polynomial TauCeti.SimilarityClass ComplexConjugate

namespace TauCeti.HallAlgebra

section General

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and satisfies
`∂_{d i, f i} B = 0`, then right multiplication by `B` scales the rank-`r` inner product with
`∏_{i ∈ s} f i` by the rank-`0` value `B o`. -/
theorem rankInner_prod_mul_of_mulAdjoint_eq_zero {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} {B : HallAlgebra k}
    (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (hB : ∀ i ∈ s, mulAdjoint (d i) (f i) B = 0) (r : ℕ) (A : HallAlgebra k)
    {o : SimilarityClass k} (ho : o.dim = 0) :
    rankInner r (s.map f).prod (A * B) = B o * rankInner r (s.map f).prod A := by
  induction s using Multiset.induction_on generalizing r A with
  | empty =>
    by_cases hr : r = 0
    · subst hr
      have h_adj := rankInner_mul_eq_sum_mulAdjoint 0 A B 1
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, rankInner_zero _ _ ho,
        rankInner_zero _ _ ho, mulAdjoint_one, smul_apply, rankInner_zero _ _ ho] at h_adj
      simp only [one_apply, ho, ↓reduceIte, mul_one] at h_adj
      have h_mul : (A * B) o = A o * B o := by simpa using congrArg conj h_adj
      simp [rankInner_zero _ _ ho, ho, h_mul, mul_comm (A o)]
    · have h1 : ∀ c : SimilarityClass k, c.dim = r → (1 : HallAlgebra k) c = 0 :=
        fun c hc ↦ by simp [one_apply, hc, hr]
      simp [rankInner_eq_zero_of_left h1]
  | cons i s ih =>
    have hi : i ∈ i ::ₘ s := Multiset.mem_cons_self i s
    have h_sub : ∀ j ∈ s, j ∈ i ::ₘ s := fun _ hj ↦ Multiset.mem_cons_of_mem hj
    simp only [Multiset.map_cons, Multiset.prod_cons]
    by_cases hdi : d i = 0
    · have h0 := congrFun (hB i hi)
      simp only [hdi, mulAdjoint_apply, rankInner_zero _ _ ho,
        blockAverage_of_dim_eq_zero_right _ ho, zero_apply, mul_eq_zero, map_eq_zero] at h0
      by_cases hfi : f i o = 0
      · have hfi_zero : f i = 0 := ext fun c ↦ by
          by_cases hc : c.dim = 0
          · rwa [eq_of_dim_eq_zero hc ho]
          · exact hf_dim i hi c (hdi ▸ hc)
        simp [hfi_zero, rankInner_eq_zero_of_left (fun _ _ ↦ zero_apply _)]
      · have hB_zero : B = 0 := ext fun c ↦ (h0 c).resolve_left hfi
        simp [hB_zero, rankInner_eq_zero_of_right _ (fun _ _ ↦ zero_apply _)]
    · rcases lt_or_ge r (d i) with hlt | hle
      · have h_zero : ∀ c : SimilarityClass k, c.dim = r → (f i * (s.map f).prod) c = 0 :=
          fun c hc ↦ mul_apply_eq_zero_of_dim_lt (m := d i) (n := 0)
            (fun x hx ↦ hf_dim i hi x hx.ne) (fun _ hx ↦ (Nat.not_lt_zero _ hx).elim) c (by omega)
        simp [rankInner_eq_zero_of_left h_zero]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [rankInner_mul_eq_rankInner_mulAdjoint m (hf_dim i hi),
          rankInner_mul_eq_rankInner_mulAdjoint m (hf_dim i hi),
          mulAdjoint_mul (hf_cusp i hi) hdi, hB i hi, mul_zero, add_zero]
        exact ih (fun j hj ↦ hf_cusp j (h_sub j hj)) (fun j hj ↦ hf_dim j (h_sub j hj))
          (fun j hj ↦ hB j (h_sub j hj)) m (mulAdjoint (d i) (f i) A)

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and orthogonal to `𝟙`,
then pairing with `∏_{i ∈ s} f i` is invariant under right multiplication by `𝟙`. -/
theorem rankInner_prod_mul_constOne {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (h_orth : ∀ i ∈ s, rankInner (d i) (f i) constOne = 0) (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map f).prod (A * constOne) = rankInner r (s.map f).prod A := by
  let o : SimilarityClass k := ofEnd (0 : Module.End k (Fin 0 → k))
  simpa [constOne_apply] using rankInner_prod_mul_of_mulAdjoint_eq_zero hf_cusp hf_dim
    (fun i hi ↦ (mulAdjoint_constOne_eq_zero_iff (d i) (f i)).mpr (h_orth i hi)) r A
    (by simp [o] : o.dim = 0)

/-- If every factor `f i` (`i ∈ s`) is cuspidal, supported in rank `d i`, and orthogonal to `𝟙`,
then pairing with `∏_{i ∈ s} f i` is invariant under right multiplication by `μ = moebius`. -/
theorem rankInner_prod_mul_moebius {ι : Type*} {s : Multiset ι} {d : ι → ℕ}
    {f : ι → HallAlgebra k} (hf_cusp : ∀ i ∈ s, (f i).IsCuspidal)
    (hf_dim : ∀ i ∈ s, ∀ c : SimilarityClass k, c.dim ≠ d i → f i c = 0)
    (h_orth : ∀ i ∈ s, rankInner (d i) (f i) constOne = 0) (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map f).prod (A * moebius) = rankInner r (s.map f).prod A := by
  rw [← rankInner_prod_mul_constOne hf_cusp hf_dim h_orth r (A * moebius), mul_assoc,
    moebius_mul_constOne, mul_one]

/-- Any Hall-algebra product `f * F` whose first factor is supported in rank `d` and orthogonal to
`𝟙` is orthogonal to `𝟙` in every rank `r`. -/
theorem rankInner_mul_constOne_eq_zero {d : ℕ} {f : HallAlgebra k}
    (hf_dim : ∀ c : SimilarityClass k, c.dim ≠ d → f c = 0)
    (h_orth : rankInner d f constOne = 0) (F : HallAlgebra k) (r : ℕ) :
    rankInner r (f * F) constOne = 0 := by
  rcases lt_or_ge r d with hlt | hle
  · exact rankInner_eq_zero_of_left (fun c hc ↦ mul_apply_eq_zero_of_dim_lt (m := d) (n := 0)
      (fun x hx ↦ hf_dim x hx.ne) (fun _ hx ↦ (Nat.not_lt_zero _ hx).elim) c (by omega)) _
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [rankInner_mul_eq_rankInner_mulAdjoint m hf_dim,
      (mulAdjoint_constOne_eq_zero_iff d f).mpr h_orth]
    exact rankInner_eq_zero_of_right _ fun _ _ ↦ zero_apply _

end General

section GreenTau

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {K : Type*} [Field K] [Algebra k K]

/-- For any multiset `s` of irreducible polynomials in `k[X]` with nonzero constant terms,
`P(1) ≠ 0`, roots in `K`, and `T` injective on the `(|k| ^ deg P - 1)`-th roots of unity, pairing
with `∏_{P ∈ s} τ_P` is invariant under right multiplication by `𝟙`. -/
theorem rankInner_prod_greenTau_mul_constOne (T : MulChar K ℂ) {s : Multiset k[X]}
    (hT : ∀ P ∈ s, Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (h_irred : ∀ P ∈ s, Irreducible P) (h_coeff : ∀ P ∈ s, P.coeff 0 ≠ 0)
    (h_eval : ∀ P ∈ s, P.eval 1 ≠ 0) (h_root : ∀ P ∈ s, ∃ x : K, aeval x P = 0)
    (r : ℕ) (A : HallAlgebra k) :
    rankInner r (s.map (greenTau T)).prod (A * constOne) =
      rankInner r (s.map (greenTau T)).prod A :=
  rankInner_prod_mul_constOne (d := Polynomial.natDegree) (fun P _ ↦ isCuspidal_greenTau T P)
    (fun P _ _ hc ↦ greenTau_eq_zero_of_dim_ne T P hc)
    (fun P hP ↦ (mulAdjoint_constOne_eq_zero_iff P.natDegree (greenTau T P)).mp
      (mulAdjoint_greenTau_constOne_eq_zero (hT P hP) (h_irred P hP) (h_coeff P hP)
        (h_eval P hP) (h_root P hP))) r A

end GreenTau

end TauCeti.HallAlgebra
