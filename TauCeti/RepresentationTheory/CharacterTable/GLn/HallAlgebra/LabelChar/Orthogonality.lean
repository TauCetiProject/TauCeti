/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Twist
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

/-!
# Adjoint action and orthonormality for Green's class functions `Ξ_c`

Let `k` be a finite field, `K` a field extension of `k`, and `T : MulChar K ℂ` a multiplicative
character. This file proves the multiplication-adjoint and orthogonality properties of Green's
class functions `Ξ_c = TauCeti.HallAlgebra.labelChar T c` in `TauCeti.HallAlgebra k`:

* `TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_eq_zero`: for irreducible `P` with
  `P(0) ≠ 0` and a root in `K`, and `T` injective on the `(|k|^{deg P} - 1)`-th roots of unity,
  if `¬ P ∣ c` and `c(0) ≠ 0`, then `∂_{deg P, τ_P} Ξ_c = 0`.
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_pow_mul`: under the same hypotheses,
  `∂_{deg P, τ_P} Ξ_{P ^ (m + 1) * c} = (m + 1 : ℂ) • Ξ_{P ^ m * c}` for every `m : ℕ`.
* `TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_mul`: the `m = 0` specialization,
  `∂_{deg P, τ_P} Ξ_{P * c} = Ξ_c`.
* `TauCeti.HallAlgebra.mulAdjoint_rankPart_detChar_labelChar_eq_zero`: for a nonzero `a ∈ k`,
  `T` injective on the `(|k| - 1)`-th roots of unity, and a character `χ : MulChar k ℂ` agreeing
  with `T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`, if `c(a) ≠ 0` and `c(0) ≠ 0`, then
  `∂_{1, (detChar χ)|_1} Ξ_c = 0`.
* `TauCeti.HallAlgebra.rankInner_labelChar_mul_constOne`: if `T` is injective on `Kˣ`, every
  irreducible factor of `c` has a root in `K`, `c(0) ≠ 0`, and `c(1) ≠ 0`, then
  `⟨Ξ_c, A ∗ 𝟙⟩_r = ⟨Ξ_c, A⟩_r` for every `r : ℕ` and `A ∈ HallAlgebra k`.
* `TauCeti.HallAlgebra.rankInner_labelChar_eq_ite_normalize`,
  `TauCeti.HallAlgebra.rankInner_labelChar`: **orthonormality of `Ξ_c`** — if `T` is injective on
  `Kˣ`, `c, c' ∈ k[X]` have nonzero constant terms, `c` is squarefree, and every irreducible factor
  of `c` has a root in `K`, then `⟨Ξ_c, Ξ_{c'}⟩_{deg c}` is `1` if `normalize c = normalize c'`
  (or `c = c'` when `c, c'` are monic) and `0` otherwise.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from `src/Lib/LocalGL/Green/LabelCharacters.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.skew_greenTau_labelChar_eq_zero`, `New.skew_detChar_labelChar_eq_zero`,
  `New.rankInner_labelChar_mul_constOne`, and `New.rankInner_labelChar`, generalized by dropping
  unnecessary `Monic`, `Squarefree`, `IsAlgClosed`, and equal-degree hypotheses where they are not
  used.
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace TauCeti.HallAlgebra

open TauCeti.SimilarityClass

section Helpers

private theorem coeff_zero_ne_zero_of_dvd {k : Type*} [Field k] {Q c : k[X]} (hdvd : Q ∣ c)
    (hc0 : c.coeff 0 ≠ 0) : Q.coeff 0 ≠ 0 := by
  obtain ⟨r, rfl⟩ := hdvd
  exact left_ne_zero_of_mul (by rwa [← mul_coeff_zero])

private theorem injOn_of_injOn_ne_zero {K : Type*} [Field K] {T : MulChar K ℂ}
    (hT : Set.InjOn T {x : K | x ≠ 0}) (s : Set K) : Set.InjOn T s := by
  have hne : ∀ {x : K}, x ≠ 0 → T x ≠ 0 := fun hx ↦ (hx.isUnit.map T).ne_zero
  intro x _ y _ hxy
  rcases eq_or_ne x 0 with rfl | hx <;> rcases eq_or_ne y 0 with rfl | hy
  · rfl
  · exact absurd (MulChar.map_zero T ▸ hxy.symm) (hne hy)
  · exact absurd (MulChar.map_zero T ▸ hxy) (hne hx)
  · exact hT hx hy hxy

end Helpers

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {K : Type*} [Field K] [Algebra k K]
  (T : MulChar K ℂ)

/-- If `P` is an irreducible polynomial with `P(0) ≠ 0` and a root in `K`, `T` is injective on
`{x | x ^ (|k| ^ deg P - 1) = 1}`, and `c` has nonzero constant term and is not divisible by `P`,
then the multiplication adjoint `∂_{deg P, τ_P}` kills `Ξ_c`. -/
theorem mulAdjoint_greenTau_labelChar_eq_zero {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T c) = 0 := by
  have hc : c ≠ 0 := by rintro rfl; exact hc0 (by simp)
  rw [labelChar_apply_of_ne_zero T hc]
  suffices ∀ s : Multiset k[X],
      (∀ Q ∈ s, Irreducible Q ∧ Q.coeff 0 ≠ 0 ∧ normalize P ≠ normalize Q) →
      mulAdjoint P.natDegree (greenTau T P) (s.map (greenTau T)).prod = 0 by
    -- `labelChar_apply_of_ne_zero` uses `Classical.propDecidable` inside `normalizedFactors c`,
    -- whereas the ambient section supplies `[DecidableEq k]`.
    convert this (normalizedFactors c) fun Q hQ ↦ ?_
    have hQdvd : Q ∣ c := dvd_of_mem_normalizedFactors hQ
    exact ⟨irreducible_of_normalized_factor Q hQ, coeff_zero_ne_zero_of_dvd hQdvd hc0,
      fun h ↦ hnd ((normalize_eq_normalize_iff.mp h).left.trans hQdvd)⟩
  intro s hs
  induction s using Multiset.induction with
  | empty =>
    simpa using mulAdjoint_mul (isCuspidal_greenTau T P) hP.natDegree_pos.ne' 1 1
  | cons Q s ih =>
    obtain ⟨hQ, hQ0, hPQ⟩ := hs Q (Multiset.mem_cons_self Q s)
    have h_inner : rankInner P.natDegree (greenTau T P) (greenTau T Q) = 0 := by
      rw [rankInner_greenTau_eq_ite_normalize hT hP hP0 hPK hQ hQ0, ite_eq_right hPQ]
    have h_tail : mulAdjoint P.natDegree (greenTau T P) (s.map (greenTau T)).prod = 0 :=
      ih fun R hR ↦ hs R (Multiset.mem_cons_of_mem hR)
    rw [Multiset.map_cons, Multiset.prod_cons,
      mulAdjoint_mul (isCuspidal_greenTau T P) hP.natDegree_pos.ne',
      mulAdjoint_of_isCuspidal (isCuspidal_greenTau T Q) hP.natDegree_pos.ne']
    simp [h_inner, h_tail]

/-- If `P` is an irreducible polynomial with `P(0) ≠ 0` and a root in `K`, `T` is injective on
`{x | x ^ (|k| ^ deg P - 1) = 1}`, and `c` has nonzero constant term and is not divisible by `P`,
then `∂_{deg P, τ_P} Ξ_{P ^ (m + 1) * c} = (m + 1 : ℂ) • Ξ_{P ^ m * c}` for every `m : ℕ`. -/
theorem mulAdjoint_greenTau_labelChar_pow_mul {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) (m : ℕ) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T (P ^ (m + 1) * c)) =
      (m + 1 : ℂ) • labelChar T (P ^ m * c) := by
  have h_step (n : ℕ) :
      labelChar T (P ^ (n + 1) * c) = greenTau T P * labelChar T (P ^ n * c) := by
    rw [pow_succ', mul_assoc, map_mul, labelChar_eq_greenTau T hP]
  have h_self : rankInner P.natDegree (greenTau T P) (greenTau T P) = 1 := by
    rw [rankInner_greenTau_eq_ite_normalize hT hP hP0 hPK hP hP0, ite_eq_left rfl]
  induction m with
  | zero =>
    rw [h_step 0, mulAdjoint_mul (isCuspidal_greenTau T P) hP.natDegree_pos.ne',
      mulAdjoint_of_isCuspidal (isCuspidal_greenTau T P) hP.natDegree_pos.ne']
    simp [h_self, mulAdjoint_greenTau_labelChar_eq_zero T hT hP hP0 hPK hc0 hnd]
  | succ m ih =>
    rw [h_step (m + 1), mulAdjoint_mul (isCuspidal_greenTau T P) hP.natDegree_pos.ne',
      mulAdjoint_of_isCuspidal (isCuspidal_greenTau T P) hP.natDegree_pos.ne', ih,
      mul_smul_comm, ← h_step m]
    simp [h_self]
    module

/-- If `P` is an irreducible polynomial with `P(0) ≠ 0` and a root in `K`, `T` is injective on
`{x | x ^ (|k| ^ deg P - 1) = 1}`, and `c` has nonzero constant term and is not divisible by `P`,
then `∂_{deg P, τ_P} Ξ_{P * c} = Ξ_c`. -/
theorem mulAdjoint_greenTau_labelChar_mul {P c : k[X]}
    (hT : Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0)
    (hPK : ∃ x : K, aeval x P = 0) (hc0 : c.coeff 0 ≠ 0) (hnd : ¬ P ∣ c) :
    mulAdjoint P.natDegree (greenTau T P) (labelChar T (P * c)) = labelChar T c := by
  simpa using mulAdjoint_greenTau_labelChar_pow_mul T hT hP hP0 hPK hc0 hnd 0

/-- If `a ≠ 0` is not a root of `c` (with `c(0) ≠ 0`), `T` is injective on
`{x | x ^ (|k| - 1) = 1}`, and `χ : MulChar k ℂ` agrees with
`T.thetaChar (|k| - 1) (algebraMap k K a)` on `k`, then `∂_{1, (detChar χ)|_1} Ξ_c = 0`. -/
theorem mulAdjoint_rankPart_detChar_labelChar_eq_zero {a : k} (ha : a ≠ 0) (χ : MulChar k ℂ)
    (hχ : ∀ x : k, χ x = T.thetaChar (Nat.card k - 1) (algebraMap k K a) (algebraMap k K x))
    (hT : Set.InjOn T {x | x ^ (Nat.card k - 1) = 1})
    {c : k[X]} (hc0 : c.coeff 0 ≠ 0) (h_eval : c.eval a ≠ 0) :
    mulAdjoint 1 (rankPart 1 χ.detChar) (labelChar T c) = 0 := by
  rw [← MulChar.greenTau_X_sub_C T a χ hχ, ← natDegree_X_sub_C a]
  exact mulAdjoint_greenTau_labelChar_eq_zero T (by simpa using hT) (irreducible_X_sub_C a)
    (by simp [ha]) ⟨algebraMap k K a, by simp⟩ hc0 (mt dvd_iff_isRoot.mp h_eval)

/-- If `T` is injective on `Kˣ` and `c ∈ k[X]` has `c(0) ≠ 0`, `c(1) ≠ 0`, and every irreducible
factor of `c` has a root in `K` (for instance, `K` algebraically closed), then
`⟨Ξ_c, A ∗ 𝟙⟩_r = ⟨Ξ_c, A⟩_r` for every `r : ℕ` and `A ∈ HallAlgebra k`. -/
theorem rankInner_labelChar_mul_constOne (hT : Set.InjOn T {x : K | x ≠ 0})
    {c : k[X]} (hc0 : c.coeff 0 ≠ 0) (hc1 : c.eval 1 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0) (r : ℕ)
    (A : HallAlgebra k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by
  have hc : c ≠ 0 := by rintro rfl; exact hc0 (by simp)
  rw [labelChar_apply_of_ne_zero T hc]
  -- `labelChar_apply_of_ne_zero` uses `Classical.propDecidable` inside `normalizedFactors c`,
  -- whereas the ambient section supplies `[DecidableEq k]`.
  convert rankInner_prod_greenTau_mul_constOne T (fun P _ ↦ injOn_of_injOn_ne_zero hT _)
    (fun P hP ↦ irreducible_of_normalized_factor P hP)
    (fun P hP ↦ coeff_zero_ne_zero_of_dvd (dvd_of_mem_normalizedFactors hP) hc0)
    (fun P hP h1 ↦ by
      obtain ⟨q, hq⟩ := dvd_of_mem_normalizedFactors hP
      exact hc1 (by simp [hq, h1]))
    (fun P hP ↦ hcK P (irreducible_of_normalized_factor P hP) (dvd_of_mem_normalizedFactors hP))
    r A

/-- **Orthonormality of Green's class functions `Ξ_c`.** Let `T : MulChar K ℂ` be injective on
`Kˣ`, let `c, c' ∈ k[X]` be monic polynomials with nonzero constant terms, and assume `c` is
squarefree and every irreducible factor of `c` has a root in `K` (for instance, `K` algebraically
closed). Then `⟨Ξ_c, Ξ_{c'}⟩_{deg c} = 1` if `c = c'` and `0` otherwise. -/
theorem rankInner_labelChar (hT : Set.InjOn T {x : K | x ≠ 0})
    {c c' : k[X]} (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0)
    (hc'_monic : c'.Monic) (hc'0 : c'.coeff 0 ≠ 0) :
    rankInner c.natDegree (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by
  induction h_deg : c.natDegree using Nat.strong_induction_on generalizing c c' with
  | ind n ih =>
    by_cases hn : n = 0
    · -- Base case: `c = 1`.
      obtain rfl : c = 1 := hc_monic.natDegree_eq_zero.mp (h_deg.trans hn)
      rcases eq_or_ne c' 1 with rfl | hc'1
      · simp [hn, rankInner_zero _ _ (by simp : (ofEnd (0 : Module.End k (Fin 0 → k))).dim = 0)]
      · rw [hn, map_one, ite_eq_right (Ne.symm hc'1)]
        exact rankInner_eq_zero_of_right _ fun x hx ↦ labelChar_eq_zero_of_dim_ne T c'
          (hx.trans_ne (Ne.symm (mt hc'_monic.natDegree_eq_zero.mp hc'1)))
    · -- Inductive step: peel off a monic irreducible factor `P` of `c = P * d`.
      obtain ⟨P, hP_mem⟩ := Multiset.exists_mem_of_ne_zero
        ((normalizedFactors_eq_zero_iff hc_monic.ne_zero).not.mpr fun hu ↦
          hn (h_deg.symm.trans (natDegree_eq_zero_of_isUnit hu)))
      have hP : Irreducible P := irreducible_of_normalized_factor P hP_mem
      have hPm : P.Monic := normalize_normalized_factor P hP_mem ▸ monic_normalize hP.ne_zero
      obtain ⟨d, rfl⟩ := dvd_of_mem_normalizedFactors hP_mem
      have hd_monic : d.Monic := hPm.of_mul_monic_left hc_monic
      have hP0 : P.coeff 0 ≠ 0 := coeff_zero_ne_zero_of_dvd (dvd_mul_right P d) hc0
      have hTP := injOn_of_injOn_ne_zero hT {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}
      -- Transfer `τ_P = Ξ_P` to the right via `∂_{deg P, τ_P}` and split on `P ∣ c'`.
      rw [← h_deg, hPm.natDegree_mul hd_monic, map_mul, labelChar_eq_greenTau T hP,
        rankInner_mul_eq_rankInner_mulAdjoint _ (fun _ hx ↦ greenTau_eq_zero_of_dim_ne T P hx)]
      by_cases hPdvd : P ∣ c'
      · obtain ⟨e, d', hnd', rfl⟩ := WfDvdMonoid.max_power_factor hc'_monic.ne_zero hP
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := e) (by rintro rfl; simp_all)
        rw [mulAdjoint_greenTau_labelChar_pow_mul T hTP hP hP0 (hcK P hP (dvd_mul_right P d))
            (coeff_zero_ne_zero_of_dvd (dvd_mul_left d' _) hc'0) hnd' m, rankInner_smul_right,
          ih _ (by have := hPm.natDegree_mul hd_monic; have := hP.natDegree_pos; omega)
            hd_monic hc_sq.of_mul_right (coeff_zero_ne_zero_of_dvd (dvd_mul_left d P) hc0)
            (fun Q hQ hQd ↦ hcK Q hQ (hQd.mul_left P))
            ((hPm.pow m).mul ((hPm.pow _).of_mul_monic_left hc'_monic))
            (coeff_zero_ne_zero_of_dvd (mul_dvd_mul_right (pow_dvd_pow P m.le_succ) d') hc'0) rfl]
        cases m with
        | zero => simp [hP.ne_zero]
        | succ m => -- `c = P * d` is squarefree, so `¬ P ∣ d` and both sides vanish.
          have hne : d ≠ P ^ (m + 1) * d' := fun h ↦
            (hP.isRelPrime_iff_not_dvd.mp (squarefree_mul_iff.mp hc_sq).left)
              (h ▸ dvd_mul_of_dvd_left (dvd_pow_self P (Nat.succ_ne_zero m)) d')
          rw [ite_eq_right hne, mul_zero, ite_eq_right fun h ↦
            hne (mul_left_cancel₀ hP.ne_zero (by simpa [pow_succ', mul_assoc] using h))]
      · -- `¬ P ∣ c'`: `∂_{deg P, τ_P} Ξ_{c'} = 0` and `P * d ≠ c'`.
        rw [mulAdjoint_greenTau_labelChar_eq_zero T hTP hP hP0 (hcK P hP (dvd_mul_right P d))
            hc'0 hPdvd, ite_eq_right (fun h : P * d = c' ↦ hPdvd (h ▸ dvd_mul_right P d))]
        exact rankInner_eq_zero_of_right _ fun _ _ ↦ zero_apply _
/-- **Orthonormality of Green's class functions `Ξ_c` up to associates.** Let `T : MulChar K ℂ`
be injective on `Kˣ`, let `c, c' ∈ k[X]` have nonzero constant terms, and assume `c` is squarefree
and every irreducible factor of `c` has a root in `K` (for instance, `K` algebraically closed).
Then `⟨Ξ_c, Ξ_{c'}⟩_{deg c} = 1` if `normalize c = normalize c'` and `0` otherwise. -/
theorem rankInner_labelChar_eq_ite_normalize (hT : Set.InjOn T {x : K | x ≠ 0})
    {c c' : k[X]} (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hcK : ∀ P : k[X], Irreducible P → P ∣ c → ∃ x : K, aeval x P = 0)
    (hc'0 : c'.coeff 0 ≠ 0) :
    rankInner c.natDegree (labelChar T c) (labelChar T c') =
      if normalize c = normalize c' then 1 else 0 := by
  have hc : c ≠ 0 := by rintro rfl; exact hc0 (by simp)
  have hc' : c' ≠ 0 := by rintro rfl; exact hc'0 (by simp)
  rw [← natDegree_normalize (p := c), ← labelChar_normalize T c, ← labelChar_normalize T c']
  exact rankInner_labelChar T hT (monic_normalize hc)
    (fun x hx ↦ hc_sq x (hx.trans (associated_normalize c).symm.dvd))
    (coeff_zero_ne_zero_of_dvd (associated_normalize c).symm.dvd hc0)
    (fun P hP hPd ↦ hcK P hP (hPd.trans (associated_normalize c).symm.dvd))
    (monic_normalize hc') (coeff_zero_ne_zero_of_dvd (associated_normalize c').symm.dvd hc'0)

end TauCeti.HallAlgebra
