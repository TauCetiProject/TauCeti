/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.DifferentialIdeal
public import TauCeti.RingTheory.MvPolynomial.Ideal.Wustholz
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Derivation.DualFamily

/-!
# Cosets of algebraic subgroups of the additive group times the torus

The multiplicity estimate in the rank argument of Waldschmidt's proof (W00 §9.2.3) takes place on
`G = 𝔾ₐᵐ × 𝔾ₘ`, written on the ambient polynomial ring `K[z₀, …, z_{m-1}, Y]` with torus
coordinate `Y` (the variable `none`), along the invariant derivation `D = ∂/∂z₀ + Y ∂/∂Y`
(`TauCeti.waldschmidtDerivation`) in the direction `(e₀, 1)`. Its algebraic subgroups are the
products `U × μ_N` of a subspace `U ⊆ Kᵐ` and the group of `N`-th roots of unity, with the
convention `μ₀ = 𝔾ₘ` (W00, Proposition 5.6, for one torus factor; this classification is not
proved here). This file treats the ideals defining their cosets: for `u ∈ Kᵐ` and `a ∈ Kˣ`,

`J(u, a) = (L(z) - L(u) : L ∈ U^⊥) + (Y^N - a^N)`

(`TauCeti.waldschmidtCosetIdeal`), whose zero locus is the set of `(z, y)` with `z - u ∈ U` and
`y^N = a^N`; for `N = 0` this is `(u + U) × 𝔸¹`, the closure of `(u + U) × 𝔾ₘ`. Their
intersections are the ideals `J = I(Σ + G*)` of the finite unions of translates of an algebraic
subgroup `G*` to which Wüstholz's lemma (W00, Theorem 8.18) is applied. Pullback by translation by
a grid point `(s · y, α^s)` (`TauCeti.waldschmidtTranslate`) maps `J(u, a)` onto
`J(u - s · y, α^(-s) a)`.

The generators have constant derivatives along `D` modulo the ideal: `D (L - L(u)) = L(e₀)`, and
`D (Y^N - a^N) = N Y^N ≡ N a^N`. Hence, when `a ≠ 0` in characteristic zero, there is `Q ∈ J` with
`D Q ≡ 1 mod J` exactly when `(e₀, 1)` is not tangent to `U × μ_N`, that is `e₀ ∉ U` or `N ≠ 0`
(W00, Lemma 8.14 for the single direction `W = K (e₀, 1)`, so that `ℓ = 1` in this case and
`ℓ = 0` otherwise). Ideals of distinct cosets are comaximal, so the dual element passes to the
intersection of the ideals of finitely many cosets (W00, Lemma 8.15). Feeding it into
`TauCeti.MvPolynomial.choose_mul_multiWeightHilbertFunction_le` gives W00, inequality (8.20)
for these ideals: if `(e₀, 1)` is not tangent to `G*` and the derivatives `D^k x`, `k ≤ S₀`, of
every element `x` of an ideal `A` lie in `J`, then `(S₀ + 1) H(J; T) ≤ H(A; T + S₀ C)` for every
multidegree `T`, with `C` independent of `T`. When `(e₀, 1)` is tangent to `G*`, so `ℓ = 0`,
the corresponding inequality `H(J; T) ≤ H(A; T)` is the antitonicity
`TauCeti.MvPolynomial.multiWeightHilbertFunction_le_of_le` of the Hilbert function.

The computation of the Hilbert function of `J`, the stabilizer argument producing `G*`, and the
remaining steps of the zero estimate are not treated here.

## Main definitions

* `TauCeti.waldschmidtLinearPolynomial`: the linear polynomial `L(z)` of a linear form `L` on `Kᵐ`.
* `TauCeti.waldschmidtCosetIdeal`: the ideal of the coset `(u, a) · (U × μ_N)`.

## Main results

* `TauCeti.waldschmidtCosetIdeal_le_ker_eval_iff`: the zero locus of the coset ideal.
* `TauCeti.map_waldschmidtTranslate_waldschmidtCosetIdeal`: translation by a grid point
  `(s · y, α^s)` permutes the coset ideals.
* `TauCeti.waldschmidtCosetIdeal_eq_iff`, `TauCeti.isCoprime_waldschmidtCosetIdeal_iff`: ideals
  of cosets agree exactly when the cosets do, and are otherwise comaximal.
* `TauCeti.exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff`: W00, Lemma 8.14
  for the direction `(e₀, 1)`.
* `TauCeti.exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal`: W00,
  Lemma 8.15 for finitely many cosets.
* `TauCeti.exists_add_one_mul_multiWeightHilbertFunction_iInf_waldschmidtCosetIdeal_le`: W00,
  inequality (8.20) in the proof of Theorem 8.18, for these ideals.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Springer (2000),
  §5.1, Proposition 5.6, and §8.3.2–§8.3.3, Lemmas 8.13–8.15 and Theorem 8.18 (chapters by
  D. Roy), and §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Module

namespace TauCeti

variable {n : ℕ}

section LinearForm

variable {R : Type*} [CommSemiring R]

/-- The linear polynomial `L(z) = ∑ᵢ L(eᵢ) zᵢ` of a linear form `L` on `Rᵐ`, in the ambient
polynomial ring of the additive group times the torus. -/
noncomputable def waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R)) :
    MvPolynomial (Option (Fin (n + 1))) R :=
  ∑ i, L (Pi.single i 1) • X (some i)

/-- Evaluating the linear polynomial of `L` at a point gives the value of `L` at its additive
coordinates. -/
@[simp]
theorem eval_waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R))
    (x : Option (Fin (n + 1)) → R) :
    eval x (waldschmidtLinearPolynomial L) = L fun i ↦ x (some i) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' (fun i ↦ x (some i))]
  simp [waldschmidtLinearPolynomial, smul_eval, mul_comm]

/-- The invariant direction `(e₀, 1)` differentiates the linear polynomial of `L` to the constant
`L(e₀)`. -/
@[simp]
theorem waldschmidtDerivation_waldschmidtLinearPolynomial (L : Dual R (Fin (n + 1) → R)) :
    waldschmidtDerivation (waldschmidtLinearPolynomial L) = C (L (Pi.single 0 1)) := by
  simp [waldschmidtLinearPolynomial, waldschmidtDerivation_X_some, smul_eq_C_mul]

/-- The invariant direction `(e₀, 1)` differentiates `Y^N` to `N Y^N`. -/
theorem waldschmidtDerivation_X_none_pow (N : ℕ) :
    waldschmidtDerivation (X none ^ N : MvPolynomial (Option (Fin (n + 1))) R) =
      C (N : R) * X none ^ N := by
  simpa [Algebra.smul_def] using waldschmidtDerivation_rename_mul_pow (n := n) (K := R) 1 N

end LinearForm

/-- Pullback by translation by `(s · y, α^s)` adds the constant `L(s · y)` to the linear
polynomial of `L`. -/
@[simp]
theorem waldschmidtTranslate_waldschmidtLinearPolynomial {R : Type*} [CommRing R]
    (α : Fin (n + 1) → Rˣ) (b : Fin (n + 1) → R) (s : Fin (n + 1) → ℤ)
    (L : Dual R (Fin (n + 1) → R)) :
    waldschmidtTranslate α b s (waldschmidtLinearPolynomial L) =
      waldschmidtLinearPolynomial L + C (L (waldschmidtPoint b s)) := by
  classical
  conv_rhs => rw [pi_eq_sum_univ' (waldschmidtPoint b s)]
  simp [waldschmidtLinearPolynomial, smul_eq_C_mul, mul_comm, add_mul, Finset.sum_add_distrib]

variable {K : Type*} [Field K]

/-- The ideal defining the coset `(u, a) · (U × μ_N)` of the algebraic subgroup `U × μ_N` of
`𝔾ₐᵐ × 𝔾ₘ` (for `a ≠ 0`), where `μ_N` is the group of `N`-th roots of unity and `μ₀ = 𝔾ₘ`: it is
generated by the polynomials `L(z) - L(u)` for the linear forms `L` vanishing on `U`, and by
`Y^N - a^N`. Its zero locus is the set of `(z, y)` with `z - u ∈ U` and `y^N = a^N`
(`TauCeti.waldschmidtCosetIdeal_le_ker_eval_iff`). -/
noncomputable def waldschmidtCosetIdeal (U : Submodule K (Fin (n + 1) → K)) (N : ℕ)
    (u : Fin (n + 1) → K) (a : K) : Ideal (MvPolynomial (Option (Fin (n + 1))) K) :=
  Ideal.span (insert (X none ^ N - C (a ^ N))
    ((fun L ↦ waldschmidtLinearPolynomial L - C (L u)) '' (U.dualAnnihilator : Set (Dual K _))))

variable {U : Submodule K (Fin (n + 1) → K)} {N : ℕ} {u : Fin (n + 1) → K} {a : K}

/-- The coset ideal contains `L(z) - L(u)` for every linear form `L` vanishing on `U`. -/
theorem waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal
    {L : Dual K (Fin (n + 1) → K)} (hL : L ∈ U.dualAnnihilator) :
    waldschmidtLinearPolynomial L - C (L u) ∈ waldschmidtCosetIdeal U N u a :=
  Ideal.subset_span (Set.mem_insert_of_mem _ ⟨L, hL, rfl⟩)

/-- The coset ideal contains `Y^N - a^N`. -/
theorem X_none_pow_sub_C_mem_waldschmidtCosetIdeal :
    X none ^ N - C (a ^ N) ∈ waldschmidtCosetIdeal U N u a :=
  Ideal.subset_span (Set.mem_insert _ _)

/-- An ideal contains the coset ideal exactly when it contains its generators. -/
theorem waldschmidtCosetIdeal_le_iff {I : Ideal (MvPolynomial (Option (Fin (n + 1))) K)} :
    waldschmidtCosetIdeal U N u a ≤ I ↔
      (∀ L ∈ U.dualAnnihilator, waldschmidtLinearPolynomial L - C (L u) ∈ I) ∧
        X none ^ N - C (a ^ N) ∈ I := by
  rw [waldschmidtCosetIdeal, Ideal.span_le, Set.insert_subset_iff, Set.image_subset_iff]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun L hL ↦ h₂ hL, h₁⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₂, fun L hL ↦ h₁ L hL⟩⟩

/-- The zero locus of the ideal of `(u, a) · (U × μ_N)`: a point `(z, y)` is a zero exactly when
`z - u ∈ U` and `y^N = a^N`. -/
theorem waldschmidtCosetIdeal_le_ker_eval_iff (x : Option (Fin (n + 1)) → K) :
    waldschmidtCosetIdeal U N u a ≤ RingHom.ker (eval x) ↔
      (fun i ↦ x (some i)) - u ∈ U ∧ x none ^ N = a ^ N := by
  simp only [waldschmidtCosetIdeal_le_iff, RingHom.mem_ker, map_sub,
    eval_waldschmidtLinearPolynomial, eval_C, map_pow, eval_X, sub_eq_zero]
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp [sub_eq_zero]

/-- The ideal of a coset is proper: its zero locus contains `(u, a)`. -/
theorem waldschmidtCosetIdeal_ne_top : waldschmidtCosetIdeal U N u a ≠ ⊤ :=
  ne_top_of_le_ne_top (RingHom.ker_ne_top _)
    ((waldschmidtCosetIdeal_le_ker_eval_iff (fun i ↦ i.elim a u)).mpr ⟨by simp, rfl⟩)

/-- The ideals of two cosets agree when the cosets do. -/
theorem waldschmidtCosetIdeal_eq_of_sub_mem {u' : Fin (n + 1) → K} {a' : K} (hu : u - u' ∈ U)
    (ha : a ^ N = a' ^ N) : waldschmidtCosetIdeal U N u a = waldschmidtCosetIdeal U N u' a' := by
  have h (L) (hL : L ∈ U.dualAnnihilator) : L u = L u' := by
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.mem_dualAnnihilator L).mp hL _ hu
  rw [waldschmidtCosetIdeal, waldschmidtCosetIdeal, ha, Set.image_congr fun L hL ↦ by rw [h L hL]]

/-- The ideals of two distinct cosets are comaximal. -/
theorem isCoprime_waldschmidtCosetIdeal {u' : Fin (n + 1) → K} {a' : K}
    (h : u - u' ∉ U ∨ a ^ N ≠ a' ^ N) :
    IsCoprime (waldschmidtCosetIdeal U N u a) (waldschmidtCosetIdeal U N u' a') := by
  rw [Ideal.isCoprime_iff_sup_eq]
  -- a nonzero constant lies in the sum of the two ideals
  suffices ∃ c : K, c ≠ 0 ∧
      C c ∈ waldschmidtCosetIdeal U N u a ⊔ waldschmidtCosetIdeal U N u' a' by
    obtain ⟨c, hc, hmem⟩ := this
    exact Ideal.eq_top_of_isUnit_mem _ hmem (hc.isUnit.map C)
  rcases h with hu | ha
  · rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hu
    push Not at hu
    obtain ⟨L, hL, hLu⟩ := hu
    refine ⟨L u' - L u, by rwa [ne_eq, sub_eq_zero, eq_comm, ← sub_eq_zero, ← map_sub], ?_⟩
    have := Ideal.sub_mem _
      (Ideal.mem_sup_left (waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal
        (N := N) (a := a) hL))
      (Ideal.mem_sup_right (S := waldschmidtCosetIdeal U N u a)
        (waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal (N := N) (u := u') (a := a')
          hL))
    simpa [C_sub] using this
  · refine ⟨a' ^ N - a ^ N, sub_ne_zero.mpr (Ne.symm ha), ?_⟩
    have := Ideal.sub_mem _
      (Ideal.mem_sup_left (X_none_pow_sub_C_mem_waldschmidtCosetIdeal (U := U) (u := u) (a := a)))
      (Ideal.mem_sup_right (S := waldschmidtCosetIdeal U N u a)
        (X_none_pow_sub_C_mem_waldschmidtCosetIdeal (U := U) (N := N) (u := u') (a := a')))
    simpa [C_sub] using this

/-- The ideals of two cosets agree exactly when the cosets do. -/
theorem waldschmidtCosetIdeal_eq_iff {u' : Fin (n + 1) → K} {a' : K} :
    waldschmidtCosetIdeal U N u a = waldschmidtCosetIdeal U N u' a' ↔
      u - u' ∈ U ∧ a ^ N = a' ^ N := by
  refine ⟨fun h ↦ ?_, fun h ↦ waldschmidtCosetIdeal_eq_of_sub_mem h.1 h.2⟩
  by_contra hne
  have := isCoprime_waldschmidtCosetIdeal (U := U) (N := N) (u := u) (a := a) (u' := u')
    (a' := a') (not_and_or.mp hne)
  rw [Ideal.isCoprime_iff_sup_eq, h, sup_idem] at this
  exact waldschmidtCosetIdeal_ne_top this

/-- The ideals of two cosets are comaximal exactly when they are distinct. -/
theorem isCoprime_waldschmidtCosetIdeal_iff {u' : Fin (n + 1) → K} {a' : K} :
    IsCoprime (waldschmidtCosetIdeal U N u a) (waldschmidtCosetIdeal U N u' a') ↔
      waldschmidtCosetIdeal U N u a ≠ waldschmidtCosetIdeal U N u' a' := by
  refine ⟨fun h heq ↦ ?_, fun h ↦ isCoprime_waldschmidtCosetIdeal ?_⟩
  · rw [Ideal.isCoprime_iff_sup_eq, heq, sup_idem] at h
    exact waldschmidtCosetIdeal_ne_top h
  · rw [ne_eq, waldschmidtCosetIdeal_eq_iff] at h
    exact not_and_or.mp h

/-- Pullback by translation by `γ(s) = (s · y, α^s)` maps the ideal of the coset
`(u, a) · (U × μ_N)` onto the ideal of its translate `(u - s · y, α^(-s) a) · (U × μ_N)` by `-γ(s)`.
-/
theorem map_waldschmidtTranslate_waldschmidtCosetIdeal (α : Fin (n + 1) → Kˣ)
    (b : Fin (n + 1) → K) (s : Fin (n + 1) → ℤ) :
    (waldschmidtCosetIdeal U N u a).map (waldschmidtTranslate α b s) =
      waldschmidtCosetIdeal U N (u - waldschmidtPoint b s) (↑(∏ j, α j ^ s j)⁻¹ * a) := by
  have hc := (∏ j, α j ^ s j).isUnit
  -- the image of `Y^N - a^N` is `α^(sN) (Y^N - (α^(-s) a)^N)`
  have hY : waldschmidtTranslate α b s (X none ^ N - C (a ^ N)) =
      C ((↑(∏ j, α j ^ s j) : K) ^ N) * (X none ^ N - C ((↑(∏ j, α j ^ s j)⁻¹ * a) ^ N)) := by
    have key := congrArg (C (σ := Option (Fin (n + 1))))
      (show (↑(∏ j, α j ^ s j) : K) ^ N * (↑(∏ j, α j ^ s j)⁻¹ * a) ^ N = a ^ N by
        rw [← mul_pow, ← mul_assoc, Units.mul_inv, one_mul])
    simp only [map_sub, map_pow, map_mul, waldschmidtTranslate_X_none, algHom_C,
      algebraMap_eq] at key ⊢
    linear_combination key
  rw [waldschmidtCosetIdeal, waldschmidtCosetIdeal, Ideal.map_span, Set.image_insert_eq,
    Set.image_image, Ideal.span_insert, Ideal.span_insert]
  simp only [RingHom.coe_coe]
  rw [hY, Ideal.span_singleton_mul_left_unit ((hc.pow N).map C)]
  congr 3
  funext L
  rw [map_sub, waldschmidtTranslate_waldschmidtLinearPolynomial, algHom_C, algebraMap_eq,
    map_sub, C_sub]
  ring

/-- If `(e₀, 1)` is tangent to `U × 𝔾ₘ`, that is `e₀ ∈ U`, the invariant direction maps the
ideal of every coset of `U × 𝔾ₘ` into itself. -/
theorem waldschmidtDerivation_mem_waldschmidtCosetIdeal (he : Pi.single 0 1 ∈ U)
    {x : MvPolynomial (Option (Fin (n + 1))) K} (hx : x ∈ waldschmidtCosetIdeal U 0 u a) :
    waldschmidtDerivation x ∈ waldschmidtCosetIdeal U 0 u a := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with rfl | ⟨L, hL, rfl⟩
    · simp
    · simp [(Submodule.mem_dualAnnihilator L).mp hL _ he]
  | zero => simp
  | add y z _ _ hy hz => simpa using Ideal.add_mem _ hy hz
  | smul r y hy hDy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hDy) (Ideal.mul_mem_right _ _ hy)

/-- **The dual element of a coset ideal** (W00, Lemma 8.14 for the direction `W = K (e₀, 1)`).
In characteristic zero, for `a ≠ 0`, the ideal `J` of the coset `(u, a) · (U × μ_N)` contains
`Q` with `D Q ≡ 1 mod J` exactly when `(e₀, 1)` is not tangent to `U × μ_N`, that is when
`e₀ ∉ U` or `N ≠ 0`. -/
theorem exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff [CharZero K]
    (ha : a ≠ 0) :
    (∃ Q ∈ waldschmidtCosetIdeal U N u a,
        waldschmidtDerivation Q - 1 ∈ waldschmidtCosetIdeal U N u a) ↔
      Pi.single 0 1 ∉ U ∨ N ≠ 0 := by
  constructor
  · rintro ⟨Q, hQ, hDQ⟩
    by_contra! h
    obtain ⟨he, rfl⟩ := h
    have h1 := Ideal.sub_mem _ (waldschmidtDerivation_mem_waldschmidtCosetIdeal he hQ) hDQ
    rw [sub_sub_cancel] at h1
    exact waldschmidtCosetIdeal_ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · rintro (he | hN)
    · -- a linear form vanishing on `U` with value `1` at `e₀`
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at he
      push Not at he
      obtain ⟨L, hL, hLe⟩ := he
      refine ⟨waldschmidtLinearPolynomial ((L (Pi.single 0 1))⁻¹ • L) -
          C (((L (Pi.single 0 1))⁻¹ • L) u),
        waldschmidtLinearPolynomial_sub_C_mem_waldschmidtCosetIdeal (Submodule.smul_mem _ _ hL), ?_⟩
      simp [hLe]
    · -- a multiple of `Y^N - a^N`
      have hb : a ^ N ≠ 0 := pow_ne_zero _ ha
      refine ⟨C ((N : K) * a ^ N)⁻¹ * (X none ^ N - C (a ^ N)),
        Ideal.mul_mem_left _ _ X_none_pow_sub_C_mem_waldschmidtCosetIdeal, ?_⟩
      have hC0 (c : K) : waldschmidtDerivation (n := n) (C c) = 0 := by
        rw [← algebraMap_eq]
        exact Derivation.map_algebraMap _ c
      -- `D Q - 1 = a^{-N} (Y^N - a^N)`
      have hD : waldschmidtDerivation (n := n)
            (C ((N : K) * a ^ N)⁻¹ * (X none ^ N - C (a ^ N))) - 1 =
          C (a ^ N)⁻¹ * (X none ^ N - C (a ^ N)) := by
        rw [Derivation.leibniz, map_sub, waldschmidtDerivation_X_none_pow, hC0, hC0, sub_zero,
          smul_zero, add_zero, smul_eq_mul, mul_sub, ← C_mul, inv_mul_cancel₀ hb, C_1,
          ← mul_assoc, ← C_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ (by exact_mod_cast hN),
          one_mul]
      rw [hD]
      exact Ideal.mul_mem_left _ _ X_none_pow_sub_C_mem_waldschmidtCosetIdeal

/-- **The dual element for finitely many cosets** (W00, Lemma 8.15 for the direction
`W = K (e₀, 1)`). In characteristic zero, if `(e₀, 1)` is not tangent to `U × μ_N`, then the
intersection `J` of the ideals of finitely many cosets `(u_k, a_k) · (U × μ_N)` with `a_k ≠ 0`
contains `Q` with `D Q ≡ 1 mod J`. -/
theorem exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal [CharZero K]
    {ι : Type*} [Finite ι] {u : ι → Fin (n + 1) → K} {a : ι → K} (ha : ∀ k, a k ≠ 0)
    (hUN : Pi.single 0 1 ∉ U ∨ N ≠ 0) :
    ∃ Q ∈ ⨅ k, waldschmidtCosetIdeal U N (u k) (a k),
      waldschmidtDerivation Q - 1 ∈ ⨅ k, waldschmidtCosetIdeal U N (u k) (a k) := by
  set J := fun k ↦ waldschmidtCosetIdeal U N (u k) (a k)
  choose P hP hDP using fun k ↦
    (exists_waldschmidtDerivation_sub_one_mem_waldschmidtCosetIdeal_iff (U := U) (N := N)
      (u := u k) (ha k)).mpr hUN
  -- the distinct ideals among the `J k` are pairwise comaximal, with the same intersection
  have hJ : Pairwise (Function.onFun IsCoprime fun I : Set.range J ↦ I.val) := by
    rintro ⟨_, k, rfl⟩ ⟨_, l, rfl⟩ hkl
    exact isCoprime_waldschmidtCosetIdeal_iff.mpr fun h ↦ hkl (Subtype.ext h)
  have hP' (I : Set.range J) : P (Set.rangeSplitting J I) ∈ (I : Ideal _) :=
    Set.apply_rangeSplitting J I ▸ hP _
  have hDP' (I : Set.range J) :
      waldschmidtDerivation (P (Set.rangeSplitting J I)) - 1 ∈ (I : Ideal _) :=
    Set.apply_rangeSplitting J I ▸ hDP _
  obtain ⟨Q, hQ, hDQ⟩ := Derivation.exists_dual_family_iInf (ι := Unit)
    (fun _ ↦ waldschmidtDerivation) hJ (P := fun I _ ↦ P (Set.rangeSplitting J I))
    (fun I _ ↦ hP' I) (fun I _ _ ↦ by simpa using hDP' I)
  have hinf : ⨅ I : Set.range J, (I : Ideal _) = ⨅ k, J k := iInf_range' id J
  rw [hinf] at hQ hDQ
  exact ⟨Q (), hQ (), by simpa using hDQ () ()⟩

/-- **Wüstholz's dimension count for cosets** (W00, inequality (8.20) in the proof of
Theorem 8.18, for the direction `W = K (e₀, 1)` on `𝔾ₐᵐ × 𝔾ₘ`). Let `w` be weights on the
variables, each variable having a positive weight for some `k`, and let `J` be the intersection
of the ideals of finitely many cosets `(u_k, a_k) · (U × μ_N)` with `a_k ≠ 0`, where
`(e₀, 1)` is not tangent to `U × μ_N` (`e₀ ∉ U` or `N ≠ 0`). If the derivatives `D^k x`,
`k ≤ S₀`, of every element `x` of an ideal `A` lie in `J`, there is a multidegree `C` with
`(S₀ + 1) · H(J; T) ≤ H(A; T + S₀ C)` for every multidegree `T`. -/
theorem exists_add_one_mul_multiWeightHilbertFunction_iInf_waldschmidtCosetIdeal_le [CharZero K]
    {κ : Type*} {w : κ → Option (Fin (n + 1)) → ℕ} (hw : ∀ i, ∃ k, w k i ≠ 0)
    {ι : Type*} [Finite ι] {u : ι → Fin (n + 1) → K} {a : ι → K} (ha : ∀ k, a k ≠ 0)
    (hUN : Pi.single 0 1 ∉ U ∨ N ≠ 0) {A : Ideal (MvPolynomial (Option (Fin (n + 1))) K)}
    {S₀ : ℕ} (hA : ∀ x ∈ A, ∀ k ≤ S₀,
      waldschmidtDerivation^[k] x ∈ ⨅ k, waldschmidtCosetIdeal U N (u k) (a k)) :
    ∃ C : κ → ℕ, ∀ T : κ → ℕ,
      (S₀ + 1) * MvPolynomial.multiWeightHilbertFunction w
          (⨅ k, waldschmidtCosetIdeal U N (u k) (a k)) T ≤
        MvPolynomial.multiWeightHilbertFunction w A (T + S₀ • C) := by
  obtain ⟨Q, hQ, hDQ⟩ :=
    exists_waldschmidtDerivation_sub_one_mem_iInf_waldschmidtCosetIdeal ha hUN
  obtain ⟨C, hC⟩ := MvPolynomial.exists_mem_multiWeightFiltration (R := K) w Q
  refine ⟨C, fun T ↦ ?_⟩
  have := MvPolynomial.choose_mul_multiWeightHilbertFunction_le hw
    (fun _ : Unit ↦ waldschmidtDerivation) (Q := fun _ ↦ Q) (fun _ ↦ hQ)
    (fun _ _ ↦ by simpa using hDQ) (fun _ ↦ hC) (I := A) (S₀ := S₀) (fun l hl x hx ↦ ?_) T
  · simpa using this
  · rw [List.map_const', List.prod_replicate, pow_apply_eq_iterate]
    simpa using hA x hx l.length hl

end TauCeti
