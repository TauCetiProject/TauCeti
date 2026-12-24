/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.OqSL2.Basis
public import TauCeti.QuantumGroups.OqSL2.PairedAction
import TauCeti.QuantumGroups.QuantumInteger.Factorial
import TauCeti.QuantumGroups.UqSl2.ComulPow
import TauCeti.QuantumGroups.UqSl2.PBW
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Nondegeneracy of the Hopf pairing of `U_q(sl₂)` and `O_q(SL₂)`

For `q - q⁻¹ ≠ 0` and a unit `β`, `TauCeti.UqSl2.hopfPairing hq β` pairs `U_q(sl₂)` with
`O_q(SL₂)`. This file proves that the pairing is nondegenerate in the `O_q(SL₂)` argument exactly
when `q` is not a root of unity: for a generic parameter, an element `f` with `⟨x, f⟩ = 0` for all
`x` is zero. Equivalently, the presentation of `O_q(SL₂)` by the quantum matrix relations and the
quantum determinant is a complete set of relations for the matrix coefficients of the
`U_q(sl₂)`-modules of type `1` (Jantzen's §7.13, where this is stated without proof).

As a consequence, the paired action is fully faithful: a linear map between two
`O_q(SL₂)`-comodules that intertwines the paired `U_q(sl₂)`-actions is a comodule morphism.

## Main results

* `TauCeti.UqSl2.hopfPairing_flip_injective`: for generic `q`, `f ↦ ⟨-, f⟩` is injective.
* `TauCeti.UqSl2.hopfPairing_flip_injective_iff`: it is injective if and only if `q` is generic.
  At a root of unity `q ^ n = 1`, `n > 0`, the nonzero element `b ^ n` pairs to zero with all of
  `U_q(sl₂)`, because `[n]_q = 0`.
* `TauCeti.UqSl2.hopfPairing_b_pow_eq_zero`: if `[n]_q! = 0`, then `b ^ n` pairs to zero with all
  of `U_q(sl₂)`.
* `TauCeti.UqSl2.tensor_eq_of_forall_tensorComponent_hopfPairing_eq`: for generic `q`, an element
  of `N ⊗ O_q(SL₂)` is determined by its contractions with the functionals `⟨x, -⟩`.
* `TauCeti.Comodule.Hom.ofPairedAction`: for generic `q`, a linear map intertwining the paired
  actions, as a comodule morphism.

## Implementation notes

The proof is triangular. Write `M(r, s)` for the span of the products `F ^ s t E ^ r t'` with
`t`, `t'` monomials in `K` and `K⁻¹`; these spans contain the PBW basis. On the fundamental
representation, `E` and `F` square to zero, so `a`, `d` pair to zero with `M(r, s)` unless
`r = s`, `b` unless `(r, s) = (1, 0)`, and `c` unless `(r, s) = (0, 1)`. The coproduct sends
`M(r, s)` into the sum of `M(i, j) ⊗ M(r - i, s - j)`, so these supports add along products:
the ordered monomial `a^n b^j c^k` (or `d^n b^j c^k`) pairs to zero with `M(r, s)` unless
`r - j = s - k ≥ 0`.

Given `f ≠ 0`, let `j₀` be the least exponent of `b` among its monomials, attained at a monomial
with exponent `k₀` of `c`. Pairing `f` with `F ^ k₀ E ^ j₀ K ^ l` then only sees the monomials with
exponents `(j₀, k₀)`, and on `a^n b^j₀ c^k₀` it gives
`q^(n j₀) [j₀]_q! [k₀]_q! β^(j₀ - k₀) (q^(n - j₀ + k₀))^l`, from the explicit coproducts of
`E ^ j` and `F ^ k`. For generic `q` the quantum factorials are nonzero and the ratios
`q^(n - j₀ + k₀)` are distinct, so the vanishing for all `l` forces the coefficients to vanish
(Vandermonde).

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996,
  §7.12–7.13, for `k_q[SL₂]` as the algebra of matrix coefficients and the completeness of its
  defining relations.
* C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Section VII.4, for the duality
  between `U_q(sl₂)` and `SL_q(2)`.
-/

public section

open scoped TensorProduct

namespace TauCeti.UqSl2

variable {q : ℂ}

/-! ### Torus monomials -/

/-- `t` is a torus monomial `K ^ a * K⁻¹ ^ b`. -/
private def IsTorus (t : UqSl2 q) : Prop := ∃ a b : ℕ, t = k q ^ a * kInv q ^ b

private theorem isTorus_one : IsTorus (1 : UqSl2 q) := ⟨0, 0, by simp⟩

private theorem isTorus_k_pow (n : ℕ) : IsTorus (k q ^ n) := ⟨n, 0, by simp⟩

private theorem isTorus_kInv_pow (n : ℕ) : IsTorus (kInv q ^ n) := ⟨0, n, by simp⟩

private theorem IsTorus.mul {t t' : UqSl2 q} (ht : IsTorus t) (ht' : IsTorus t') :
    IsTorus (t * t') := by
  obtain ⟨a, b, rfl⟩ := ht
  obtain ⟨c, d, rfl⟩ := ht'
  refine ⟨a + c, b + d, ?_⟩
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (kInv q ^ b),
    (Commute.pow_pow (kInv_mul_k.trans k_mul_kInv.symm) b c).eq]
  simp only [mul_assoc]

private theorem IsTorus.comul [Fact (q ≠ 0)] {t : UqSl2 q} (ht : IsTorus t) :
    Coalgebra.comul (R := ℂ) t = t ⊗ₜ[ℂ] t := by
  obtain ⟨a, b, rfl⟩ := ht
  rw [← Bialgebra.comulAlgHom_apply, map_mul, map_pow, map_pow, Bialgebra.comulAlgHom_apply,
    Bialgebra.comulAlgHom_apply, comul_k, comul_kInv, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]

private theorem fundamentalRep_torus (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) (a b : ℕ) :
    fundamentalRep q hq β (k q ^ a * kInv q ^ b) =
      !![q ^ a * q⁻¹ ^ b, 0; 0, q⁻¹ ^ a * q ^ b] := by
  rw [map_mul, map_pow, map_pow, fundamentalRep_k, fundamentalRep_kInv, ← Matrix.diagonal_vec2,
    ← Matrix.diagonal_vec2, ← Matrix.diagonal_vec2, Matrix.diagonal_pow, Matrix.diagonal_pow,
    Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;> simp

private theorem IsTorus.fundamentalRep (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) {t : UqSl2 q}
    (ht : IsTorus t) : ∃ x y : ℂ, fundamentalRep q hq β t = !![x, 0; 0, y] := by
  obtain ⟨a, b, rfl⟩ := ht
  exact ⟨_, _, fundamentalRep_torus hq β a b⟩

/-! ### The PBW spans `M(r, s)` -/

/-- The span `M(r, s)` of the products `F ^ s * t * E ^ r * t'` with torus monomials `t`, `t'`. -/
private def pbwSpan (q : ℂ) (r s : ℕ) : Submodule ℂ (UqSl2 q) :=
  Submodule.span ℂ {y | ∃ t t' : UqSl2 q, IsTorus t ∧ IsTorus t' ∧ y = f q ^ s * t * e q ^ r * t'}

private theorem mem_pbwSpan {r s : ℕ} {t t' : UqSl2 q} (ht : IsTorus t) (ht' : IsTorus t') :
    f q ^ s * t * e q ^ r * t' ∈ pbwSpan q r s :=
  Submodule.subset_span ⟨t, t', ht, ht', rfl⟩

/-- The span of `y ⊗ z` with `y ∈ M(i, j)` and `z ∈ M(r - i, s - j)`. -/
private def pbwTensorSpan (q : ℂ) (r s : ℕ) : Submodule ℂ (UqSl2 q ⊗[ℂ] UqSl2 q) :=
  Submodule.span ℂ {w | ∃ i ≤ r, ∃ j ≤ s, ∃ y ∈ pbwSpan q i j, ∃ z ∈ pbwSpan q (r - i) (s - j),
    w = y ⊗ₜ[ℂ] z}

/-- The coproduct of `F ^ s * t * E ^ r * t'`, expanded. -/
private theorem comul_pbw [Fact (q ≠ 0)] {s r : ℕ} {t t' : UqSl2 q} (ht : IsTorus t)
    (ht' : IsTorus t') :
    Coalgebra.comul (R := ℂ) (f q ^ s * t * e q ^ r * t') =
      ∑ a ∈ Finset.range (r + 1), ∑ u ∈ Finset.range (s + 1),
        ((q ^ (u * (s - u)) * quantumBinomial q s u) * (q ^ (a * (r - a)) * quantumBinomial q r a))
          • ((f q ^ (s - u) * t * e q ^ a * (k q ^ (r - a) * t')) ⊗ₜ[ℂ]
            (f q ^ u * (kInv q ^ (s - u) * t) * e q ^ (r - a) * t')) := by
  rw [← Bialgebra.comulAlgHom_apply, map_mul, map_mul, map_mul, Bialgebra.comulAlgHom_apply,
    Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply, Bialgebra.comulAlgHom_apply,
    comul_f_pow, comul_e_pow, ht.comul, ht'.comul]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_smul]
  congr 1
  ring

private theorem comul_mem_pbwTensorSpan [Fact (q ≠ 0)] {r s : ℕ} {y : UqSl2 q}
    (hy : y ∈ pbwSpan q r s) : Coalgebra.comul (R := ℂ) y ∈ pbwTensorSpan q r s := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, t', ht, ht', rfl⟩ := hy
    rw [comul_pbw ht ht']
    refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun u hu =>
      Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨a, Finset.mem_range_succ_iff.mp ha, s - u, Nat.sub_le _ _, _,
      mem_pbwSpan ht ((isTorus_k_pow _).mul ht'), _, ?_, rfl⟩
    rw [Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hu)]
    exact mem_pbwSpan ((isTorus_kInv_pow _).mul ht) ht'
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-! ### Supports of elements of `O_q(SL₂)` -/

variable (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]

/-- `g` pairs to zero with `M(r, s)` whenever `(r, s)` is outside `S`. -/
private def PairingSupport (S : ℕ → ℕ → Prop) (g : OqSL2 q) : Prop :=
  ∀ r s, ¬ S r s → ∀ y ∈ pbwSpan q r s, hopfPairing hq β y g = 0

variable {hq β}

private theorem PairingSupport.mono {S S' : ℕ → ℕ → Prop} {g : OqSL2 q}
    (hg : PairingSupport hq β S g) (h : ∀ r s, S r s → S' r s) : PairingSupport hq β S' g :=
  fun r s hrs => hg r s fun hS => hrs (h r s hS)

private theorem PairingSupport.mul {S S' : ℕ → ℕ → Prop} {g g' : OqSL2 q}
    (hg : PairingSupport hq β S g) (hg' : PairingSupport hq β S' g') :
    PairingSupport hq β (fun r s => ∃ i ≤ r, ∃ j ≤ s, S i j ∧ S' (r - i) (s - j)) (g * g') := by
  intro r s hrs y hy
  rw [hopfPairing_mul_right]
  have h := comul_mem_pbwTensorSpan hy
  generalize Coalgebra.comul (R := ℂ) y = w at h ⊢
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, j, hj, y, hy, z, hz, rfl⟩ := hw
    simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply]
    by_cases hS : S i j
    · rw [hg' _ _ (fun h => hrs ⟨i, hi, j, hj, hS, h⟩) z hz, mul_zero]
    · rw [hg _ _ hS y hy, zero_mul]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

omit [Fact (q ≠ 0)] in
private theorem fundamentalRep_e_pow (r : ℕ) :
    fundamentalRep q hq β (e q ^ r) =
      if r = 0 then 1 else if r = 1 then !![0, (β : ℂ); 0, 0] else 0 := by
  rw [map_pow, fundamentalRep_e]
  rcases r with _ | _ | r
  · simp
  · simp
  · have h : !![0, (β : ℂ); 0, 0] * !![0, (β : ℂ); 0, 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ, pow_succ, mul_assoc, h, mul_zero]
    simp

omit [Fact (q ≠ 0)] in
private theorem fundamentalRep_f_pow (s : ℕ) :
    fundamentalRep q hq β (f q ^ s) =
      if s = 0 then 1 else if s = 1 then !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] else 0 := by
  rw [map_pow, fundamentalRep_f]
  rcases s with _ | _ | s
  · simp
  · simp
  · have h : !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] * !![0, 0; ((β⁻¹ : ℂˣ) : ℂ), 0] = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [pow_succ, pow_succ, mul_assoc, h, mul_zero]
    simp

omit [Fact (q ≠ 0)] in
/-- The matrix entries of the fundamental representation on `F ^ s * t * E ^ r * t'`. -/
private theorem fundamentalRep_pbw_eq_zero {r s : ℕ} {t t' : UqSl2 q} (ht : IsTorus t)
    (ht' : IsTorus t') (i j : Fin 2)
    (h : ¬ ((i = j ∧ r = s) ∨ (i = 0 ∧ j = 1 ∧ r = 1 ∧ s = 0) ∨ (i = 1 ∧ j = 0 ∧ r = 0 ∧ s = 1))) :
    fundamentalRep q hq β (f q ^ s * t * e q ^ r * t') i j = 0 := by
  obtain ⟨x, y, hxy⟩ := ht.fundamentalRep hq β
  obtain ⟨x', y', hxy'⟩ := ht'.fundamentalRep hq β
  rw [map_mul, map_mul, map_mul, hxy, hxy', fundamentalRep_e_pow, fundamentalRep_f_pow]
  rcases r with _ | _ | r <;> rcases s with _ | _ | s <;> fin_cases i <;> fin_cases j <;>
    simp_all [Matrix.one_fin_two]

private theorem pairingSupport_fundamentalMatrix (i j : Fin 2) :
    PairingSupport hq β
      (fun r s => (i = j ∧ r = s) ∨ (i = 0 ∧ j = 1 ∧ r = 1 ∧ s = 0) ∨
        (i = 1 ∧ j = 0 ∧ r = 0 ∧ s = 1)) (OqSL2.fundamentalMatrix q i j) := by
  intro r s hrs y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, t', ht, ht', rfl⟩ := hy
    rw [hopfPairing_fundamentalMatrix]
    exact fundamentalRep_pbw_eq_zero ht ht' i j hrs
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

private theorem pairingSupport_one : PairingSupport hq β (fun r s => r = 0 ∧ s = 0) 1 := by
  intro r s hrs y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, t', -, -, rfl⟩ := hy
    rw [hopfPairing_one_right, ← Bialgebra.counitAlgHom_apply]
    simp only [map_mul, map_pow, Bialgebra.counitAlgHom_apply, counit_e, counit_f]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have hr : r ≠ 0 := fun hr => hrs ⟨hr, rfl⟩
      simp [zero_pow hr]
    · simp [zero_pow hs.ne']
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]


private theorem pairingSupport_a : PairingSupport hq β (fun r s => r = s) (OqSL2.a q) :=
  by
  have := (pairingSupport_fundamentalMatrix (hq := hq) (β := β) (q := q) 0 0).mono
    (S' := fun r s => r = s) fun r s h => by simpa using h
  rwa [OqSL2.fundamentalMatrix_zero_zero] at this

private theorem pairingSupport_d : PairingSupport hq β (fun r s => r = s) (OqSL2.d q) :=
  by
  have := (pairingSupport_fundamentalMatrix (hq := hq) (β := β) (q := q) 1 1).mono
    (S' := fun r s => r = s) fun r s h => by simpa using h
  rwa [OqSL2.fundamentalMatrix_one_one] at this

private theorem pairingSupport_b : PairingSupport hq β (fun r s => r = 1 ∧ s = 0) (OqSL2.b q) :=
  by
  have := (pairingSupport_fundamentalMatrix (hq := hq) (β := β) (q := q) 0 1).mono
    (S' := fun r s => r = 1 ∧ s = 0) fun r s h => by simpa using h
  rwa [OqSL2.fundamentalMatrix_zero_one] at this

private theorem pairingSupport_c : PairingSupport hq β (fun r s => r = 0 ∧ s = 1) (OqSL2.c q) :=
  by
  have := (pairingSupport_fundamentalMatrix (hq := hq) (β := β) (q := q) 1 0).mono
    (S' := fun r s => r = 0 ∧ s = 1) fun r s h => by simpa using h
  rwa [OqSL2.fundamentalMatrix_one_zero] at this

private theorem PairingSupport.pow {S : ℕ → ℕ → Prop} {g : OqSL2 q}
    (hg : PairingSupport hq β S g) (T : ℕ → ℕ → ℕ → Prop) (h₀ : ∀ r s, r = 0 ∧ s = 0 → T 0 r s)
    (h₁ : ∀ n r s, (∃ i ≤ r, ∃ j ≤ s, T n i j ∧ S (r - i) (s - j)) → T (n + 1) r s) (n : ℕ) :
    PairingSupport hq β (T n) (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact (pairingSupport_one (q := q) (hq := hq) (β := β)).mono h₀
  | succ n ih => rw [pow_succ]; exact (ih.mul hg).mono (h₁ n)

private theorem pairingSupport_a_pow (n : ℕ) :
    PairingSupport hq β (fun r s => r = s) (OqSL2.a q ^ n) :=
  pairingSupport_a.pow (fun _ r s => r = s) (fun r s h => by omega)
    (fun _ r s ⟨i, _, j, _, h₁, h₂⟩ => by omega) n

private theorem pairingSupport_d_pow (n : ℕ) :
    PairingSupport hq β (fun r s => r = s) (OqSL2.d q ^ n) :=
  pairingSupport_d.pow (fun _ r s => r = s) (fun r s h => by omega)
    (fun _ r s ⟨i, _, j, _, h₁, h₂⟩ => by omega) n

private theorem pairingSupport_b_pow (n : ℕ) :
    PairingSupport hq β (fun r s => r = n ∧ s = 0) (OqSL2.b q ^ n) :=
  pairingSupport_b.pow (fun n r s => r = n ∧ s = 0) (fun r s h => by omega)
    (fun n r s ⟨i, _, j, _, h₁, h₂⟩ => by omega) n

private theorem pairingSupport_c_pow (n : ℕ) :
    PairingSupport hq β (fun r s => r = 0 ∧ s = n) (OqSL2.c q ^ n) :=
  pairingSupport_c.pow (fun n r s => r = 0 ∧ s = n) (fun r s h => by omega)
    (fun _ r s ⟨i, _, j, _, h₁, h₂⟩ => by omega) n

private theorem pairingSupport_b_pow_mul_c_pow (j k' : ℕ) :
    PairingSupport hq β (fun r s => r = j ∧ s = k') (OqSL2.b q ^ j * OqSL2.c q ^ k') :=
  ((pairingSupport_b_pow j).mul (pairingSupport_c_pow k')).mono
    fun r s ⟨i, _, i', _, h₁, h₂⟩ => by omega

private theorem pairingSupport_monomial (x : ℤ × ℕ × ℕ) :
    PairingSupport hq β (fun r s => x.2.1 ≤ r ∧ x.2.2 ≤ s ∧ r - x.2.1 = s - x.2.2)
      (OqSL2.monomial q x) := by
  rw [OqSL2.monomial_def, mul_assoc _ (OqSL2.b q ^ _)]
  refine (((pairingSupport_a_pow _).mul (pairingSupport_d_pow _)).mul
    (pairingSupport_b_pow_mul_c_pow _ _)).mono ?_
  rintro r s ⟨i, hi, j, hj, ⟨i', hi', j', hj', h₁, h₂⟩, h₃⟩
  omega

/-! ### Exact values on the diagonal -/

/-- The pairing of `F ^ s * t * E ^ r * t'` with a product, expanded. -/
private theorem hopfPairing_pbw_mul {s r : ℕ} {t t' : UqSl2 q} (ht : IsTorus t)
    (ht' : IsTorus t') (g g' : OqSL2 q) :
    hopfPairing hq β (f q ^ s * t * e q ^ r * t') (g * g') =
      ∑ a ∈ Finset.range (r + 1), ∑ u ∈ Finset.range (s + 1),
        ((q ^ (u * (s - u)) * quantumBinomial q s u) * (q ^ (a * (r - a)) * quantumBinomial q r a))
          * (hopfPairing hq β (f q ^ (s - u) * t * e q ^ a * (k q ^ (r - a) * t')) g *
            hopfPairing hq β (f q ^ u * (kInv q ^ (s - u) * t) * e q ^ (r - a) * t') g') := by
  rw [hopfPairing_mul_right, comul_pbw ht ht']
  simp [map_sum]

private theorem counit_torus {t : UqSl2 q} (ht : IsTorus t) : Coalgebra.counit (R := ℂ) t = 1 := by
  obtain ⟨a, b, rfl⟩ := ht
  rw [← Bialgebra.counitAlgHom_apply]
  simp only [map_mul, map_pow, Bialgebra.counitAlgHom_apply, counit_k, counit_kInv, one_pow,
    mul_one]

/-- `⟨t E^j t', b^j⟩ = [j]! (x β y)^j` for torus monomials `t = K^a K⁻¹^b`, `t' = K^c K⁻¹^d`. -/
private theorem hopfPairing_torus_e_pow_b_pow (a b c d j : ℕ) :
    hopfPairing hq β (f q ^ 0 * (k q ^ a * kInv q ^ b) * e q ^ j * (k q ^ c * kInv q ^ d))
        (OqSL2.b q ^ j) =
      quantumFactorial q j * (q ^ a * q⁻¹ ^ b * β * (q⁻¹ ^ c * q ^ d)) ^ j := by
  have ht : IsTorus (k q ^ a * kInv q ^ b) := ⟨a, b, rfl⟩
  have ht' : IsTorus (k q ^ c * kInv q ^ d) := ⟨c, d, rfl⟩
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, mul_one, hopfPairing_one_right,
      ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
      Bialgebra.counitAlgHom_apply, counit_torus ht, counit_torus ht']
    simp
  | succ j ih =>
    rw [pow_succ' (OqSL2.b q), hopfPairing_pbw_mul ht ht', Finset.sum_eq_single 1]
    · simp only [pow_zero, one_mul] at ih
      simp only [zero_add, Finset.sum_range_one, Nat.sub_self, mul_zero, pow_zero, pow_one,
        quantumBinomial_zero_right, one_mul, mul_one, Nat.add_sub_cancel, ih]
      rw [quantumBinomial_one_right hq, Nat.cast_succ, hopfPairing_b, ← mul_assoc (k q ^ j),
        ← pow_add, map_mul, map_mul, fundamentalRep_torus, fundamentalRep_torus, fundamentalRep_e,
        quantumFactorial_succ]
      simp only [inv_pow, Matrix.cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.vecMul_cons,
        Matrix.head_cons, Matrix.smul_cons, smul_eq_mul, mul_zero, Matrix.smul_empty,
        Matrix.tail_cons, zero_smul, Matrix.empty_vecMul, add_zero, Matrix.symm_of, zero_add,
        Matrix.empty_mul, Matrix.coe_rowEquiv, Matrix.row_of, Fin.isValue, Matrix.mul_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.sum_univ_two]
      have hq0 : q ≠ 0 := Fact.out
      rw [pow_add, pow_succ]
      field_simp
    · intro a' _ ha'
      refine Finset.sum_eq_zero fun u hu => ?_
      obtain rfl : u = 0 := by simpa using hu
      rw [pairingSupport_b a' (0 - 0) (fun h => ha' h.1) _
        (mem_pbwSpan ht ((isTorus_k_pow _).mul ht'))]
      simp
    · simp


omit [Fact (q ≠ 0)] in
private theorem kInv_pow_mul_torus (n a b : ℕ) :
    kInv q ^ n * (k q ^ a * kInv q ^ b) = k q ^ a * kInv q ^ (n + b) := by
  rw [← mul_assoc, (Commute.pow_pow (kInv_mul_k.trans k_mul_kInv.symm) n a).eq, mul_assoc,
    ← pow_add]

/-- `⟨F^n t, c^n⟩ = [n]! (β⁻¹ x)^n` for a torus monomial `t = K^a K⁻¹^b`. -/
private theorem hopfPairing_f_pow_torus_c_pow (a b n : ℕ) :
    hopfPairing hq β (f q ^ n * (k q ^ a * kInv q ^ b) * e q ^ 0 * 1) (OqSL2.c q ^ n) =
      quantumFactorial q n * (((β⁻¹ : ℂˣ) : ℂ) * (q ^ a * q⁻¹ ^ b)) ^ n := by
  have ht : IsTorus (k q ^ a * kInv q ^ b) := ⟨a, b, rfl⟩
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, mul_one, mul_one, hopfPairing_one_right,
      counit_torus ht]
    simp
  | succ n ih =>
    rw [pow_succ (OqSL2.c q), hopfPairing_pbw_mul ht isTorus_one, zero_add, Finset.sum_range_one,
      Finset.sum_eq_single 1]
    · simp only [pow_zero, mul_one] at ih
      simp only [Nat.sub_self, mul_zero, pow_zero, pow_one, quantumBinomial_zero_right, one_mul,
        mul_one, Nat.add_sub_cancel, ih]
      rw [quantumBinomial_one_right hq, Nat.cast_succ, hopfPairing_c, kInv_pow_mul_torus, map_mul,
        fundamentalRep_torus, fundamentalRep_f, quantumFactorial_succ]
      simp only [Units.val_inv_eq_inv_val, inv_pow, Fin.isValue, Matrix.mul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.sum_univ_two, mul_zero, add_zero]
      have hq0 : q ≠ 0 := Fact.out
      rw [pow_add, pow_succ]
      field_simp
    · intro u _ hu
      rw [pairingSupport_c 0 u (fun h => hu h.2) _
        (by simpa using mem_pbwSpan (r := 0) (s := u) ((isTorus_kInv_pow _).mul ht) isTorus_one)]
      simp
    · simp

private theorem hopfPairing_torus_mul {t : UqSl2 q} (ht : IsTorus t) (g g' : OqSL2 q) :
    hopfPairing hq β t (g * g') = hopfPairing hq β t g * hopfPairing hq β t g' := by
  rw [hopfPairing_mul_right, ht.comul]
  simp

private theorem hopfPairing_torus_pow {t : UqSl2 q} (ht : IsTorus t) (g : OqSL2 q) (m : ℕ) :
    hopfPairing hq β t (g ^ m) = hopfPairing hq β t g ^ m := by
  induction m with
  | zero => simp [hopfPairing_one_right, counit_torus ht]
  | succ m ih => rw [pow_succ, hopfPairing_torus_mul ht, ih, pow_succ]

private theorem hopfPairing_k_pow_a_pow_d_pow (p : ℕ) (n : ℤ) :
    hopfPairing hq β (k q ^ p) (OqSL2.a q ^ n.toNat * OqSL2.d q ^ (-n).toNat) = (q ^ n) ^ p := by
  have ht : IsTorus (k q ^ p) := isTorus_k_pow p
  have hk : fundamentalRep q hq β (k q ^ p) = !![q ^ p, 0; 0, q⁻¹ ^ p] := by
    simpa using fundamentalRep_torus hq β p 0
  rw [hopfPairing_torus_mul ht, hopfPairing_torus_pow ht, hopfPairing_torus_pow ht,
    hopfPairing_a, hopfPairing_d, hk]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simp [← pow_mul, mul_comm]
  · simp [← pow_mul, mul_comm]

/-- `⟨F^k E^j K^l, b^j c^k⟩ = ⟨E^j K^l, b^j⟩ ⟨F^k K^l, c^k⟩`. -/
private theorem hopfPairing_b_pow_mul_c_pow (j k' l : ℕ) :
    hopfPairing hq β (f q ^ k' * e q ^ j * k q ^ l) (OqSL2.b q ^ j * OqSL2.c q ^ k') =
      hopfPairing hq β (e q ^ j * k q ^ l) (OqSL2.b q ^ j) *
        hopfPairing hq β (f q ^ k' * k q ^ l) (OqSL2.c q ^ k') := by
  have hl := isTorus_k_pow (q := q) l
  rw [show f q ^ k' * e q ^ j * k q ^ l = f q ^ k' * 1 * e q ^ j * k q ^ l by rw [mul_one],
    hopfPairing_pbw_mul isTorus_one hl, Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k']
    · simp
    · intro u hu huk
      rw [pairingSupport_b_pow j j (k' - u) (fun h => huk (by
          have := Finset.mem_range_succ_iff.mp hu; omega)) _
        (mem_pbwSpan isTorus_one ((isTorus_k_pow _).mul hl))]
      simp
    · simp
  · intro a _ haj
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [pairingSupport_b_pow j a (k' - u) (fun h => haj h.1) _
      (mem_pbwSpan isTorus_one ((isTorus_k_pow _).mul hl))]
    simp
  · simp

/-- **The diagonal values.** `⟨F^k E^j K^l, a^n b^j c^k⟩` (or `d^(-n)` for `n < 0`) is a nonzero
constant, for generic `q`, times the `l`-th power of `q^n q^(-j) q^k`. -/
private theorem hopfPairing_diag (n : ℤ) (j k' l : ℕ) :
    hopfPairing hq β (f q ^ k' * 1 * e q ^ j * k q ^ l) (OqSL2.monomial q (n, j, k')) =
      ((q ^ n) ^ j * quantumFactorial q j * quantumFactorial q k' * (β : ℂ) ^ j *
        ((β⁻¹ : ℂˣ) : ℂ) ^ k') * (q ^ n * q⁻¹ ^ j * q ^ k') ^ l := by
  have hl := isTorus_k_pow (q := q) l
  have hY := pairingSupport_b_pow_mul_c_pow (hq := hq) (β := β) j k'
  have hmono : OqSL2.monomial q (n, j, k') =
      (OqSL2.a q ^ n.toNat * OqSL2.d q ^ (-n).toNat) * (OqSL2.b q ^ j * OqSL2.c q ^ k') := by
    rw [OqSL2.monomial_def]
    simp only [mul_assoc]
  rw [hmono, hopfPairing_pbw_mul isTorus_one hl, Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single k']
    · simp only [Nat.sub_self, mul_zero, zero_mul, pow_zero, quantumBinomial_self,
        quantumBinomial_zero_right, mul_one, one_mul, Nat.sub_zero]
      rw [← pow_add, hopfPairing_k_pow_a_pow_d_pow, hopfPairing_b_pow_mul_c_pow]
      have hb := hopfPairing_torus_e_pow_b_pow (hq := hq) (β := β) 0 0 l 0 j
      have hc := hopfPairing_f_pow_torus_c_pow (hq := hq) (β := β) l 0 k'
      simp only [pow_zero, mul_one, one_mul] at hb hc
      rw [hb, hc, pow_add]
      ring
    · intro u _ huk
      rw [hY (j - 0) u (fun h => huk h.2) _
        (mem_pbwSpan ((isTorus_kInv_pow _).mul isTorus_one) hl)]
      simp
    · simp
  · intro a ha ha0
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hY (j - a) u (fun h => ha0 (by have := Finset.mem_range_succ_iff.mp ha; omega)) _
      (mem_pbwSpan ((isTorus_kInv_pow _).mul isTorus_one) hl)]
    simp
  · simp

/-! ### Nondegeneracy -/

/-- The pairing with `g` in terms of the coordinates of `g` in the monomial basis. -/
private theorem hopfPairing_eq_sum_monomial (y : UqSl2 q) (g : OqSL2 q) :
    hopfPairing hq β y g = ∑ x ∈ ((OqSL2.monomialBasis q).repr g).support,
      (OqSL2.monomialBasis q).repr g x * hopfPairing hq β y (OqSL2.monomial q x) := by
  conv_lhs => rw [← (OqSL2.monomialBasis q).linearCombination_repr g]
  simp [Finsupp.linearCombination_apply, Finsupp.sum, OqSL2.monomialBasis_apply]

/-- **The triangular step.** If `g` pairs to zero with `U_q(sl₂)` and `j₀` is the least exponent of
`b` among the monomials of `g`, then pairing with `F^k₀ E^j₀ K^l` sees only the monomials with
exponents `(j₀, k₀)` of `b` and `c`, each through its diagonal value. -/
private theorem sum_diag_eq_zero {g : OqSL2 q} (hg : ∀ y, hopfPairing hq β y g = 0) {j₀ k₀ : ℕ}
    (hmin : ∀ x ∈ ((OqSL2.monomialBasis q).repr g).support, j₀ ≤ x.2.1) (l : ℕ) :
    ∑ x ∈ ((OqSL2.monomialBasis q).repr g).support.filter (fun x => x.2 = (j₀, k₀)),
      ((OqSL2.monomialBasis q).repr g x * ((q ^ x.1) ^ j₀ * quantumFactorial q j₀ *
        quantumFactorial q k₀ * (β : ℂ) ^ j₀ * ((β⁻¹ : ℂˣ) : ℂ) ^ k₀)) *
          (q ^ x.1 * q⁻¹ ^ j₀ * q ^ k₀) ^ l = 0 := by
  have h := hg (f q ^ k₀ * 1 * e q ^ j₀ * k q ^ l)
  rw [hopfPairing_eq_sum_monomial, ← Finset.sum_filter_add_sum_filter_not _
    (fun x => x.2 = (j₀, k₀)), Finset.sum_eq_zero
      (s := ((OqSL2.monomialBasis q).repr g).support.filter fun x => ¬ x.2 = (j₀, k₀))
      fun x hx => ?_, add_zero] at h
  · rw [← h]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨n, j, k'⟩ := x
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_filter.mp hx).2
    rw [hopfPairing_diag]
    ring
  · rw [Finset.mem_filter] at hx
    have := hmin x hx.1
    rw [pairingSupport_monomial x _ _ (fun h => hx.2 (Prod.ext (by omega) (by omega))) _
      (mem_pbwSpan isTorus_one (isTorus_k_pow l)), mul_zero]

variable (hq β) in
/-- **Nondegeneracy of the Hopf pairing.** For a generic parameter `q`, an element of `O_q(SL₂)`
pairing to zero with all of `U_q(sl₂)` is zero: `f ↦ ⟨-, f⟩` is injective. -/
theorem hopfPairing_flip_injective (hgen : IsGenericQuantumParameter q) :
    Function.Injective (hopfPairing hq β).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  have hg' : ∀ y, hopfPairing hq β y g = 0 := fun y => by simpa using LinearMap.congr_fun hg y
  by_contra hne
  set c := (OqSL2.monomialBasis q).repr g
  have hc0 : c ≠ 0 := fun h => hne ((OqSL2.monomialBasis q).repr.map_eq_zero_iff.mp h)
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.mpr hc0
  have hJ : (c.support.image fun x => x.2.1).Nonempty := ⟨_, Finset.mem_image_of_mem _ hx₀⟩
  obtain ⟨x₁, hx₁, hx₁j⟩ := Finset.mem_image.mp ((c.support.image fun x => x.2.1).min'_mem hJ)
  have key := sum_diag_eq_zero hg' (k₀ := x₁.2.2) fun x hx =>
    hx₁j ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
  -- Separate the remaining terms by their distinct ratios `q ^ n q^(-j₀) q^k₀` (Vandermonde).
  set T := c.support.filter fun x => x.2 = (x₁.2.1, x₁.2.2)
  have hq0 : q ≠ 0 := hgen.ne_zero
  have hinj : Function.Injective fun i : Fin T.card =>
      q ^ (T.equivFin.symm i : ℤ × ℕ × ℕ).1 * q⁻¹ ^ x₁.2.1 * q ^ x₁.2.2 := by
    intro i i' h
    have hT := (Finset.mem_filter.mp (T.equivFin.symm i).property).right
    have hT' := (Finset.mem_filter.mp (T.equivFin.symm i').property).right
    exact T.equivFin.symm.injective (Subtype.ext (Prod.ext (hgen.zpow_injective
      (by simpa [hq0] using h)) (hT.trans hT'.symm)))
  let W : ℤ × ℕ × ℕ → ℂ := fun x => c x * ((q ^ x.1) ^ x₁.2.1 * quantumFactorial q x₁.2.1 *
    quantumFactorial q x₁.2.2 * (β : ℂ) ^ x₁.2.1 * ((β⁻¹ : ℂˣ) : ℂ) ^ x₁.2.2)
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun i : Fin T.card => W (T.equivFin.symm i)) hinj fun l => by
      rw [← key l, ← Finset.sum_coe_sort T]
      exact Equiv.sum_comp T.equivFin.symm
        (fun x : T => W x * (q ^ (x : ℤ × ℕ × ℕ).1 * q⁻¹ ^ x₁.2.1 * q ^ x₁.2.2) ^ (l : ℕ))
  have h₁ := congrFun hv (T.equivFin ⟨x₁, Finset.mem_filter.mpr ⟨hx₁, rfl⟩⟩)
  simp [W, Finsupp.mem_support_iff.mp hx₁, quantumFactorial_ne_zero hgen, hq0, β.ne_zero] at h₁

omit [Fact (q ≠ 0)] in
private theorem exists_kUnit_zpow (z : ℤ) :
    ∃ a b : ℕ, ((kUnit q ^ z : (UqSl2 q)ˣ) : UqSl2 q) = k q ^ a * kInv q ^ b := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · exact ⟨m, 0, by simp [Units.val_pow_eq_pow_val, val_kUnit]⟩
  · exact ⟨0, m, by simp [zpow_neg, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_kUnit]⟩

/-- **Degeneracy at roots of unity.** If `[n]_q! = 0`, then `b ^ n` pairs to zero with every
element of `U_q(sl₂)`. -/
theorem hopfPairing_b_pow_eq_zero {n : ℕ} (hn : quantumFactorial q n = 0)
    (y : UqSl2 q) : hopfPairing hq β y (OqSL2.b q ^ n) = 0 := by
  have hy : y ∈ Submodule.span ℂ (Set.range (pbwBasis q)) := by
    rw [(pbwBasis q).span_eq]
    trivial
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨a, z, c⟩, rfl⟩ := hy
    obtain ⟨α, γ, hz⟩ := exists_kUnit_zpow (q := q) z
    rw [pbwBasis_apply, hz]
    by_cases h : c = n ∧ a = 0
    · obtain ⟨rfl, rfl⟩ := h
      have := hopfPairing_torus_e_pow_b_pow (hq := hq) (β := β) α γ 0 0 c
      simp only [pow_zero, one_mul, mul_one, hn, zero_mul] at this ⊢
      exact this
    · simpa using pairingSupport_b_pow n c a (fun h' => h ⟨h'.1, h'.2⟩) _
        (mem_pbwSpan (r := c) (s := a) ⟨α, γ, rfl⟩ isTorus_one)
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

variable (hq β) in
/-- **The pairing is nondegenerate exactly at generic parameters.** For `q - q⁻¹ ≠ 0`,
`f ↦ ⟨-, f⟩` is injective on `O_q(SL₂)` if and only if `q` is not a root of unity. At a root of
unity `q ^ n = 1` with `n > 0`, the nonzero element `b ^ n` pairs to zero with every element of
`U_q(sl₂)`, because `[n]_q = 0`. -/
theorem hopfPairing_flip_injective_iff :
    Function.Injective (hopfPairing hq β).flip ↔ IsGenericQuantumParameter q := by
  refine ⟨fun hinj => ?_, hopfPairing_flip_injective hq β⟩
  have hq0 : q ≠ 0 := Fact.out
  by_contra hgen
  rw [isGenericQuantumParameter_iff] at hgen
  push Not at hgen
  obtain ⟨n, hn, hqn⟩ := hgen hq0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hint : quantumInteger q ((m : ℤ) + 1) = 0 := by
    rw [quantumInteger_eq_zero_iff hq0, mul_comm, zpow_mul, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ)
      by push_cast; ring, zpow_natCast, hqn, one_zpow]
  have hfac : quantumFactorial q (m + 1) = 0 := by
    rw [quantumFactorial_succ, hint, mul_zero]
  have hb : OqSL2.b q ^ (m + 1) ≠ 0 := by
    have := (OqSL2.monomialBasis q).ne_zero (((0 : ℕ) : ℤ), m + 1, 0)
    rw [OqSL2.monomialBasis_apply, OqSL2.monomial_natCast] at this
    simpa using this
  exact hb (hinj (LinearMap.ext fun y => by simpa using hopfPairing_b_pow_eq_zero hfac y))

/-- For a generic parameter, an element of `N ⊗ O_q(SL₂)` is determined by its contractions with
the functionals `⟨x, -⟩`, `x ∈ U_q(sl₂)`. -/
theorem tensor_eq_of_forall_tensorComponent_hopfPairing_eq (hgen : IsGenericQuantumParameter q)
    {N : Type*} [AddCommMonoid N] [Module ℂ N] {w w' : N ⊗[ℂ] OqSL2 q}
    (h : ∀ x, LinearMap.tensorComponent (hopfPairing hq β x) w =
      LinearMap.tensorComponent (hopfPairing hq β x) w') : w = w' := by
  classical
  let := Module.addCommMonoidToAddCommGroup ℂ (M := N)
  let bN := Module.Basis.ofVectorSpace ℂ N
  have key : ∀ (x : UqSl2 q) (v : N ⊗[ℂ] OqSL2 q) (i : Module.Basis.ofVectorSpaceIndex ℂ N),
      hopfPairing hq β x (TensorProduct.equivFinsuppOfBasisLeft bN v i) =
        bN.repr (LinearMap.tensorComponent (hopfPairing hq β x) v) i := by
    intro x v i
    induction v using TensorProduct.inductionOn with
    | tmul n g => simp [mul_comm]
    | add v v' hv hv' => simp [hv, hv']
  refine (TensorProduct.equivFinsuppOfBasisLeft bN).injective (Finsupp.ext fun i => ?_)
  refine hopfPairing_flip_injective hq β hgen (LinearMap.ext fun x => ?_)
  simp only [LinearMap.flip_apply]
  rw [key, key, h]

end TauCeti.UqSl2

namespace TauCeti.Comodule.Hom

open TauCeti.UqSl2

variable {q : ℂ} (hq : q - q⁻¹ ≠ 0) (β : ℂˣ) [Fact (q ≠ 0)]
variable {M N : Type*} [AddCommMonoid M] [Module ℂ M] [Comodule ℂ (OqSL2 q) M]
  [AddCommMonoid N] [Module ℂ N] [Comodule ℂ (OqSL2 q) N]

/-- **Intertwiners are comodule morphisms.** For a generic parameter, a linear map between
`O_q(SL₂)`-comodules that intertwines the paired `U_q(sl₂)`-actions is a comodule morphism. -/
noncomputable def ofPairedAction (hgen : IsGenericQuantumParameter q) (g : M →ₗ[ℂ] N)
    (hg : ∀ x m, g (pairedAction hq β x m) = pairedAction hq β x (g m)) :
    Hom ℂ (OqSL2 q) M N where
  toLinearMap := g
  map_coact := LinearMap.ext fun m =>
    tensor_eq_of_forall_tensorComponent_hopfPairing_eq hgen fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.tensorComponent_map,
        LinearMap.comp_id, ← pairedAction_apply, ← pairedAction_apply, hg]

@[simp]
theorem ofPairedAction_apply (hgen : IsGenericQuantumParameter q) (g : M →ₗ[ℂ] N)
    (hg : ∀ x m, g (pairedAction hq β x m) = pairedAction hq β x (g m)) (m : M) :
    ofPairedAction hq β hgen g hg m = g m := (rfl)

end TauCeti.Comodule.Hom
