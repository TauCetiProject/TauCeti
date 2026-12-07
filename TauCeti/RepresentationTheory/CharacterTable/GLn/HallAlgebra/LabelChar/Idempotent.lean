/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PiTensor
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import Mathlib.RingTheory.Idempotents
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality

/-!
# Central idempotents of Green's label characters

For a finite field `k`, an algebraically closed extension `K / k`, a multiplicative character
`T : MulChar K ℂ`, and a finite index type `n` of cardinality `r`, this file attaches to each
polynomial `c ∈ k[X]` the group-algebra element `labelIdem T n c ∈ ℂ[GL n k]`: when `c` is a
label of degree `r` (monic, squarefree, with `c(0) ≠ 0` and `deg c = r`), it is the central
idempotent `|GL n k|⁻¹ · Ξ_c(1) · ∑ g, conj (Ξ_c(g)) · g` of the irreducible character
`Ξ_c|_{GL n k}`; otherwise it is `0`.

For a finite family of finite fields `(k_w)_{w ∈ ι}`, the tensor products
`tupleIdem T n c = ⊗_w e_{c_w}` in `ℂ[∏_w GL n (k_w)]` are likewise orthogonal central
idempotents, and so is any finite sum of them.

## Main definitions

* `TauCeti.HallAlgebra.labelIdem`: the central idempotent `e_c ∈ ℂ[GL n k]` attached to `c ∈ k[X]`.
* `TauCeti.HallAlgebra.tupleIdem`: the tensor-product idempotent `⊗_w e_{c_w}` in
  `ℂ[∏_w GL n (k_w)]`.

## Main results

* `TauCeti.HallAlgebra.labelIdem_of_isLabel`, `TauCeti.HallAlgebra.labelIdem_of_not_isLabel`:
  definitional evaluation of `labelIdem` on and off labels of degree `|n|`.
* `TauCeti.HallAlgebra.labelIdem_mem_center`: `labelIdem T n c` lies in the center of `ℂ[GL n k]`.
* `TauCeti.HallAlgebra.labelIdem_coeff_of_isLabel`: for a label `c` of degree `|n|`, the
  coefficient of `g` in `labelIdem T n c` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`.
* `TauCeti.HallAlgebra.one_sub_div_div_pow_le_labelIdem_coeff_one_re`: for a label `c` of degree
  `r = |n|`, `(1 - r / q) / q ^ r ≤ ((labelIdem T n c).coeff 1).re`.
* `TauCeti.HallAlgebra.eq_of_toClassFunction_labelChar_eq`: distinct labels of degree `|n|` give
  distinct class functions on `GL n k`.
* `TauCeti.HallAlgebra.orthogonalIdempotents_labelIdem`: the family `c ↦ labelIdem T n c` forms
  orthogonal idempotents in `ℂ[GL n k]`.
* `TauCeti.HallAlgebra.labelIdem_ne_zero`: `labelIdem T n c ≠ 0` for every label `c` of degree
  `|n|`.
* `TauCeti.HallAlgebra.tupleIdem_mem_center`,
  `TauCeti.HallAlgebra.orthogonalIdempotents_tupleIdem`,
  `TauCeti.HallAlgebra.sum_tupleIdem_mem_center`,
  `TauCeti.HallAlgebra.isIdempotentElem_sum_tupleIdem`: centrality, orthogonality, and stability
  under finite sums for tuple idempotents.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.labelIdem`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.labelIdem_orthogonal`, `New.tupleIdem`,
  `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`, `New.isCentralProj_sum_tupleIdem`)
  in grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Polynomial TauCeti.Representation
open scoped ComplexConjugate

namespace TauCeti.HallAlgebra

section LabelIdem

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- The central idempotent `e_c ∈ ℂ[GL n k]` attached to `c ∈ k[X]`: when `c` is a monic
squarefree polynomial of degree `|n|` with `c(0) ≠ 0`, it is the class-function idempotent of
`Ξ_c|_{GL n k}`; otherwise it is `0`. -/
noncomputable def labelIdem (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) : MonoidAlgebra ℂ (GL n k) :=
  open scoped Classical in
  letI : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  if c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n then
    classFunctionIdempotent ((labelChar T c).toClassFunction n)
  else 0

/-- For a label `c` of degree `|n|`, `labelIdem T n c` is `classFunctionIdempotent` of
`Ξ_c|_{GL n k}`. -/
theorem labelIdem_of_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] {c : k[X]} (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hn : c.natDegree = Fintype.card n) :
    labelIdem T n c = classFunctionIdempotent ((labelChar T c).toClassFunction n) := by
  classical
  rw [labelIdem, ite_eq_left ⟨hc_monic, hc_sq, hc0, hn⟩]
  congr 1
  exact Subsingleton.elim _ _

/-- Outside the labels of degree `|n|`, `labelIdem T n c` vanishes. -/
theorem labelIdem_of_not_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : k[X]} (h : ¬(c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n)) :
    labelIdem T n c = 0 := by
  classical
  simp [labelIdem, h]

/-- `labelIdem T n c` lies in the center of `ℂ[GL n k]` for every `c ∈ k[X]`. -/
theorem labelIdem_mem_center (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) :
    labelIdem T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (GL n k)) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  by_cases h : c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n
  · rw [labelIdem_of_isLabel T h.left h.right.left h.right.right.left h.right.right.right]
    exact classFunctionIdempotent_mem_center _
  · rw [labelIdem_of_not_isLabel T h]
    exact Subalgebra.zero_mem _

/-- For a label `c` of degree `|n|` over an algebraically closed extension `K / k`, the
coefficient of `g` in `labelIdem T n c` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`. -/
theorem labelIdem_coeff_of_isLabel [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hn : c.natDegree = Fintype.card n) (g : GL n k) :
    (labelIdem T n c).coeff g =
      ((labelChar T c).toClassFunction n).val 1 / (Nat.card (GL n k) : ℂ) *
        conj (((labelChar T c).toClassFunction n).val g) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdem_of_isLabel T hc_monic hc_sq hc0 hn]
  exact classFunctionIdempotent_coeff_of_mem_virtualCharacters
    (toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring c) n) g

/-- Lower bound for the real part of the identity coefficient of `labelIdem T n c`: for a label
`c` of degree `r = |n|` over `k` of cardinality `q`,
`(1 - r / q) / q ^ r ≤ ((labelIdem T n c).coeff 1).re`. -/
theorem one_sub_div_div_pow_le_labelIdem_coeff_one_re (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hsplits : (c.map (algebraMap k K)).Splits) (hn : c.natDegree = Fintype.card n) :
    (1 - (Fintype.card n : ℝ) / (Nat.card k : ℝ)) / (Nat.card k : ℝ) ^ Fintype.card n ≤
      ((labelIdem T n c).coeff 1).re := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdem_of_isLabel T hc_monic hc_sq hc0 hn, classFunctionIdempotent_coeff, inv_one]
  have him := toClassFunction_labelChar_one_im T hsplits (n := n)
  have hre :
      ((Nat.card (GL n k) : ℂ)⁻¹ * ((labelChar T c).toClassFunction n).val 1 *
          ((labelChar T c).toClassFunction n).val 1).re =
        (((labelChar T c).toClassFunction n).val 1).re ^ 2 / (Nat.card (GL n k) : ℝ) := by
    rw [mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      Complex.mul_re, him]
    ring
  rw [hre]
  exact one_sub_div_div_pow_le_toClassFunction_labelChar_one_re_sq_div_natCard_GL T
    hc_monic.ne_zero hsplits hn.symm

/-- If a monic squarefree label `c₁` of degree `|n|` with `c₁(0) ≠ 0` and a monic polynomial
`c₂` with `c₂(0) ≠ 0` induce the same class function on `GL n k`, then `c₁ = c₂`. -/
theorem eq_of_toClassFunction_labelChar_eq (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {c₁ c₂ : k[X]}
    (hT : ∀ P : k[X], Irreducible P → P ∣ c₁ →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (hroot : ∀ P : k[X], Irreducible P → P ∣ c₁ → ∃ x : K, aeval x P = 0)
    (hm₁ : c₁.Monic) (hsq₁ : Squarefree c₁) (hc0₁ : c₁.coeff 0 ≠ 0)
    (hn₁ : c₁.natDegree = Fintype.card n) (hm₂ : c₂.Monic) (hc0₂ : c₂.coeff 0 ≠ 0)
    (heq : (labelChar T c₁).toClassFunction n = (labelChar T c₂).toClassFunction n) :
    c₁ = c₂ := by
  classical
  let _ := Fintype.ofFinite k
  have h1 := rankInner_labelChar_eq_ite_normalize T hT hsq₁ hc0₁ hroot hc0₂
  have h2 := rankInner_labelChar_eq_ite_normalize T hT hsq₁ hc0₁ hroot hc0₁
  rw [hm₁.normalize_eq_self, hm₂.normalize_eq_self] at h1
  rw [hm₁.normalize_eq_self, ite_eq_left rfl] at h2
  have h_eq : rankInner (Fintype.card n) (labelChar T c₁) (labelChar T c₂) =
      rankInner (Fintype.card n) (labelChar T c₁) (labelChar T c₁) := by
    rw [← expect_toClassFunction_eq_rankInner n, ← expect_toClassFunction_eq_rankInner n, heq]
  rw [← hn₁] at h_eq
  by_contra hne
  rw [ite_eq_right hne] at h1
  exact zero_ne_one (h1.symm.trans (h_eq.trans h2))

/-- The label idempotents `c ↦ labelIdem T n c` form a family of orthogonal idempotents in
`ℂ[GL n k]`. -/
theorem orthogonalIdempotents_labelIdem [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n]
    (hT : ∀ P : k[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    OrthogonalIdempotents (labelIdem (k := k) T n) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  let f : k[X] → ClassFunction ℂ (GL n k) := fun c ↦
    if c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n then
      (labelChar T c).toClassFunction n
    else 0
  have hf_eq : labelIdem (k := k) T n = fun c ↦ classFunctionIdempotent (f c) := by
    ext c
    by_cases h : c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n
    · obtain ⟨hm, hsq, hc0, hn⟩ := h
      rw [labelIdem_of_isLabel T hm hsq hc0 hn]
      simp [f, hm, hsq, hc0, hn]
    · rw [labelIdem_of_not_isLabel T h]
      simp [f, h]
  rw [hf_eq]
  refine orthogonalIdempotents_classFunctionIdempotent (fun c ↦ ?_) (fun c₁ c₂ hne heq ↦ ?_)
  · by_cases h : c.Monic ∧ Squarefree c ∧ c.coeff 0 ≠ 0 ∧ c.natDegree = Fintype.card n
    · obtain ⟨hm, hsq, hc0, hn⟩ := h
      right
      simpa [f, hm, hsq, hc0, hn] using toClassFunction_labelChar_mem_irreducibleCharacters T
        (fun P hP hPc ↦ hT P hP (hn ▸ Polynomial.natDegree_le_of_dvd hPc hm.ne_zero))
        hsq hc0 hn.symm
    · left
      simp [f, h]
  · have h1 : c₁.Monic ∧ Squarefree c₁ ∧ c₁.coeff 0 ≠ 0 ∧ c₁.natDegree = Fintype.card n := by
      by_contra h; exact hne (by simp [f, h])
    have h2 : c₂.Monic ∧ Squarefree c₂ ∧ c₂.coeff 0 ≠ 0 ∧ c₂.natDegree = Fintype.card n := by
      by_contra h; exact hne (heq.trans (by simp [f, h]))
    obtain ⟨hm₁, hsq₁, hc0₁, hn₁⟩ := h1
    obtain ⟨hm₂, hsq₂, hc0₂, hn₂⟩ := h2
    exact eq_of_toClassFunction_labelChar_eq T
      (fun P hP hPc ↦ hT P hP (hn₁ ▸ Polynomial.natDegree_le_of_dvd hPc hm₁.ne_zero))
      (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne')
      hm₁ hsq₁ hc0₁ hn₁ hm₂ hc0₂
      (by simpa [f, hm₁, hsq₁, hc0₁, hn₁, hm₂, hsq₂, hc0₂, hn₂] using heq)

/-- For every label `c` of degree `|n|`, `labelIdem T n c` is nonzero. -/
theorem labelIdem_ne_zero [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc_monic : c.Monic) (hc_sq : Squarefree c) (hc0 : c.coeff 0 ≠ 0)
    (hn : c.natDegree = Fintype.card n)
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    labelIdem T n c ≠ 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdem_of_isLabel T hc_monic hc_sq hc0 hn]
  exact classFunctionIdempotent_ne_zero
    (toClassFunction_labelChar_mem_irreducibleCharacters T hT hc_sq hc0 hn.symm)

end LabelIdem

section TupleIdem

variable {ι : Type*} [Fintype ι]
variable {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- The tensor-product central idempotent `⊗_w e_{c_w}` in `ℂ[∏_w GL n (k w)]` attached to a
tuple of polynomials `c : ∀ w, (k w)[X]`. -/
noncomputable def tupleIdem (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : ∀ w, (k w)[X]) : MonoidAlgebra ℂ (∀ w, GL n (k w)) :=
  MonoidAlgebra.piTensor fun w ↦ labelIdem (T w) n (c w)

/-- `tupleIdem T n c` lies in the center of `ℂ[∏_w GL n (k w)]`. -/
theorem tupleIdem_mem_center (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : ∀ w, (k w)[X]) :
    tupleIdem T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  MonoidAlgebra.piTensor_mem_center fun w ↦ labelIdem_mem_center (T w) n (c w)

/-- The tuple idempotents `c ↦ tupleIdem T n c` form orthogonal idempotents in
`ℂ[∏_w GL n (k w)]`. -/
theorem orthogonalIdempotents_tupleIdem [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1}) :
    OrthogonalIdempotents (tupleIdem (k := k) T n) :=
  MonoidAlgebra.orthogonalIdempotents_piTensor fun w ↦
    orthogonalIdempotents_labelIdem (k := k w) (T w) (hT w)

/-- Any finite sum of tuple idempotents lies in the center of `ℂ[∏_w GL n (k w)]`. -/
theorem sum_tupleIdem_mem_center (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (S : Finset (∀ w, (k w)[X])) :
    ∑ c ∈ S, tupleIdem T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  Subalgebra.sum_mem _ fun c _ ↦ tupleIdem_mem_center T n c

/-- Any finite sum of tuple idempotents is an idempotent in `ℂ[∏_w GL n (k w)]`. -/
theorem isIdempotentElem_sum_tupleIdem [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1})
    (S : Finset (∀ w, (k w)[X])) :
    IsIdempotentElem (∑ c ∈ S, tupleIdem T n c) :=
  (orthogonalIdempotents_tupleIdem (k := k) T hT).isIdempotentElem_sum

end TupleIdem

end TauCeti.HallAlgebra
