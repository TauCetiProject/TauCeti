/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PiTensor
public import TauCeti.NumberTheory.SecondMoment.AllowedLabel
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic
public import TauCeti.RingTheory.CentralIdempotent

import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Central idempotents of Green's label characters

For a finite field `k`, a field extension `K / k`, a multiplicative character `T : MulChar K ℂ`,
and a finite index type `n` of cardinality `r`, this file attaches to each polynomial `c ∈ k[X]`
the central group-algebra element `labelIdempotent T n c ∈ ℂ[GL n k]`: when `c` is a label
(`TauCeti.SecondMoment.IsLabel c`: monic, squarefree, with `c(0) ≠ 0`) of degree `r`, it is
`classFunctionIdempotent ((labelChar T c).toClassFunction n)`; otherwise it is `0`.

When `K` is algebraically closed and `T` is injective on `{x : K | x ^ (|k| ^ d - 1) = 1}` for
the degrees `d` of the irreducible factors involved, each `Ξ_c|_{GL n k}` is an irreducible
character, so the elements `labelIdempotent T n c` are orthogonal central idempotents
(`orthogonalIdempotents_labelIdempotent`) and nonzero on labels (`labelIdempotent_ne_zero`).

For a finite family of finite fields `(k_w)_{w ∈ ι}`, the tensor products
`tupleIdempotent T n c = ⊗_w e_{c_w}` in `ℂ[∏_w GL n (k_w)]` are central elements
(`tupleIdempotent_mem_center`) that likewise form orthogonal idempotents under the same
injectivity hypotheses (`orthogonalIdempotents_tupleIdempotent`); finite sums of them are then
central idempotents via `Subalgebra.sum_mem` and `OrthogonalIdempotents.isIdempotentElem_sum`.

## Main definitions

* `TauCeti.HallAlgebra.labelIdempotent`: the central element `e_c ∈ ℂ[GL n k]` attached to
  `c ∈ k[X]` (idempotent when `K` is algebraically closed and `T` is injective on the relevant
  roots of unity).
* `TauCeti.HallAlgebra.tupleIdempotent`: the tensor-product central element `⊗_w e_{c_w}` in
  `ℂ[∏_w GL n (k_w)]`.

## Main results

* `TauCeti.HallAlgebra.labelIdempotent_eq_classFunctionIdempotent_ite`: expresses
  `labelIdempotent T n c` as `classFunctionIdempotent` of
  `if SecondMoment.IsLabel c ∧ c.natDegree = |n| then Ξ_c else 0`.
* `TauCeti.HallAlgebra.labelIdempotent_of_isLabel`,
  `TauCeti.HallAlgebra.labelIdempotent_eq_zero_of_not_isLabel`,
  `TauCeti.HallAlgebra.labelIdempotent_eq_zero_of_natDegree_ne`: evaluation on labels of degree
  `|n|`, and vanishing when `c` is not a label or has degree different from `|n|`.
* `TauCeti.HallAlgebra.isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero`: a nonzero
  `labelIdempotent T n c` has `c` a label of degree `|n|`.
* `TauCeti.HallAlgebra.asAlgebraHom_labelIdempotent_apply_eq_zero`: in a representation `τ`, the
  idempotent of a label kills `y` when `∑ x, Ξ_c(x⁻¹) • τ x y = 0`.
* `TauCeti.HallAlgebra.labelIdempotent_mem_center`: `labelIdempotent T n c` lies in the center of
  `ℂ[GL n k]`.
* `TauCeti.HallAlgebra.labelIdempotent_coeff_mul_comm`: the coefficients of `labelIdempotent T n c`
  are invariant under cyclic permutation.
* `TauCeti.HallAlgebra.labelIdempotent_coeff_of_isLabel`: for a label `c` of degree `|n|` over an
  algebraically closed `K / k`, the coefficient of `g` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`.
* `TauCeti.HallAlgebra.isIntegral_natCard_mul_labelIdempotent_coeff`,
  `TauCeti.HallAlgebra.isIntegral_natCard_mul_tupleIdempotent_coeff`: over algebraically closed
  extensions, the coefficients scaled by the order of the group are algebraic integers.
* `TauCeti.HallAlgebra.exists_labelIdempotent_eq_primitiveCentralIdempotent`: for a label `c` of
  degree `|n|` over an algebraically closed `K / k`, with `T` injective on the relevant roots of
  unity, `Ξ_c|_{GL n k}` is the character of an irreducible representation `ρ` and
  `labelIdempotent T n c` is the primitive central idempotent of `ρ`.
* `TauCeti.HallAlgebra.labelIdempotent_coeff_one_im`: for `c` splitting over `K`, the identity
  coefficient of `labelIdempotent T n c` is real.
* `TauCeti.HallAlgebra.one_sub_div_div_pow_le_labelIdempotent_coeff_one_re`: for a label `c` of
  degree `r = |n|` splitting over `K`, `(1 - r / q) / q ^ r ≤ ((labelIdempotent T n c).coeff 1).re`.
* `TauCeti.HallAlgebra.orthogonalIdempotents_labelIdempotent`: when `K` is algebraically closed
  and `T` is injective on the `(|k| ^ d - 1)`-th roots of unity for `d ≤ |n|`,
  `c ↦ labelIdempotent T n c` forms orthogonal idempotents in `ℂ[GL n k]`.
* `TauCeti.HallAlgebra.labelIdempotent_ne_zero`: `labelIdempotent T n c ≠ 0` for every label `c`
  of degree `|n|` under the same injectivity hypothesis on factors of `c`.
* `TauCeti.HallAlgebra.tupleIdempotent_def`, `TauCeti.HallAlgebra.coeff_tupleIdempotent`,
  `TauCeti.HallAlgebra.tupleIdempotent_mem_center`,
  `TauCeti.HallAlgebra.orthogonalIdempotents_tupleIdempotent`: unfolding, coefficient formula,
  centrality, and orthogonality for tuple idempotents.
* `TauCeti.HallAlgebra.re_coeff_one_tupleIdempotent`: for tuples splitting over the `K w`, the real
  part of the identity coefficient of `tupleIdempotent T n c` is the product of the local ones.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.labelIdem`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.labelIdem_orthogonal`, `New.tupleIdem`,
  `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`) in grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Polynomial TauCeti.Representation TauCeti.SecondMoment
open scoped ComplexConjugate

namespace TauCeti.HallAlgebra

section LabelIdempotent

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- The central element `e_c ∈ ℂ[GL n k]` attached to `c ∈ k[X]`: when `IsLabel c` and
`c.natDegree = Fintype.card n`, it is `classFunctionIdempotent ((labelChar T c).toClassFunction n)`;
otherwise it is `0`. It is idempotent when `K` is algebraically closed and `T` is injective on the
relevant roots of unity (see `orthogonalIdempotents_labelIdempotent`). -/
noncomputable def labelIdempotent (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) : MonoidAlgebra ℂ (GL n k) :=
  open scoped Classical in
  letI : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  classFunctionIdempotent
    (if IsLabel c ∧ c.natDegree = Fintype.card n then (labelChar T c).toClassFunction n else 0)

/-- `labelIdempotent T n c` is `classFunctionIdempotent` of `Ξ_c|_{GL n k}` on labels of degree
`|n|` and `0` elsewhere. -/
theorem labelIdempotent_eq_classFunctionIdempotent_ite (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] [Fintype (GL n k)] (c : k[X]) :
    labelIdempotent T n c =
      open scoped Classical in
      classFunctionIdempotent
        (if IsLabel c ∧ c.natDegree = Fintype.card n then
          (labelChar T c).toClassFunction n
        else 0) := by
  classical
  unfold labelIdempotent
  congr 1
  exact Subsingleton.elim _ _

/-- On a label `c` of degree `|n|`, `labelIdempotent T n c` is `classFunctionIdempotent` of
`Ξ_c|_{GL n k}`. -/
theorem labelIdempotent_of_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] {c : k[X]} (hc : IsLabel c) (hn : c.natDegree = Fintype.card n) :
    labelIdempotent T n c = classFunctionIdempotent ((labelChar T c).toClassFunction n) := by
  classical
  rw [labelIdempotent_eq_classFunctionIdempotent_ite, ite_eq_left ⟨hc, hn⟩]

/-- When `c` is not a label, `labelIdempotent T n c` vanishes. -/
theorem labelIdempotent_eq_zero_of_not_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc : ¬IsLabel c) :
    labelIdempotent T n c = 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite, ite_eq_right (fun h ↦ hc h.left),
    classFunctionIdempotent_zero]

/-- When `c.natDegree ≠ Fintype.card n`, `labelIdempotent T n c` vanishes. -/
theorem labelIdempotent_eq_zero_of_natDegree_ne (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hn : c.natDegree ≠ Fintype.card n) :
    labelIdempotent T n c = 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite, ite_eq_right (fun h ↦ hn h.right),
    classFunctionIdempotent_zero]

/-- If the idempotent of `c` in `ℂ[GL n k]` does not vanish, then `c` is a label of degree
`|n|`. -/
theorem isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {c : k[X]} (h : labelIdempotent T n c ≠ 0) :
    IsLabel c ∧ c.natDegree = Fintype.card n :=
  ⟨by_contra fun hc ↦ h (labelIdempotent_eq_zero_of_not_isLabel T hc),
    by_contra fun hn ↦ h (labelIdempotent_eq_zero_of_natDegree_ne T hn)⟩

/-- The idempotent of a label `c` of degree `|n|` kills `y` in a representation `τ` of `GL n k`
once `∑ x, Ξ_c(x⁻¹) • τ x y = 0`. -/
theorem asAlgebraHom_labelIdempotent_apply_eq_zero (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] [Fintype (GL n k)] {c : k[X]} (hc : IsLabel c)
    (hn : c.natDegree = Fintype.card n) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : _root_.Representation ℂ (GL n k) V) {y : V}
    (h : ∑ x, ((labelChar T c).toClassFunction n).val x⁻¹ • τ x y = 0) :
    τ.asAlgebraHom (labelIdempotent T n c) y = 0 := by
  rw [labelIdempotent_of_isLabel T hc hn, classFunctionIdempotent_eq_sum, map_sum,
    LinearMap.sum_apply]
  simp only [_root_.Representation.asAlgebraHom_single, LinearMap.smul_apply, mul_smul,
    ← Finset.smul_sum, h, smul_zero]

/-- `labelIdempotent T n c` lies in the center of `ℂ[GL n k]` for every `c ∈ k[X]`. -/
theorem labelIdempotent_mem_center (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) :
    labelIdempotent T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (GL n k)) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite]
  exact classFunctionIdempotent_mem_center _

/-- The coefficients of `labelIdempotent T n c` are invariant under cyclic permutation, since
`labelIdempotent T n c` is central. -/
theorem labelIdempotent_coeff_mul_comm (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (c : k[X]) (u v : GL n k) :
    (labelIdempotent T n c).coeff (u * v) = (labelIdempotent T n c).coeff (v * u) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  exact center_coeff_eq_of_isConj ⟨_, labelIdempotent_mem_center T n c⟩
    (isConj_iff.mpr ⟨v, by simp [mul_assoc]⟩)

/-- For a label `c` of degree `|n|` over an algebraically closed extension `K / k`, the
coefficient of `g` in `labelIdempotent T n c` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`. -/
theorem labelIdempotent_coeff_of_isLabel [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc : IsLabel c) (hn : c.natDegree = Fintype.card n) (g : GL n k) :
    (labelIdempotent T n c).coeff g =
      ((labelChar T c).toClassFunction n).val 1 / (Nat.card (GL n k) : ℂ) *
        conj (((labelChar T c).toClassFunction n).val g) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_of_isLabel T hc hn]
  exact classFunctionIdempotent_coeff_of_mem_virtualCharacters
    (toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring c) n) g

/-- Over an algebraically closed extension `K / k`, multiplying any coefficient of
`labelIdempotent T n c` by `|GL n k|` gives an algebraic integer, for every multiplicative
character `T` of `K`: `Ξ_c` is a virtual character. -/
theorem isIntegral_natCard_mul_labelIdempotent_coeff [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] (c : k[X]) (g : GL n k) :
    IsIntegral ℤ ((Nat.card (GL n k) : ℂ) * (labelIdempotent T n c).coeff g) := by
  by_cases h : IsLabel c ∧ c.natDegree = Fintype.card n
  · have hval (x : GL n k) : IsIntegral ℤ (((labelChar T c).toClassFunction n).val x) := by
      obtain ⟨A, B, hAB⟩ := exists_eq_character_sub_character
        (toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring c) n)
      have hint (V : FDRep ℂ (GL n k)) : IsIntegral ℤ (V.character x) :=
        _root_.Representation.isIntegral_char V.ρ (orderOf_pos x).ne' (pow_orderOf_eq_one x)
      rw [hAB]
      exact (hint A).sub (hint B)
    rw [labelIdempotent_coeff_of_isLabel T h.1 h.2, ← mul_assoc,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
    exact (hval 1).mul ((hval g).map (starRingEnd ℂ).toIntAlgHom)
  · have h0 : labelIdempotent T n c = 0 := by
      by_contra h0
      exact h (isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero T h0)
    simpa [h0] using isIntegral_zero

/-- For a label `c` of degree `|n|` over an algebraically closed extension `K / k`, with `T`
injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}` for the irreducible factors `P` of `c`, the
character `Ξ_c|_{GL n k}` is the character of an irreducible representation `ρ`, and
`labelIdempotent T n c` is the primitive central idempotent of `ρ`. -/
theorem exists_labelIdempotent_eq_primitiveCentralIdempotent [IsAlgClosed K] (T : MulChar K ℂ)
    {n : Type*} [Fintype n] [DecidableEq n] [Fintype (GL n k)] {c : k[X]} (hc : IsLabel c)
    (hn : c.natDegree = Fintype.card n)
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    ∃ (m : ℕ) (ρ : _root_.Representation ℂ (GL n k) (Fin m → ℂ)), ρ.IsIrreducible ∧
      ρ.character = ((labelChar T c).toClassFunction n).val ∧
      labelIdempotent T n c = primitiveCentralIdempotent ρ := by
  obtain ⟨_, hsq, hc0⟩ := isLabel_iff.mp hc
  obtain ⟨m, ρ, hρ, hchar⟩ := mem_irreducibleCharacters_iff.mp
    (toClassFunction_labelChar_mem_irreducibleCharacters T hT hsq hc0 hn.symm)
  refine ⟨m, ρ, hρ, hchar, ?_⟩
  rw [labelIdempotent_of_isLabel T hc hn, ← ρ.classFunctionIdempotent_ofCharacter]
  exact congrArg _ (Subtype.ext (funext fun g ↦ by rw [ClassFunction.ofCharacter_apply, hchar]))

/-- For `c ∈ k[X]` splitting over `K`, the identity coefficient of `labelIdempotent T n c` is
real. -/
theorem labelIdempotent_coeff_one_im (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : k[X]} (hsplits : (c.map (algebraMap k K)).Splits) :
    ((labelIdempotent T n c).coeff 1).im = 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  by_cases hc : IsLabel c
  · by_cases hn : c.natDegree = Fintype.card n
    · rw [labelIdempotent_of_isLabel T hc hn, classFunctionIdempotent_coeff, inv_one]
      simp only [Complex.mul_im, toClassFunction_labelChar_one_im T hsplits]
      simp [← Complex.ofReal_natCast]
    · simp [labelIdempotent_eq_zero_of_natDegree_ne T hn]
  · simp [labelIdempotent_eq_zero_of_not_isLabel T hc]

/-- Lower bound for the real part of the identity coefficient of `labelIdempotent T n c`: for a
label `c` of degree `r = |n|` splitting over `K`,
`(1 - r / q) / q ^ r ≤ ((labelIdempotent T n c).coeff 1).re`. -/
theorem one_sub_div_div_pow_le_labelIdempotent_coeff_one_re (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {c : k[X]} (hc : IsLabel c) (hn : c.natDegree = Fintype.card n)
    (hsplits : (c.map (algebraMap k K)).Splits) :
    (1 - (Fintype.card n : ℝ) / (Nat.card k : ℝ)) / (Nat.card k : ℝ) ^ Fintype.card n ≤
      ((labelIdempotent T n c).coeff 1).re := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_of_isLabel T hc hn, classFunctionIdempotent_coeff, inv_one]
  set z : ℂ := ((labelChar T c).toClassFunction n).val 1
  have him : z.im = 0 := toClassFunction_labelChar_one_im T hsplits (n := n)
  have hre : ((Nat.card (GL n k) : ℂ)⁻¹ * z * z).re = z.re ^ 2 / (Nat.card (GL n k) : ℝ) := by
    simp [Complex.mul_re, him, ← Complex.ofReal_natCast]
    ring
  rw [hre]
  exact one_sub_div_div_pow_le_toClassFunction_labelChar_one_re_sq_div_natCard_GL T
    hc.monic.ne_zero hsplits hn.symm

/-- When `K` is algebraically closed and `T` is injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}`
for every irreducible `P ∈ k[X]` of degree at most `|n|`, the family `c ↦ labelIdempotent T n c`
forms orthogonal idempotents in `ℂ[GL n k]`. -/
theorem orthogonalIdempotents_labelIdempotent [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n]
    (hT : ∀ P : k[X], Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    OrthogonalIdempotents (labelIdempotent (k := k) T n) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  have hTdvd : ∀ {c : k[X]}, IsLabel c → c.natDegree = Fintype.card n →
      ∀ P : k[X], Irreducible P → P ∣ c →
        Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1} := fun hc hn P hP hPc ↦
    hT P hP (hn ▸ Polynomial.natDegree_le_of_dvd hPc hc.monic.ne_zero)
  have hf : labelIdempotent (k := k) T n = fun c ↦
      classFunctionIdempotent
        (if IsLabel c ∧ c.natDegree = Fintype.card n then
          (labelChar T c).toClassFunction n
        else 0) :=
    funext (labelIdempotent_eq_classFunctionIdempotent_ite T)
  rw [hf]
  refine orthogonalIdempotents_classFunctionIdempotent (fun c ↦ ?_) (fun c₁ c₂ hne heq ↦ ?_)
  · by_cases hc : IsLabel c ∧ c.natDegree = Fintype.card n
    · obtain ⟨hl, hn⟩ := hc
      obtain ⟨_, hsq, hc0⟩ := isLabel_iff.mp hl
      right
      rw [ite_eq_left ⟨hl, hn⟩]
      exact toClassFunction_labelChar_mem_irreducibleCharacters T (hTdvd hl hn) hsq hc0 hn.symm
    · left
      rw [ite_eq_right hc]
  · have h1 : IsLabel c₁ ∧ c₁.natDegree = Fintype.card n := by
      by_contra h; exact hne (ite_eq_right h)
    have h2 : IsLabel c₂ ∧ c₂.natDegree = Fintype.card n := by
      by_contra h; exact hne (heq.trans (ite_eq_right h))
    obtain ⟨hm₁, hsq₁, hc0₁⟩ := isLabel_iff.mp h1.left
    obtain ⟨hm₂, _, hc0₂⟩ := isLabel_iff.mp h2.left
    exact eq_of_toClassFunction_labelChar_eq T (hTdvd h1.left h1.right)
      (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne')
      hm₁ hsq₁ hc0₁ h1.right hm₂ hc0₂ (by simpa [h1, h2] using heq)

/-- For every label `c` of degree `|n|`, `labelIdempotent T n c` is nonzero when `K` is
algebraically closed and `T` is injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}` for every
irreducible factor `P ∣ c`. -/
theorem labelIdempotent_ne_zero [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc : IsLabel c) (hn : c.natDegree = Fintype.card n)
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    labelIdempotent T n c ≠ 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  obtain ⟨_, hsq, hc0⟩ := isLabel_iff.mp hc
  rw [labelIdempotent_of_isLabel T hc hn]
  exact classFunctionIdempotent_ne_zero
    (toClassFunction_labelChar_mem_irreducibleCharacters T hT hsq hc0 hn.symm)

end LabelIdempotent

section TupleIdempotent

variable {ι : Type*} [Fintype ι]
variable {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]

/-- The tensor-product central element `⊗_w e_{c_w}` in `ℂ[∏_w GL n (k w)]` attached to a tuple
of polynomials `c : ∀ w, (k w)[X]`. It is idempotent when each `K w` is algebraically closed and
each `T w` is injective on the relevant roots of unity (see
`orthogonalIdempotents_tupleIdempotent`). -/
noncomputable def tupleIdempotent (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (c : ∀ w, (k w)[X]) : MonoidAlgebra ℂ (∀ w, GL n (k w)) :=
  MonoidAlgebra.piTensor fun w ↦ labelIdempotent (T w) n (c w)

/-- Unfolding lemma for `tupleIdempotent`. -/
theorem tupleIdempotent_def (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : ∀ w, (k w)[X]) :
    tupleIdempotent T n c = MonoidAlgebra.piTensor fun w ↦ labelIdempotent (T w) n (c w) :=
  (rfl)

/-- The coefficient of `g` in `tupleIdempotent T n c` is the product over `w` of the coefficients
of `g w` in `labelIdempotent (T w) n (c w)`. -/
@[simp]
theorem coeff_tupleIdempotent (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : ∀ w, (k w)[X]) (g : ∀ w, GL n (k w)) :
    (tupleIdempotent T n c).coeff g = ∏ w, (labelIdempotent (T w) n (c w)).coeff (g w) :=
  MonoidAlgebra.coeff_piTensor _ _

/-- When each `K w` is algebraically closed, multiplying any coefficient of `tupleIdempotent T n c`
by the order of `∏_w GL n (k w)` gives an algebraic integer. -/
theorem isIntegral_natCard_mul_tupleIdempotent_coeff [∀ w, IsAlgClosed (K w)]
    (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n] [DecidableEq n] (c : ∀ w, (k w)[X])
    (g : ∀ w, GL n (k w)) :
    IsIntegral ℤ ((Nat.card (∀ w, GL n (k w)) : ℂ) * (tupleIdempotent T n c).coeff g) := by
  rw [coeff_tupleIdempotent, Nat.card_pi, Nat.cast_prod, ← Finset.prod_mul_distrib]
  exact IsIntegral.prod _ fun w _ ↦ isIntegral_natCard_mul_labelIdempotent_coeff (T w) (c w) (g w)

/-- For polynomials splitting in the chosen extensions, the real part of the identity
coefficient of the tuple element is the product of those of the local elements. -/
theorem re_coeff_one_tupleIdempotent (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : ∀ w, (k w)[X]}
    (hs : ∀ w, ((c w).map (algebraMap (k w) (K w))).Splits) :
    ((tupleIdempotent T n c).coeff 1).re = ∏ w, ((labelIdempotent (T w) n (c w)).coeff 1).re := by
  have hreal w : (((labelIdempotent (T w) n (c w)).coeff 1).re : ℂ) =
      (labelIdempotent (T w) n (c w)).coeff 1 :=
    Complex.ext (by simp) (by simp [labelIdempotent_coeff_one_im (T w) (hs w)])
  rw [coeff_tupleIdempotent, ← Complex.ofReal_re (∏ w, _), Complex.ofReal_prod]
  simp only [Pi.one_apply, hreal]

/-- `tupleIdempotent T n c` lies in the center of `ℂ[∏_w GL n (k w)]`. -/
theorem tupleIdempotent_mem_center (T : ∀ w, MulChar (K w) ℂ) (n : Type*) [Fintype n]
    [DecidableEq n] (c : ∀ w, (k w)[X]) :
    tupleIdempotent T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  MonoidAlgebra.piTensor_mem_center fun w ↦ labelIdempotent_mem_center (T w) n (c w)

/-- When each `K w` is algebraically closed and each `T w` is injective on the
`(|k w| ^ deg P - 1)`-th roots of unity for irreducible `P` of degree at most `|n|`, the tuple
idempotents `c ↦ tupleIdempotent T n c` form orthogonal idempotents in `ℂ[∏_w GL n (k w)]`. -/
theorem orthogonalIdempotents_tupleIdempotent [∀ w, IsAlgClosed (K w)] (T : ∀ w, MulChar (K w) ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1}) :
    OrthogonalIdempotents (tupleIdempotent (k := k) T n) :=
  MonoidAlgebra.orthogonalIdempotents_piTensor fun w ↦
    orthogonalIdempotents_labelIdempotent (k := k w) (T w) (hT w)

/-- Under the hypotheses of `orthogonalIdempotents_tupleIdempotent`, each `tupleIdempotent T n c`
is a central idempotent of `ℂ[∏_w GL n (k w)]`. -/
theorem tupleIdempotent_mem_centralIdempotents [∀ w, IsAlgClosed (K w)]
    (T : ∀ w, MulChar (K w) ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (hT : ∀ w (P : (k w)[X]), Irreducible P → P.natDegree ≤ Fintype.card n →
      Set.InjOn (T w) {x | x ^ (Nat.card (k w) ^ P.natDegree - 1) = 1}) (c : ∀ w, (k w)[X]) :
    tupleIdempotent T n c ∈ centralIdempotents (MonoidAlgebra ℂ (∀ w, GL n (k w))) :=
  mem_centralIdempotents.2 ⟨(orthogonalIdempotents_tupleIdempotent T hT).idem c,
    Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 (tupleIdempotent_mem_center T n c))⟩

end TupleIdempotent

end TauCeti.HallAlgebra
