/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.RadicalAverage
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic

/-!
# Radical sums of label idempotents of irreducible labels

Let `k` be a finite field, `K / k` an algebraically closed extension and `T : MulChar K ℂ`
injective on the relevant roots of unity. For an irreducible label `c ∈ k[X]` of degree `|n|`,
Green's character `Ξ_c = τ_c` is Hall-cuspidal (`TauCeti.HallAlgebra.isCuspidal_greenTau`) and is
the character of an irreducible representation of `GL n k`, so the coefficients of the label
idempotent `e_c ∈ ℂ[GL n k]` sum to zero over every two-sided translate of the unipotent radical
of a proper coordinate parabolic. The same holds for the tuple idempotent `⊗_w e_{c_w}` when the
member at one place is such a label, with the radical placed in the factor at that place.

## Main results

* `TauCeti.HallAlgebra.labelIdempotent_coeff_mul_comm`: the coefficients of `e_c` are invariant
  under cyclic permutation.
* `TauCeti.HallAlgebra.sum_labelIdempotent_coeff_mul_radicalHom_mul_eq_zero`: the radical sums of
  `e_c` vanish for an irreducible label `c`.
* `TauCeti.HallAlgebra.sum_tupleIdempotent_coeff_mul_mulSingle_radicalHom_eq_zero`: the radical
  sums of `⊗_w e_{c_w}` in the factor of an irreducible member vanish.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Adapted from `New.sum_coeff_labelIdem_radicalHom` and `New.sum_coeff_tupleIdem_radicalHom` in
  `src/Lib/Adelic/TraceFormula/CuspidalType.lean` of leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC).
-/

public section

open Matrix Multiplicative Polynomial TauCeti.SecondMoment

namespace TauCeti.HallAlgebra

section Label

variable {k K : Type*} [Field k] [Fintype k] [Field K] [Algebra k K] [IsAlgClosed K]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Radical sums of a label idempotent.** Let `c` be irreducible and `T` injective on the
relevant roots of unity. For a proper nonempty set `S` of coordinates, the coefficients of
`labelIdempotent T n c` at `y * u * t` sum to zero as `u` runs over the unipotent radical of the
parabolic of `S` (each element counted once per matrix `Z`). Unless `c` is a label of degree
`|n|`, `labelIdempotent T n c = 0` and there is nothing to prove. -/
theorem sum_labelIdempotent_coeff_mul_radicalHom_mul_eq_zero (T : MulChar K ℂ) {c : k[X]}
    (hirr : Irreducible c)
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1})
    (S : Set n) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (y t : GL n k) :
    ∑ Z : Matrix n n k, (labelIdempotent T n c).coeff
      (y * ((isIdempotentElem_diagonal_indicator_one S).radicalHom (ofAdd Z) * t)) = 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  by_cases h0 : labelIdempotent T n c = 0
  · simp [h0]
  obtain ⟨hc, hn⟩ := isLabel_and_natDegree_eq_of_labelIdempotent_ne_zero T h0
  obtain ⟨_, hsq, hc0⟩ := isLabel_iff.mp hc
  obtain ⟨m, ρ, -, hρ⟩ := mem_irreducibleCharacters_iff.mp
    (toClassFunction_labelChar_mem_irreducibleCharacters T hT hsq hc0 hn.symm)
  have he : labelIdempotent T n c = TauCeti.Representation.primitiveCentralIdempotent ρ := by
    refine MonoidAlgebra.ext (Finsupp.ext fun g ↦ ?_)
    change (labelIdempotent T n c).coeff g =
      (TauCeti.Representation.primitiveCentralIdempotent ρ).coeff g
    rw [labelIdempotent_of_isLabel T hc hn, TauCeti.Representation.classFunctionIdempotent_coeff,
      TauCeti.Representation.primitiveCentralIdempotent_coeff, hρ]
  have hρ' : ρ.character = ((greenTau T c).toClassFunction n).val := by
    rw [hρ, labelChar_eq_greenTau T hirr]
  have h := ρ.sum_primitiveCentralIdempotent_coeff_radicalHom_mul_eq_zero (isCuspidal_greenTau T c)
    hρ' S hS hSc (t * y)
  rw [he, ← h]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  simp only [TauCeti.Representation.primitiveCentralIdempotent_coeff, _root_.mul_inv_rev,
    ← mul_assoc]
  rw [ρ.char_mul_comm y⁻¹]
  simp only [mul_assoc]

omit [Fintype k] [IsAlgClosed K] in
/-- The coefficients of a label idempotent are invariant under cyclic permutation:
`e_c` is built from a class function. -/
theorem labelIdempotent_coeff_mul_comm [Finite k] (T : MulChar K ℂ) (c : k[X]) (u v : GL n k) :
    (labelIdempotent T n c).coeff (u * v) = (labelIdempotent T n c).coeff (v * u) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite,
    TauCeti.Representation.classFunctionIdempotent_coeff,
    TauCeti.Representation.classFunctionIdempotent_coeff, _root_.mul_inv_rev, _root_.mul_inv_rev,
    ClassFunction.apply_mul_comm]

end Label

section Tuple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Fintype (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)] [∀ w, IsAlgClosed (K w)]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Radical sums of a tuple idempotent.** If the member `c x` of a tuple of polynomials is
irreducible and `T x` is injective on the relevant roots of unity, then the coefficients of
`tupleIdempotent T n c` at `s * (y * u * t)`, with `u` in the radical of a proper coordinate
parabolic placed at the factor `x`, sum to zero. -/
theorem sum_tupleIdempotent_coeff_mul_mulSingle_radicalHom_eq_zero (T : ∀ w, MulChar (K w) ℂ)
    {c : ∀ w, (k w)[X]} {x : ι} (hirr : Irreducible (c x))
    (hT : ∀ P : (k x)[X], Irreducible P → P ∣ c x →
      Set.InjOn (T x) {z | z ^ (Nat.card (k x) ^ P.natDegree - 1) = 1})
    (S : Set n) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (s : ∀ w, GL n (k w)) (t : GL n (k x)) :
    ∑ Z : Matrix n n (k x), (tupleIdempotent T n c).coeff
      (s * Pi.mulSingle x ((isIdempotentElem_diagonal_indicator_one S).radicalHom (ofAdd Z) * t)) =
      0 := by
  have hcoeff (u : GL n (k x)) : (tupleIdempotent T n c).coeff (s * Pi.mulSingle x u) =
      (labelIdempotent (T x) n (c x)).coeff (s x * u) *
        ∏ w ∈ {x}ᶜ, (labelIdempotent (T w) n (c w)).coeff (s w) := by
    rw [coeff_tupleIdempotent, Fintype.prod_eq_mul_prod_compl x]
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
    congr 1
    refine Finset.prod_congr rfl fun w hw ↦ ?_
    rw [Pi.mulSingle_eq_of_ne (by simpa using hw), mul_one]
  simp only [hcoeff, ← Finset.sum_mul]
  rw [sum_labelIdempotent_coeff_mul_radicalHom_mul_eq_zero (T x) hirr hT S hS hSc (s x) t,
    zero_mul]

end Tuple

end TauCeti.HallAlgebra
