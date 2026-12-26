/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.RadicalAverage
import TauCeti.Algebra.MonoidAlgebra.FactorAverage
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
  obtain ⟨m, ρ, -, hρ, he⟩ := exists_labelIdempotent_eq_primitiveCentralIdempotent T hc hn hT
  have hρ' : ρ.character = ((greenTau T c).toClassFunction n).val := by
    rw [hρ, labelChar_eq_greenTau T hirr]
  have h := ρ.sum_primitiveCentralIdempotent_coeff_radicalHom_mul_eq_zero (isCuspidal_greenTau T c)
    hρ' S hS hSc (t * y)
  refine (Finset.sum_congr rfl fun Z _ ↦ ?_).trans h
  rw [labelIdempotent_coeff_mul_comm T c y, mul_assoc, he]

end Label

section Tuple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {k K : ι → Type*} [∀ w, Field (k w)] [∀ w, Finite (k w)]
  [∀ w, Field (K w)] [∀ w, Algebra (k w) (K w)]
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Radical sums of a tuple idempotent.** If the member `c x` of a tuple of polynomials is
irreducible and `T x` is injective on the relevant roots of unity, then for every tuple `s` and
every `t : GL n (k x)` the coefficients of `tupleIdempotent T n c` at `s * Pi.mulSingle x (u * t)`
sum to zero as `u` runs over the unipotent radical of a proper coordinate parabolic of `GL n (k x)`
(each element counted once per matrix `Z`). -/
theorem sum_tupleIdempotent_coeff_mul_mulSingle_radicalHom_eq_zero (T : ∀ w, MulChar (K w) ℂ)
    {c : ∀ w, (k w)[X]} {x : ι} [Fintype (k x)] [IsAlgClosed (K x)] (hirr : Irreducible (c x))
    (hT : ∀ P : (k x)[X], Irreducible P → P ∣ c x →
      Set.InjOn (T x) {z | z ^ (Nat.card (k x) ^ P.natDegree - 1) = 1})
    (S : Set n) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (s : ∀ w, GL n (k w)) (t : GL n (k x)) :
    ∑ Z : Matrix n n (k x), (tupleIdempotent T n c).coeff
      (s * Pi.mulSingle x ((isIdempotentElem_diagonal_indicator_one S).radicalHom (ofAdd Z) * t)) =
      0 := by
  rw [← finsum_eq_sum_of_fintype]
  refine (tupleIdempotent T n c).finsum_coeff_mul_mulSingle_eq_zero
    (fun w y ↦ (labelIdempotent (T w) n (c w)).coeff y) (coeff_tupleIdempotent T n c)
    (fun Z ↦ (isIdempotentElem_diagonal_indicator_one S).radicalHom (ofAdd Z))
    (labelIdempotent_coeff_mul_comm (T x) (c x)) (fun t ↦ ?_) s t
  rw [finsum_eq_sum_of_fintype]
  simpa only [one_mul] using
    sum_labelIdempotent_coeff_mul_radicalHom_mul_eq_zero (T x) hirr hT S hS hSc 1 t

end Tuple

end TauCeti.HallAlgebra
