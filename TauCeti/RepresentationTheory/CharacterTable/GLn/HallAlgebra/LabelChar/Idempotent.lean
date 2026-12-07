/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.PiTensor
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Idempotent
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Degree.Bounds
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible

/-!
# Central idempotents of Green's label characters

For a finite field `k`, a field extension `K / k`, a multiplicative character `T : MulChar K ℂ`,
and a finite index type `n` of cardinality `r`, this file attaches to each polynomial `c ∈ k[X]`
the central group-algebra element `labelIdempotent T n c ∈ ℂ[GL n k]`: when `c` is a label of
degree `r` (`IsLabel r c`: monic, squarefree, with `c(0) ≠ 0` and `deg c = r`), it is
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

* `TauCeti.HallAlgebra.IsLabel`: predicate that `c ∈ k[X]` is a monic squarefree polynomial of
  degree `r` with `c(0) ≠ 0`.
* `TauCeti.HallAlgebra.labelIdempotent`: the central element `e_c ∈ ℂ[GL n k]` attached to
  `c ∈ k[X]` (idempotent when `K` is algebraically closed and `T` is injective on the relevant
  roots of unity).
* `TauCeti.HallAlgebra.tupleIdempotent`: the tensor-product central element `⊗_w e_{c_w}` in
  `ℂ[∏_w GL n (k_w)]`.

## Main results

* `TauCeti.HallAlgebra.labelIdempotent_eq_classFunctionIdempotent_ite`: expresses
  `labelIdempotent T n c` as `classFunctionIdempotent` of `if IsLabel |n| c then Ξ_c else 0`.
* `TauCeti.HallAlgebra.labelIdempotent_of_isLabel`,
  `TauCeti.HallAlgebra.labelIdempotent_of_not_isLabel`: evaluation on and off labels of degree
  `|n|`.
* `TauCeti.HallAlgebra.labelIdempotent_mem_center`: `labelIdempotent T n c` lies in the center of
  `ℂ[GL n k]`.
* `TauCeti.HallAlgebra.labelIdempotent_coeff_of_isLabel`: for a label `c` of degree `|n|` over an
  algebraically closed `K / k`, the coefficient of `g` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`.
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

open Polynomial TauCeti.Representation
open scoped ComplexConjugate

namespace TauCeti.HallAlgebra

section LabelIdempotent

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- A polynomial `c ∈ k[X]` is a *label* of degree `r` if it is monic, squarefree, has nonzero
constant term, and has `natDegree = r`. -/
structure IsLabel (r : ℕ) (c : k[X]) : Prop where
  monic : c.Monic
  squarefree : Squarefree c
  coeff_zero_ne_zero : c.coeff 0 ≠ 0
  natDegree_eq : c.natDegree = r

/-- The central element `e_c ∈ ℂ[GL n k]` attached to `c ∈ k[X]`: when `IsLabel (Fintype.card n) c`
holds, it is `classFunctionIdempotent ((labelChar T c).toClassFunction n)`; otherwise it is `0`.
It is idempotent when `K` is algebraically closed and `T` is injective on the relevant roots of
unity (see `orthogonalIdempotents_labelIdempotent`). -/
noncomputable def labelIdempotent (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) : MonoidAlgebra ℂ (GL n k) :=
  open scoped Classical in
  letI : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  classFunctionIdempotent
    (if IsLabel (Fintype.card n) c then (labelChar T c).toClassFunction n else 0)

/-- `labelIdempotent T n c` is `classFunctionIdempotent` of `Ξ_c|_{GL n k}` on labels of degree
`|n|` and `0` elsewhere. -/
theorem labelIdempotent_eq_classFunctionIdempotent_ite (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] [Fintype (GL n k)] (c : k[X]) :
    labelIdempotent T n c =
      open scoped Classical in
      classFunctionIdempotent
        (if IsLabel (Fintype.card n) c then (labelChar T c).toClassFunction n else 0) := by
  classical
  unfold labelIdempotent
  congr 1
  exact Subsingleton.elim _ _

/-- On a label `c` of degree `|n|`, `labelIdempotent T n c` is `classFunctionIdempotent` of
`Ξ_c|_{GL n k}`. -/
theorem labelIdempotent_of_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    [Fintype (GL n k)] {c : k[X]} (hc : IsLabel (Fintype.card n) c) :
    labelIdempotent T n c = classFunctionIdempotent ((labelChar T c).toClassFunction n) := by
  classical
  rw [labelIdempotent_eq_classFunctionIdempotent_ite, ite_eq_left hc]

/-- Outside the labels of degree `|n|`, `labelIdempotent T n c` vanishes. -/
theorem labelIdempotent_of_not_isLabel (T : MulChar K ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : k[X]} (hc : ¬IsLabel (Fintype.card n) c) :
    labelIdempotent T n c = 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite, ite_eq_right hc, classFunctionIdempotent_zero]

/-- `labelIdempotent T n c` lies in the center of `ℂ[GL n k]` for every `c ∈ k[X]`. -/
theorem labelIdempotent_mem_center (T : MulChar K ℂ) (n : Type*) [Fintype n] [DecidableEq n]
    (c : k[X]) :
    labelIdempotent T n c ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (GL n k)) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_eq_classFunctionIdempotent_ite]
  exact classFunctionIdempotent_mem_center _

/-- For a label `c` of degree `|n|` over an algebraically closed extension `K / k`, the
coefficient of `g` in `labelIdempotent T n c` is `Ξ_c(1) / |GL n k| * conj (Ξ_c(g))`. -/
theorem labelIdempotent_coeff_of_isLabel [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc : IsLabel (Fintype.card n) c) (g : GL n k) :
    (labelIdempotent T n c).coeff g =
      ((labelChar T c).toClassFunction n).val 1 / (Nat.card (GL n k) : ℂ) *
        conj (((labelChar T c).toClassFunction n).val g) := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_of_isLabel T hc]
  exact classFunctionIdempotent_coeff_of_mem_virtualCharacters
    (toClassFunction_mem_virtualCharacters (T.labelChar_mem_virtualCharSubring c) n) g

/-- Lower bound for the real part of the identity coefficient of `labelIdempotent T n c`: for a
label `c` of degree `r = |n|` splitting over `K`,
`(1 - r / q) / q ^ r ≤ ((labelIdempotent T n c).coeff 1).re`. -/
theorem one_sub_div_div_pow_le_labelIdempotent_coeff_one_re (T : MulChar K ℂ) {n : Type*}
    [Fintype n] [DecidableEq n] {c : k[X]} (hc : IsLabel (Fintype.card n) c)
    (hsplits : (c.map (algebraMap k K)).Splits) :
    (1 - (Fintype.card n : ℝ) / (Nat.card k : ℝ)) / (Nat.card k : ℝ) ^ Fintype.card n ≤
      ((labelIdempotent T n c).coeff 1).re := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_of_isLabel T hc, classFunctionIdempotent_coeff, inv_one]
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
    hc.monic.ne_zero hsplits hc.natDegree_eq.symm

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
  have hTdvd : ∀ {c : k[X]}, IsLabel (Fintype.card n) c →
      ∀ P : k[X], Irreducible P → P ∣ c →
        Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1} := fun hc P hP hPc ↦
    hT P hP (hc.natDegree_eq ▸ Polynomial.natDegree_le_of_dvd hPc hc.monic.ne_zero)
  have hf : labelIdempotent (k := k) T n = fun c ↦
      classFunctionIdempotent
        (if IsLabel (Fintype.card n) c then (labelChar T c).toClassFunction n else 0) :=
    funext (labelIdempotent_eq_classFunctionIdempotent_ite T)
  rw [hf]
  refine orthogonalIdempotents_classFunctionIdempotent (fun c ↦ ?_) (fun c₁ c₂ hne heq ↦ ?_)
  · by_cases hc : IsLabel (Fintype.card n) c
    · right
      rw [ite_eq_left hc]
      exact toClassFunction_labelChar_mem_irreducibleCharacters T (hTdvd hc)
        hc.squarefree hc.coeff_zero_ne_zero hc.natDegree_eq.symm
    · left
      rw [ite_eq_right hc]
  · have h1 : IsLabel (Fintype.card n) c₁ := by
      by_contra h; exact hne (ite_eq_right h)
    have h2 : IsLabel (Fintype.card n) c₂ := by
      by_contra h; exact hne (heq.trans (ite_eq_right h))
    exact eq_of_toClassFunction_labelChar_eq T (hTdvd h1)
      (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne')
      h1.monic h1.squarefree h1.coeff_zero_ne_zero h1.natDegree_eq
      h2.monic h2.coeff_zero_ne_zero (by simpa [h1, h2] using heq)

/-- For every label `c` of degree `|n|`, `labelIdempotent T n c` is nonzero when `K` is
algebraically closed and `T` is injective on `{x : K | x ^ (|k| ^ deg P - 1) = 1}` for every
irreducible factor `P ∣ c`. -/
theorem labelIdempotent_ne_zero [IsAlgClosed K] (T : MulChar K ℂ) {n : Type*} [Fintype n]
    [DecidableEq n] {c : k[X]} (hc : IsLabel (Fintype.card n) c)
    (hT : ∀ P : k[X], Irreducible P → P ∣ c →
      Set.InjOn T {x | x ^ (Nat.card k ^ P.natDegree - 1) = 1}) :
    labelIdempotent T n c ≠ 0 := by
  classical
  let _ : Fintype (GL n k) := Fintype.ofFinite (GL n k)
  rw [labelIdempotent_of_isLabel T hc]
  exact classFunctionIdempotent_ne_zero
    (toClassFunction_labelChar_mem_irreducibleCharacters T hT hc.squarefree
      hc.coeff_zero_ne_zero hc.natDegree_eq.symm)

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

end TupleIdempotent

end TauCeti.HallAlgebra
