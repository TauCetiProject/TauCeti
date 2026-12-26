/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.SIntegral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.Primitive
import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# The Subspace Theorem for integer points

This file states the Subspace Theorem in its classical form, for integer points of `ℚⁿ` and their
sup norm `‖x‖`, as in Schmidt's and Schlickewei's original papers.

* **Schlickewei's `p`-adic Subspace Theorem.** Let `S` be a finite set of primes and `K` a number
  field, with an absolute value `v ∞` of `K` extending the ordinary absolute value of `ℚ` and an
  absolute value `v p` of `K` extending the `p`-adic absolute value for each `p ∈ S`. At each of
  these places let `L v 1, …, L v n` be linearly independent linear forms with coefficients in `K`,
  `n ≥ 2`. For `C` and `ε > 0`, the integer points `x` with
  `∏_v ∏ᵢ |Lᵥᵢ(x)|_v ≤ C‖x‖^(-ε)` lie in finitely many proper subspaces of `ℚⁿ`.
* **Schmidt's Subspace Theorem.** For linearly independent linear forms `L₁, …, Lₙ`, `n ≥ 2`, with
  complex algebraic coefficients, and for `C` and `δ > 0`, the integer points `x` with
  `|L₁(x)⋯Lₙ(x)| ≤ C‖x‖^(-δ)` lie in finitely many proper subspaces of `ℚⁿ`.

Both are read off from the affine Subspace Theorem
`TauCeti.NumberField.exists_finset_submodule_of_integer_of_affineProd_le` over `ℚ`, with the real
place and the finite places of the primes of `S`. An integer point is integral at every finite
place, its affine product is the product of the statement, and its height is at most `‖x‖`. Above
a threshold for `‖x‖` the constant `C` is absorbed into `‖x‖ ^ (ε / 2)`, so the points satisfy the
affine inequality with exponent `ε / 2`. The points below it have bounded height, so they lie on
finitely many lines.

## Main results

* `TauCeti.exists_finset_submodule_of_prod_prod_le`: Schlickewei's `p`-adic Subspace Theorem.
* `TauCeti.exists_finset_submodule_of_norm_prod_le`: Schmidt's Subspace Theorem.

## References

* W. M. Schmidt, *Norm form equations*, Ann. of Math. 96 (1972), 526–551.
* H. P. Schlickewei, *The 𝔭-adic Thue–Siegel–Roth–Schmidt theorem*, Arch. Math. 29 (1977),
  267–270.
* J.-H. Evertse, *Diophantine Approximation*, lecture notes (2019), Chapter 7, Theorem 7.1, and
  Chapter 8, Theorem 8.7.
-/

public section

open Finset Height IsDedekindDomain Module NumberField

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The height of a nonzero integer point of `ℚⁿ` is at most its sup norm. -/
private theorem mulHeight_intCast_le_norm [Nonempty ι] {x : ι → ℤ}
    (hx : (fun j ↦ (x j : ℚ)) ≠ 0) : mulHeight (fun j ↦ (x j : ℚ)) ≤ ‖x‖ := by
  refine (mulHeight_le_prod ∅ hx fun j ↦ intCast_mem _ _).trans ?_
  have hmult (v : InfinitePlace ℚ) : v.mult = 1 :=
    (Subsingleton.elim v Rat.infinitePlace ▸ Rat.isReal_infinitePlace).mult_eq_one
  simp only [Fintype.prod_unique, hmult, pow_one, prod_empty, mul_one, Rat.infinitePlace_apply,
    Rat.cast_abs, Rat.cast_intCast]
  exact ciSup_le fun j ↦ by simpa only [Int.norm_eq_abs] using norm_le_pi_norm x j

/-- Above the threshold `max C 1 ^ (2 / ε)` for the sup norm of an integer point `x`, the bound
`C * ‖x‖ ^ (-ε)` is at most the `-(ε / 2)`-th power of the height of `x`. -/
private theorem mul_norm_rpow_neg_le_mulHeight_rpow_neg [Nonempty ι] {C ε : ℝ} (hε : 0 < ε)
    {x : ι → ℤ} (hx0 : (fun j ↦ (x j : ℚ)) ≠ 0) (hx : max C 1 ^ (2 / ε) ≤ ‖x‖) :
    C * ‖x‖ ^ (-ε) ≤ mulHeight (fun j ↦ (x j : ℚ)) ^ (-(ε / 2)) := by
  have hpos : 0 < ‖x‖ := (Real.rpow_pos_of_pos (by positivity) _).trans_le hx
  have hC : C ≤ ‖x‖ ^ (ε / 2) := calc
    C ≤ max C 1 := le_max_left _ _
    _ = (max C 1 ^ (2 / ε)) ^ (ε / 2) := by
      rw [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm, div_self (by positivity),
        Real.rpow_one]
    _ ≤ ‖x‖ ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hx (by positivity)
  calc C * ‖x‖ ^ (-ε) ≤ ‖x‖ ^ (ε / 2) * ‖x‖ ^ (-ε) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ‖x‖ ^ (-(ε / 2)) := by rw [← Real.rpow_add hpos]; ring_nf
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (one_le_mulHeight _))
      (mulHeight_intCast_le_norm hx0) (by linarith)

variable {K : Type*} [Field K] [NumberField K]

/-- The data of Schlickewei's theorem as data of the affine Subspace Theorem over `ℚ`: the real
place and the finite places of the primes of `S`, carrying the absolute values `v` and the forms
`L`. The affine product of an integer point is the product `∏_v ∏ᵢ |L v i (x)|_v`. -/
private theorem exists_affineProd_eq_prod_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (v : Option S → AbsoluteValue K ℝ) (hvInf : ∀ q : ℚ, v none (q : K) = |(q : ℝ)|)
    (hvp : ∀ (p : S) (q : ℚ), v (some p) (q : K) = padicNorm p q)
    (L : Option S → ι → ι → K) (hL : ∀ p, LinearIndependent K (L p)) :
    ∃ (S' : Finset (HeightOneSpectrum (𝓞 ℚ))) (w : AbsoluteValue ℚ ℝ → AbsoluteValue K ℝ)
      (L' : AbsoluteValue ℚ ℝ → ι → Dual K (ι → K)),
      (∀ z : InfinitePlace ℚ, (w z.val).LiesOver z.val) ∧
      (∀ P ∈ S', (w (FinitePlace.mk P).val).LiesOver (FinitePlace.mk P).val) ∧
      (∀ z : InfinitePlace ℚ, LinearIndependent K (L' z.val)) ∧
      (∀ P ∈ S', LinearIndependent K (L' (FinitePlace.mk P).val)) ∧
      ∀ x : ι → ℤ, NumberField.affineProd S' w L' (fun j ↦ (x j : ℚ)) =
        ∏ p, ∏ i, v p (L p i ⬝ᵥ fun j ↦ (x j : K)) := by
  classical
  -- The real place of `ℚ` and the finite place `P p` of each prime `p ∈ S`, as absolute values.
  let P (p : S) : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p.val, hS p p.property⟩
  have hP : Function.Injective P := (Equiv.injective _).comp
    fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ q.val) h)
  let u (o : Option S) : AbsoluteValue ℚ ℝ :=
    o.elim Rat.infinitePlace.val fun p ↦ (FinitePlace.mk (P p)).val
  have hu : Function.Injective u := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact ((FinitePlace.mk (P q)).val_ne_infinitePlace_val _ h.symm).elim
    · exact ((FinitePlace.mk (P p)).val_ne_infinitePlace_val _ h).elim
    · exact congrArg some (hP (FinitePlace.mk_injective (Subtype.val_injective h)))
  -- The absolute values `v` and the forms `L`, indexed by these places.
  let w := Function.extend u v fun _ ↦ v none
  let L' := Function.extend u (fun o i ↦ dotProductEquiv K ι (L o i)) fun _ ↦ 0
  have hwInf (z : InfinitePlace ℚ) : w z.val = v none := by
    rw [Subsingleton.elim z Rat.infinitePlace]; exact hu.extend_apply _ _ none
  have hwFin (p : S) : w (FinitePlace.mk (P p)).val = v (some p) := hu.extend_apply _ _ (some p)
  have hLInf (z : InfinitePlace ℚ) : L' z.val = fun i ↦ dotProductEquiv K ι (L none i) := by
    rw [Subsingleton.elim z Rat.infinitePlace]; exact hu.extend_apply _ _ none
  have hLFin (p : S) : L' (FinitePlace.mk (P p)).val = fun i ↦ dotProductEquiv K ι (L (some p) i) :=
    hu.extend_apply _ _ (some p)
  have hind (o : Option S) : LinearIndependent K fun i ↦ dotProductEquiv K ι (L o i) :=
    (hL o).map' _ (dotProductEquiv K ι).ker
  refine ⟨univ.image P, w, L', fun z ↦ ⟨AbsoluteValue.ext fun q ↦ ?_⟩, ?_,
    fun z ↦ hLInf z ▸ hind none, ?_, fun x ↦ ?_⟩
  · simp only [hwInf, AbsoluteValue.under_apply, eq_ratCast, hvInf]
    rw [← Rat.cast_abs]
    exact (Rat.infinitePlace_apply z q).symm
  · simp only [forall_mem_image, mem_univ, forall_const]
    intro p
    have : Fact (p : ℕ).Prime := ⟨hS p p.property⟩
    have := ((v (some p)).liesOver_padic_iff p).mpr (hvp p)
    rw [hwFin]
    exact (v (some p)).liesOver_finitePlace_mk_primesEquiv_symm p
  · simpa only [forall_mem_image, mem_univ, forall_const, hLFin] using fun p ↦ hind (some p)
  · rw [NumberField.affineProd_def, prod_image hP.injOn, Fintype.prod_option]
    simp [hwInf, hwFin, hLInf, hLFin]

/-- **Schlickewei's `p`-adic Subspace Theorem** (Schlickewei 1977; Evertse, Theorem 8.7). Let `S`
be a finite set of primes and `K` a number field, and let `v` be absolute values of `K` extending
the ordinary absolute value of `ℚ` (index `none`) and the `p`-adic absolute value for each `p ∈ S`
(index `some p`). If at each of these places the linear forms `L v i`, `i : ι`, with coefficients
in `K` are linearly independent, `ι` has at least two elements and `ε > 0`, then for every `C`
finitely many proper subspaces of `ι → ℚ` contain every integer point `x` with
`∏_v ∏ᵢ |L v i (x)|_v ≤ C * ‖x‖ ^ (-ε)`. -/
theorem exists_finset_submodule_of_prod_prod_le [Nontrivial ι] (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (v : Option S → AbsoluteValue K ℝ)
    (hvInf : ∀ q : ℚ, v none (q : K) = |(q : ℝ)|)
    (hvp : ∀ (p : S) (q : ℚ), v (some p) (q : K) = padicNorm p q)
    (L : Option S → ι → ι → K) (hL : ∀ p, LinearIndependent K (L p)) {C ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, ∏ p, ∏ i, v p (L p i ⬝ᵥ fun j ↦ (x j : K)) ≤ C * ‖x‖ ^ (-ε) →
        ∃ V ∈ T, (fun j ↦ (x j : ℚ)) ∈ V := by
  obtain ⟨S', w, L', hwInf, hwFin, hLInf, hLFin, hprod⟩ :=
    exists_affineProd_eq_prod_prod S hS v hvInf hvp L hL
  -- The points of large norm satisfy the affine inequality with exponent `ε / 2`.
  obtain ⟨T, hT, hcov⟩ := NumberField.exists_finset_submodule_of_integer_of_affineProd_le
    S' w hwInf hwFin L' hLInf hLFin (half_pos hε)
  -- The nonzero points of small norm have small height, so they lie on finitely many lines.
  obtain ⟨T₁, hT₁, hlines⟩ := Real.exists_finset_finrank_eq_one_forall_exists_mem_of_mulHeight_le
    (K := ℚ) (ι := ι) (max C 1 ^ (2 / ε))
  refine ⟨insert ⊥ (T ∪ T₁), ?_, fun x hx ↦ ?_⟩
  · simp only [forall_mem_insert, forall_mem_union]
    refine ⟨bot_ne_top, hT, fun W hW ↦ (Submodule.lt_top_of_finrank_lt_finrank ?_).ne⟩
    rw [hT₁ W hW, Module.finrank_fintype_fun_eq_card]
    exact Fintype.one_lt_card
  by_cases hx0 : (fun j ↦ (x j : ℚ)) = 0
  · exact ⟨⊥, mem_insert_self _ _, hx0 ▸ zero_mem _⟩
  by_cases hsmall : ‖x‖ < max C 1 ^ (2 / ε)
  · obtain ⟨W, hW, hxW⟩ := hlines _ hx0 ((mulHeight_intCast_le_norm hx0).trans hsmall.le)
    exact ⟨W, mem_insert_of_mem (mem_union_right _ hW), hxW⟩
  push Not at hsmall
  obtain ⟨W, hW, hxW⟩ := hcov _ hx0 (fun j ↦ intCast_mem _ _) <|
    (hprod x).trans_le (hx.trans (mul_norm_rpow_neg_le_mulHeight_rpow_neg hε hx0 hsmall))
  exact ⟨W, mem_insert_of_mem (mem_union_left _ hW), hxW⟩

/-- **Schmidt's Subspace Theorem** (Schmidt 1972; Evertse, Theorem 7.1). Let `L i`, `i : ι`, be
linearly independent linear forms on `ι → ℂ` with algebraic coefficients, where `ι` has at least
two elements, and let `δ > 0`. Then for every `C` finitely many proper subspaces of `ι → ℚ`
contain every integer point `x` with `|∏ᵢ L i (x)| ≤ C * ‖x‖ ^ (-δ)`. -/
theorem exists_finset_submodule_of_norm_prod_le [Nontrivial ι] (L : ι → ι → ℂ)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) (hL : LinearIndependent ℂ L) {C δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, ‖∏ i, L i ⬝ᵥ fun j ↦ (x j : ℂ)‖ ≤ C * ‖x‖ ^ (-δ) →
        ∃ V ∈ T, (fun j ↦ (x j : ℚ)) ∈ V := by
  classical
  -- The number field `F` generated by the coefficients, and the forms over `F`.
  let F := IntermediateField.adjoin ℚ (Set.range fun ij : ι × ι ↦ L ij.1 ij.2)
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    fun _ ⟨ij, h⟩ ↦ h ▸ (halg ij.1 ij.2).isIntegral
  have : NumberField F := ⟨⟩
  let L' (i j : ι) : F := ⟨L i j, IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩
  have hL' : LinearIndependent F L' :=
    LinearIndependent.of_comp ((Algebra.linearMap F ℂ).compLeft ι)
      (hL.restrict_scalars' F)
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_prod_prod_le (K := F) ∅ (by simp)
    (fun _ ↦ place (algebraMap F ℂ)) (fun q ↦ by simp [place_apply])
    (fun p ↦ absurd p.property (notMem_empty _)) (fun _ ↦ L') (fun _ ↦ hL') hδ (C := C)
  refine ⟨T, hT, fun x hx ↦ hcov x ?_⟩
  convert hx using 1
  simp [place_apply, norm_prod, RingHom.map_dotProduct, Function.comp_def, L']

end TauCeti
