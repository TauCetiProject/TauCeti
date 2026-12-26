/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearIndependent.GeneralPosition
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat

import Mathlib.LinearAlgebra.Matrix.Dual
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Vojta
import TauCeti.NumberTheory.Height.Northcott
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.NumberTheory.NumberField.AdjoinPair
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# The Subspace Theorem for integer points

Schmidt's and Schlickewei's inequalities use products of values of linear forms on integer
vectors and the ordinary sup norm. We derive them from the projective Subspace Theorem
`TauCeti.NumberField.exists_finset_submodule_of_generalProd_le` over the rationals.

At infinity each form contributes one power of the sup norm to the denominator. At a prime
there are two ways to account for the denominator. For a primitive tuple the local sup norm
is one. For a square system the local sup norms combine with the archimedean norm to give
an upper bound for the projective height, even on nonprimitive tuples.

The constant `C` in each inequality can be any real number. A power of the height absorbs
its positive part outside a bounded-height set, which projective Northcott covers by
finitely many rational lines. The covers also include the zero vector.

## References

* J.-H. Evertse, *Diophantine Approximation* (2019), Theorems 7.1, 7.4, 8.7 and 8.8.
* The indexing of places by rational primes follows
  `Rat.finite_setOfPred_mul_prod_onePointApprox_le` in the proof of Roth's theorem.
-/

public section

open Finset Height Module NumberField

namespace TauCeti

variable {n : ℕ} {K : Type*} [Field K]

-- Use a common index type for the varying numbers of forms at different places.
private theorem exists_forms_on_range {r : ℕ} (hr : n ≤ r) (L : Fin r → Fin n → K)
    (hL : InGeneralPosition L) :
    ∃ F : ℕ → Dual K (Fin n → K),
      Dual.IsGeneralPosition (fun k : range r ↦ F k) ∧
      ∀ i : Fin r, ∀ x, F i x = L i ⬝ᵥ x := by
  let F := Function.extend Fin.val (fun i ↦ dotProductEquiv K (Fin n) (L i)) (fun _ ↦ 0)
  have hF (i : Fin r) : F i = dotProductEquiv K (Fin n) (L i) :=
    Fin.val_injective.extend_apply _ _ i
  refine ⟨F, ?_, fun i x ↦ by rw [hF, dotProductEquiv_apply_apply]⟩
  rw [Dual.isGeneralPosition_iff_inGeneralPosition (Equiv.refl (Fin n)) (by simpa using hr)]
  let e : range r → Fin r := fun i ↦ ⟨i, mem_range.mp i.property⟩
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  have hcoeff (i : range r) (j : Fin n) :
      F i (Pi.single j 1) = L (e i) j := by
    simpa only [dotProductEquiv_apply_apply, dotProduct_single, mul_one] using
      congrArg (fun f : Dual K (Fin n → K) ↦ f (Pi.single j 1)) (hF (e i))
  simpa only [Equiv.refl_symm, Equiv.refl_apply, hcoeff, Function.comp_def] using
    hL.comp_injective e he

-- A power of the height absorbs the constant. The remaining powers of X account for
-- the extra forms at infinity, and Y is the product of the finite local sup norms.
private theorem generalProd_le_of_large {r : ℕ} {G H X Y C δ : ℝ}
    (hG : 0 ≤ G) (hH : 0 < H) (hHX : H ≤ X * Y) (hle : X * Y ≤ X)
    (hδ : 0 < δ) (hC : C ≤ H ^ (δ / 2))
    (h : G * (X ^ r * Y ^ n) ≤ C * X ^ ((r : ℝ) - n - δ)) :
    G ≤ H ^ (-(n : ℝ) - δ / 2) := by
  have hXH : H ≤ X := hHX.trans hle
  have hX := hH.trans_le hXH
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hH n)
    (Real.rpow_pos_of_pos hX ((r : ℝ) - n)))
  calc
    _ ≤ G * ((X * Y) ^ n * X ^ ((r : ℝ) - n)) := by gcongr
    _ = G * (X ^ r * Y ^ n) := by
      rw [mul_pow, mul_right_comm, ← Real.rpow_natCast X n, ← Real.rpow_add hX,
        add_sub_cancel, Real.rpow_natCast]
    _ ≤ C * X ^ ((r : ℝ) - n - δ) := h
    _ = C * X ^ (-δ) * X ^ ((r : ℝ) - n) := by
      rw [mul_assoc, ← Real.rpow_add hX, sub_eq_add_neg _ δ, add_comm (-δ)]
    _ ≤ H ^ (δ / 2) * H ^ (-δ) * X ^ ((r : ℝ) - n) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul hC ?_ (by positivity) (by positivity))
        (by positivity)
      exact Real.rpow_le_rpow_of_nonpos hH hXH (by linarith)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_natCast H n, ← Real.rpow_add hH, ← Real.rpow_add hH]
      ring_nf

variable [NumberField K]

-- Clear the local denominators before comparing the raw product with the height bound.
private theorem generalProd_le_of_prod_le [Nonempty (Fin n)] (T : Finset (FinitePlace ℚ))
    (w : AbsoluteValue ℚ ℝ → AbsoluteValue K ℝ) (d : AbsoluteValue ℚ ℝ → ℕ)
    (F : AbsoluteValue ℚ ℝ → ℕ → Dual K (Fin n → K)) (x : Fin n → ℤ)
    (hx : ∀ v ∈ T, d v.val = n ∨ univ.gcd x = 1) (hx₀ : (fun j ↦ (x j : ℚ)) ≠ 0)
    {C δ : ℝ} (hδ : 0 < δ) (hC : C ≤ mulHeight (fun j ↦ (x j : ℚ)) ^ (δ / 2))
    (hprod : (∏ i ∈ range (d Rat.infinitePlace.val),
        w Rat.infinitePlace.val (F Rat.infinitePlace.val i fun j ↦ (x j : K))) *
      (∏ v ∈ T, ∏ i ∈ range (d v.val), w v.val (F v.val i fun j ↦ (x j : K))) ≤
        C * ‖x‖ ^ ((d Rat.infinitePlace.val : ℝ) - n - δ)) :
    generalProd {Rat.infinitePlace} T w (range ∘ d) F (fun j ↦ (x j : ℚ)) ≤
      mulHeight (fun j ↦ (x j : ℚ)) ^ (-(n : ℝ) - δ / 2) := by
  have hinf : (⨆ i, Rat.infinitePlace (x i)) = ‖x‖ := by
    simp only [InfinitePlace.map_intCast]
    exact le_antisymm (ciSup_le fun i ↦ norm_le_pi_norm x i)
      ((pi_norm_le_iff_of_nonempty x).mpr fun i ↦ Finite.le_ciSup (fun j ↦ ‖x j‖) i)
  have hfin : (∏ v ∈ T, (⨆ j, v (x j)) ^ d v.val) = (∏ v ∈ T, ⨆ j, v (x j)) ^ n := by
    rw [← prod_pow]
    refine prod_congr rfl fun v hv ↦ ?_
    rcases hx v hv with h | h
    · rw [h]
    · simp [Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v h]
  have hle (v : FinitePlace ℚ) (i : Fin n) : v (x i) ≤ 1 :=
    IsNonarchimedean.apply_intCast_le_one (f := (v ·)) (map_zero_le v 1) (map_one v)
      (map_neg_eq_map v) v.add_le
  have hb := mulHeight_le_prod_of_forall_le_one T hx₀ fun v _ ↦ hle v
  rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, hinf] at hb
  refine generalProd_le_of_large (r := d Rat.infinitePlace.val) (generalProd_nonneg _)
    (mulHeight_pos _) hb ?_ hδ hC ?_
  · exact mul_le_of_le_one_right (norm_nonneg _)
      (prod_le_one₀ (fun v _ ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v _)
        fun v _ ↦ ciSup_le (hle v))
  have heq := NumberField.generalProd_mul_prod_iSup_pow {Rat.infinitePlace} T w (range ∘ d) F
    (fun j ↦ (x j : ℚ))
  simp only [Function.comp_apply, card_range, prod_singleton, Rat.isReal_infinitePlace.mult_eq_one,
    pow_one, hinf, hfin, map_intCast] at heq
  exact heq.trans_le hprod

private theorem exists_cover_of_prod_le (hn : 2 ≤ n) (T : Finset (FinitePlace ℚ))
    (w : AbsoluteValue ℚ ℝ → AbsoluteValue K ℝ)
    (hw : (w Rat.infinitePlace.val).LiesOver Rat.infinitePlace.val)
    (hwT : ∀ v ∈ T, (w v.val).LiesOver v.val)
    (d : AbsoluteValue ℚ ℝ → ℕ) (F : AbsoluteValue ℚ ℝ → ℕ → Dual K (Fin n → K))
    (hF : ∀ v, Dual.IsGeneralPosition fun i : range (d v) ↦ F v i)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, (∀ v ∈ T, d v.val = n ∨ univ.gcd x = 1) →
        (∏ i ∈ range (d Rat.infinitePlace.val),
          w Rat.infinitePlace.val (F Rat.infinitePlace.val i fun j ↦ (x j : K))) *
        (∏ v ∈ T, ∏ i ∈ range (d v.val), w v.val (F v.val i fun j ↦ (x j : K))) ≤
          C * ‖x‖ ^ ((d Rat.infinitePlace.val : ℝ) - n - δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  classical
  have := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨U, hU, hlarge⟩ := NumberField.exists_finset_submodule_of_generalProd_le
    {Rat.infinitePlace} T w (by simpa using hw) hwT (range ∘ d) F
    (fun v _ ↦ hF v.val) (fun v _ ↦ hF v.val) (half_pos hδ)
  obtain ⟨A, hA, hsmall⟩ :=
    Real.exists_finset_finrank_eq_one_forall_exists_mem_of_mulHeight_le (K := ℚ) (ι := Fin n)
      ((max C 0) ^ (δ / 2)⁻¹)
  refine ⟨insert ⊥ (A ∪ U), ?_, fun x hx hprod ↦ ?_⟩
  · simp only [forall_mem_insert, forall_mem_union]
    refine ⟨bot_ne_top, fun V hV ↦ (Submodule.lt_top_of_finrank_lt_finrank ?_).ne, hU⟩
    rw [hA V hV, finrank_fintype_fun_eq_card]
    exact Fintype.one_lt_card
  let y := fun j ↦ (x j : ℚ)
  by_cases hy : y = 0
  · exact ⟨⊥, mem_insert_self .., (Submodule.mem_bot ℚ).mpr hy⟩
  by_cases hs : mulHeight y ≤ (max C 0) ^ (δ / 2)⁻¹
  · obtain ⟨V, hV, hyV⟩ := hsmall y hy hs
    exact ⟨V, mem_insert_of_mem (mem_union_left _ hV), hyV⟩
  have hC := (le_max_left C 0).trans
    ((Real.rpow_inv_le_iff_of_pos (le_max_right C 0) (mulHeight_pos y).le
      (half_pos hδ)).mp (le_of_not_ge hs))
  have h := generalProd_le_of_prod_le T w d F x hx hy hδ hC hprod
  rw [Fintype.card_fin] at hlarge
  obtain ⟨V, hV, hyV⟩ := hlarge y hy h
  exact ⟨V, mem_insert_of_mem (mem_union_right _ hV), hyV⟩

-- At a finite place with exactly n forms one can dispense with primitivity.
private theorem exists_cover_of_padic_prod_le (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : Option S → AbsoluteValue K ℝ)
    (hv : ∀ q : ℚ, v none q = |(q : ℝ)|)
    (hp : ∀ (p : S) (q : ℚ), v (some p) q = padicNorm p q)
    (r : Option S → ℕ) (hr : ∀ p, n ≤ r p)
    (L : (p : Option S) → Fin (r p) → Fin n → K) (hL : ∀ p, InGeneralPosition (L p))
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, (∀ p : S, r (some p) = n ∨ univ.gcd x = 1) →
        ∏ p, ∏ i, v p (L p i ⬝ᵥ (fun j ↦ (x j : K))) ≤ C * ‖x‖ ^ ((r none : ℝ) - n - δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  classical
  let P (p : S) : Nat.Primes := ⟨p, hS p p.property⟩
  let u (p : S) := FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (P p))
  have hu : Function.Injective u :=
    FinitePlace.mk_injective.comp (Equiv.injective _ |>.comp
      (fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ q.val) h)))
  let f (p : S) := (u p).val
  let a := Function.extend f some (fun _ ↦ none)
  have ha (p : S) : a (u p).val = some p :=
    (Subtype.val_injective.comp hu).extend_apply _ _ p
  have ha₀ : a Rat.infinitePlace.val = none := Function.extend_apply' _ _ _ fun ⟨p, h⟩ ↦
    (u p).val_ne_infinitePlace_val Rat.infinitePlace h
  have hw : (v (a Rat.infinitePlace.val)).LiesOver Rat.infinitePlace.val := by
    refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
    rw [AbsoluteValue.under_apply, eq_ratCast, ha₀, hv, ← InfinitePlace.coe_apply,
      Rat.infinitePlace_apply, Rat.cast_abs]
  have hwT : ∀ z ∈ univ.image u, (v (a z.val)).LiesOver z.val := by
    simp only [forall_mem_image, mem_univ, forall_const]
    intro p
    have : Fact p.val.Prime := ⟨hS p p.property⟩
    rw [ha, Nat.Primes.finitePlace_mk_val_eq_padic]
    exact ((v (some p)).liesOver_padic_iff p).mpr (hp p)
  choose F hF heval using fun p ↦ exists_forms_on_range (hr p) (L p) (hL p)
  obtain ⟨U, hU, hcov⟩ := exists_cover_of_prod_le hn (univ.image u) (v ∘ a) hw hwT
    (r ∘ a) (F ∘ a) (fun z ↦ hF (a z)) C hδ
  refine ⟨U, hU, fun x hx h ↦ hcov x ?_ ?_⟩
  · simpa only [forall_mem_image, mem_univ, forall_const, Function.comp_apply, ha] using hx
  rw [prod_image hu.injOn]
  simp only [Function.comp_apply, ha, ha₀, ← Fin.prod_univ_eq_prod_range, heval]
  rwa [Fintype.prod_option] at h

/-- **Schlickewei's Subspace Theorem in general position** for primitive integer points.
The number of forms may vary with the place. Only the number at infinity occurs in the
exponent of the sup norm. -/
theorem padic_subspace_theorem_general_position (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : Option S → AbsoluteValue K ℝ)
    (hv : ∀ q : ℚ, v none q = |(q : ℝ)|)
    (hp : ∀ (p : S) (q : ℚ), v (some p) q = padicNorm p q)
    (r : Option S → ℕ) (hr : ∀ p, n ≤ r p)
    (L : (p : Option S) → Fin (r p) → Fin n → K) (hL : ∀ p, InGeneralPosition (L p))
    {C δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, univ.gcd x = 1 →
        ∏ p, ∏ i, v p (L p i ⬝ᵥ (fun j ↦ (x j : K))) ≤ C * ‖x‖ ^ ((r none : ℝ) - n - δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  obtain ⟨U, hU, hcov⟩ := exists_cover_of_padic_prod_le hn S hS v hv hp r hr L hL C hδ
  exact ⟨U, hU, fun x hx ↦ hcov x fun _ ↦ Or.inr hx⟩

/-- **Schlickewei's p-adic Subspace Theorem** for integer points. With an independent
system of `n` forms at each place no primitivity condition is needed. -/
theorem padic_subspace_theorem (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : Option S → AbsoluteValue K ℝ)
    (hv : ∀ q : ℚ, v none q = |(q : ℝ)|)
    (hp : ∀ (p : S) (q : ℚ), v (some p) q = padicNorm p q)
    (L : Option S → Fin n → Fin n → K) (hL : ∀ p, LinearIndependent K (L p))
    {C δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ,
        ∏ p, ∏ i, v p (L p i ⬝ᵥ (fun j ↦ (x j : K))) ≤ C * ‖x‖ ^ (-δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  obtain ⟨U, hU, hcov⟩ := exists_cover_of_padic_prod_le hn S hS v hv hp (fun _ ↦ n)
    (fun _ ↦ le_rfl) L
    (fun p ↦ (inGeneralPosition_iff_linearIndependent (Fintype.card_fin n)).mpr (hL p)) C hδ
  exact ⟨U, hU, fun x h ↦ hcov x (fun _ ↦ Or.inl rfl) (by simpa using h)⟩

/-- **Schmidt's Subspace Theorem in general position**. For `r ≥ n` algebraic linear forms
in `n ≥ 2` variables, every `n` of them independent, the integer vectors satisfying the
product inequality of exponent `r - n - δ` lie in finitely many proper rational subspaces. -/
theorem subspace_theorem_general_position {r : ℕ} (hn : 2 ≤ n) (hr : n ≤ r)
    (L : Fin r → Fin n → ℂ) (halg : ∀ i j, IsAlgebraic ℚ (L i j)) (hL : InGeneralPosition L)
    {C δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, ‖∏ i, L i ⬝ᵥ (fun j ↦ (x j : ℂ))‖ ≤ C * ‖x‖ ^ ((r : ℝ) - n - δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  obtain ⟨E, _, b, hb⟩ := exists_numberField_comp (x := Function.uncurry L)
    (fun ij ↦ halg ij.1 ij.2)
  let B := Function.curry b
  have hB : (fun i j ↦ algebraMap E ℂ (B i j)) = L :=
    funext fun i ↦ funext fun j ↦ congrFun hb (i, j)
  have hgen : InGeneralPosition B :=
    ((algebraMap E ℂ).inGeneralPosition_map_iff).mp (hB.symm ▸ hL)
  obtain ⟨F, hF, heval⟩ := exists_forms_on_range hr B hgen
  let v := InfinitePlace.mk (algebraMap E ℂ)
  have hv : v.val.LiesOver Rat.infinitePlace.val :=
    InfinitePlace.liesOver_iff_comap_eq.mpr (Subsingleton.elim _ _)
  obtain ⟨U, hU, hcov⟩ := exists_cover_of_prod_le hn ∅ (fun _ ↦ v.val) hv (by simp)
    (fun _ ↦ r) (fun _ ↦ F) (fun _ ↦ hF) C hδ
  refine ⟨U, hU, fun x hx ↦ hcov x (by simp) ?_⟩
  rw [prod_empty, mul_one, ← Fin.prod_univ_eq_prod_range]
  have he (i : Fin r) : v.val (F i fun j ↦ (x j : E)) = ‖L i ⬝ᵥ (fun j ↦ (x j : ℂ))‖ := by
    rw [heval, ← InfinitePlace.coe_apply, InfinitePlace.apply, ← hB]
    simp [dotProduct]
  simpa only [he, norm_prod] using hx

/-- **Schmidt's Subspace Theorem**. For `n ≥ 2` independent algebraic linear forms,
the integer vectors with product of absolute values at most `C * ‖x‖ ^ (-δ)` lie in
finitely many proper rational subspaces. -/
theorem subspace_theorem (hn : 2 ≤ n) (L : Fin n → Fin n → ℂ)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) (hL : LinearIndependent ℂ L)
    {C δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ U, V ≠ ⊤) ∧
      ∀ x : Fin n → ℤ, ‖∏ i, L i ⬝ᵥ (fun j ↦ (x j : ℂ))‖ ≤ C * ‖x‖ ^ (-δ) →
        ∃ V ∈ U, (fun j ↦ (x j : ℚ)) ∈ V := by
  simpa using subspace_theorem_general_position hn le_rfl L halg
    ((inGeneralPosition_iff_linearIndependent (Fintype.card_fin n)).mpr hL) (C := C) hδ

end TauCeti
