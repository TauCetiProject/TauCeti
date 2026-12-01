/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.KloostermanSum.Basic
public import TauCeti.NumberTheory.AddCharacter.LiftTrace
public import TauCeti.NumberTheory.MulChar.LiftNorm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.Hilbert90
import TauCeti.NumberTheory.MulChar.Orthogonality

/-!
# The point count for the Kloosterman family

Over an extension of a finite field of cardinality `q`, the equation `y ^ q - y = c` has
`q` solutions if `c` has trace zero, and none otherwise. Additive and multiplicative character
orthogonality express the associated curve count as a sum of twisted Kloosterman sums.
-/

public section

namespace TauCeti

open Finset

variable {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- The fiber of the relative Artin–Schreier map has `#F` elements exactly at trace zero. -/
theorem FiniteField.natCard_pow_card_sub_eq (c : E) [Decidable (Algebra.trace F E c = 0)] :
    Nat.card {y : E // y ^ Fintype.card F - y = c} =
      if Algebra.trace F E c = 0 then Fintype.card F else 0 := by
  classical
  let g := _root_.FiniteField.frobeniusAlgEquivOfAlgebraic F E
  let f : E →+ E := g.toLinearMap.toAddMonoidHom - AddMonoidHom.id E
  have hmem : c ∈ Set.range f ↔ Algebra.trace F E c = 0 := by
    apply exists_apply_sub_eq_iff_trace_eq_zero (g := g)
    intro σ
    obtain ⟨n, rfl⟩ := (_root_.FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F E).2 σ
    exact Subgroup.npow_mem_zpowers g n.val
  have hker (x : E) : x ∈ f.ker ↔ x ∈ Set.range (algebraMap F E) := by
    change x ^ Fintype.card F - x = 0 ↔ _
    rw [sub_eq_zero, FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  have e := (Equiv.subtypeEquivRight hker).trans
    (Equiv.ofInjective (algebraMap F E) (algebraMap F E).injective).symm
  change Nat.card {y : E // f y = c} = _
  rw [f.natCard_fiber_eq_ite, Nat.card_congr e, Nat.card_eq_fintype_card]
  rw [if_congr hmem rfl rfl]

/-- Additive characters detect the relative Artin–Schreier fibers. -/
theorem FiniteField.card_pow_card_sub_eq_sum_char {R : Type*} [CommRing R] [IsDomain R]
    {ψ : AddChar F R} (hψ : ψ ≠ 1) (c : E) :
    (Nat.card {y : E // y ^ Fintype.card F - y = c} : R) =
      ∑ t : F, ψ (t * Algebra.trace F E c) := by
  classical
  rw [FiniteField.natCard_pow_card_sub_eq, AddChar.sum_mulShift _ (.of_ne_one hψ)]

open scoped Classical in
private theorem sum_pow_eq_sum_char_twist [Fintype Eˣ] [Fintype (MulChar E ℂ)]
    (d : ℕ) (φ : Eˣ → ℂ) :
    ∑ z : Eˣ, φ (z ^ d) = ∑ χ : MulChar E ℂ with χ ^ d = 1, ∑ x : Eˣ, χ x * φ x := by
  classical
  calc
    _ = ∑ x : Eˣ, ∑ _ : {z : Eˣ // z ^ d = x}, φ x := by
      rw [← Fintype.sum_fiberwise (fun z : Eˣ ↦ z ^ d) (fun z ↦ φ (z ^ d))]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      exact congrArg φ z.property
    _ = ∑ x : Eˣ, (∑ χ : MulChar E ℂ with χ ^ d = 1, χ x) * φ x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [sum_filter_mulChar_pow_eq_one_apply_eq_card_pow_eq]
      simp [Nat.card_eq_fintype_card]
    _ = _ := by simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]

open scoped Classical in
/-- Counting `y ^ q - y = a z ^ d + b z ^ (-d)` over the nonzero `z` gives a sum
of Kloosterman sums, with additive characters from `F` and `d`-torsion twists on `E`. -/
theorem card_kloostermanCurve_eq_sum [Fintype (MulChar E ℂ)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : E) (d : ℕ) :
    (Nat.card (Σ z : Eˣ, {y : E // y ^ Fintype.card F - y =
      a * ((z ^ d : Eˣ) : E) + b * (((z ^ d)⁻¹ : Eˣ) : E)}) : ℂ) =
      ∑ t : F, ∑ χ : MulChar E ℂ with χ ^ d = 1,
        kloostermanSum χ ((ψ.mulShift t).liftTrace E) a b := by
  classical
  let := Fintype.ofFinite E
  rw [Nat.card_sigma, Nat.cast_sum]
  simp_rw [FiniteField.card_pow_card_sub_eq_sum_char hψ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp_rw [kloostermanSum_def, AddChar.liftTrace_apply, AddChar.mulShift_apply]
  exact sum_pow_eq_sum_char_twist d (fun x : Eˣ ↦ ψ (t * Algebra.trace F E (a * ↑x + b * ↑x⁻¹)))

omit [Fintype F] in
open scoped Classical in
private theorem sum_liftNorm_eq_sum [Fintype (MulChar F ℂ)] [Fintype (MulChar E ℂ)]
    {d : ℕ} (hd : d ∣ Nat.card F - 1) (φ : MulChar E ℂ → ℂ) :
    ∑ χ : MulChar F ℂ with χ ^ d = 1, φ (χ.liftNorm E) =
      ∑ χ : MulChar E ℂ with χ ^ d = 1, φ χ := by
  classical
  apply Finset.sum_bij (fun χ _ ↦ χ.liftNorm E)
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _, by rw [← MulChar.liftNorm_pow, (mem_filter.mp hχ).2,
      MulChar.liftNorm_one]⟩
  · intro χ₁ _ χ₂ _ h
    exact MulChar.liftNorm_injective E h
  · intro χ hχ
    obtain ⟨χ₀, hχ₀, h⟩ := MulChar.exists_liftNorm_eq_of_pow_eq_one hd (mem_filter.mp hχ).2
    exact ⟨χ₀, mem_filter.mpr ⟨mem_univ _, hχ₀⟩, h⟩
  · intros
    rfl

open scoped Classical in
/-- If `d ∣ #F - 1`, all twists in the curve count come from `F` by the norm. The trivial
additive character contributes the constant term `#E - 1`. -/
theorem card_kloostermanCurve_eq_sum_lift [Fintype (MulChar F ℂ)]
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : E) {d : ℕ} (hd : d ∣ Nat.card F - 1) :
    (Nat.card (Σ z : Eˣ, {y : E // y ^ Fintype.card F - y =
      a * ((z ^ d : Eˣ) : E) + b * (((z ^ d)⁻¹ : Eˣ) : E)}) : ℂ) =
      ↑(Nat.card E - 1) + ∑ t : F with t ≠ 0, ∑ χ : MulChar F ℂ with χ ^ d = 1,
        kloostermanSum (χ.liftNorm E) ((ψ.mulShift t).liftTrace E) a b := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite (MulChar E ℂ)
  trans ∑ t : F, ∑ χ : MulChar F ℂ with χ ^ d = 1,
    kloostermanSum (χ.liftNorm E) ((ψ.mulShift t).liftTrace E) a b
  · rw [card_kloostermanCurve_eq_sum hψ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact (sum_liftNorm_eq_sum hd (fun χ ↦ kloostermanSum χ ((ψ.mulShift t).liftTrace E) a b)).symm
  · rw [← Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun t : F ↦ t = 0)]
    congr 1
    rw [Finset.sum_eq_single (0 : F)]
    · rw [AddChar.mulShift_zero, AddChar.liftTrace_one, Finset.sum_eq_single (1 : MulChar F ℂ)]
      · simp [Fintype.card_units]
      · intro χ _ hχ
        exact kloostermanSum_addChar_one_eq_zero (mt MulChar.liftNorm_eq_one_iff.mp hχ) a b
      · simp
    · intro t ht hne
      exact (hne (mem_filter.mp ht).2).elim
    · simp


end TauCeti
