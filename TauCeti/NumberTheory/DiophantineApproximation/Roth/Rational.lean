/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.OnePoint
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# Rational approximation at the real and p-adic places

Roth's theorem for rational approximants can be indexed directly by primes, with one
additional target at the real place. In particular, taking infinity at the real place
contributes the inverse height of an integer and gives the exponent `1 + ε` in p-adic
approximation by integers.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, §6.2, (6.2.5)–(6.2.6).
-/

public section

open NumberField Height Finset
open scoped OnePoint

variable {F : Type*} [Field F] [NumberField F]

/-- Roth's theorem for rational approximants with one target at the real place and one
at each prime in `S`. The absolute values on the coefficient field must restrict to the
usual p-adic norms, and any target may be infinity. The height bound allows an arbitrary
real factor `C`. -/
theorem Rat.finite_setOfPred_mul_prod_onePointApprox_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (v : InfinitePlace F) (w : ℕ → AbsoluteValue F ℝ)
    (hw : ∀ p ∈ S, ∀ x : ℚ, w p x = padicNorm p x)
    (a : OnePoint F) (b : ℕ → OnePoint F) {κ : ℝ} (hκ : 2 < κ) (C : ℝ) :
    {x : ℚ | v.val.onePointApprox x a * ∏ p ∈ S, (w p).onePointApprox x (b p) ≤
      C * mulHeight₁ x ^ (-κ)}.Finite := by
  classical
  let P (p : S) : Nat.Primes := ⟨p.val, hS p p.property⟩
  let u (p : S) := FinitePlace.mk ((HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (P p))
  have hu : Function.Injective u :=
    FinitePlace.mk_injective.comp (Equiv.injective _ |>.comp
      (fun _ _ h ↦ Subtype.ext (congrArg (fun q : Nat.Primes ↦ q.val) h)))
  let f (p : S) := (u p).val
  have hf : Function.Injective f := Subtype.val_injective.comp hu
  have hoff : ¬∃ p, f p = infinitePlace.val := fun ⟨p, h⟩ ↦
    (u p).val_ne_infinitePlace_val infinitePlace h
  let W := Function.extend f (fun p ↦ w p.val) (fun _ ↦ v.val)
  let α := Function.extend f (fun p ↦ b p.val) (fun _ ↦ a)
  have hW (p : S) : W (u p).val = w p.val := hf.extend_apply _ _ p
  have hα (p : S) : α (u p).val = b p.val := hf.extend_apply _ _ p
  have hWInf : W infinitePlace.val = v.val := Function.extend_apply' _ _ _ hoff
  have hαInf : α infinitePlace.val = a := Function.extend_apply' _ _ _ hoff
  have hinf : ∀ z ∈ ({infinitePlace} : Finset (InfinitePlace ℚ)), (W z.val).LiesOver z.val := by
    simp only [mem_singleton, forall_eq, hWInf]
    exact InfinitePlace.liesOver_iff_comap_eq.mpr (Subsingleton.elim _ _)
  have hfin : ∀ z ∈ S.attach.image u, (W z.val).LiesOver z.val := by
    simp only [forall_mem_image]
    intro p _
    have : Fact p.val.Prime := ⟨hS p p.property⟩
    rw [hW, Nat.Primes.finitePlace_mk_val_eq_padic]
    exact ((w p).liesOver_padic_iff p).mpr (hw p p.property)
  refine (finite_setOf_prod_onePointApprox_le_const {infinitePlace} (S.attach.image u)
    W hinf hfin α hκ C).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, prod_image hu.injOn]
  simp only [hW, hα, eq_ratCast]
  rw [prod_attach S (fun p ↦ (w p).onePointApprox x (b p))]
  simpa [hWInf, hαInf, isReal_infinitePlace.mult_eq_one] using hx

/-- **p-adic Roth theorem for integers** (Bombieri–Gubler 6.2.6). At any extension
of the p-adic absolute value, only finitely many integers approximate a fixed algebraic
target to exponent `1 + ε`. -/
theorem AbsoluteValue.finite_setOfPred_apply_sub_intCast_le_rpow (w : AbsoluteValue F ℝ)
    {p : ℕ} [Fact p.Prime] [w.LiesOver (Rat.AbsoluteValue.padic p)] (a : F)
    {ε : ℝ} (hε : 0 < ε) :
    {n : ℤ | w (a - n) ≤ |(n : ℝ)| ^ (-1 - ε)}.Finite := by
  let v : InfinitePlace F := Classical.arbitrary _
  have hw : ∀ q ∈ ({p} : Finset ℕ), ∀ x : ℚ, w x = padicNorm q x := by
    simp only [mem_singleton, forall_eq]
    exact (w.liesOver_padic_iff p).mp inferInstance
  have h := Rat.finite_setOfPred_mul_prod_onePointApprox_le {p} (by simpa using Fact.out)
    v (fun _ ↦ w) hw ∞ (fun _ ↦ a) (κ := 2 + ε) (by linarith) 1
  refine ((h.preimage (Int.cast_injective (α := ℚ)).injOn).insert 0).subset ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  by_cases hn₀ : n = 0
  · exact Or.inl hn₀
  right
  have hn₁ : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn₀
  have hv : v.val (n : F) = |(n : ℝ)| := by
    rw [← InfinitePlace.coe_apply, InfinitePlace.map_intCast, Int.norm_eq_abs]
  suffices |(n : ℝ)|⁻¹ * min 1 (w (n - a)) ≤ |(n : ℝ)| ^ (-(2 + ε)) by
    simpa [hv, max_eq_left hn₁, max_eq_right hn₁] using this
  calc
    _ ≤ |(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-1 - ε) := by
      rw [w.map_sub]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn) (by positivity)
    _ = _ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (zero_lt_one.trans_le hn₁)]
      ring_nf
