/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Roth.OnePoint
public import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.InfinitePlace
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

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
usual p-adic norms, and any target may be infinity. -/
theorem Rat.finite_setOf_mul_prod_onePointApprox_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (v : InfinitePlace F) (w : ℕ → AbsoluteValue F ℝ)
    (hw : ∀ p ∈ S, ∀ x : ℚ, w p x = padicNorm p x)
    (a : OnePoint F) (b : ℕ → OnePoint F) {κ : ℝ} (hκ : 2 < κ) :
    {x : ℚ | v.val.onePointApprox x a * ∏ p ∈ S, (w p).onePointApprox x (b p) ≤
      mulHeight₁ x ^ (-κ)}.Finite := by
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
  have hinf : ∀ z ∈ ({infinitePlace} : Finset (InfinitePlace ℚ)), (W z.val).LiesOver z.val := by
    simp only [mem_singleton, forall_eq, W, Function.extend_apply' _ _ _ hoff]
    exact InfinitePlace.liesOver_iff_comap_eq.mpr (Subsingleton.elim _ _)
  have hfin : ∀ z ∈ S.attach.image u, (W z.val).LiesOver z.val := by
    simp only [forall_mem_image]
    intro p _
    rw [hW]
    constructor
    ext x
    rw [AbsoluteValue.under_apply, eq_ratCast, hw _ p.property, ← FinitePlace.coe_apply,
      Nat.Primes.finitePlace_mk_apply]
  have h := finite_setOf_prod_onePointApprox_le {infinitePlace} (S.attach.image u) W hinf hfin α hκ
  simp only [prod_singleton, isReal_infinitePlace.mult_eq_one, pow_one, prod_image hu.injOn,
    hW, hα, eq_ratCast] at h
  simp only [W, α, Function.extend_apply' _ _ _ hoff] at h
  simpa only [← prod_attach S] using h

/-- **p-adic Roth theorem for integers** (Bombieri–Gubler 6.2.6). At any extension
of the p-adic absolute value, only finitely many integers approximate a fixed algebraic
target to exponent `1 + ε`. -/
theorem AbsoluteValue.finite_setOf_apply_sub_intCast_le_rpow (w : AbsoluteValue F ℝ)
    {p : ℕ} [Fact p.Prime] [w.LiesOver (Rat.AbsoluteValue.padic p)] (a : F)
    {ε : ℝ} (hε : 0 < ε) :
    {n : ℤ | w (a - n) ≤ |(n : ℝ)| ^ (-1 - ε)}.Finite := by
  let v : InfinitePlace F := Classical.arbitrary _
  have hw : ∀ q ∈ ({p} : Finset ℕ), ∀ x : ℚ, w x = padicNorm q x := by
    simp only [mem_singleton, forall_eq]
    intro x
    rw [← eq_ratCast (algebraMap ℚ F) x, AbsoluteValue.LiesOver.apply_algebraMap
      (Rat.AbsoluteValue.padic p), Rat.AbsoluteValue.padic_eq_padicNorm]
  have h := Rat.finite_setOf_mul_prod_onePointApprox_le {p} (by simpa using Fact.out)
    v (fun _ ↦ w) hw ∞ (fun _ ↦ a) (κ := 2 + ε) (by linarith)
  refine ((h.preimage (Int.cast_injective (α := ℚ)).injOn).insert 0).subset ?_
  intro n hn
  rw [Set.mem_ofPred_eq] at hn
  by_cases hn₀ : n = 0
  · exact Or.inl hn₀
  right
  have hn₁ : 1 ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn₀
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, prod_singleton,
    AbsoluteValue.onePointApprox_infty, AbsoluteValue.onePointApprox_coe,
    ← InfinitePlace.coe_apply, InfinitePlace.map_ratCast,
    ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast, Rat.mulHeight₁_intCast,
    max_eq_left hn₁, max_eq_right hn₁]
  calc
    _ ≤ |(n : ℝ)|⁻¹ * |(n : ℝ)| ^ (-1 - ε) := by
      rw [w.map_sub]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hn) (by positivity)
    _ = _ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (zero_lt_one.trans_le hn₁)]
      ring_nf
