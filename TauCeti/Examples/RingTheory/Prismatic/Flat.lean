/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Flat.Bounded
import TauCeti.RingTheory.Prismatic.Bounded

/-!
# Examples of completely flat modules over bounded prisms

* For `M = A`, the results on completely flat modules over a bounded prism `(A, I)` recover the
  classical `(p, I)`-adic completeness of `A` and the bounded `p`-power torsion of `A ⧸ I ^ n`.
* Derived completeness of `M` cannot be omitted: over the prism `(ℤ_p, (p))`, the module `ℚ_p` is
  completely flat, but it is neither classically nor derived `p`-complete.
-/

public section

open TauCeti TauCeti.DerivedDeRham

universe u

variable {p : ℕ} [Fact p.Prime]

section Ring

variable {A : Type u} [CommRing A] [DeltaRing p A] {P : Prism p A}

/-- For `M = A`: a bounded prism is classically `(p, I)`-adically complete. -/
example (hP : P.IsBounded) : IsAdicComplete (Ideal.span {(p : A)} ⊔ P.ideal) A :=
  hP.isAdicComplete_of_isCompletelyFlatModule (M := .of A A) (isCompletelyFlatModule_of_flat _)
    P.isDerivedComplete

/-- For `M = A`: `A ⧸ I ^ n` has bounded `p`-power torsion. -/
example (hP : P.IsBounded) : ∃ k : ℕ, ∀ n m (x : A), (p : A) ^ m * x ∈ P.ideal ^ n →
    (p : A) ^ (k * n) * x ∈ P.ideal ^ n := by
  simpa using hP.exists_forall_pow_smul_mem_pow_smul_top (M := .of A A)
    (isCompletelyFlatModule_of_flat _) P.isDerivedComplete

end Ring

/-- `ℚ_p` is completely flat over the bounded prism `(ℤ_p, (p))`, but not classically complete. -/
example : IsCompletelyFlatModule ℤ_[p] (Ideal.span {(p : ℤ_[p])} ⊔ (Prism.padicInt (p := p)).ideal)
      (.of ℤ_[p] ℚ_[p]) ∧
    ¬IsAdicComplete (Ideal.span {(p : ℤ_[p])} ⊔ (Prism.padicInt (p := p)).ideal) ℚ_[p] := by
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  refine ⟨isCompletelyFlatModule_of_flat _, fun h ↦ one_ne_zero (α := ℚ_[p]) ?_⟩
  -- `1` is divisible by every power of `p`.
  refine h.toIsHausdorff.haus 1 fun n ↦ ?_
  rw [SModEq.zero]
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : (p : ℤ_[p]) ^ n • ((p : ℚ_[p]) ^ n)⁻¹ = 1 := by
    rw [Algebra.smul_def, map_pow, map_natCast, mul_inv_cancel₀ (pow_ne_zero n hp)]
  rw [← h1]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) n) Submodule.mem_top

/-- Over `(ℤ_p, (p))`, `ℚ_p` is not derived `p`-complete, so the theorems do not apply to it. -/
example : ¬IsDerivedComplete (Ideal.span {(p : ℤ_[p])} ⊔ (Prism.padicInt (p := p)).ideal)
    ℚ_[p] := by
  intro h
  refine not_subsingleton ℚ_[p] <| h.subsingleton_of_smul_top_eq_top
    ((Submodule.fg_span_singleton _).sup (Prism.padicInt (p := p)).fg_ideal) <|
      top_unique fun x _ ↦ ?_
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : (p : ℤ_[p]) • ((p : ℚ_[p])⁻¹ * x) = x := by
    rw [Algebra.smul_def, map_natCast, mul_inv_cancel_left₀ hp]
  rw [← h1]
  exact Submodule.smul_mem_smul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    Submodule.mem_top
