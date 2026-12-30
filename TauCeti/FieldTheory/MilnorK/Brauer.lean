/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.RingTheory.MilnorK.Grading
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Symbol
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.SymbolAlgebra
import TauCeti.RingTheory.MilnorK.Transfer.Norm

/-!
# Divisibility of `K₂`, norms and the Brauer group

Let `F` be a field that contains a primitive `n`-th root of unity `ζ`. The class in `Br(F)` of the
cup product `(a) ∪ (b)` of Kummer classes vanishes exactly when `a` is a norm from `F(ⁿ√b)`
(`TauCeti.ClassFieldTheory.kummerBrauerClass_eq_zero_iff_mem_normGroup`). This file compares the
`n`-divisibility of `K₂(F)` with both properties.

* The class of `(a) ∪ (b)` is killed by `n` and depends only on the symbol `{a, b}` in `K₂(F)`. So
  if `K₂(F)` is `n`-divisible, these classes vanish, and the norms from `F(ⁿ√b)` are onto.
* If `Br(F)` has no nonzero `n`-torsion, then `b` is a norm from `F(ⁿ√a)`, and `{a, b}` is divisible
  by `n` by the projection formula (`TauCeti.MilnorK.exists_nsmul_eq_symbol_norm`).

## Main results

* `IsPrimitiveRoot.normGroup_eq_top_of_surjective_nsmul`: if `K₂(F)` is `n`-divisible, every unit of
  `F` is a norm from `F(ⁿ√b)`.
* `IsPrimitiveRoot.surjective_nsmul_degree_two_of_forall_nsmul_eq_zero`: if `Br(F)` has no nonzero
  `n`-torsion, then `K₂(F)` is `n`-divisible.

## References

* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge University Press
  (2006), Chapter 8.
-/

public section

open IntermediateField TauCeti TauCeti.ClassFieldTheory TauCeti.MilnorK

namespace IsPrimitiveRoot

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}

/-- **Every unit is a norm from `F(ⁿ√b)` when `K₂(F)` is divisible by `n`.** Here `F` contains a
primitive `n`-th root of unity `ζ`, and `E = F(s)` with `s ^ n = b`. -/
theorem normGroup_eq_top_of_surjective_nsmul (hζ : IsPrimitiveRoot ζ n)
    (hK : Function.Surjective fun x : degree F 2 ↦ n • x) {E : Type*} [Field E] [Algebra F E]
    {b : Fˣ} {s : E} (hs : s ^ n = algebraMap F E b) (hgen : F⟮s⟯ = ⊤) : normGroup F E = ⊤ := by
  refine eq_top_iff.2 fun a _ ↦ (kummerBrauerClass_eq_zero_iff_mem_normGroup hζ a b hs hgen).1 ?_
  obtain ⟨y, hy⟩ := hK ((degreeTwoEquiv F).symm (SymbolGroup.symbol a b))
  rw [← brauerSymbol_symbol, ← (degreeTwoEquiv F).apply_symm_apply (SymbolGroup.symbol a b), ← hy]
  simp

/-- **`K₂(F)` is divisible by `n` when the Brauer group of `F` has no nonzero `n`-torsion** and `F`
contains a primitive `n`-th root of unity. -/
theorem surjective_nsmul_degree_two_of_forall_nsmul_eq_zero (hζ : IsPrimitiveRoot ζ n)
    (hBr : ∀ x : Br F, n • x = 0 → x = 0) : Function.Surjective fun x : degree F 2 ↦ n • x := by
  suffices H : ∀ x : SymbolGroup F, ∃ y, n • y = x by
    intro x
    obtain ⟨y, hy⟩ := H (degreeTwoEquiv F x)
    exact ⟨(degreeTwoEquiv F).symm y, (degreeTwoEquiv F).injective (by simp [← hy])⟩
  intro x
  induction x using SymbolGroup.induction_on with
  | symbol a b =>
    -- `(b) ∪ (a)` vanishes in `Br(F)`, so `b` is a norm from `F(α)`, where `α ^ n = a`
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a)
      (NeZero.pos n)
    have hs : AdjoinSimple.gen F α ^ n = algebraMap F F⟮α⟯ a :=
      AdjoinSimple.gen_pow_eq_algebraMap_iff.2 hα
    have hb : b ∈ normGroup F F⟮α⟯ :=
      (kummerBrauerClass_eq_zero_iff_mem_normGroup hζ b a hs (adjoin_adjoinSimple_gen_eq_top _)).1
        (hBr _ (nsmul_kummerBrauerClass_eq_zero ζ hζ b a))
    obtain ⟨u, rfl⟩ := mem_normGroup_iff_exists_normUnits.1 hb
    simpa [Algebra.unitsMap_norm_eq_normUnits] using exists_nsmul_eq_symbol_norm hs u
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, smul_add n x y⟩

end IsPrimitiveRoot
