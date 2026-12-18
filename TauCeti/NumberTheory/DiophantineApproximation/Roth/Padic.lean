/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.Roth.Rational
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.Complex
import TauCeti.NumberTheory.Padics.AbsoluteValue

/-!
# Ridout's theorem with `p`-adic algebraic targets

For finitely many primes `p` let `γ p` be a point of the projective line over `ℚ_[p]`: either
infinity or a `p`-adic number algebraic over `ℚ`. **Ridout's theorem** (Ridout 1958) says that
for `κ > 2` and any constant `C`, only finitely many rational numbers `x` satisfy

```text
∏ p ∈ S, min 1 ‖x - γ p‖_p ≤ C · H(x) ^ (-κ),
```

where the factor at a target at infinity is the reciprocal local height `(max 1 ‖x‖_p)⁻¹`
(`Rat.finite_setOfPred_prod_padic_onePointApprox_le`).

The targets live in different fields `ℚ_[p]`, while Roth's theorem over a number field
(`Rat.finite_setOfPred_mul_prod_onePointApprox_le`) needs all targets in one number field. We
take for this field the splitting field `F` of the product of the minimal polynomials of the
finite targets. It embeds into the algebraic closure of each `ℚ_[p]`, and every target is the
image of a root of that product in `F`. Pulling back the norm of the algebraic closure along the
embedding gives an absolute value of `F` lying over the `p`-adic one, at which the local factors
of a rational number are its `p`-adic ones.

## References

* D. Ridout, *The p-adic generalisation of the Thue–Siegel–Roth theorem*,
  Mathematika 5 (1958), 40–48.
* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press
  (2006), §6.2, (6.2.5).
-/

public section

open NumberField Height Finset Polynomial
open scoped OnePoint

namespace Rat

/-- Finitely many `p`-adic numbers algebraic over `ℚ`, at distinct primes, are the images of
elements of one number field `F` under `ℚ`-algebra maps from `F` to the algebraic closures of the
`ℚ_[p]`: take for `F` the splitting field of the product of their minimal polynomials. -/
private theorem exists_numberField_algHom_padicAlgCl (S : Finset Nat.Primes)
    (a : (p : Nat.Primes) → ℚ_[p]) (ha : ∀ p ∈ S, IsAlgebraic ℚ (a p)) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (τ : (p : Nat.Primes) → F →ₐ[ℚ] PadicAlgCl p)
      (δ : Nat.Primes → F), ∀ p ∈ S, τ p (δ p) = (a p : PadicAlgCl p) := by
  classical
  let f : ℚ[X] := ∏ p ∈ S, minpoly ℚ (a p)
  have hf : f ≠ 0 := prod_ne_zero_iff.mpr fun p hp ↦ minpoly.ne_zero (ha p hp).isIntegral
  let τ (p : Nat.Primes) : f.SplittingField →ₐ[ℚ] PadicAlgCl p :=
    SplittingField.lift f (IsAlgClosed.splits _)
  -- Every `a p` is a root of `f`, hence the image of a root of `f` in its splitting field.
  have hroot (p : Nat.Primes) (hp : p ∈ S) :
      ∃ δ : f.SplittingField, τ p δ = (a p : PadicAlgCl p) := by
    have hmem : (a p : PadicAlgCl p) ∈ (f.map (algebraMap ℚ (PadicAlgCl p))).roots := by
      rw [mem_roots (map_ne_zero hf), IsRoot, eval_map_algebraMap]
      obtain ⟨g, hg⟩ : minpoly ℚ (a p) ∣ f := dvd_prod_of_mem (fun p ↦ minpoly ℚ (a p)) hp
      rw [hg, map_mul, aeval_algebraMap_apply, minpoly.aeval, map_zero, zero_mul]
    have hroots := (SplittingField.splits f).roots_map (τ p : f.SplittingField →+* PadicAlgCl p)
    rw [Polynomial.map_map, AlgHom.comp_algebraMap] at hroots
    rw [hroots] at hmem
    obtain ⟨δ, -, hδ⟩ := Multiset.mem_map.mp hmem
    exact ⟨δ, hδ⟩
  choose! δ hδ using hroot
  exact ⟨f.SplittingField, inferInstance, {}, τ, δ, hδ⟩

/-- Points of the projective lines over finitely many `ℚ_[p]`, each infinity or algebraic over
`ℚ`, are the targets of one number field `F`: there are absolute values `w p` of `F` lying over
the `p`-adic one and points `b p` of the projective line over `F` at which the local
approximation factors of rational numbers are the `p`-adic ones. -/
private theorem exists_numberField_onePointApprox_eq (S : Finset Nat.Primes)
    (γ : (p : Nat.Primes) → OnePoint ℚ_[p])
    (hγ : ∀ p ∈ S, ∀ a : ℚ_[p], γ p = a → IsAlgebraic ℚ a) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (w : Nat.Primes → AbsoluteValue F ℝ)
      (b : Nat.Primes → OnePoint F), ∀ p ∈ S, (∀ x : ℚ, w p x = padicNorm p x) ∧
        ∀ x : ℚ, (w p).onePointApprox (x : F) (b p) =
          (NormedField.toAbsoluteValue ℚ_[p]).onePointApprox (x : ℚ_[p]) (γ p) := by
  -- The finite parts of the targets, with `0` in place of infinity, come from one number field.
  let a (p : Nat.Primes) : ℚ_[p] := (γ p).elim 0 id
  obtain ⟨F, _, _, τ, δ, hδ⟩ := exists_numberField_algHom_padicAlgCl S a fun p hp ↦ by
    induction h : γ p using OnePoint.rec with
    | infty => simpa [a, h] using isAlgebraic_zero
    | coe z => simpa [a, h] using hγ p hp z h
  have hτ (p : Nat.Primes) (x : ℚ) : τ p (x : F) = ((x : ℚ_[p]) : PadicAlgCl p) := by
    rw [map_ratCast, ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p))]
  refine ⟨F, inferInstance, inferInstance, fun p ↦ place (τ p : F →+* PadicAlgCl p),
    fun p ↦ (γ p).elim ∞ fun _ ↦ (δ p : OnePoint F), fun p hp ↦
      ⟨((place (τ p : F →+* PadicAlgCl p)).liesOver_padic_iff p).mp inferInstance, fun x ↦ ?_⟩⟩
  dsimp only
  induction h : γ p using OnePoint.rec with
  | infty =>
    simp only [OnePoint.elim_infty, AbsoluteValue.onePointApprox_infty, place_apply,
      NormedField.toAbsoluteValue_apply]
    rw [AlgHom.coe_toRingHom, hτ, PadicAlgCl.norm_extends]
  | coe z =>
    have hz : a p = z := by simp [a, h]
    simp only [OnePoint.elim_some, AbsoluteValue.onePointApprox_coe, place_apply,
      NormedField.toAbsoluteValue_apply]
    rw [AlgHom.coe_toRingHom, map_sub, hτ, hδ p hp, hz, ← map_sub, PadicAlgCl.norm_extends]

/-- **Ridout's theorem with `p`-adic algebraic targets.** Let `S` be a finite set of primes and,
for `p ∈ S`, let `γ p` be infinity or a `p`-adic number algebraic over `ℚ`. For `κ > 2` and any
real `C`, only finitely many rational numbers `x` have product of local approximation factors
`∏ p ∈ S, min 1 ‖x - γ p‖_p` (with `(max 1 ‖x‖_p)⁻¹` at a target at infinity) at most
`C * H(x) ^ (-κ)`. -/
theorem finite_setOfPred_prod_padic_onePointApprox_le (S : Finset Nat.Primes)
    (γ : (p : Nat.Primes) → OnePoint ℚ_[p])
    (hγ : ∀ p ∈ S, ∀ a : ℚ_[p], γ p = a → IsAlgebraic ℚ a) {κ : ℝ} (hκ : 2 < κ) (C : ℝ) :
    {x : ℚ | ∏ p ∈ S, (NormedField.toAbsoluteValue ℚ_[p]).onePointApprox (x : ℚ_[p]) (γ p) ≤
      C * mulHeight₁ x ^ (-κ)}.Finite := by
  obtain ⟨F, _, _, w, b, hwb⟩ := exists_numberField_onePointApprox_eq S γ hγ
  -- Index the absolute values and targets by natural numbers, as Roth's theorem over `ℚ` asks.
  let v : InfinitePlace F := Classical.arbitrary _
  let w' := Function.extend ((↑) : Nat.Primes → ℕ) w fun _ ↦ v.val
  let b' := Function.extend ((↑) : Nat.Primes → ℕ) b fun _ ↦ ∞
  have hw (p : Nat.Primes) : w' p = w p := Nat.Primes.coe_nat_injective.extend_apply _ _ p
  have hb (p : Nat.Primes) : b' p = b p := Nat.Primes.coe_nat_injective.extend_apply _ _ p
  let S' := S.image ((↑) : Nat.Primes → ℕ)
  have hS' : ∀ n ∈ S', n.Prime := by
    intro n hn
    obtain ⟨p, -, rfl⟩ := mem_image.mp hn
    exact p.prop
  have hwS' : ∀ n ∈ S', ∀ x : ℚ, w' n x = padicNorm n x := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ : ∃ p : Nat.Primes, p ∈ S ∧ (p : ℕ) = n := mem_image.mp hn
    rw [hw]
    exact (hwb p hp).1
  refine (finite_setOfPred_mul_prod_onePointApprox_le S' hS' v w' hwS' ∞ b' hκ C).subset ?_
  intro x hx
  rw [Set.mem_ofPred_eq] at hx ⊢
  have hprod : ∏ n ∈ S', (w' n).onePointApprox (x : F) (b' n) =
      ∏ p ∈ S, (w' p).onePointApprox (x : F) (b' p) :=
    prod_image fun p _ q _ h ↦ Nat.Primes.coe_nat_injective h
  rw [hprod, prod_congr rfl fun p hp ↦ by rw [hw, hb, (hwb p hp).2 x]]
  exact (mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ AbsoluteValue.onePointApprox_nonneg _ _ _)
    (AbsoluteValue.onePointApprox_le_one _ _ _)).trans hx

end Rat
