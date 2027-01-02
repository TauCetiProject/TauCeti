/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.WittVector.Frobenius
public import TauCeti.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
public import TauCeti.RingTheory.Prismatic.BreuilKisin.Reduction
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Checks for the Breuil–Kisin prism

The Breuil–Kisin prism is `(W(k)⟦u⟧, (E))` for an Eisenstein polynomial `E`, with Frobenius lift
`φ = σ ∘ (u ↦ u ^ p)` applying the Witt vector Frobenius `σ` to the coefficients (see
`TauCeti.DeltaRing.IsFrobeniusLift.powerSeries`). The checks:

* for any nontrivial `k` of characteristic `p`, `u` is not in the image of `φ` on `W(k)⟦u⟧`
  (`PowerSeries.X_notMem_range_map_comp_expand`, for any nontrivial coefficient ring and
  any `σ`), so the prism is not perfect;
* every generator of `(E)` is distinguished;
* for a finite totally ramified extension `K` of `W(k)[1/p]` with ring of integers `O`, the minimal
  polynomial `E` of a uniformizer of `O` has degree `[K : W(k)[1/p]]`;
* for `E = u - p` over `ℤ_p`, the ideal `(E)` of `ℤ_p⟦u⟧` is not `(p)`;
* `ℤ_p⟦u⟧ ⧸ (u - p) ≃ ℤ_p` via `u ↦ p` (`TauCeti.PowerSeries.quotientSpanXSubCAlgEquiv`, from
  Mathlib's Weierstrass division and `Polynomial.quotientSpanXSubCAlgEquiv`).
-/

public section

open Polynomial IsLocalRing
open scoped PowerSeries

namespace TauCeti.Examples.BreuilKisin

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Breuil–Kisin Frobenius of `W(k)⟦u⟧` does not have `u` in its image. -/
example (k : Type*) [CommRing k] [Nontrivial k] [CharP k p] :
    PowerSeries.X ∉ Set.range ((PowerSeries.map (WittVector.frobenius (p := p) (R := k))).comp
      (PowerSeries.expand p hp.out.ne_zero : (WittVector p k)⟦X⟧ →ₐ[_] _).toRingHom) :=
  PowerSeries.X_notMem_range_map_comp_expand _ hp.out.ne_zero hp.out.ne_one

/-- **The Breuil–Kisin prism is not perfect.** -/
example (k : Type*) [Field k] [CharP k p] [PerfectRing k p] :
    ¬ DeltaRing.IsPerfect p (WittVector p k)⟦X⟧ :=
  not_isPerfect_powerSeries_wittVector

/-- **Every generator of the ideal `(E)` of the Breuil–Kisin prism is distinguished.** -/
example {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {E : (WittVector p k)[X]}
    (hE : E.IsEisensteinAt (Ideal.span {(p : WittVector p k)})) (hE₀ : 0 < E.natDegree)
    {d : (WittVector p k)⟦X⟧} (hd : (Prism.breuilKisin hE hE₀).ideal = Ideal.span {d}) :
    DeltaRing.IsDistinguished p d :=
  (Prism.Orientation.mk d hd).isDistinguished

/-- **The degree of `E` is `[K : W(k)[1/p]]`.** Let `O` be a discrete valuation ring, finite over
`W(k)` and with the residue field of `W(k)`, let `K` be its fraction field, and `K₀` that of
`W(k)`. The minimal polynomial over `W(k)` of a uniformizer `π` of `O` has degree `[K : K₀]`. -/
example {k : Type*} [Field k] [CharP k p] [PerfectRing k p] {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WittVector p k) O]
    [IsLocalHom (algebraMap (WittVector p k) O)] [Module.Finite (WittVector p k) O]
    (hres : Function.Surjective (algebraMap (ResidueField (WittVector p k)) (ResidueField O)))
    (K₀ K : Type*) [Field K₀] [Field K] [Algebra (WittVector p k) K₀]
    [IsFractionRing (WittVector p k) K₀] [Algebra O K] [IsFractionRing O K]
    [Algebra (WittVector p k) K] [Algebra K₀ K] [IsScalarTower (WittVector p k) K₀ K]
    [IsScalarTower (WittVector p k) O K] {π : O} (hπ : Irreducible π) :
    (minpoly (WittVector p k) π).natDegree = Module.finrank K₀ K := by
  have : FaithfulSMul (WittVector p k) O :=
    TauCeti.IsDiscreteValuationRing.faithfulSMul_of_isIntegral
  rw [TauCeti.IsDiscreteValuationRing.natDegree_minpoly hres hπ,
    ← TauCeti.IsDiscreteValuationRing.finrank_eq_ramificationIdx hres,
    IsFractionRing.finrank_eq (WittVector p k) K₀ O K]

/-- The Eisenstein polynomial `E = u - p` over `ℤ_p`. -/
noncomputable abbrev E : ℤ_[p][X] := X - C (p : ℤ_[p])

/-- `ℤ_p⟦u⟧ ⧸ (u - p) ≃ ℤ_p` via `u ↦ p`. -/
example : ∃ e : (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) ≃ₐ[ℤ_[p]] ℤ_[p],
    e (Ideal.Quotient.mk _ PowerSeries.X) = p :=
  have hmem : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    simp [PadicInt.maximalIdeal_eq_span_p]
  ⟨PowerSeries.quotientSpanXSubCAlgEquiv hmem, by simp⟩

/-- **`(u - p) ≠ (p)`** in `ℤ_p⟦u⟧`: the coefficient `1` of `u` in `u - p` is not divisible
by `p`. -/
theorem span_E_ne_span_p :
    Ideal.span {((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧)} ≠ Ideal.span {(p : ℤ_[p]⟦X⟧)} := by
  intro h
  have hmem : ((E p : ℤ_[p][X]) : ℤ_[p]⟦X⟧) ∈ Ideal.span {(p : ℤ_[p]⟦X⟧)} :=
    h ▸ Ideal.mem_span_singleton_self _
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
  have h1 := congrArg (PowerSeries.coeff 1) hg
  rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), PowerSeries.coeff_C_mul] at h1
  simp only [E, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_sub,
    PowerSeries.coeff_one_X, PowerSeries.coeff_C, one_ne_zero, ite_false, sub_zero] at h1
  exact PadicInt.prime_p.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, h1.symm⟩)

end TauCeti.Examples.BreuilKisin
