/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.EssentialFiniteness
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Ring.WithAbs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.NumberTheory.Padics.MvPolynomial

/-!
# Embedding finitely generated fields into p-adic fields

A finitely generated extension of the rationals embeds into a finite extension of a p-adic
field, with any prescribed finite set of nonzero elements mapping to elements of norm one.
In the p-adic proof of the Skolem–Mahler–Lech theorem the prescribed elements are the
characteristic roots. Injectivity preserves both the exponential-sum relations and the
distinctness of positive powers of their bases.
For fields of finite transcendence degree over the rationals, the embedding into an algebraic
closure of a p-adic field still preserves the prescribed norms.

The proof clears denominators over an integer polynomial ring on a transcendence basis.
A p-adic evaluation at an algebraically independent tuple sends the common denominator
to a unit. The embedding extends over the algebraic part. In the finitely generated case, the
image lies in the finite extension generated over the p-adics by the images of the generators.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Algebra IntermediateField MvPolynomial Set

namespace TauCeti

/-- A field of finite transcendence degree over the rationals embeds into the algebraic closure
of some p-adic field, sending a prescribed finite set of nonzero elements to norm-one elements. -/
theorem exists_algHom_padicAlgCl {K : Type*} [Field K] [CharZero K] [FinTrdeg ℚ K]
    (s : Finset K) (hs : ∀ x ∈ s, x ≠ 0) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (f : K →ₐ[ℚ] PadicAlgCl p), ∀ x ∈ s, ‖f x‖ = 1 := by
  classical
  obtain ⟨t, ht⟩ := exists_finset_isTranscendenceBasis ℚ K
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have htZ : IsTranscendenceBasis ℤ ((↑) : t → K) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℤ ℚ).mpr ht
  let A := Algebra.adjoin ℤ (range ((↑) : t → K))
  let e : MvPolynomial t ℤ ≃ₐ[ℤ] A := htZ.1.aevalEquiv
  have : Algebra.IsAlgebraic A K := htZ.isAlgebraic
  obtain ⟨d, hd, hint⟩ :=
    Algebra.IsAlgebraic.exists_integral_multiples A (s ∪ s.image Inv.inv)
  obtain ⟨p, hp, b, hb, hu⟩ := exists_injective_aeval_padicInt_isUnit
    (e.symm.map_eq_zero_iff.not.mpr hd)
  let g : A →+* ℤ_[p] := (aeval b).toRingHom.comp e.symm.toRingHom
  let j : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] _).comp (PadicInt.Coe.ringHom)
  have hj (z : ℤ_[p]) : ‖j z‖ = ‖z‖ :=
    (PadicAlgCl.norm_extends p (z : ℚ_[p])).trans (PadicInt.norm_coe z)
  let : Algebra A (PadicAlgCl p) := (j.comp g).toAlgebra
  have : Module.IsTorsionFree A (PadicAlgCl p) := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap ℚ_[p] (PadicAlgCl p)).injective.comp
      (Subtype.val_injective.comp (hb.comp e.symm.injective)))
  let f : K →ₐ[A] PadicAlgCl p := IsAlgClosed.lift
  have hd' : ‖algebraMap A (PadicAlgCl p) d‖ = 1 := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hj]
    exact PadicInt.isUnit_iff.mp hu
  have hle (x : K) (hx : x ∈ s ∪ s.image Inv.inv) : ‖f x‖ ≤ 1 := by
    have h := (PadicAlgCl.isNonarchimedean p).apply_le_one_of_isIntegral_of_isPowMul
      norm_nonneg norm_mul_le (fun _ _ _ ↦ norm_pow _ _) (R := A)
      (fun a ↦ by
        rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hj]
        exact PadicInt.norm_le_one (g a))
      ((hint x hx).map f)
    simpa only [Algebra.smul_def, map_mul, f.commutes, norm_mul, hd', one_mul] using h
  refine ⟨p, hp, f.toRingHom.toRatAlgHom, fun x hx ↦ ?_⟩
  refine (hle x (Finset.mem_union_left _ hx)).antisymm ?_
  have hi := hle x⁻¹ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have hpos : 0 < ‖f x‖ := norm_pos_iff.mpr ((map_ne_zero f).mpr (hs x hx))
  simpa only [map_inv₀, norm_inv, inv_le_one₀ hpos] using hi

/-- **Lech's embedding lemma.** A finitely generated field of characteristic zero embeds into a
finite extension of some `ℚ_[p]`, with every member of a prescribed finite set of nonzero elements
mapping to an element of p-adic norm one. -/
theorem exists_algHom_padic_of_essFiniteType {K : Type*} [Field K] [CharZero K]
    [Algebra.EssFiniteType ℚ K] (s : Finset K) (hs : ∀ x ∈ s, x ≠ 0) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (L : IntermediateField ℚ_[p] (PadicAlgCl p)),
      FiniteDimensional ℚ_[p] L ∧
        ∃ f : K →ₐ[ℚ] L, ∀ x ∈ s, ‖(f x : PadicAlgCl p)‖ = 1 := by
  classical
  obtain ⟨p, hp, f, hf⟩ := exists_algHom_padicAlgCl s hs
  obtain ⟨t, ht⟩ := IntermediateField.fg_top ℚ K
  let L := IntermediateField.adjoin ℚ_[p] (f '' (t : Set K))
  have : Finite (f '' (t : Set K)) := (t.finite_toSet.image f).to_subtype
  have hL : FiniteDimensional ℚ_[p] L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have htop : (⊤ : IntermediateField ℚ K) ≤ (L.restrictScalars ℚ).comap f := by
    rw [← ht, IntermediateField.adjoin_le_iff]
    exact fun x hx ↦ IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  let fL := f.codRestrict (L.restrictScalars ℚ).toSubalgebra
    fun _ ↦ htop IntermediateField.mem_top
  exact ⟨p, hp, L, hL, fL, hf⟩

end TauCeti

namespace IntermediateField

open TauCeti

/-- The norm induced by the embedding into the p-adic algebraic closure agrees with the
local-field spectral norm on an intermediate field. -/
theorem norm_coe_padicAlgCl {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (x : L) :
    letI := algebraicExtensionNormedField ℚ_[p] L
    ‖(x : PadicAlgCl p)‖ = ‖x‖ := by
  let v := (NormedField.toAbsoluteValue (PadicAlgCl p)).under L
  refine algebraicExtensionNormedField_norm_unique ℚ_[p] (f := v) ?_ x
  intro y
  simp only [v, AbsoluteValue.under_apply, NormedField.toAbsoluteValue_apply,
    ← IsScalarTower.algebraMap_apply, PadicAlgCl.norm_extends]
  rw [← coe_nnNorm, ← Padic.normalizedAbsoluteValue_eq_nnnorm p y]
  exact Nonneg.coe_nnratCast _

end IntermediateField
