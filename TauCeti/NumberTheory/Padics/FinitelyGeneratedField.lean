/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.EssentialFiniteness

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Algebra.Polynomial.Eval.Nonarchimedean
import TauCeti.Topology.Algebra.MvPolynomial.AlgebraicIndependent

/-!
# Embedding finitely generated fields into p-adic fields

A finitely generated extension of the rationals embeds into a finite extension of a p-adic
field, with any prescribed finite set of nonzero elements mapping to elements of norm one.
In the p-adic proof of the Skolem–Mahler–Lech theorem the prescribed elements are the
characteristic roots. Injectivity preserves both the exponential-sum relations and the
distinctness of positive powers of their bases.

The proof clears denominators over an integer polynomial ring on a transcendence basis.
A p-adic evaluation at an algebraically independent tuple sends the common denominator
to a unit. The embedding extends over the algebraic part, and the image of the original
field lies in the finite extension generated over the p-adics by the images of its generators.

## References

* C. Lech, *A note on recurring series*, Arkiv för Matematik 2 (1953), 417–421.
-/

public section

open Algebra IntermediateField MvPolynomial Set

namespace TauCeti

/-- A nonzero integer polynomial admits an injective evaluation in some ring of p-adic integers
at which its value is a unit. -/
private theorem exists_injective_aeval_padicInt_isUnit {ι : Type*} [Finite ι]
    {P : MvPolynomial ι ℤ} (hP : P ≠ 0) :
    ∃ (p : ℕ) (hp : Fact p.Prime) (b : ι → ℤ_[p]),
      Function.Injective (aeval b : MvPolynomial ι ℤ →ₐ[ℤ] ℤ_[p]) ∧ IsUnit (aeval b P) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ : ∃ a : ι → ℤ, eval a P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun a ↦ by simpa only [map_zero] using h a)
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes ((eval a P).natAbs + 1)
  have : Fact p.Prime := ⟨hprime⟩
  have ha' : ‖((eval a P : ℤ) : ℚ_[p])‖ = 1 := by
    refine (Padic.norm_int_le_one _).antisymm (le_of_not_gt fun h ↦ ?_)
    have hd := Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp h)
    exact (Nat.not_le_of_lt (Nat.lt_of_succ_le hp))
      (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd)
  let a' (i : ι) : ℚ_[p] := a i
  let Q := P.map (algebraMap ℤ ℚ_[p])
  have hQa : eval a' Q = ((eval a P : ℤ) : ℚ_[p]) := by
    simpa [a', Q, Function.comp_def] using (map_eval (algebraMap ℤ ℚ_[p]) a P).symm
  have hQanorm : ‖eval a' Q‖ = 1 := hQa ▸ ha'
  let U := Metric.ball a' 1 ∩ (fun x ↦ eval x Q) ⁻¹' Metric.ball (eval a' Q) 1
  obtain ⟨x, hx, hind⟩ :=
    (dense_setOf_algebraicIndependent (R := ℤ) (E := ℚ_[p]) (ι := ι)).inter_open_nonempty U
      (Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (continuous_eval Q)))
      ⟨a', Metric.mem_ball_self zero_lt_one, Metric.mem_ball_self zero_lt_one⟩
  have hxnorm (i : ι) : ‖x i‖ ≤ 1 := by
    have hi := (dist_le_pi_dist x a' i).trans_lt (Metric.mem_ball.mp hx.1)
    rw [dist_eq_norm] at hi
    calc
      ‖x i‖ = ‖(x i - a' i) + a' i‖ := by rw [sub_add_cancel]
      _ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hi.le (Padic.norm_int_le_one (a i)))
  let b (i : ι) : ℤ_[p] := Padic.lift (x i) (hxnorm i)
  have hcoe (q : MvPolynomial ι ℤ) : ((aeval b q : ℤ_[p]) : ℚ_[p]) = aeval x q := by
    simpa only [b, RingHom.toIntAlgHom_apply, PadicInt.Coe.ringHom_apply, PadicInt.coe_lift] using
      comp_aeval_apply b (PadicInt.Coe.ringHom (p := p)).toIntAlgHom q
  refine ⟨p, inferInstance, b, fun f g heq ↦
    (algebraicIndependent_iff_injective_aeval.mp hind) ?_, PadicInt.isUnit_iff.mpr ?_⟩
  · simpa only [← hcoe] using congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) heq
  · rw [← PadicInt.norm_coe, hcoe, aeval_def, eval₂_eq_eval_map]
    refine (Padic.norm_eq_of_norm_sub_lt_right ?_).trans hQanorm
    rw [hQanorm, ← dist_eq_norm]
    exact Metric.mem_ball.mp hx.2

/-- A finite set of nonzero elements of a field of finite transcendence degree over the rationals
can be sent to norm-one elements of an algebraic closure of a p-adic field. -/
private theorem exists_algHom_padicAlgCl {K : Type*} [Field K] [CharZero K] [FinTrdeg ℚ K]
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
