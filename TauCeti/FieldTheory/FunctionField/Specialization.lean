/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
import Mathlib.Algebra.Order.SuccPred.WithBot
import Mathlib.RingTheory.Flat.Localization
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.FunctionField.ResidueField
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.FiniteType.AlgHom
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.KrullDimension.CurveThroughPoint
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Transcendence

/-!
# Branches of affine varieties

Let `A` be a finite type algebra over an algebraically closed field `k`. A *branch* of `Spec A` is
an algebra map `A → k((t))`. This file produces branches with prescribed limiting behaviour.

* **Poles.** A regular function on `Spec A` is transcendental over `k` exactly when it has a pole
  along some branch. This allows one to find a branch at infinity of an affine variety by
  specifying a coordinate taking infinitely many values. The generic fibre of a transcendental
  function is a nonempty affine scheme of finite type over `k(X)`. Its closed points give function
  fields of one variable, in which we can take a Laurent expansion at a pole (Stichtenoth,
  Corollary 1.1.20).
* **Curve selection.** Let `f : S → A` be a map of finite type algebras. A rational point `r` of
  `Spec S` lies in the closure of the image of `Spec A` exactly when some branch of `Spec A` tends
  to `r` in `Spec S`. The point need not lie in the image: the branch itself may go to infinity in
  `Spec A`. By Chevalley's theorem the image contains a dense open subset of its closure. A curve
  through `r` meeting this open subset lifts to `Spec A` over a finite extension of its function
  field, and the lift is expanded at a place centred at `r`.

## Main results

* `TauCeti.transcendental_iff_exists_algHom_order_neg`: transcendence and poles.
* `TauCeti.IsFunctionField.exists_algHom_laurentSeries_of_ker_le_ker`: branches of a curve centred
  at a given point.
* `TauCeti.ker_le_ker_iff_exists_algHom_laurentSeries`: curve selection.
* `TauCeti.exists_algHom_laurentSeries_of_forall_mem_span`: curve selection for the closed subset
  cut out by a system of equations.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 1.1.19 and Corollary 1.1.20.
* P. Mondal, *How many zeroes? Counting the number of solutions of systems of polynomials via
  geometry at infinity*, CMS/CAIMS Books in Mathematics 2, Springer, 2021 (arXiv:1806.05346),
  Proposition B.6 of arXiv version 1, for curve selection.
-/

public section

open Polynomial TensorProduct

namespace TauCeti

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- An element of a finite type algebra over an algebraically closed field is transcendental
precisely when some algebra map to Laurent series sends it to a series of negative order. -/
theorem transcendental_iff_exists_algHom_order_neg {a : A} :
    Transcendental k a ↔ ∃ φ : A →ₐ[k] LaurentSeries k, (φ a).order < 0 := by
  refine ⟨fun ha ↦ ?_, fun ⟨φ, hφ⟩ h ↦
    LaurentSeries.transcendental_of_order_ne_zero hφ.ne (h.algHom φ)⟩
  -- The generic fibre is nonzero by flatness of the fraction field.
  let : Algebra k[X] A := (aeval a).toRingHom.toAlgebra
  have : IsScalarTower k k[X] A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ ((aeval a).commutes c).symm
  have : Algebra.FiniteType k[X] A := Algebra.FiniteType.of_restrictScalars_finiteType k k[X] A
  have hinj : Function.Injective (algebraMap k[X] A) := transcendental_iff_injective.mp ha
  have : Module.Flat k[X] (RatFunc k) := IsLocalization.flat _ (nonZeroDivisors k[X])
  have : Nontrivial (RatFunc k ⊗[k[X]] A) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k[X] (RatFunc k) A hinj
  -- A closed point of the generic fibre retains the transcendence of the parameter.
  obtain ⟨F, _, _, hF, i, g, hig⟩ :=
    (IsFunctionField.ratFunc k).exists_algHom_of_nontrivial_tensorProduct (A := A) k[X]
  have hg : Transcendental k (g a) := by
    have hX : algebraMap k[X] A X = a := aeval_X a
    rw [← hX, hig, RatFunc.algebraMap_X, Transcendental, isAlgebraic_algHom_iff i i.injective]
    exact RatFunc.transcendental_X
  -- Expand at a pole. Its leading coefficient witnesses a negative exponent.
  obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hg
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  refine ⟨(P.laurentSeriesExpansion hdeg ht).comp g, ?_⟩
  have hc := P.laurentCoeff_ord_ne_zero hdeg ht hg.ne_zero
  rw [Place.laurentCoeff_apply] at hc
  exact (HahnSeries.order_le_of_coeff_ne_zero hc).trans_lt hP

/-- Let `F` be a function field of one variable over an algebraically closed field `k`, `g : S → F`
a `k`-algebra map and `r` a rational point of `Spec S` in the closure of the image of `Spec F`. Then
some `k`-algebra map `ψ : F → k((t))` sends `g s`, for every `s ∈ S`, to a power series with
constant term the value of `s` at `r`. -/
theorem IsFunctionField.exists_algHom_laurentSeries_of_ker_le_ker {F S : Type*} [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [CommRing S] [Algebra k S] (g : S →ₐ[k] F)
    (r : S →ₐ[k] k) (hgr : RingHom.ker (g : S →+* F) ≤ RingHom.ker (r : S →+* k)) :
    ∃ ψ : F →ₐ[k] LaurentSeries k, ∀ s, 0 ≤ (ψ (g s)).order ∧ (ψ (g s)).coeff 0 = r s := by
  -- The ideal of `r` generates a proper ideal of the image of `S`.
  let R := (g : S →+* F).range
  let g' : S →+* R := (g : S →+* F).rangeRestrict
  let m := RingHom.ker (r : S →+* k)
  have hker : RingHom.ker g' = RingHom.ker (g : S →+* F) := RingHom.ker_rangeRestrict _
  have : m.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hP, hPr⟩ : ∃ P : Place k F, (∀ x : R, (x : F) ∈ P.integers) ∧
      ∀ a ∈ m.map g', P.valuation (a : F) < 1 := by
    by_cases h : m.map g' = ⊥
    · -- The image of `S` consists of constants, so every place is centred at `r`.
      obtain ⟨P⟩ := Place.nonempty hF
      refine ⟨P, ?_, fun a ha ↦ ?_⟩
      · rintro ⟨-, s, rfl⟩
        have hs : s - algebraMap k S (r s) ∈ RingHom.ker (g : S →+* F) :=
          ((Ideal.map_eq_bot_iff_le_ker _).mp h).trans_eq hker (by simp [m, RingHom.mem_ker])
        have hgs : g s = algebraMap k F (r s) := by simpa [sub_eq_zero] using hs
        simp [hgs]
      · simp [Ideal.mem_bot.mp (h ▸ ha)]
    · exact Place.exists_forall_mem_integers_and_valuation_lt_one hF
        (R := R) (fun c ↦ ⟨algebraMap k S c, g.commutes c⟩) (I := m.map g')
        (Ideal.map_isPrime_of_surjective (RingHom.rangeRestrict_surjective _)
          (hker.trans_le hgr)).ne_top h
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  refine ⟨P.laurentSeriesExpansion hdeg ht, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [← LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order]
    exact ⟨_, (P.laurentSeriesExpansion_coe hdeg ht ⟨g s, hP ⟨g s, s, rfl⟩⟩).symm⟩
  · -- `s - r s` vanishes at `r`, so `g s` and `r s` have the same constant term.
    have hs : s - algebraMap k S (r s) ∈ m := by simp [m, RingHom.mem_ker]
    have hlt := P.mem_filtration_one_iff.mpr (hPr _ (Ideal.mem_map_of_mem g' hs))
    have hsub : g s - algebraMap k F (r s) ∈ P.filtration 1 := by
      rw [← g.commutes, ← map_sub]
      exact hlt
    rw [P.coeff_laurentSeriesExpansion_eq_of_sub_mem_filtration hdeg ht hsub zero_lt_one,
      ← P.laurentCoeff_apply, P.laurentCoeff_algebraMap, ite_eq_left rfl]

/-- The main case of curve selection: the closure of the image of `Spec A` is irreducible and
contains `r`. -/
private theorem exists_algHom_laurentSeries_of_ker_le_ker {S : Type*} [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] {f : S →ₐ[k] A} {r : S →ₐ[k] k}
    [(RingHom.ker (f : S →+* A)).IsPrime]
    (h : RingHom.ker (f : S →+* A) ≤ RingHom.ker (r : S →+* k)) :
    ∃ φ : A →ₐ[k] LaurentSeries k, ∀ s, 0 ≤ (φ (f s)).order ∧ (φ (f s)).coeff 0 = r s := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hfp := f.finitePresentation_of_isNoetherianRing
  -- The primes of `S` in the closure of the image of `Spec A` that do not contain `a` lift to `A`.
  -- If `r` is one of them, the constant branch at a lift works.
  obtain ⟨a, ha, hlift⟩ := (f : S →+* A).exists_notMem_ker_forall_mem_range_comap hfp
  by_cases hra : a ∉ RingHom.ker (r : S →+* k)
  · obtain ⟨P, hP⟩ := hlift ⟨_, RingHom.ker_isPrime (r : S →+* k)⟩ h hra
    obtain ⟨q, hq⟩ := f.exists_comp_eq_of_comap_eq_ker (.of_finitePresentation hfp) r P hP
    refine ⟨(Algebra.ofId k _).comp q, fun s ↦ ?_⟩
    have : q (f s) = r s := DFunLike.congr_fun hq s
    rw [AlgHom.comp_apply, this, Algebra.ofId_apply, LaurentSeries.algebraMap_eq_C]
    exact ⟨HahnSeries.order_C.ge, by simp⟩
  -- Otherwise take a curve `V(p)` through `r` whose generic point lies in `D(a)`.
  rw [not_not] at hra
  have : (RingHom.ker (r : S →+* k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k S c, r.commutes c⟩
  obtain ⟨p, hp, hfp', hpr, hap, hdim⟩ :=
    Ideal.exists_isPrime_notMem_ringKrullDim_quotient_le_one k h ha
  have hlt : p < RingHom.ker (r : S →+* k) := lt_of_le_of_ne hpr fun h ↦ hap (h ▸ hra)
  have hdim0 : ringKrullDim (S ⧸ p) ≠ 0 := fun h ↦ by
    have : Ring.KrullDimLE 0 (S ⧸ p) := Ring.krullDimLE_iff.mpr h.le
    exact hlt.ne ((Ideal.Quotient.maximal_of_isField p
      Ring.KrullDimLE.isField_of_isDomain).eq_of_le (RingHom.ker_ne_top _) hpr)
  have hF : IsFunctionField k p.ResidueField := p.isFunctionField_residueField_iff.mpr <|
    hdim.antisymm <| (WithBot.one_le_iff_pos _).mpr <|
      ringKrullDim_nonneg_of_nontrivial.lt_of_ne' hdim0
  -- The branch is the expansion, at a place centred at `r`, of a lift of the curve to `A`.
  obtain ⟨L, _, _, hL, q, hq⟩ :=
    IsFunctionField.exists_ker_comp_eq_of_mem_range_comap (p := ⟨p, hp⟩) hF
      (.of_finitePresentation hfp) (hlift ⟨p, hp⟩ hfp' hap)
  obtain ⟨ψ, hψ⟩ := hL.exists_algHom_laurentSeries_of_ker_le_ker (q.comp f) r (hq.trans_le hpr)
  exact ⟨ψ.comp q, hψ⟩

/-- **Curve selection.** Let `f : S → A` be a map of finite type algebras over an algebraically
closed field `k`. A rational point `r` of `Spec S` lies in the closure of the image of `Spec A`
exactly when some branch of `Spec A`, with values in `k((t))`, specializes to `r` in `Spec S`: the
branch sends every `s ∈ S` to a power series with constant term the value of `s` at `r`. -/
theorem ker_le_ker_iff_exists_algHom_laurentSeries {S : Type*} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {f : S →ₐ[k] A} {r : S →ₐ[k] k} :
    RingHom.ker (f : S →+* A) ≤ RingHom.ker (r : S →+* k) ↔ ∃ φ : A →ₐ[k] LaurentSeries k,
      ∀ s, 0 ≤ (φ (f s)).order ∧ (φ (f s)).coeff 0 = r s := by
  refine ⟨fun h ↦ ?_, fun ⟨φ, hφ⟩ s hs ↦ ?_⟩
  · -- Replace `Spec A` by an irreducible closed subset `V(Q)` whose image specializes to `r`.
    have : (RingHom.ker (r : S →+* k)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨Q, -, hQ, hQr⟩ := Ideal.exists_ideal_comap_le_prime (RingHom.ker (r : S →+* k))
      (⊥ : Ideal A) (f := (f : S →+* A)) h
    have hker : RingHom.ker ((Ideal.Quotient.mkₐ k Q).comp f : S →+* A ⧸ Q) =
        Q.comap (f : S →+* A) := by
      rw [← AlgHom.comap_ker, Ideal.Quotient.mkₐ_ker]
    have : (RingHom.ker ((Ideal.Quotient.mkₐ k Q).comp f : S →+* A ⧸ Q)).IsPrime :=
      RingHom.ker_isPrime _
    obtain ⟨φ, hφ⟩ := exists_algHom_laurentSeries_of_ker_le_ker (hker.trans_le hQr)
    exact ⟨φ.comp (Ideal.Quotient.mkₐ k Q), hφ⟩
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hs ⊢
    rw [← (hφ s).2, hs, map_zero, HahnSeries.coeff_zero]

/-- **Curve selection for a system of equations.** Let `F` be a system of elements of a finite type
algebra `A` over an algebraically closed field `k`, let `f : S → A` be a map of finite type algebras
and `r` a rational point of `Spec S`. If `r` lies in the closure of the image of the closed subset
`F = 0` of `Spec A`, then some branch of `Spec A` kills every `F j` and tends to `r` in `Spec S`. -/
theorem exists_algHom_laurentSeries_of_forall_mem_span {ι S : Type*} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {F : ι → A} (f : S →ₐ[k] A) (r : S →ₐ[k] k)
    (h : ∀ s, f s ∈ Ideal.span (Set.range F) → r s = 0) :
    ∃ φ : A →ₐ[k] LaurentSeries k, (∀ j, φ (F j) = 0) ∧
      ∀ s, 0 ≤ (φ (f s)).order ∧ (φ (f s)).coeff 0 = r s := by
  let I := Ideal.span (Set.range F)
  have hker : RingHom.ker ((Ideal.Quotient.mkₐ k I).comp f : S →+* A ⧸ I) ≤
      RingHom.ker (r : S →+* k) := by
    rw [← AlgHom.comap_ker, Ideal.Quotient.mkₐ_ker]
    exact fun s hs ↦ RingHom.mem_ker.mpr (h s (Ideal.mem_comap.mp hs))
  obtain ⟨φ, hφ⟩ := ker_le_ker_iff_exists_algHom_laurentSeries.mp hker
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k I), fun j ↦ ?_, hφ⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)), map_zero]

end TauCeti
