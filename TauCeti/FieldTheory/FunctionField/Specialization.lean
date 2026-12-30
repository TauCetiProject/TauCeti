/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Flat.Localization
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.FiniteType.GenericPointLifting
import TauCeti.RingTheory.KrullDimension.CurveThroughPoint
import TauCeti.RingTheory.KrullDimension.FiniteType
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
* `TauCeti.ker_le_ker_iff_exists_algHom_laurentSeries`: curve selection.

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
  let B := RatFunc k ⊗[k[X]] A
  have hinj : Function.Injective (algebraMap k[X] A) := transcendental_iff_injective.mp ha
  have : Module.Flat k[X] (RatFunc k) := IsLocalization.flat _ (nonZeroDivisors k[X])
  have : Nontrivial B :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left k[X] (RatFunc k) A hinj
  -- A closed point of the generic fibre retains the transcendence of the parameter.
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  let F := B ⧸ m
  let : Field F := Ideal.Quotient.field m
  have : Module.Finite (RatFunc k) F := finite_of_finite_type_of_isJacobsonRing (RatFunc k) F
  have hF : IsFunctionField k F := isFunctionField_iff_functionField.mpr inferInstance
  let g : A →ₐ[k[X]] F := (Ideal.Quotient.mkₐ k[X] m).comp Algebra.TensorProduct.includeRight
  have hg : Transcendental k (g a) := by
    have hX : algebraMap k[X] A X = a := aeval_X a
    rw [← hX, g.commutes, IsScalarTower.algebraMap_apply k[X] (RatFunc k) F, RatFunc.algebraMap_X]
    exact transcendental_algebraMap_X
  -- Expand at a pole. Its leading coefficient witnesses a negative exponent.
  obtain ⟨P, hP⟩ := Place.exists_ord_neg hF hg
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  refine ⟨(P.laurentSeriesExpansion hdeg ht).comp (g.restrictScalars k), ?_⟩
  have hc := P.laurentCoeff_ord_ne_zero hdeg ht hg.ne_zero
  rw [Place.laurentCoeff_apply] at hc
  exact (HahnSeries.order_le_of_coeff_ne_zero hc).trans_lt hP

/-- Let `F / k` be a function field of one variable, `g : S → F` a `k`-algebra map and `r` a
rational point of `S` in the closure of the image of the generic point of `F` but distinct from it.
Then the expansion at some place of `F` centred at `r` sends every element of `S` to a power series
with constant term its value at `r`. -/
private theorem exists_algHom_laurentSeries_of_isFunctionField {F S : Type*} [Field F]
    [Algebra k F] (hF : IsFunctionField k F) [CommRing S] [Algebra k S] (g : S →ₐ[k] F)
    (r : S →ₐ[k] k) (hgr : RingHom.ker (g : S →+* F) < RingHom.ker (r : S →+* k)) :
    ∃ ψ : F →ₐ[k] LaurentSeries k, ∀ s, 0 ≤ (ψ (g s)).order ∧ (ψ (g s)).coeff 0 = r s := by
  -- The ideal of `r` generates a proper nonzero ideal of the image of `S`.
  let R := (g : S →+* F).range
  let g' : S →+* R := (g : S →+* F).rangeRestrict
  let m := RingHom.ker (r : S →+* k)
  have hker : RingHom.ker g' = RingHom.ker (g : S →+* F) := RingHom.ker_rangeRestrict _
  have hcomap : (m.map g').comap g' = m := by
    rw [Ideal.comap_map_of_surjective' _ (RingHom.rangeRestrict_surjective _), hker,
      sup_eq_left.mpr hgr.le]
  obtain ⟨P, hP, hPr⟩ := Place.exists_forall_mem_integers_and_valuation_lt_one hF
    (R := R) (fun c ↦ ⟨algebraMap k S c, g.commutes c⟩) (I := m.map g')
    (fun h ↦ RingHom.ker_ne_top (r : S →+* k) (hcomap.symm.trans (by rw [h, Ideal.comap_top])))
    (fun h ↦ hgr.not_ge (((Ideal.map_eq_bot_iff_le_ker _).mp h).trans_eq hker))
  obtain ⟨t, -, ht⟩ := P.exists_ne_zero_ord_eq 1
  have hdeg := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  refine ⟨P.laurentSeriesExpansion hdeg ht, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [← LaurentSeries.mem_range_ofPowerSeries_iff_zero_le_order]
    exact ⟨_, (P.laurentSeriesExpansion_coe hdeg ht ⟨g s, hP ⟨g s, s, rfl⟩⟩).symm⟩
  · -- `s - r s` vanishes at `r`, so its expansion has no constant term.
    have hs : s - algebraMap k S (r s) ∈ m := by simp [m, RingHom.mem_ker]
    have hlt : P.valuation (g (s - algebraMap k S (r s))) < 1 := hPr _ (Ideal.mem_map_of_mem g' hs)
    have h0 : P.laurentCoeff hdeg ht 0 (g (s - algebraMap k S (r s))) = 0 := by
      by_cases hz : g (s - algebraMap k S (r s)) = 0
      · rw [hz, map_zero]
      · exact P.laurentCoeff_eq_zero_of_lt_ord hdeg ht ((P.valuation_lt_one_iff_ord_pos hz).mp hlt)
    rw [map_sub, map_sub, sub_eq_zero, AlgHom.commutes, P.laurentCoeff_algebraMap,
      ite_eq_left rfl] at h0
    rwa [← P.laurentCoeff_apply]

omit [IsAlgClosed k] in
/-- The residue field of a prime `p` of a finite type algebra, other than a maximal ideal, is a
function field of one variable if the quotient by `p` has dimension at most one. -/
private theorem isFunctionField_residueField {S : Type*} [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] {p : Ideal S} [p.IsPrime] (hp : ¬ p.IsMaximal)
    (hdim : ringKrullDim (S ⧸ p) ≤ 1) : IsFunctionField k p.ResidueField := by
  have : Algebra.EssFiniteType k p.ResidueField := .comp k S _
  have h0 : ringKrullDim (S ⧸ p) ≠ 0 := fun h ↦ hp <| by
    have : Ring.KrullDimLE 0 (S ⧸ p) := Ring.krullDimLE_iff.mpr h.le
    exact Ideal.Quotient.maximal_of_isField p Ring.KrullDimLE.isField_of_isDomain
  rw [Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField k] at h0 hdim
  rw [isFunctionField_iff_trdeg_eq_one, ← Cardinal.toNat_eq_one]
  norm_cast at h0 hdim
  omega

/-- Let `f : S → A` be an algebra map and `p` a prime of `S` in the image of `Spec A` whose residue
field is a function field of one variable over `k`. Then some point of `A` with values in a function
field of one variable over `k` lies over `p`. -/
private theorem exists_isFunctionField_ker_comp_eq.{u, v, w} {k : Type u} [Field k] {A : Type v}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {S : Type w} [CommRing S] [Algebra k S]
    {p : Ideal S} [p.IsPrime] (hF : IsFunctionField k p.ResidueField) {f : S →ₐ[k] A}
    (hp : ⟨p, ‹_›⟩ ∈ Set.range (PrimeSpectrum.comap (f : S →+* A))) :
    ∃ (L : Type (max v w)) (_ : Field L) (_ : Algebra k L), IsFunctionField k L ∧
      ∃ q : A →ₐ[k] L, RingHom.ker ((q.comp f : S →ₐ[k] L) : S →+* L) = p := by
  let : Algebra S A := (f : S →+* A).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq fun c ↦ (f.commutes c).symm
  have : Algebra.FiniteType S A := Algebra.FiniteType.of_restrictScalars_finiteType k S A
  -- Take a closed point of the fibre of `Spec A` over `p`.
  have : Nontrivial (p.ResidueField ⊗[S] A) :=
    (PrimeSpectrum.nontrivial_iff_mem_rangeComap ⟨p, ‹_›⟩).mpr hp
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (p.ResidueField ⊗[S] A)
  let L := (p.ResidueField ⊗[S] A) ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : Module.Finite p.ResidueField L := finite_of_finite_type_of_isJacobsonRing p.ResidueField L
  let q : A →ₐ[S] L := (Ideal.Quotient.mkₐ S m).comp Algebra.TensorProduct.includeRight
  refine ⟨L, inferInstance, inferInstance, hF.finite_extension, q.restrictScalars k, ?_⟩
  ext s
  have hs : (q.restrictScalars k).comp f s = algebraMap S L s := q.commutes s
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, hs,
    IsScalarTower.algebraMap_apply S p.ResidueField L, map_eq_zero,
    Ideal.algebraMap_residueField_eq_zero]

/-- The main case of curve selection: `A` is a domain and `r` lies in the closure of the image of
`Spec A`. -/
private theorem exists_algHom_laurentSeries_of_ker_le_ker [IsDomain A] {S : Type*} [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] {f : S →ₐ[k] A} {r : S →ₐ[k] k}
    (h : RingHom.ker (f : S →+* A) ≤ RingHom.ker (r : S →+* k)) :
    ∃ φ : A →ₐ[k] LaurentSeries k, ∀ s, 0 ≤ (φ (f s)).order ∧ (φ (f s)).coeff 0 = r s := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  have hft : f.FiniteType := by
    have h := RingHom.finiteType_algebraMap.mpr ‹Algebra.FiniteType k A›
    rw [← f.comp_algebraMap] at h
    exact h.of_comp_finiteType
  -- The primes of `S` in the closure of the image of `Spec A` that do not contain `a` lift to `A`.
  -- If `r` is one of them, the constant branch at a lift works.
  obtain ⟨a, ha, hlift⟩ := (f : S →+* A).exists_notMem_ker_forall_mem_range_comap
    (AlgHom.FinitePresentation.of_finiteType.mp hft)
  by_cases hra : a ∉ RingHom.ker (r : S →+* k)
  · obtain ⟨P, hP⟩ := hlift ⟨_, RingHom.ker_isPrime (r : S →+* k)⟩ h hra
    obtain ⟨q, hq⟩ := f.exists_comp_eq_of_comap_eq_ker hft r P hP
    refine ⟨(Algebra.ofId k _).comp q, fun s ↦ ?_⟩
    have : q (f s) = r s := DFunLike.congr_fun hq s
    rw [AlgHom.comp_apply, this, Algebra.ofId_apply, LaurentSeries.algebraMap_eq_C]
    exact ⟨HahnSeries.order_C.ge, by simp⟩
  -- Otherwise join `r` to the generic point by a curve `V(p)` on which `a` does not vanish.
  rw [not_not] at hra
  have : (RingHom.ker (f : S →+* A)).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (r : S →+* k)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap k S c, r.commutes c⟩
  obtain ⟨p, hp, hfp, hpr, hap, hdim⟩ :=
    Ideal.exists_isPrime_notMem_ringKrullDim_quotient_le_one k h ha
  have hlt : p < RingHom.ker (r : S →+* k) := lt_of_le_of_ne hpr fun h ↦ hap (h ▸ hra)
  have hF : IsFunctionField k p.ResidueField := isFunctionField_residueField
    (fun h ↦ hlt.ne (h.eq_of_le (RingHom.ker_ne_top _) hpr)) hdim
  -- The branch is the expansion, at a place centred at `r`, of a lift of the curve to `A`.
  obtain ⟨L, _, _, hL, q, hq⟩ :=
    exists_isFunctionField_ker_comp_eq hF (f := f) (hlift ⟨p, hp⟩ hfp hap)
  obtain ⟨ψ, hψ⟩ :=
    exists_algHom_laurentSeries_of_isFunctionField hL (q.comp f) r (hq.trans_lt hlt)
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
  · -- Replace `A` by the coordinate ring `A ⧸ Q` of a component whose image specializes to `r`.
    have : (RingHom.ker (r : S →+* k)).IsPrime := RingHom.ker_isPrime _
    obtain ⟨Q, -, hQ, hQr⟩ := Ideal.exists_ideal_comap_le_prime (RingHom.ker (r : S →+* k))
      (⊥ : Ideal A) (f := (f : S →+* A)) h
    obtain ⟨φ, hφ⟩ := exists_algHom_laurentSeries_of_ker_le_ker (r := r)
      (f := (Ideal.Quotient.mkₐ k Q).comp f)
      fun s hs ↦ hQr (Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hs))
    exact ⟨φ.comp (Ideal.Quotient.mkₐ k Q), hφ⟩
  · rw [RingHom.mem_ker, AlgHom.coe_toRingHom] at hs ⊢
    rw [← (hφ s).2, hs, map_zero, HahnSeries.coeff_zero]

end TauCeti
