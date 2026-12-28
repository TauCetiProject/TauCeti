/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Chart

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import TauCeti.NumberTheory.LocalField.Teichmuller
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Chart.Existence
import TauCeti.RingTheory.Perfectoid.Integral.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.Untilt
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.WittVector.FiniteField

/-!
# The chart of a uniformizer of a finite `p`-adic field

Let `K / ℚ_[p]` be a finite extension inside `PadicAlgCl p`, with ramification index `e`, residue
degree `f` and a uniformizer `π`. Write `Λ = W(𝔽_{p^f})` and `-p = π ^ e v` with a unit `v` of the
ring of integers `𝒪[K]`. A series over `Λ` can be evaluated at a system `π♭` of `p`-power roots of
`π`, and `θ` carries `Λ⟦X⟧` onto `𝒪[K]`: modulo `π`, every element of `𝒪[K]` is `0` or a
Teichmüller representative, and one concludes by successive approximation. In particular `v` is the
value of a unit series `A`, and `E = [π♭] ^ e A([π♭]) + p` defines a chart
(`TauCeti.Perfectoid.Chart`) with `θ(z) = π` whose ring `S` is carried onto `𝒪[K]`.

Applied to `K = ℚ_p(α)`, this shows that every `α ∈ PadicAlgCl p` is, up to a power of `p`, the
value of `θ` at an element of the ring `S` of a chart.

## Main results

* `TauCeti.PadicComplexInt.coe_algebraMap_mem_of_mem_integerRing`: `𝒪[K]` lies in `𝓞_ℂ_[p]`.
* `TauCeti.PadicComplexInt.exists_chart_of_irreducible`: the chart of a uniformizer.
* `TauCeti.PadicComplexInt.exists_chart_fontaineTheta_eq_pow_mul`: every algebraic number is seen
  by a chart.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), for the embedding `W(k)⟦u⟧ → A_inf` attached to a uniformizer.
* Adapted from `New.Lift.exists_kummerChart` in `src/Lib/PadicHodge/Kisin/KummerChartExistence.lean`
  of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The source
  constructs the chart inside its proof that Kummer charts exist, for the fixed field of an open
  subgroup; here it is stated for a finite `p`-adic field and a given uniformizer.
-/

public section

open Ideal IsLocalRing PowerSeries ValuativeRel _root_.WittVector

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [hp : Fact p.Prime]

section Series

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {k : Type*} [Field k] [CharP k p] [Finite k] {S : Type*}
  [CommRing S] [IsDomain S] (hk : Nat.card 𝓀[K] = Nat.card k) {ψ : (WittVector p k)⟦X⟧ →+* S}
  {j : 𝒪[K] →+* S} {π : 𝒪[K]} (hπ : Irreducible π) (hX : ψ X = j π)
include hk hπ hX

/-- A unit of `𝒪[K]` is a Teichmüller representative modulo `π`. -/
private theorem exists_eq_teichmuller_add {y : 𝒪[K]} (hy : IsUnit y) :
    ∃ (x : kˣ) (z : 𝒪[K]), j y = ψ (C (_root_.WittVector.teichmuller p (x : k))) + ψ X * j z := by
  have h : j (teichmullerLift K (residue 𝒪[K] y)) ^ (Nat.card k - 1) = 1 := by
    rw [← hk, ← map_pow, ← map_pow, ← Units.val_mk0 ((residue_ne_zero_iff_isUnit y).mpr hy),
      ← Units.val_pow_eq_pow_val, ← Nat.card_units, pow_card_eq_one', Units.val_one, map_one,
      map_one]
  obtain ⟨x, hx⟩ := ((ψ.comp C).pow_natCard_sub_one_eq_one_iff_exists_teichmuller _).mp h
  obtain ⟨z, hz⟩ : π ∣ y - teichmullerLift K (residue 𝒪[K] y) := by
    rw [← mem_span_singleton, ← hπ.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub,
      residue_teichmullerLift, sub_self]
  refine ⟨x, z, ?_⟩
  rw [← RingHom.comp_apply, hx, hX, ← map_mul, ← hz, map_sub, add_sub_cancel]

/-- Every element of `𝒪[K]` is the value of a power series at `π`. -/
private theorem range_subset_range [IsHausdorff (span {ψ X}) S] : Set.range j ⊆ Set.range ψ := by
  refine subset_range_of_forall_exists ψ ?_
  rintro _ ⟨y, rfl⟩
  by_cases hy : IsUnit y
  · obtain ⟨x, z, h⟩ := exists_eq_teichmuller_add hk hπ hX hy
    exact ⟨_, _, ⟨z, rfl⟩, h⟩
  · obtain ⟨z, rfl⟩ : π ∣ y := by
      rwa [← mem_span_singleton, ← hπ.maximalIdeal_eq, mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨0, j z, ⟨z, rfl⟩, by simp [hX]⟩

/-- Every unit of `𝒪[K]` is the value of a unit power series at `π`. -/
private theorem exists_units_map_eq [IsHausdorff (span {ψ X}) S] (v : 𝒪[K]ˣ) :
    ∃ A : ((WittVector p k)⟦X⟧)ˣ, ψ A = j v := by
  obtain ⟨x, z, h⟩ := exists_eq_teichmuller_add hk hπ hX v.isUnit
  obtain ⟨g, hg⟩ := range_subset_range hk hπ hX ⟨z, rfl⟩
  have hA : IsUnit (C (_root_.WittVector.teichmuller p (x : k)) + X * g) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa using x.isUnit.map (_root_.WittVector.teichmuller p)
  exact ⟨hA.unit, by rw [hA.unit_spec, map_add, map_mul, hg, ← h]⟩

end Series

section LocalField

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K] [ValuativeExtension ℚ_[p] K]

/-- If `π` is a uniformizer of `K` and `e` the ramification index, `-p = π ^ e v` for a unit `v`. -/
private theorem exists_units_pow_mul_eq_neg {π : 𝒪[K]} (hπ : Irreducible π) :
    ∃ v : 𝒪[K]ˣ, π ^ ramificationIndex ℚ_[p] K * v = -(p : 𝒪[K]) := by
  have h := map_maximalIdeal_eq_maximalIdeal_pow ℚ_[p] K
  rw [(Padic.irreducible_natCast_self p).maximalIdeal_eq, hπ.maximalIdeal_eq, Ideal.map_span,
    Set.image_singleton, map_natCast, Ideal.span_singleton_pow,
    Ideal.span_singleton_eq_span_singleton] at h
  exact h.symm.neg_right

variable [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The ring of integers of a finite `p`-adic field inside `PadicAlgCl p` maps to `𝓞_ℂ_[p]`. -/
theorem coe_algebraMap_mem_of_mem_integerRing {y : K} (hy : y ∈ 𝒪[K]) :
    ((algebraMap K (PadicAlgCl p) y : PadicAlgCl p) : ℂ_[p]) ∈ 𝓞_ℂ_[p] := by
  obtain ⟨P, hP, hPy⟩ : IsIntegral 𝒪[ℚ_[p]] (⟨y, hy⟩ : 𝒪[K]) := Algebra.IsIntegral.isIntegral _
  let φ : 𝒪[ℚ_[p]] →+* 𝓞_ℂ_[p] :=
    (PadicComplex.integralCoefficientMap p).comp (Padic.integerRingEquiv p : 𝒪[ℚ_[p]] →+* ℤ_[p])
  have hint : IsIntegral 𝓞_ℂ_[p] ((algebraMap K (PadicAlgCl p) y : PadicAlgCl p) : ℂ_[p]) := by
    refine ⟨P.map φ, hP.map φ, ?_⟩
    have h := congrArg (((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))).comp
      (algebraMap 𝒪[K] K)) hPy
    rw [Polynomial.hom_eval₂, map_zero] at h
    rw [Polynomial.eval₂_map]
    refine .trans ?_ h
    congr 1
    ext x
    have hx : algebraMap 𝒪[K] K (algebraMap 𝒪[ℚ_[p]] 𝒪[K] x) = algebraMap ℚ_[p] K x := rfl
    change _ = algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap K (PadicAlgCl p) _)
    rw [hx, ← IsScalarTower.algebraMap_apply ℚ_[p] K (PadicAlgCl p),
      ← IsScalarTower.algebraMap_apply]
    simp [φ]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact hz ▸ z.property

/-- **The chart of a uniformizer.** Let `K` be a finite extension of `ℚ_p` inside `PadicAlgCl p`
and `π` a uniformizer of `K`. Then there is a chart whose residue degree and ramification index are
those of `K`, with `θ(z) = π`, and such that every element of the ring of integers of `K` is the
value of `θ` at an element of the ring `S` of the chart. -/
theorem exists_chart_of_irreducible {π : 𝒪[K]} (hπ : Irreducible π) :
    ∃ c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] (inertiaDegree ℚ_[p] K),
      c.e = ramificationIndex ℚ_[p] K ∧
      ((fontaineTheta 𝓞_ℂ_[p] p c.z : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) (π : K) : PadicAlgCl p) : ℂ_[p]) ∧
      ∀ y : 𝒪[K], ∃ s ∈ c.S, ((fontaineTheta 𝓞_ℂ_[p] p s : 𝓞_ℂ_[p]) : ℂ_[p]) =
        ((algebraMap K (PadicAlgCl p) (y : K) : PadicAlgCl p) : ℂ_[p]) := by
  set f := inertiaDegree ℚ_[p] K
  have hf : f ≠ 0 := (inertiaDegree_pos (K := ℚ_[p]) (L := K)).ne'
  let j : 𝒪[K] →+* 𝓞_ℂ_[p] :=
    (((algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap K (PadicAlgCl p))).comp
      (𝒪[K]).subtype).codRestrict (𝓞_ℂ_[p]).toSubring
        fun y ↦ coe_algebraMap_mem_of_mem_integerRing (K := K) y.property
  -- `-p = π ^ e v` in `𝓞_ℂ_[p]`, which gives the chart once `v` is the value of a unit series
  obtain ⟨v, hv⟩ := exists_units_pow_mul_eq_neg (p := p) hπ
  have hpow : j π ^ ramificationIndex ℚ_[p] K * (v.map (j : 𝒪[K] →* 𝓞_ℂ_[p])) =
      -(p : 𝓞_ℂ_[p]) := by
    simpa using congrArg j hv
  obtain ⟨ev, hev, hchart⟩ := TauCeti.Perfectoid.Chart.exists_of_pow_mul_eq_neg hf
    (PreTilt.untilt_surjective (fun y : 𝓞_ℂ_[p] ↦
      TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq y hp.out.pos) (j π)) hpow
  let ψ := (fontaineTheta 𝓞_ℂ_[p] p).comp ev
  have hX : ψ X = j π := hev
  have : IsHausdorff (span {ψ X}) 𝓞_ℂ_[p] := by
    refine .of_pow_le (I := span {(p : 𝓞_ℂ_[p])}) (k := ramificationIndex ℚ_[p] K) ?_
    rw [hX, Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton]
    exact (Units.isUnit _).dvd_mul_right.mp (hpow ▸ dvd_neg.mpr dvd_rfl)
  let k := frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f
  let : Field k := (isField_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p hf).toField
  have : Finite k := finite_frobeniusFixedSubring (PreTilt 𝓞_ℂ_[p] p) p f hf
  have hk : Nat.card 𝓀[K] = Nat.card k := by
    rw [natCard_residueField ℚ_[p] K, Padic.natCard_residueField,
      IsAbsolutelyIntegrallyClosed.natCard_frobeniusFixedSubring p hf]
  obtain ⟨A, hA⟩ := exists_units_map_eq hk hπ hX v
  obtain ⟨c, rfl, hz, he, -⟩ := hchart A hA
  refine ⟨c, he, ?_, fun y ↦ ?_⟩
  · rw [c.fontaineTheta_z, hz]
    rfl
  · obtain ⟨g, hg⟩ := range_subset_range hk hπ hX ⟨y, rfl⟩
    exact ⟨c.seriesMap g, c.seriesMap_mem_S g, congrArg _ hg⟩

end LocalField

/-- **Every algebraic number is seen by a chart.** For `α ∈ PadicAlgCl p`, some `p ^ n α` is the
value of `θ` at an element of the ring `S` of a chart, namely of the chart of a uniformizer of
`ℚ_p(α)`. -/
theorem exists_chart_fontaineTheta_eq_pow_mul (α : PadicAlgCl p) :
    ∃ (f : ℕ) (c : TauCeti.Perfectoid.Chart p 𝓞_ℂ_[p] f) (n : ℕ), ∃ s ∈ c.S,
      ((fontaineTheta 𝓞_ℂ_[p] p s : 𝓞_ℂ_[p]) : ℂ_[p]) = p ^ n * (α : ℂ_[p]) := by
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := IntermediateField.adjoin ℚ_[p] {α}
  have : FiniteDimensional ℚ_[p] K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral α)
  let _ := finiteIntermediateFieldValuativeRel ℚ_[p] (PadicAlgCl p) K
  let _ := finiteIntermediateFieldTopology ℚ_[p] (PadicAlgCl p) K
  have : ValuativeExtension ℚ_[p] K :=
    finiteIntermediateField_valuativeExtension ℚ_[p] (PadicAlgCl p) K
  have : IsNonarchimedeanLocalField K :=
    finiteIntermediateField_isNonarchimedeanLocalField ℚ_[p] (PadicAlgCl p) K
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  obtain ⟨c, -, -, hc⟩ := exists_chart_of_irreducible (p := p) hπ
  let a : K := ⟨α, IntermediateField.mem_adjoin_simple_self _ α⟩
  obtain ⟨b, hb, hba⟩ := exists_algebraMap_mul_mem_integerRing ℚ_[p] K a
  -- `b` divides a power of `p`
  obtain ⟨n, d, hd⟩ := IsDiscreteValuationRing.associated_pow_irreducible hb
    (Padic.irreducible_natCast_self p)
  have hmem : (p : K) ^ n * a ∈ 𝒪[K] := by
    have h : (p : K) ^ n * a = algebraMap 𝒪[ℚ_[p]] 𝒪[K] d * (algebraMap ℚ_[p] K b * a) := by
      have h : (algebraMap 𝒪[ℚ_[p]] 𝒪[K] d : K) = algebraMap ℚ_[p] K d := rfl
      rw [h, ← mul_assoc, ← map_mul, mul_comm (d.val : ℚ_[p]), ← Subring.coe_mul, hd]
      simp
    exact h ▸ mul_mem (SetLike.coe_mem _) hba
  obtain ⟨s, hs, hsα⟩ := hc ⟨_, hmem⟩
  refine ⟨_, c, n, s, hs, hsα.trans ?_⟩
  have h : algebraMap K (PadicAlgCl p) ((p : K) ^ n * a) = (p : PadicAlgCl p) ^ n * α := by
    simp [a]
  change algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap K (PadicAlgCl p) ((p : K) ^ n * a)) = _
  rw [h, map_mul, map_pow, map_natCast]
  rfl

end TauCeti.PadicComplexInt
