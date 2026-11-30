/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.TransferInstance
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodSolutions.Basic
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.ZMod
public import TauCeti.RingTheory.WittVector.FractionRing
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
import TauCeti.RingTheory.Valuation.Henselian
import TauCeti.RingTheory.Valuation.PeriodTruncation.Lifting
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Fontaine's period solutions: Hensel lifting and bijection for algebraic extensions

Let `k` be a perfect field of characteristic `p`, `W(k) = WittVector p k`, `K = Frac W(k)`,
`E` an algebraic field extension of `K` equipped with a valuation `v` extending `(p)` with
`0 < v p < 1`, and `0 ≤ r < p - 1`. Let `M` be a generating `p`-torsion filtered Frobenius module
over `(W(k), σ, p)` supported in `[0, r]` with filtered basis `b` and permitted lift `Λhat`.

This module establishes surjectivity (and hence bijectivity) of
`ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` by reducing a finite datum to a
finite subextension `E₁ / K`, identifying `v.integer ∩ E₁` with the complete DVR
`integralClosure W(k) E₁`, and running multivariable Hensel iteration. It then defines
`ExactPeriodSolutions.equivHom` and transports the `ZMod p`-vector space structure from
`M ⟶ A(E)` to `Ĵ(M, Λhat, E)`.

## Main definitions

* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.equivHom`: Fontaine's bijection
  `Ĵ(M, Λhat, E) ≃ (M ⟶ A(E))`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.addCommGroup`,
  `ExactPeriodSolutions.zmodModule`, and `ExactPeriodSolutions.linearEquivHom`: the transported
  `ZMod p`-vector space structure on `Ĵ(M, Λhat, E)` (note: addition is *not* coordinatewise
  in `v.integer`).

## Main results

* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.toHom_surjective` and
  `ExactPeriodSolutions.toHom_bijective`: surjectivity and bijectivity of `toHom` whenever `E / K`
  is algebraic.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §§3.3–3.4, pp. 8–10.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

/-! ### Integral closure DVR vs. valuation ring on finite subextensions -/

section ValuationDVRHelpers

private theorem val_algebraMap_le_one {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    (w : WittVector p k) :
    (v.comap E₁.val.toRingHom) (algebraMap (WittVector p k) E₁ w) ≤ 1 := by
  have heq : E₁.val (algebraMap (WittVector p k) E₁ w) = (f w : E) := by
    rw [IsScalarTower.algebraMap_apply (WittVector p k) K E₁ w, AlgHom.commutes, hf w]
  rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, heq]
  exact (f w).property

private theorem mem_integralClosure_iff_mem_comap_integer {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁]
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp1 : v (p : E) < 1) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {x : E₁} :
    x ∈ integralClosure (WittVector p k) E₁ ↔ x ∈ (v.comap E₁.val.toRingHom).integer :=
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq ▸ WittVector.isAdicCompleteIdealSpanP
  have hpW1 :
      (v.comap E₁.val.toRingHom) (algebraMap (WittVector p k) E₁ (p : WittVector p k)) < 1 := by
    simpa [Valuation.comap_apply] using hp1
  Valuation.mem_integralClosure_iff_mem_integer (O := WittVector p k) (K := K)
    (val_algebraMap_le_one E₁ f hf) (WittVector.p_ne_zero p k) hpW1
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x)

private theorem integers_integralClosure {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁]
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp1 : v (p : E) < 1) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w)) :
    (v.comap E₁.val.toRingHom).Integers (integralClosure (WittVector p k) E₁) :=
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq ▸ WittVector.isAdicCompleteIdealSpanP
  have hpW1 :
      (v.comap E₁.val.toRingHom) (algebraMap (WittVector p k) E₁ (p : WittVector p k)) < 1 := by
    simpa [Valuation.comap_apply] using hp1
  Valuation.integers_integralClosure (O := WittVector p k) (K := K)
    (val_algebraMap_le_one E₁ f hf) (WittVector.p_ne_zero p k) hpW1

end ValuationDVRHelpers

/-! ### Existence for algebraic `E / K`, bijection `equivHom`, and `ZMod p`-structure -/

section ExistenceAndEquiv

private theorem isUnit_det_integralClosure {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁] [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp1 : v (p : E) < 1)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {Λhat : Matrix ι ι v.integer} (hΛ : IsUnit Λhat.det)
    (Amat : Matrix ι ι (integralClosure (WittVector p k) E₁))
    (hAmat_eq : ∀ s t, E₁.val (Amat s t : E₁) = (Λhat s t : E)) :
    IsUnit Amat.det := by
  let O₁ := integralClosure (WittVector p k) E₁
  let B : ValuationSubring E₁ := v.valuationSubring.comap E₁.val.toRingHom
  have hsub : O₁.toSubring = B.toSubring := by
    ext x
    exact mem_integralClosure_iff_mem_comap_integer E₁ hp1 f hf
  let e : O₁.toSubring ≃+* B.toSubring := RingEquiv.subringCongr hsub
  let inc : B →+* v.valuationSubring :=
    E₁.val.toRingHom.restrict B v.valuationSubring fun _ hx => ValuationSubring.mem_comap.mp hx
  have hinc : IsLocalHom inc :=
    ValuationSubring.isLocalHom_restrict v.valuationSubring E₁.val.toRingHom rfl
  let φ : O₁ →+* v.integer := inc.comp e.toRingHom
  have hmat : φ.mapMatrix Amat = Λhat := Matrix.ext fun s t => Subtype.ext (hAmat_eq s t)
  have hdet : IsUnit (φ Amat.det) := by
    rw [RingHom.map_det φ Amat, hmat]
    exact hΛ
  rw [RingHom.comp_apply] at hdet
  have he_det : IsUnit (e Amat.det) := hinc.map_nonunit (e Amat.det) hdet
  rw [← e.symm_apply_apply Amat.det]
  exact he_det.map e.symm.toRingHom

private theorem isAdicComplete_integralClosure {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁] [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁]
    [IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (integralClosure (WittVector p k) E₁))
      (integralClosure (WittVector p k) E₁) :=
  have _ : Module.Finite (WittVector p k) (integralClosure (WittVector p k) E₁) :=
    TauCeti.IsIntegralClosure.finite_of_isAdicComplete (WittVector p k) K E₁ _
  _root_.IsAdicComplete.of_finite_of_isLocalRing (WittVector p k) _

private theorem exists_integralClosure_ramification {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1)
    [IsDiscreteValuationRing (integralClosure (WittVector p k) E₁)]
    (hv₁ : (v.comap E₁.val.toRingHom).Integers (integralClosure (WittVector p k) E₁)) :
    ∃ (e : ℕ) (ϖ u_p : integralClosure (WittVector p k) E₁),
      1 ≤ e ∧ Irreducible ϖ ∧ IsUnit u_p ∧
        (p : integralClosure (WittVector p k) E₁) = u_p * ϖ ^ e := by
  let O₁ := integralClosure (WittVector p k) E₁
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible O₁
  let ψ : O₁ →+* E := E₁.val.toRingHom.comp (algebraMap O₁ E₁)
  have hpO0 : (p : O₁) ≠ 0 := ne_zero_of_map (f := ψ) (by simpa using hp0)
  have hpO_nu : ¬ IsUnit (p : O₁) := fun h => by
    have h1 : (v.comap E₁.val.toRingHom) (algebraMap O₁ E₁ (p : O₁)) = 1 := hv₁.one_of_isUnit h
    rw [map_natCast, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_natCast] at h1
    exact hp1.ne h1
  obtain ⟨e, u_p, hp_fac⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpO0 hϖ
  have he : 1 ≤ e := by
    by_contra! he0
    rw [Nat.lt_one_iff.1 he0, pow_zero, mul_one] at hp_fac
    exact hpO_nu (hp_fac ▸ u_p.isUnit)
  exact ⟨e, ϖ, u_p, he, hϖ, u_p.isUnit, hp_fac⟩

private theorem mem_maximalIdeal_pow_integralClosure_iff {p r e : ℕ} [hp : Fact p.Prime]
    {k : Type*} [Field k] {K : Type*} [Field K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0)
    (hv₁ : (v.comap E₁.val.toRingHom).Integers (integralClosure (WittVector p k) E₁))
    {ϖ u_p : integralClosure (WittVector p k) E₁}
    [IsDiscreteValuationRing (integralClosure (WittVector p k) E₁)]
    (hϖ : Irreducible ϖ) (hu_p : IsUnit u_p)
    (hp_fac : (p : integralClosure (WittVector p k) E₁) = u_p * ϖ ^ e)
    (u : integralClosure (WittVector p k) E₁) (y : v.integer)
    (huy : E₁.val (algebraMap (integralClosure (WittVector p k) E₁) E₁ u) = (y : E)) :
    u ∈ IsLocalRing.maximalIdeal (integralClosure (WittVector p k) E₁) ^
        ((e * r) / (p - 1) + 1) ↔
      y ∈ v.periodIdeal p r := by
  rw [← hv₁.pow_sub_one_lt_pow_iff_mem_maximalIdeal_pow hp.out.one_lt hϖ hu_p hp_fac,
    Valuation.comap_apply, Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    huy, map_natCast, v.mem_periodIdeal hp0]

private theorem exists_exact_lift_finite {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {ι : Type*} [Fintype ι] [DecidableEq ι] {weight : ι → ℕ} (hw : ∀ t, weight t ≤ r)
    {Λhat : Matrix ι ι v.integer} (hΛ : IsUnit Λhat.det)
    (x₀ q₀ : ι → v.integer)
    (hx₀ : ∀ t, x₀ t ^ p = (-(p : v.integer)) ^ weight t * q₀ t)
    (hu₀ : ∀ t, (∑ s, Λhat s t * x₀ s) - q₀ t ∈ v.periodIdeal p r)
    (hx₀_E₁ : ∀ t, (x₀ t : E) ∈ E₁) (hq₀_E₁ : ∀ t, (q₀ t : E) ∈ E₁)
    (hΛ_E₁ : ∀ s t, (Λhat s t : E) ∈ E₁) :
    ∃ x : ExactPeriodSolutions v p weight Λhat,
      ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) =
        Ideal.Quotient.mk (v.periodIdeal p r) (x₀ t) := by
  -- Equip `O₁ = integralClosure W(k) E₁` with its complete DVR structure and ramification data,
  -- apply `TauCeti.IsDiscreteValuationRing.exists_exact_lift_of_isAdicComplete`, and push to `E`.
  have hp0 : (p : E) ≠ 0 := WittVector.FractionRing.p_ne_zero_of_algebra p k K
  let _ : Algebra (WittVector p k) E₁ := Algebra.compHom E₁ (algebraMap (WittVector p k) K)
  have _ : IsScalarTower (WittVector p k) K E₁ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) :=
    (WittVector.irreducible (k := k) p).maximalIdeal_eq ▸ WittVector.isAdicCompleteIdealSpanP
  let O₁ := integralClosure (WittVector p k) E₁
  have _ : IsDiscreteValuationRing O₁ :=
    TauCeti.integralClosure.isDiscreteValuationRing (WittVector p k) K E₁
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal O₁) O₁ :=
    isAdicComplete_integralClosure E₁
  have hv₁ : (v.comap E₁.val.toRingHom).Integers O₁ := integers_integralClosure E₁ hp1 f hf
  obtain ⟨e, ϖ, u_p, he, hϖ, hu_p, hp_fac⟩ :=
    exists_integralClosure_ramification E₁ hp0 hp1 hv₁
  have hm0_lt : e * r < (p - 1) * ((e * r) / (p - 1) + 1) :=
    Nat.lt_mul_div_succ (e * r) (Nat.sub_pos_of_lt hp.out.one_lt)
  let ψ : O₁ →+* E := E₁.val.toRingHom.comp (algebraMap O₁ E₁)
  have hψ_inj : Function.Injective ψ := E₁.val.injective.comp Subtype.coe_injective
  have hψ_coe : ∀ u : O₁, E₁.val (algebraMap O₁ E₁ u) = ψ u := fun _ => rfl
  let toO₁ : ∀ y : v.integer, (y : E) ∈ E₁ → O₁ := fun y hy =>
    ⟨⟨(y : E), hy⟩, (mem_integralClosure_iff_mem_comap_integer E₁ hp1 f hf).2 y.property⟩
  have hψ_toO₁ : ∀ y hy, ψ (toO₁ y hy) = (y : E) := fun _ _ => rfl
  let z₀O : ι → O₁ := fun t => toO₁ (x₀ t) (hx₀_E₁ t)
  let q₀O : ι → O₁ := fun t => toO₁ (q₀ t) (hq₀_E₁ t)
  let Amat : Matrix ι ι O₁ := fun s t => toO₁ (Λhat s t) (hΛ_E₁ s t)
  have hAmat : IsUnit Amat.det := isUnit_det_integralClosure E₁ hp1 f hf hΛ Amat (fun _ _ => rfl)
  have hz₀ : ∀ t, z₀O t ^ p = (-(p : O₁)) ^ weight t * q₀O t := fun t => hψ_inj <| by
    have h := congrArg v.integer.subtype (hx₀ t)
    simp only [map_pow, map_mul, map_neg, map_natCast, Subring.coe_subtype,
      z₀O, q₀O, hψ_toO₁] at h ⊢
    exact h
  have hu₀O : ∀ t, (∑ s, Amat s t * z₀O s) - q₀O t ∈
      IsLocalRing.maximalIdeal O₁ ^ ((e * r) / (p - 1) + 1) := fun t => by
    have hval : E₁.val (algebraMap O₁ E₁ ((∑ s, Amat s t * z₀O s) - q₀O t)) =
        (((∑ s, Λhat s t * x₀ s) - q₀ t : v.integer) : E) := by
      rw [hψ_coe, map_sub, map_sum, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun s _ => ?_) (hψ_toO₁ _ _)
      rw [map_mul, Subring.coe_mul, hψ_toO₁, hψ_toO₁]
    exact (mem_maximalIdeal_pow_integralClosure_iff E₁ hp0 hv₁ hϖ hu_p hp_fac _ _ hval).2
      (hu₀ t)
  obtain ⟨zLim, hzLim_sub, hzLim_eq⟩ :=
    TauCeti.IsDiscreteValuationRing.exists_exact_lift_of_isAdicComplete hr he hw
      hm0_lt hϖ hu_p hp_fac hAmat z₀O q₀O hz₀ hu₀O
  let zVal : ι → v.integer := fun t =>
    ⟨ψ (zLim t), (mem_integralClosure_iff_mem_comap_integer E₁ hp1 f hf).1 (zLim t).property⟩
  refine ⟨⟨zVal, fun t => Subtype.ext ?_⟩, fun t => ?_⟩
  · have h := congrArg ψ (hzLim_eq t)
    simp only [map_pow, map_mul, map_neg, map_natCast, map_sum, Amat, hψ_toO₁,
      Subring.coe_pow, Subring.coe_mul, Subring.coe_neg, Subring.coe_natCast,
      AddSubmonoidClass.coe_finsetSum, zVal] at h ⊢
    exact h
  · rw [Ideal.Quotient.eq]
    have hval : E₁.val (algebraMap O₁ E₁ (zLim t - z₀O t)) =
        ((zVal t - x₀ t : v.integer) : E) := by
      rw [hψ_coe, map_sub, AddSubgroupClass.coe_sub, hψ_toO₁]
    exact (mem_maximalIdeal_pow_integralClosure_iff E₁ hp0 hv₁ hϖ hu_p hp_fac _ _ hval).1
      (hzLim_sub t)

/-- Surjectivity of `ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` whenever `E` is
an algebraic extension of `K = Frac W(k)`. -/
theorem ExactPeriodSolutions.toHom_surjective {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : v.IsPermittedLift
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr f b.frobMatrix Λhat) :
    Function.Surjective (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) := by
  classical
  -- Lift the target `HomTuple` to approximate integral coordinates `(x₀, q₀)`, adjoin them
  -- with `Λhat` to obtain a finite subextension `E₁ / K`, and apply `exists_exact_lift_finite`.
  have hp0 : (p : E) ≠ 0 := WittVector.FractionRing.p_ne_zero_of_algebra p k K
  intro g
  let tuple := homEquivTuple v hp0 hp1 hr f b g
  have hx₀_ex : ∀ t, ∃ x₀ : v.integer,
      v (x₀ : E) ^ p ≤ v (p : E) ^ b.weight t ∧
        Ideal.Quotient.mk (v.periodIdeal p r) x₀ = tuple.val t := fun t =>
    v.mem_periodFiltration.1 (tuple.mem_fil t)
  choose x₀ hx₀_val hx₀_mk using hx₀_ex
  have hmem : ∀ t, x₀ t ∈ v.periodFiltrationIdeal p (b.weight t) := fun t =>
    v.mem_periodFiltrationIdeal.2 (hx₀_val t)
  have hq₀_ex : ∀ t, ∃ q₀ : v.integer,
      (-(p : v.integer)) ^ b.weight t * q₀ = x₀ t ^ p := fun t => by
    obtain ⟨q₀, hq₀⟩ := v.dvd_pow_of_mem_periodFiltrationIdeal (hmem t)
    exact ⟨q₀, hq₀.symm⟩
  choose q₀ hq₀_eq using hq₀_ex
  have hu₀ : ∀ t, (∑ s, Λhat s t * x₀ s) - q₀ t ∈ v.periodIdeal p r := fun t => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
    have hphi := tuple.phi_eq t
    have hfro := v.periodFrobenius_eq_mk hp0 hp1 hr (b.weight_le t) (hmem t)
      (a := ⟨tuple.val t, tuple.mem_fil t⟩) (hx₀_mk t) (hq₀_eq t)
    rw [hfro] at hphi
    rw [hphi]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, (v.isPermittedLift_iff hp0 hp1 hr f).1 hlift s t, hx₀_mk s]
  let S : Finset E :=
    Finset.image (fun t => (x₀ t : E)) Finset.univ ∪
      (Finset.image (fun t => (q₀ t : E)) Finset.univ ∪
        Finset.image (fun st : Fin b.dim × Fin b.dim => (Λhat st.fst st.snd : E)) Finset.univ)
  let E₁ := IntermediateField.adjoin K (S : Set E)
  have _ : FiniteDimensional K E₁ := IntermediateField.finiteDimensional_adjoin fun a _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hx₀_E₁ : ∀ t, (x₀ t : E) ∈ E₁ := fun t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  have hq₀_E₁ : ∀ t, (q₀ t : E) ∈ E₁ := fun t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
  have hΛ_E₁ : ∀ s t, (Λhat s t : E) ∈ E₁ := fun s t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(s, t), Finset.mem_univ _, rfl⟩)))
  have hΛ : IsUnit Λhat.det :=
    Valuation.isUnit_det_of_isPermittedLift (b.isUnit_det_frobMatrix hgen) hlift
  obtain ⟨x, hx_mk⟩ := exists_exact_lift_finite E₁ hp1 hr f hf b.weight_le hΛ x₀ q₀
    (fun t => (hq₀_eq t).symm) hu₀ hx₀_E₁ hq₀_E₁ hΛ_E₁
  refine ⟨x, (homEquivTuple v hp0 hp1 hr f b).injective (HomTuple.ext (funext fun t => ?_))⟩
  rw [homEquivTuple_apply_val, ExactPeriodSolutions.toHom_basis, hx_mk t, hx₀_mk t]

/-- Bijectivity of `ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` for a generating
`p`-torsion filtered Frobenius module `M` and an algebraic extension `E / K`. -/
theorem ExactPeriodSolutions.toHom_bijective {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : v.IsPermittedLift
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr f b.frobMatrix Λhat) :
    Function.Bijective (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) :=
  ⟨ExactPeriodSolutions.toHom_injective _ hp1 hr f hgen b hlift,
   ExactPeriodSolutions.toHom_surjective hp1 hr f hf hgen b hlift⟩

/-- Fontaine's unique Hensel lift bijection `Ĵ(M, Λhat, E) ≃ (M ⟶ A(E))` for a generating
`p`-torsion filtered Frobenius module `M` over `W(k)` and an algebraic extension `E / Frac W(k)`. -/
noncomputable def ExactPeriodSolutions.equivHom {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : v.IsPermittedLift
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr f b.frobMatrix Λhat) :
    ExactPeriodSolutions v p b.weight Λhat ≃
      (M ⟶ v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f) :=
  Equiv.ofBijective (fun x => x.toHom hlift)
    (ExactPeriodSolutions.toHom_bijective hp1 hr f hf hgen b hlift)

section EquivAndModule

variable {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {K : Type*} [Field K] [Algebra (WittVector p k) K] [IsFractionRing (WittVector p k) K]
  {E : Type*} [Field E] [Algebra K E] [Algebra.IsAlgebraic K E]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
  (hp1 : v (p : E) < 1) (hr : r + 1 < p)
  (f : WittVector p k →+* v.integer)
  (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
  {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
  {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
  {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
  (hlift : v.IsPermittedLift
    (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
    hp1 hr f b.frobMatrix Λhat)

@[simp]
theorem ExactPeriodSolutions.equivHom_apply (x : ExactPeriodSolutions v p b.weight Λhat) :
    ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift x = x.toHom hlift :=
  (rfl)

@[simp]
theorem ExactPeriodSolutions.equivHom_symm_apply_basis
    (g : M ⟶ v.periodTruncationModule p r
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f) (t : Fin b.dim) :
    Ideal.Quotient.mk (v.periodIdeal p r)
        (((ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).symm g).val t) =
      Valuation.periodTruncationModuleEquiv _ hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f (g.hom (b.basis t)) := by
  rw [← ExactPeriodSolutions.toHom_basis hlift
      ((ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).symm g) t,
    ← ExactPeriodSolutions.equivHom_apply hp1 hr f hf hgen b hlift, Equiv.apply_symm_apply]

/-- The `AddCommGroup` structure on `Ĵ(M, Λhat, E)` transported from `M ⟶ A(E)` along
`ExactPeriodSolutions.equivHom`. Note that this is *not* coordinatewise addition in `v.integer`. -/
@[expose, instance_reducible]
noncomputable def ExactPeriodSolutions.addCommGroup :
    AddCommGroup (ExactPeriodSolutions v p b.weight Λhat) :=
  (ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).addCommGroup

/-- The `ZMod p`-vector space structure on `Ĵ(M, Λhat, E)` transported from `M ⟶ A(E)` along
`ExactPeriodSolutions.equivHom`. -/
@[expose, instance_reducible]
noncomputable def ExactPeriodSolutions.zmodModule :
    @Module (ZMod p) (ExactPeriodSolutions v p b.weight Λhat) _
      (ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift).toAddCommMonoid :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  letI := zmodModuleHom M
    (v.periodTruncationModule p r
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
    (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  ((ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).addEquiv).module (ZMod p)

/-- Fontaine's `ZMod p`-linear isomorphism `Ĵ(M, Λhat, E) ≃ₗ[ZMod p] (M ⟶ A(E))`. -/
noncomputable def ExactPeriodSolutions.linearEquivHom :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    letI := ExactPeriodSolutions.zmodModule hp1 hr f hf hgen b hlift
    letI := zmodModuleHom M
      (v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
      (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    ExactPeriodSolutions v p b.weight Λhat ≃ₗ[ZMod p]
      (M ⟶ v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f) :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  letI := zmodModuleHom M
    (v.periodTruncationModule p r
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
    (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  ((ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).addEquiv).linearEquiv (ZMod p)

@[simp]
theorem ExactPeriodSolutions.linearEquivHom_apply
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    ExactPeriodSolutions.linearEquivHom hp1 hr f hf hgen b hlift x = x.toHom hlift :=
  (rfl)

@[simp]
theorem ExactPeriodSolutions.linearEquivHom_symm_apply
    (g : M ⟶ v.periodTruncationModule p r
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f) :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    letI := ExactPeriodSolutions.zmodModule hp1 hr f hf hgen b hlift
    letI := zmodModuleHom M
      (v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
      (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    (ExactPeriodSolutions.linearEquivHom hp1 hr f hf hgen b hlift).symm g =
      (ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).symm g :=
  (rfl)

@[simp]
theorem ExactPeriodSolutions.linearEquivHom_toEquiv :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    letI := ExactPeriodSolutions.zmodModule hp1 hr f hf hgen b hlift
    letI := zmodModuleHom M
      (v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
      (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    (ExactPeriodSolutions.linearEquivHom hp1 hr f hf hgen b hlift).toEquiv =
      ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift :=
  (rfl)

@[simp]
theorem ExactPeriodSolutions.toHom_add
    (x y : ExactPeriodSolutions v p b.weight Λhat) :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    (x + y).toHom hlift = x.toHom hlift + y.toHom hlift :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  map_add (ExactPeriodSolutions.equivHom hp1 hr f hf hgen b hlift).addEquiv x y

@[simp]
theorem ExactPeriodSolutions.toHom_zero :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    (0 : ExactPeriodSolutions v p b.weight Λhat).toHom hlift = 0 :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  map_zero (AddMonoidHom.mk' (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift)
    (ExactPeriodSolutions.toHom_add hp1 hr f hf hgen b hlift))

@[simp]
theorem ExactPeriodSolutions.toHom_neg
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    (-x).toHom hlift = -(x.toHom hlift) :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  map_neg (AddMonoidHom.mk' (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift)
    (ExactPeriodSolutions.toHom_add hp1 hr f hf hgen b hlift)) x

@[simp]
theorem ExactPeriodSolutions.toHom_sub
    (x y : ExactPeriodSolutions v p b.weight Λhat) :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    (x - y).toHom hlift = x.toHom hlift - y.toHom hlift :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  map_sub (AddMonoidHom.mk' (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift)
    (ExactPeriodSolutions.toHom_add hp1 hr f hf hgen b hlift)) x y

@[simp]
theorem ExactPeriodSolutions.toHom_smul
    (c : ZMod p) (x : ExactPeriodSolutions v p b.weight Λhat) :
    letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
    letI := ExactPeriodSolutions.zmodModule hp1 hr f hf hgen b hlift
    letI := zmodModuleHom M
      (v.periodTruncationModule p r
        (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
        hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
      (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    (c • x).toHom hlift = c • x.toHom hlift :=
  letI := ExactPeriodSolutions.addCommGroup hp1 hr f hf hgen b hlift
  letI := ExactPeriodSolutions.zmodModule hp1 hr f hf hgen b hlift
  letI := zmodModuleHom M
    (v.periodTruncationModule p r
      (WittVector.FractionRing.p_ne_zero_of_algebra p k K)
      hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
    (Valuation.nsmul_periodTruncationModule_eq_zero _ hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  map_smul (ExactPeriodSolutions.linearEquivHom hp1 hr f hf hgen b hlift) c x

end EquivAndModule

end ExistenceAndEquiv

/-! ### Concrete checks -/

section Checks

/-- When `dim = 0`, `ExactPeriodSolutions` has a unique (trivial) element. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (weight : Fin 0 → ℕ) (Λhat : Matrix (Fin 0) (Fin 0) v.integer) :
    Unique (ExactPeriodSolutions v p weight Λhat) :=
  { default := ⟨Fin.elim0, fun t => t.elim0⟩
    uniq _ := ExactPeriodSolutions.ext (funext fun t => t.elim0) }

/-- In dimension `1` with weight `0` and `Λhat = 1`, `ExactPeriodSolutions` asks for
`x ^ p = x`. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (x : ExactPeriodSolutions v p (fun _ : Fin 1 => 0) 1) :
    x.val 0 ^ p = x.val 0 := by
  simpa using x.eq 0

/-- In dimension `1` with weight `1` and `Λhat = 1`, `ExactPeriodSolutions` asks for
`x ^ p = -p * x`. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (x : ExactPeriodSolutions v p (fun _ : Fin 1 => 1) 1) :
    x.val 0 ^ p = -(p : v.integer) * x.val 0 := by
  simpa using x.eq 0

/-- Coordinatewise addition of exact solutions need not stay a solution: `1 ^ 3 = 1` in `ℤ`,
while `(1 + 1) ^ 3 = 8 ≠ 2`. This is why the `𝔽_p`-structure on `ExactPeriodSolutions` is
transported from `M ⟶ A(E)` rather than defined coordinatewise. -/
example : (1 : ℤ) ^ 3 = 1 ∧ (1 + 1 : ℤ) ^ 3 ≠ 1 + 1 := by
  decide

/-- Concrete `p = 3` Frobenius matrix invertibility check for `Λ = !![1, 1; 0, 1]` over
`ZMod 3`. -/
example : IsUnit (Matrix.of ![![(1 : ZMod 3), 1], ![0, 1]]).det := by
  simp [Matrix.det_fin_two]

end Checks

end TauCeti.FilteredFrobeniusModule
