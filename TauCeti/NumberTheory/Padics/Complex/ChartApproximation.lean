/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.FixedSubalgebra
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.Padic
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.PadicInt
public import TauCeti.Topology.Algebra.Valued.NormedValued

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.NumberTheory.Padics.Complex.ThetaConst
import TauCeti.RingTheory.Huber.ValuedField
import TauCeti.RingTheory.Perfectoid.Chart.AdicBasis
import TauCeti.RingTheory.Perfectoid.Chart.ShiftedTheta
import TauCeti.RingTheory.Perfectoid.Pair

/-!
# Approximating Galois-fixed elements of the tilt by values on a chart

Let `c` be a chart of `A_inf = W(A♭)` with ring `S` (`TauCeti.Perfectoid.Chart`), and let
`θ_n = θ ∘ φ⁻ⁿ` be the shifted Fontaine maps. Let `j : A → ℂ_p` be an injective ring homomorphism
onto the closed unit ball. Then `j` identifies `A` with the integers of `ℂ_p`, so it is compatible
with the `p`-adic constants and `θ` is surjective. The subrings `j(θ_n(S))` of `ℂ_p` increase with
`n`, consist of elements algebraic over `ℚ_p` (`θ_n(s)` is a polynomial in `θ_n(z)` over the
constants, and `θ_n(z)` is a root of a monic polynomial over the constants), and are saturated for
nonzero `p`-adic integers on the closed unit ball. The Ax–Sen–Tate approximation
`TauCeti.PadicComplex.eventually_exists_norm_sub_lt_of_forall_fixed` then applies to `θ_N([y])` for
any `y ∈ A♭` fixed by the Galois elements fixing `S`, and reading off modulo `p` gives:

* `TauCeti.Perfectoid.Chart.eventually_exists_coeff_eq_of_fixed`: if `y ∈ A♭` is fixed by every
  Galois element whose action on `A_inf` fixes `S` pointwise, then for each `N` and all large
  `n`, the `N`-th component of `y` is the `n`-th component of the reduction modulo `p` of some
  `s ∈ S`.
* `TauCeti.Perfectoid.Chart.eventually_exists_coeff_eq_of_fixed_padicComplex`: the case
  `A = 𝒪[ℂ_p]`, the valuation ring of the norm, with the Galois action of
  `TauCeti.NumberTheory.Padics.Complex.GaloisAction`.

Along the way, the values of `θ_n` on `S` are algebraic over `ℚ_p`
(`TauCeti.Perfectoid.Chart.isIntegral_fontaineThetaShifted`).

This is the approximation input to a frame theorem for period matrices over a chart: the matrix of
a period basis has determinant prime to `p`. It is related to Kisin's construction of the
Breuil–Kisin module attached to a crystalline lattice.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006).

## Provenance

Adapted from `New.Lift.Chart.eventually_exists_coeff_eq_of_fixed`,
`New.Lift.Chart.mem_of_fixed_thetaPhiInvS`, `New.Lift.Chart.exists_thetaPhiInv_eq_of_smul_eq` and
`New.Lift.thetaPhiInv_smul` in `src/Lib/PadicHodge/Kisin/Charts.lean` of
leanprover-community/riemann-hypothesis (https://github.com/leanprover-community/riemann-hypothesis
at commit `bc0e48a9c6`, Apache 2.0, descending from grh-lean, https://github.com/lsernau/grh-lean,
Copyright 2026 Anthropic, PBC). The source works over `O_C` with a fixed Galois action; here `A` is
any `p`-adically complete ring with such a `j` and endomorphisms lifting the action.
-/

public section

open Filter Polynomial
open scoped NormedField Valued

namespace TauCeti.Perfectoid.Chart

section Approximation

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- The `p`-adic integers have preimages in the chart ring under each `θ_n`. -/
private theorem exists_fontaineThetaShifted_eq_padicInt (n : ℕ) (a : ℤ_[p]) :
    ∃ α : c.S, TauCeti.WittVector.fontaineThetaShifted A p n α =
      _root_.WittVector.fontaineTheta A p (TauCeti.WittVector.padicIntHom p (PreTilt A p) a) := by
  have hmem : TauCeti.WittVector.padicIntHom p (PreTilt A p) a ∈ c.S := by
    rw [← TauCeti.WittVector.map_padicIntHom p (frobeniusFixedSubring (PreTilt A p) p f).subtype,
      ← c.seriesMap_C]
    exact c.seriesMap_mem_S _
  refine ⟨c.frobenius^[n] ⟨_, hmem⟩, ?_⟩
  rw [coe_frobenius_iterate_apply, TauCeti.WittVector.fontaineThetaShifted_iterate_frobenius]

variable (j : A →+* ℂ_[p])
  (hj0 : ∀ x : ℤ_[p], j (_root_.WittVector.fontaineTheta A p
    (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x))
include hj0

/-- The values of `θ_n` on a chart ring are algebraic over `ℚ_p` in `ℂ_p`. -/
theorem isIntegral_fontaineThetaShifted [IsDomain (PreTilt A p)] (n : ℕ) (s : c.S) :
    IsIntegral ℚ_[p] (j (TauCeti.WittVector.fontaineThetaShifted A p n s)) := by
  have := j.charZero
  have hpA : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let T := integralClosure ℚ_[p] ℂ_[p]
  have hC (a : _root_.WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
      j (TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C a))) ∈ T := by
    obtain ⟨b, hb⟩ := c.exists_fontaineThetaShifted_seriesMap_C_eq n a
    obtain ⟨y, hy⟩ := exists_algebraMap_eq_thetaConst c.f_ne_zero j hj0 b
    rw [hb, ← hy]
    exact (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) y).map
      (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])
  have hz : j (TauCeti.WittVector.fontaineThetaShifted A p n c.z) ∈ T := by
    obtain ⟨w, hw⟩ := c.exists_fontaineThetaShifted_eq_sum hpA n (⟨c.z, c.z_mem_S⟩ ^ (p ^ n * c.e))
    set x := j (TauCeti.WittVector.fontaineThetaShifted A p n c.z)
    let P : T[X] := X ^ (p ^ n * c.e) -
      ∑ i : Fin (p ^ n * c.e), Polynomial.C (⟨_, hC (w i)⟩ : T) * X ^ (i : ℕ)
    have hx : IsIntegral T x := ⟨P, Polynomial.monic_X_pow_sub (Polynomial.degree_sum_fin_lt _),
      by
        have h := congrArg j hw
        simp only [Subring.coe_pow, map_pow, map_sum, map_mul] at h
        rw [← Polynomial.aeval_def]
        simp only [P, map_sub, map_sum, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
          sub_eq_zero]
        exact h⟩
    exact isIntegral_trans x hx
  obtain ⟨w, hw⟩ := c.exists_fontaineThetaShifted_eq_sum hpA n s
  have : j (TauCeti.WittVector.fontaineThetaShifted A p n s) ∈ T := by
    rw [hw, map_sum]
    exact Subalgebra.sum_mem _ fun i _ ↦ by
      rw [map_mul, map_pow]
      exact Subalgebra.mul_mem _ (hC (w i)) (Subalgebra.pow_mem _ hz _)
  exact this

/-- The subrings `j(θ_n(S))` of `ℂ_p` are saturated for nonzero `p`-adic integers on the closed
unit ball. -/
private theorem mem_map_fontaineThetaShifted_of_mul_mem [IsDomain (PreTilt A p)]
    (hj : Function.Injective j)
    (hθ : Function.Surjective (_root_.WittVector.fontaineTheta A p))
    (hjs : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a, j a = z) (n : ℕ) {a : ℤ_[p]} (ha : a ≠ 0) {z : ℂ_[p]}
    (hz : ‖z‖ ≤ 1)
    (hmem : algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) * z ∈
      c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n))) :
    z ∈ c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n)) := by
  have := j.charZero
  obtain ⟨s, hs, hsz⟩ := Subring.mem_map.mp hmem
  obtain ⟨w, rfl⟩ := hjs z hz
  obtain ⟨α, hα⟩ := c.exists_fontaineThetaShifted_eq_padicInt n a
  replace hα : j (TauCeti.WittVector.fontaineThetaShifted A p n α) =
      algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) := by rw [hα, hj0]
  have hdvd : TauCeti.WittVector.fontaineThetaShifted A p n α ∣
      TauCeti.WittVector.fontaineThetaShifted A p n
        ((⟨s, hs⟩ : c.S) : _root_.WittVector p (PreTilt A p)) :=
    ⟨w, hj (by rw [map_mul, hα]; exact hsz)⟩
  have hϖ := c.uniformizer_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨s', hk⟩ := c.exists_frobE_dvd_sub_of_dvd hθ n (c.coord₀ hϖ) α _ hdvd
  rw [c.coord₀_coe hϖ] at hk
  have h := c.fontaineThetaShifted_eq_of_frobE_dvd_sub hk
  simp only [MulMemClass.coe_mul, map_mul] at h
  have ha' : algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] a) ≠ 0 := by
    simpa using ha
  refine Subring.mem_map.mpr ⟨s', s'.property, mul_left_cancel₀ ha' ?_⟩
  rw [← hsz]
  simp only [RingHom.comp_apply]
  rw [h, map_mul, hα]

omit hj0 in
/-- The approximation theorem with the hypotheses `hθ`, `hj0` and `IsDomain (PreTilt A p)`, which
`eventually_exists_coeff_eq_of_fixed` derives from the others. -/
private theorem eventually_exists_coeff_eq_of_fixed_aux [IsDomain (PreTilt A p)]
    (hj0 : ∀ x : ℤ_[p], j (_root_.WittVector.fontaineTheta A p
      (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)) =
        algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x))
    (hj : Function.Injective j)
    (hθ : Function.Surjective (_root_.WittVector.fontaineTheta A p))
    (hjn : ∀ a, ‖j a‖ ≤ 1) (hjs : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a, j a = z)
    (τ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → A →+* A) (hτ : ∀ g a, j (τ g a) = g • j a)
    {y : PreTilt A p}
    (hy : ∀ g, (∀ s ∈ c.S, _root_.WittVector.map (PreTilt.map p (τ g)) s = s) →
      PreTilt.map p (τ g) y = y)
    (N : ℕ) :
    ∀ᶠ n in atTop, ∃ s : c.S, PreTilt.coeff N y = PreTilt.coeff n
      (_root_.WittVector.constantCoeff (s : _root_.WittVector p (PreTilt A p))) := by
  have := j.charZero
  have : IsDomain A := hj.isDomain j
  have hp0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpA : (p : A) ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hmono : Monotone fun n ↦
      c.S.map (j.comp (TauCeti.WittVector.fontaineThetaShifted A p n)) :=
    monotone_nat_of_le_succ fun n x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hx
      exact Subring.mem_map.mpr ⟨_root_.WittVector.frobenius s, c.frobenius_mem_S hs, by
        simp [TauCeti.WittVector.fontaineThetaShifted_succ_frobenius]⟩
  set t := j (TauCeti.WittVector.fontaineThetaShifted A p N (_root_.WittVector.teichmuller p y))
  have hpos : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr hp0
  filter_upwards [PadicComplex.eventually_exists_norm_sub_lt_of_forall_fixed (R := ℤ_[p]) hmono
    (fun n x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hx
      exact c.isIntegral_fontaineThetaShifted j hj0 n ⟨s, hs⟩)
    (fun r ↦ ⟨0, by
      obtain ⟨α, hα⟩ := c.exists_fontaineThetaShifted_eq_padicInt 0 r
      exact Subring.mem_map.mpr ⟨α, α.property, by
        rw [RingHom.comp_apply, hα, hj0]⟩⟩)
    (fun n _ ha _ hz hmem ↦ c.mem_map_fontaineThetaShifted_of_mul_mem j hj0 hj hθ hjs n ha hz hmem)
    (hjn _ : ‖t‖ ≤ 1) (fun g hg ↦ by
      rw [← hτ, ← TauCeti.WittVector.fontaineThetaShifted_map, _root_.WittVector.map_teichmuller,
        hy g fun s hs ↦ (TauCeti.WittVector.map_eq_self_iff_forall_fontaineThetaShifted hpA _ s).mpr
          fun n ↦ hj (by rw [hτ]; exact hg n _ (Subring.mem_map.mpr ⟨s, hs, rfl⟩))])
    hpos] with n ⟨b, hb, hbt⟩
  obtain ⟨s, hs, rfl⟩ := Subring.mem_map.mp hb
  obtain ⟨w, hw⟩ := hjs ((t - j (TauCeti.WittVector.fontaineThetaShifted A p n s)) / p) (by
    rw [norm_div, div_le_one hpos]
    exact hbt.le)
  have hdiv : TauCeti.WittVector.fontaineThetaShifted A p N (_root_.WittVector.teichmuller p y) -
      TauCeti.WittVector.fontaineThetaShifted A p n s = p * w := hj (by
    rw [map_sub, map_mul, map_natCast, hw, mul_div_cancel₀ _ hp0])
  refine ⟨⟨s, hs⟩, ?_⟩
  have h1 := TauCeti.WittVector.mk_fontaineThetaShifted_eq_coeff N
    (_root_.WittVector.teichmuller p y)
  have h2 := TauCeti.WittVector.mk_fontaineThetaShifted_eq_coeff n s
  rw [_root_.WittVector.teichmuller_coeff_zero] at h1
  rw [← h1, _root_.WittVector.constantCoeff_apply, ← h2, Ideal.Quotient.eq,
    Ideal.mem_span_singleton]
  exact ⟨w, hdiv⟩

omit hj0

attribute [local instance high] NormedField.toValued in
/-- **Approximation of Galois-fixed elements of the tilt by values on a chart.** Let `j : A → ℂ_p`
be an injective ring homomorphism onto the closed unit ball, and let `τ g` be ring endomorphisms of
`A` lifting the Galois action on `ℂ_p`. If `y ∈ A♭` is fixed by every `τ g` whose Witt vector map
fixes the chart ring `S` pointwise, then for each `N` and all large `n`, the `N`-th component of
`y` is the `n`-th component of the reduction of some `s ∈ S`. -/
theorem eventually_exists_coeff_eq_of_fixed (hj : Function.Injective j)
    (hjn : ∀ a, ‖j a‖ ≤ 1) (hjs : ∀ z : ℂ_[p], ‖z‖ ≤ 1 → ∃ a, j a = z)
    (τ : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → A →+* A) (hτ : ∀ g a, j (τ g a) = g • j a)
    {y : PreTilt A p}
    (hy : ∀ g, (∀ s ∈ c.S, _root_.WittVector.map (PreTilt.map p (τ g)) s = s) →
      PreTilt.map p (τ g) y = y)
    (N : ℕ) :
    ∀ᶠ n in atTop, ∃ s : c.S, PreTilt.coeff N y = PreTilt.coeff n
      (_root_.WittVector.constantCoeff (s : _root_.WittVector p (PreTilt A p))) := by
  -- `j` is an isomorphism `e` of `A` onto `𝓞_ℂ_[p]`, along which the other hypotheses transport.
  let e : A ≃+* 𝓞_ℂ_[p] := RingEquiv.ofBijective
    (j.codRestrict 𝓞_ℂ_[p] fun a ↦ PadicComplexInt.mem_iff_norm_le_one.mpr (hjn a))
    ⟨fun a b h ↦ hj (congrArg Subtype.val h), fun z ↦
      let ⟨a, ha⟩ := hjs z (PadicComplexInt.mem_iff_norm_le_one.mp z.property)
      ⟨a, Subtype.ext ha⟩⟩
  have he (a : A) : (e a : ℂ_[p]) = j a := rfl
  have : IsDomain (PreTilt A p) :=
    Function.Injective.isDomain (PreTilt.mapEquiv p e).toRingHom (PreTilt.mapEquiv p e).injective
  have hj0 (x : ℤ_[p]) : j (_root_.WittVector.fontaineTheta A p
      (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)) =
        algebraMap ℚ_[p] ℂ_[p] (algebraMap ℤ_[p] ℚ_[p] x) := by
    have h := _root_.WittVector.theta_natural (p := p) (e : A →+* 𝓞_ℂ_[p])
      (TauCeti.WittVector.padicIntHom p (PreTilt A p) x)
    rw [TauCeti.WittVector.map_padicIntHom,
      PadicComplexInt.fontaineTheta_padicIntHom_eq_integralCoefficientMap] at h
    rw [← he, show e _ = _ from h.symm]
    exact PadicComplex.integralCoefficientMap_coe p x
  -- `θ` is surjective for `𝒪[ℂ_p]`, which is integral perfectoid, and so for `A`.
  have hθ : Function.Surjective (_root_.WittVector.fontaineTheta A p) := by
    have := (TauCeti.Huber.isRingOfIntegralElements_integer ℂ_[p]).isIntegralPerfectoid (p := p)
    let e' : A ≃+* 𝒪[ℂ_[p]] := e.trans (PadicComplexInt.integerEquiv p)
    intro a
    obtain ⟨w, hw⟩ := IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := 𝒪[ℂ_[p]]) (e' a)
    refine ⟨_root_.WittVector.map (PreTilt.map p (e'.symm : 𝒪[ℂ_[p]] →+* A)) w, ?_⟩
    rw [_root_.WittVector.theta_natural, hw]
    exact e'.symm_apply_apply a
  exact c.eventually_exists_coeff_eq_of_fixed_aux j hj0 hj hθ hjn hjs τ hτ hy N

end Approximation

section PadicComplex

attribute [local instance high] NormedField.toValued

variable {p : ℕ} [Fact p.Prime]

/-- **Approximation over `ℂ_p`.** Let `c` be a chart of `𝒪[ℂ_p]` and let `y ∈ 𝒪[ℂ_p]♭` be fixed
by every `g ∈ Gal(PadicAlgCl p / ℚ_p)` whose action on `A_inf` fixes the chart ring `S`
pointwise. Then for each `N` and all large `n`, the `N`-th component of `y` is the `n`-th
component of the reduction of some `s ∈ S`. -/
theorem eventually_exists_coeff_eq_of_fixed_padicComplex {f : ℕ} (c : Chart p 𝒪[ℂ_[p]] f)
    {y : PreTilt 𝒪[ℂ_[p]] p}
    (hy : ∀ g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p,
      (∀ s ∈ c.S, _root_.WittVector.map
        (PreTilt.map p (MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g)) s = s) →
      PreTilt.map p (MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g) y = y)
    (N : ℕ) :
    ∀ᶠ n in atTop, ∃ s : c.S, PreTilt.coeff N y = PreTilt.coeff n
      (_root_.WittVector.constantCoeff (s : _root_.WittVector p (PreTilt 𝒪[ℂ_[p]] p))) := by
  set e := PadicComplexInt.integerEquiv p
  refine c.eventually_exists_coeff_eq_of_fixed (𝒪[ℂ_[p]]).subtype Subtype.val_injective
    (fun a ↦ ?_) (fun z hz ↦ ?_) (fun g ↦ MulSemiringAction.toRingHom _ 𝒪[ℂ_[p]] g)
    (fun g a ↦ ?_) hy N
  · obtain ⟨b, rfl⟩ := e.surjective a
    rw [Subring.subtype_apply, PadicComplexInt.coe_integerEquiv]
    exact PadicComplexInt.mem_iff_norm_le_one.mp b.property
  · exact ⟨e ⟨z, PadicComplexInt.mem_iff_norm_le_one.mpr hz⟩, PadicComplexInt.coe_integerEquiv _ _⟩
  · obtain ⟨b, rfl⟩ := e.surjective a
    simp only [Subring.subtype_apply, MulSemiringAction.toRingHom_apply]
    rw [← PadicComplexInt.integerEquiv_smul, PadicComplexInt.coe_integerEquiv,
      PadicComplexInt.coe_integerEquiv, TauCeti.PadicComplexInt.smul_eq_galoisEquiv,
      TauCeti.PadicComplexInt.galoisEquiv_apply_coe]

end PadicComplex

end TauCeti.Perfectoid.Chart
