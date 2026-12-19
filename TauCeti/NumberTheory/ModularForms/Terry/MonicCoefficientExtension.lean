/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm
public import TauCeti.NumberTheory.ModularForms.BoundedAtCusp

/-!
# Holomorphic extension of monic MCDE coefficients

This file glues `h / W` across the zero set of `W` from holomorphic local divisibility data
expressed by `LocalDivisorExtension`. It proves holomorphy and uniqueness of the glued quotient
and its covariance after cancelling a common multiplier.

For monic differential equations, it cancels the leading factor `W` from a cofactor identity on
the regular locus and extends the resulting annihilation identity across the zeros of `W`. It also
defines the coefficient weight `2 * (s - l)` and packages a finite family of weak coefficients
with independent cusp bounds as native `ModularForm`s.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458v1, Lemma 2.2(b), pp. 7–8, equation (16), and p. 21.
-/

public section

open Filter Function Set Topology
open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm Topology

namespace TauCeti
namespace MonicCoefficientExtension

/-- A holomorphic local factor witnessing `h = W * q` near `z`. -/
structure LocalDivisorExtension (D : Set ℂ) (W h : ℂ → ℂ) (z : ℂ) where
  /-- An open neighborhood of `z`, contained in `D`, on which the local factor is defined. -/
  carrier : Set ℂ
  isOpen_carrier : IsOpen carrier
  mem_carrier : z ∈ carrier
  carrier_subset : carrier ⊆ D
  /-- The holomorphic local factor `q` satisfying `W * q = h` on `carrier`. -/
  quotient : ℂ → ℂ
  analyticOnNhd_quotient : AnalyticOnNhd ℂ quotient carrier
  mul_eq : ∀ x ∈ carrier, W x * quotient x = h x

namespace LocalDivisorExtension

/-- Two local factors agree at every common point at which the nonzero locus of `W` is dense. -/
theorem eq_at {D : Set ℂ} {W h : ℂ → ℂ} {z z₁ z₂ : ℂ}
    (L₁ : LocalDivisorExtension D W h z₁) (L₂ : LocalDivisorExtension D W h z₂)
    (hz₁ : z ∈ L₁.carrier) (hz₂ : z ∈ L₂.carrier)
    (hfreq : ∃ᶠ x in 𝓝 z, W x ≠ 0) : L₁.quotient z = L₂.quotient z := by
  have h₁ := (L₁.analyticOnNhd_quotient z hz₁).continuousAt.tendsto
  have h₂ := (L₂.analyticOnNhd_quotient z hz₂).continuousAt.tendsto
  have hL₁ : ∀ᶠ x in 𝓝 z, x ∈ L₁.carrier := L₁.isOpen_carrier.mem_nhds hz₁
  have hL₂ : ∀ᶠ x in 𝓝 z, x ∈ L₂.carrier := L₂.isOpen_carrier.mem_nhds hz₂
  have heq : ∃ᶠ x in 𝓝 z, L₁.quotient x = L₂.quotient x :=
    (hfreq.and_eventually <| hL₁.and hL₂).mono <| by
      rintro x ⟨hx, hx₁, hx₂⟩
      apply mul_left_cancel₀ hx
      rw [L₁.mul_eq x hx₁, L₂.mul_eq x hx₂]
  exact tendsto_nhds_unique_of_frequently_eq h₁ h₂ heq

end LocalDivisorExtension

/-- The nonzero locus of a nonzero analytic function is dense in a preconnected domain. -/
theorem frequently_ne_zero_of_analyticOnNhd {D : Set ℂ} {W : ℂ → ℂ}
    (hW : AnalyticOnNhd ℂ W D) (hD : IsPreconnected D)
    (hne : ∃ z ∈ D, W z ≠ 0) {z : ℂ} (hz : z ∈ D) :
    ∃ᶠ x in 𝓝 z, W x ≠ 0 := by
  by_contra hfreq
  rw [not_frequently] at hfreq
  have hzero : W =ᶠ[𝓝 z] 0 := hfreq.mono fun x hx ↦ by simpa using hx
  have hall := hW.eqOn_zero_of_preconnected_of_eventuallyEq_zero hD hz hzero
  obtain ⟨w, hwD, hw⟩ := hne
  exact hw (hall hwD)

/-- The quotient using the supplied local factor at a zero and ordinary division elsewhere. -/
noncomputable def gluedQuotient (D : Set ℂ) (W h : ℂ → ℂ)
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z) : ℂ → ℂ := by
  classical
  exact fun z ↦ if hzD : z ∈ D then
      if hWz : W z = 0 then (ext z hzD hWz).quotient z else h z / W z
    else 0

/-- Near a zero, the glued quotient is the specified local holomorphic factor. -/
theorem gluedQuotient_eventuallyEq_local {D : Set ℂ} {W h : ℂ → ℂ}
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z)
    (hdense : ∀ z ∈ D, ∃ᶠ x in 𝓝 z, W x ≠ 0) {z : ℂ} (hzD : z ∈ D)
    (hWz : W z = 0) :
    gluedQuotient D W h ext =ᶠ[𝓝 z] (ext z hzD hWz).quotient := by
  let L := ext z hzD hWz
  filter_upwards [L.isOpen_carrier.mem_nhds L.mem_carrier] with y hy
  change gluedQuotient D W h ext y = L.quotient y
  have hyD : y ∈ D := L.carrier_subset hy
  by_cases hWy : W y = 0
  · let M := ext y hyD hWy
    have heq := LocalDivisorExtension.eq_at L M hy M.mem_carrier (hdense y hyD)
    simpa [gluedQuotient, hyD, hWy, L, M] using heq.symm
  · have hdiv : h y / W y = L.quotient y := by
      apply (div_eq_iff hWy).2
      simpa [mul_comm] using (L.mul_eq y hy).symm
    simp [gluedQuotient, hyD, hWy, hdiv]

/-- On the regular locus, the glued function is the ordinary quotient. -/
theorem gluedQuotient_eq_div {D : Set ℂ} {W h : ℂ → ℂ}
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z)
    {z : ℂ} (hzD : z ∈ D) (hWz : W z ≠ 0) :
    gluedQuotient D W h ext z = h z / W z := by
  simp [gluedQuotient, hzD, hWz]

/-- Local divisibility at every zero glues the regular quotient to a holomorphic function. -/
theorem analyticOnNhd_gluedQuotient {D : Set ℂ} {W h : ℂ → ℂ}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hW : AnalyticOnNhd ℂ W D) (hh : AnalyticOnNhd ℂ h D)
    (hWne : ∃ z ∈ D, W z ≠ 0)
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z) :
    AnalyticOnNhd ℂ (gluedQuotient D W h ext) D := by
  intro z hzD
  have hdense : ∀ y ∈ D, ∃ᶠ x in 𝓝 y, W x ≠ 0 :=
    fun y hy ↦ frequently_ne_zero_of_analyticOnNhd hW hDconn hWne hy
  by_cases hWz : W z = 0
  · let L := ext z hzD hWz
    exact (L.analyticOnNhd_quotient z L.mem_carrier).congr
      (gluedQuotient_eventuallyEq_local ext hdense hzD hWz).symm
  · have hW_ne : ∀ᶠ y in 𝓝 z, W y ≠ 0 :=
      hW z hzD |>.continuousAt (isOpen_compl_singleton.mem_nhds hWz)
    have heq : gluedQuotient D W h ext =ᶠ[𝓝 z] fun y ↦ h y / W y := by
      filter_upwards [hDopen.mem_nhds hzD, hW_ne] with y hyD hWy
      exact gluedQuotient_eq_div ext hyD hWy
    exact ((hh z hzD).div (hW z hzD) hWz).congr heq.symm

/-- The glued function really divides `h` by `W` on the whole domain. -/
theorem mul_gluedQuotient_eq {D : Set ℂ} {W h : ℂ → ℂ}
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z)
    {z : ℂ} (hzD : z ∈ D) : W z * gluedQuotient D W h ext z = h z := by
  by_cases hWz : W z = 0
  · let L := ext z hzD hWz
    have hlocal := L.mul_eq z L.mem_carrier
    simpa [gluedQuotient, hzD, hWz, L] using hlocal
  · rw [gluedQuotient_eq_div ext hzD hWz, mul_div_cancel₀ _ hWz]

/-- The holomorphic extension of `h / W` is unique. -/
theorem eq_gluedQuotient_of_mul_eq {D : Set ℂ} {W h b : ℂ → ℂ}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D) (hW : AnalyticOnNhd ℂ W D)
    (hWne : ∃ z ∈ D, W z ≠ 0) (hb : AnalyticOnNhd ℂ b D)
    (hdiv : ∀ z ∈ D, W z * b z = h z)
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z)
    (hglue : AnalyticOnNhd ℂ (gluedQuotient D W h ext) D) :
    EqOn b (gluedQuotient D W h ext) D := by
  obtain ⟨z, hzD, hWz⟩ := hWne
  apply hb.eqOn_of_preconnected_of_eventuallyEq hglue hDconn hzD
  filter_upwards [hDopen.mem_nhds hzD, (hW z hzD).continuousAt
    (isOpen_compl_singleton.mem_nhds hWz)] with y hyD hWy
  exact mul_left_cancel₀ hWy <| (hdiv y hyD).trans (mul_gluedQuotient_eq ext hyD).symm

/-- If `W (φ z) = a z * W z` and `h (φ z) = a z * m z * h z` on `D`, then the glued quotient
satisfies `gluedQuotient D W h ext (φ z) = m z * gluedQuotient D W h ext z` throughout `D`. -/
theorem gluedQuotient_covariant {D : Set ℂ} {W h a m φ : ℂ → ℂ}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hW : AnalyticOnNhd ℂ W D) (hWne : ∃ z ∈ D, W z ≠ 0)
    (ext : ∀ z, z ∈ D → W z = 0 → LocalDivisorExtension D W h z)
    (hb : ContinuousOn (gluedQuotient D W h ext) D)
    (hφ : ContinuousOn φ D) (hm : ContinuousOn m D)
    (hφD : MapsTo φ D D) (ha : ∀ z ∈ D, a z ≠ 0)
    (hWcov : ∀ z ∈ D, W (φ z) = a z * W z)
    (hhcov : ∀ z ∈ D, h (φ z) = a z * m z * h z) :
    ∀ z ∈ D, gluedQuotient D W h ext (φ z) = m z * gluedQuotient D W h ext z := by
  intro z hzD
  let b := gluedQuotient D W h ext
  have hD_z : D ∈ 𝓝 z := hDopen.mem_nhds hzD
  have hD_φz : D ∈ 𝓝 (φ z) := hDopen.mem_nhds (hφD hzD)
  have hleft :=
    ((hb (φ z) (hφD hzD)).continuousAt hD_φz |>.comp
      ((hφ z hzD).continuousAt hD_z)).tendsto
  have hright :=
    ((hm z hzD).continuousAt hD_z |>.mul ((hb z hzD).continuousAt hD_z)).tendsto
  apply tendsto_nhds_unique_of_frequently_eq hleft hright
  exact ((frequently_ne_zero_of_analyticOnNhd hW hDconn hWne hzD).and_eventually
    (hDopen.mem_nhds hzD)).mono fun x ⟨hWx, hxD⟩ ↦ by
    change b (φ x) = m x * b x
    have hWφ : W (φ x) ≠ 0 := by rw [hWcov x hxD]; exact mul_ne_zero (ha x hxD) hWx
    rw [show b (φ x) = h (φ x) / W (φ x) by
        exact gluedQuotient_eq_div ext (hφD hxD) hWφ,
      show b x = h x / W x by exact gluedQuotient_eq_div ext hxD hWx,
      hhcov x hxD, hWcov x hxD]
    field_simp [ha x hxD, hWx]

/-- A cofactor identity whose leading coefficient is `W` becomes monic wherever `W ≠ 0`. -/
theorem monic_annihilation_on_regular {X I : Type*} {s : ℕ}
    (W : X → ℂ) (b : Fin s → X → ℂ) (jet : Fin (s + 1) → I → X → ℂ)
    (hcofactor : ∀ i z,
      W z * jet (Fin.last s) i z +
        ∑ l : Fin s, (W z * b l z) * jet l.castSucc i z = 0)
    (i : I) {z : X} (hWz : W z ≠ 0) :
    jet (Fin.last s) i z + ∑ l : Fin s, b l z * jet l.castSucc i z = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hWz
  rw [mul_add, Finset.mul_sum]
  simpa only [mul_assoc] using hcofactor i z

/-- The value of the monic scalar operator on one component jet. -/
def monicOperatorValue {X I : Type*} {s : ℕ} (b : Fin s → X → ℂ)
    (jet : Fin (s + 1) → I → X → ℂ) (i : I) (z : X) : ℂ :=
  jet (Fin.last s) i z + ∑ l : Fin s, b l z * jet l.castSucc i z

/-- An analytic identity valid on the regular locus of a nonzero analytic denominator extends
across the cancellation locus. -/
theorem analytic_identity_of_eq_zero_on_regular {D : Set ℂ} {W L : ℂ → ℂ}
    (hDopen : IsOpen D) (hDconn : IsPreconnected D) (hW : AnalyticOnNhd ℂ W D)
    (hWne : ∃ z ∈ D, W z ≠ 0) (hL : AnalyticOnNhd ℂ L D)
    (hregular : ∀ z ∈ D, W z ≠ 0 → L z = 0) : EqOn L 0 D := by
  obtain ⟨z, hzD, hWz⟩ := hWne
  apply hL.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDconn hzD
  filter_upwards [hDopen.mem_nhds hzD, hW z hzD |>.continuousAt
    (isOpen_compl_singleton.mem_nhds hWz)] with y hyD hWy
  exact hregular y hyD hWy

/-- The cofactor identity gives exact monic annihilation on the regular locus, and analyticity
of the cancelled operator extends it across every zero of `W`. -/
theorem monic_annihilation_on_domain {I : Type*} {s : ℕ} {D : Set ℂ}
    (W : ℂ → ℂ) (b : Fin s → ℂ → ℂ) (jet : Fin (s + 1) → I → ℂ → ℂ)
    (hDopen : IsOpen D) (hDconn : IsPreconnected D)
    (hW : AnalyticOnNhd ℂ W D) (hWne : ∃ z ∈ D, W z ≠ 0)
    (hcofactor : ∀ i z,
      W z * jet (Fin.last s) i z +
        ∑ l : Fin s, (W z * b l z) * jet l.castSucc i z = 0)
    (han : ∀ i, AnalyticOnNhd ℂ (monicOperatorValue b jet i) D) :
    ∀ i, EqOn (monicOperatorValue b jet i) 0 D := by
  intro i
  apply analytic_identity_of_eq_zero_on_regular hDopen hDconn hW hWne (han i)
  intro z _ hWz
  exact monic_annihilation_on_regular W b jet hcofactor i hWz

/-- The scalar weight of the `l`-th coefficient in an order-`s` monic equation. -/
def coefficientWeight (s : ℕ) (l : Fin s) : ℤ := 2 * ((s : ℤ) - (l : ℕ))

/-- A finite family of holomorphic scalar coefficients of weights `2 * (s - l)`, with the
separate all-cusp bounds, gives native modular-form coefficients in exactly those weights. -/
theorem exists_modularForm_coefficients {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {s : ℕ}
    (b : Fin s → ℍ → ℂ)
    (hweak : ∀ l, IsWeakForm Γ (coefficientWeight s l) (b l))
    (hcusp : ∀ l (g : SL(2, ℤ)), IsBoundedAtImInfty (b l ∣[coefficientWeight s l] g)) :
    ∀ l, ∃ B : ModularForm Γ (coefficientWeight s l), ⇑B = b l := by
  intro l
  exact exists_modularForm_coe_eq_iff.mpr ⟨hweak l, hcusp l⟩

end MonicCoefficientExtension
end TauCeti
