/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.CuspDivisor
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Reference.Divisor
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Invertible
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.NumberTheory.ModularForms.BoundedAtCusp

/-!
# Automorphy sections of odd weight

Let `Γ ≤ PSL(2, ℝ)` be discrete with compact compactified quotient `X(Γ)`, let `Γ' ≤ SL(2, ℝ)` be
a subgroup with image `Γ`, and let `ω` be a `1`-form on `X(Γ)`, meromorphic and of finite order
everywhere, with `π^* ω = f(τ) dτ` on `ℍ`. For odd `k` a meromorphic reference
section `r` of weight `k` identifies the global sections of weight `k` with the global sections of
`𝒪(D_k)`, for `D_k = ⌊(div ψ + D_{2 k}) / 2⌋`, where `ψ` is the descent of `r ^ 2 / f ^ k`
(`Subgroup.CompactifiedQuotient.IsMeromorphicReference.automorphySectionsEquivDivisorSections`).
This file computes the parity of `s = div ψ + D_{2 k}`, and from it the degree of `D_k`, the
sections vanishing at the cusps, and a canonical divisor in weight one.

* At an orbit of `ℍ` whose stabilizer has order `e`, the pullback of `ψ` is `r ^ 2 / f ^ k` and
  `f` has order `e ord ω + e - 1`, so `e (ord ψ + k ord ω) + k (e - 1)` is twice the order of `r`.
  In odd weight `r ≠ 0` forces `-1 ∉ Γ'`, so `e` is odd
  (`Subgroup.odd_card_stabilizer_of_le_map_of_neg_one_notMem`), and `s` has the parity of the
  floor correction `⌊k (e - 1) / e⌋`. So it has in even weight, where `ψ` is the square of the
  descent of `r / f ^ (k / 2)`.
* At a cusp, `s` is the order at `q = 0` of the coefficient of `r ^ 2` in the frame of weight
  `2 k`, which is `q ^ ρ` times the square of the coefficient of `r` in the frame of weight `k`
  and exponent `ρ`; here `ρ = 0` at a regular cusp and `ρ = 1` at an irregular one
  (`Subgroup.CuspOrbit.IsRegular`). Hence `s` is even exactly at the regular cusps.

So `2 D_k = div ψ + k div ω + 2 Σ_x ⌊⌊k δ(x)⌋ / 2⌋ [x] + C_reg` for the divisor `C_reg` of the
regular cusps (`Subgroup.CompactifiedQuotient.regularCuspDivisor`), and
`2 deg D_k = k (2 g - 2) + (k - 1) ε∞ + c_reg + 2 Σ_e ⌊⌊k (e - 1) / e⌋ / 2⌋`, summed over the
elliptic orbits. A global section vanishes at a cusp exactly when its square
does (`OnePoint.isZeroAt_mul_self_iff`); at an irregular cusp this always holds, and at a regular
cusp it says that `F / r` has order at least `1 - D_k`. So the global sections vanishing at the
cusps are the global sections of `𝒪(D_k - C_reg)`. In weight one, `2 D_1 - C_reg = div ψ + div ω`
is a canonical divisor.

## Main results

* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.two_mul_degree_referenceDivisor`: the
  degree of `D_k`.
* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.forall_isZeroAt_iff`: the global sections
  vanishing at the cusps go to the global sections of `𝒪(D_k - C_reg)`.
* `Subgroup.CompactifiedQuotient.IsMeromorphicReference.isCanonicalDivisor_two_nsmul_sub`: in
  weight one, `2 D_1 - C_reg` is canonical.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §§3.6 and 3.8, with the author errata for pp. 74–75 and 90.
-/

public noncomputable section

open Filter Function Metric MulAction Set TauCeti UpperHalfPlane
open scoped MatrixGroups ModularForm Topology
open TauCeti.RiemannSurface
open TauCeti.AlgebraicGeometry (WeilDivisor)

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} {Γ' : _root_.Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
  [CompactSpace Γ.CompactifiedQuotient]

-- a compact `X(Γ)` has finitely many cusps, so its regular cusp divisor is defined
attribute [local instance] finite_cuspOrbit

/-! ### The parity of `div ψ + D_{2 k}` -/

namespace IsMeromorphicReference

variable {k : ℕ} {V : TopologicalSpace.Opens Γ.CompactifiedQuotient} {r : ℍ → ℂ}
  (ω : OneForm Γ.CompactifiedQuotient)
  (hΓ : Γ'.map (QuotientGroup.mk' (_root_.Subgroup.center SL(2, ℝ))) = Γ)
  (hω : ∀ x, ω.MeromorphicAt x) (hω₀ : ∀ x, ω.order x ≠ ⊤)
  (hr : IsMeromorphicReference Γ' k V r)

/-- **The orders at an orbit of `ℍ`.** At `x = [τ]`, where the stabilizer of `τ` has order `e`,
`e (ord_x ψ + k ord_x ω) + k (e - 1)` is twice the order of `r` at `τ`: the pullback of `ψ` is
`r ^ 2 / f ^ k`, and `f` has order `e ord_x ω + e - 1` at `τ`. -/
theorem exists_card_stabilizer_mul_add_eq_two_mul (τ : ℍ) :
    ∃ a : ℤ, (Nat.card (stabilizer Γ τ) : ℤ) *
        (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofQuotient (Quotient.mk _ τ)) +
          k * ω.divisor (ofQuotient (Quotient.mk _ τ))) +
        k * ((Nat.card (stabilizer Γ τ) : ℤ) - 1) = 2 * a := by
  have h := congrArg (MeromorphicFunction.order τ) (hr.comap_referenceFunction_mul ω hΓ hω hω₀)
  have hd := OneForm.coe_coeff_divisor hω (hω₀ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
  rw [WeilDivisor.coeff] at hd
  rw [AddValuation.map_mul, AddValuation.map_mul, order_compactifiedQuotientUpperHalfPlaneComap,
    ← hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀, order_pullbackCoeffPow, ← hd] at h
  generalize MeromorphicFunction.order τ (MeromorphicFunction.ofMeromorphic hr.meromorphicAt) = a
    at h
  induction a with
  | top => norm_cast at h
  | coe a =>
    refine ⟨a, ?_⟩
    norm_cast at h
    rw [Int.subNatNat_eq_coe, nsmul_eq_mul] at h
    linear_combination h

/-- **In even weight `div ψ` is even**: for `k = 2 l`, `ψ` is the square of the descent `φ` of
`r / f ^ l`, since the pullback of `φ` times `f ^ l` is `r` and that of `ψ` times `f ^ (2 l)` is
`r ^ 2`. -/
theorem even_referenceFunctionDivisor (hk : Even k) (x : Γ.CompactifiedQuotient) :
    Even (hr.referenceFunctionDivisor ω hΓ hω hω₀ x) := by
  obtain ⟨l, rfl⟩ := hk
  have hl : IsAutomorphySection Γ' (2 * (l : ℤ)) (V : Set Γ.CompactifiedQuotient) r := by
    simpa [two_mul] using hr.isAutomorphySection
  have hφ := comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ hr.ofCusp_mem hl hr.meromorphicAt
  set φ := MeromorphicFunction.ofMeromorphic
    (meromorphicAt_descend_div ω hΓ hω hr.ofCusp_mem hl hr.meromorphicAt)
  have hpow : pullbackCoeffPow ω hω (l + l) = pullbackCoeffPow ω hω l ^ 2 := by
    rw [pullbackCoeffPow_add, sq]
  -- `(ψ ∘ π) f ^ (2 l) = r ^ 2 = (φ ^ 2 ∘ π) f ^ (2 l)`, and `f ^ (2 l) ≠ 0`
  have h2 : compactifiedQuotientUpperHalfPlaneComap Γ (hr.referenceFunction ω hΓ hω) *
      pullbackCoeffPow ω hω (l + l) =
        compactifiedQuotientUpperHalfPlaneComap Γ (φ ^ 2) * pullbackCoeffPow ω hω (l + l) := by
    rw [hr.comap_referenceFunction_mul ω hΓ hω hω₀, map_pow, hpow, ← hφ]
    ring
  have hψ : hr.referenceFunction ω hΓ hω = φ ^ 2 :=
    (compactifiedQuotientUpperHalfPlaneComap Γ).toRingHom.injective
      (mul_right_cancel₀ (pullbackCoeffPow_ne_zero ω hω hω₀ (l + l)) h2)
  have h := hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀ x
  rw [hψ, AddValuation.map_pow] at h
  generalize MeromorphicFunction.order x φ = b at h
  induction b with
  | top =>
    rw [two_nsmul, top_add] at h
    exact absurd h WithTop.coe_ne_top
  | coe b =>
    rw [← WithTop.coe_nsmul, WithTop.coe_inj] at h
    exact ⟨b, by rw [h, two_nsmul]⟩

/-- **The parity at an orbit of `ℍ`**: `div ψ + D_{2 k}` has the parity of the floor correction
`⌊k δ(x)⌋ = ⌊k (e - 1) / e⌋`. In odd weight `e` is odd, since `r ≠ 0` forces `-1 ∉ Γ'`; in even
weight `div ψ` and `k div ω` are even. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_ofQuotient_emod_two (τ : ℍ) :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofQuotient (Quotient.mk _ τ)) +
        automorphyDivisor ω k (ofQuotient (Quotient.mk _ τ))) % 2 =
      ⌊(k : ℝ) * orbifoldDefect
        (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)⌋ % 2 := by
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨t, ht⟩ :=
      hr.even_referenceFunctionDivisor ω hΓ hω hω₀ hk (ofQuotient (Quotient.mk _ τ))
    obtain ⟨l, rfl⟩ := hk
    have hl : ((l + l : ℕ) : ℤ) * ω.divisor (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)) =
        2 * (l * ω.divisor (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ))) := by
      push_cast
      ring
    rw [automorphyDivisor_apply]
    omega
  obtain ⟨a, ha⟩ := hr.exists_card_stabilizer_mul_add_eq_two_mul ω hΓ hω hω₀ τ
  have : Finite (stabilizer Γ τ) := (ProperlyDiscontinuousSMul.finite_stabilizer τ).to_subtype
  have he : Odd (Nat.card (stabilizer Γ τ) : ℤ) := (Int.odd_natCast _).mpr
    (odd_card_stabilizer_of_le_map_of_neg_one_notMem hΓ.ge (hr.neg_one_notMem hk))
  -- `e - 1` is even, so `e (ord ψ + k ord ω)` is even, and so is `ord ψ + k ord ω`
  have h1 : Even ((Nat.card (stabilizer Γ τ) : ℤ) *
      (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofQuotient (Quotient.mk _ τ)) +
        k * ω.divisor (ofQuotient (Quotient.mk _ τ)))) := by
    rw [eq_sub_of_add_eq ha]
    exact (even_two_mul a).sub ((he.sub_odd odd_one).mul_left _)
  obtain ⟨t, ht⟩ := (Int.even_mul.mp h1).resolve_left (Int.not_even_iff_odd.mpr he)
  rw [automorphyDivisor_apply]
  omega

/-- **The parity at a cusp.** Let `s` and `g ∈ Γ'` lift the scaling and the generator of a cusp
datum `D`, with `ε ^ k = (-1) ^ ρ` for the sign `ε` of `s * g * s⁻¹`. Then `div ψ + D_{2 k}` at
the cusp orbit of `D` has the parity of `ρ`: it is the order at `q = 0` of the coefficient of
`r ^ 2` in the frame of weight `2 k`, which is `ρ % 2` plus twice the order of the coefficient of
`r` in the frame of exponent `ρ % 2`. -/
theorem exists_referenceFunctionDivisor_add_automorphyDivisor_ofCusp_eq (D : Γ.CuspDatum)
    {s g : SL(2, ℝ)} (hs : (s : PSL(2, ℝ)) = D.scaling) (hg : (g : PSL(2, ℝ)) = D.generator)
    (hgΓ : g ∈ Γ') {ρ : ℕ} (hkρ : ((s * g * s⁻¹) 1 1 : ℝ) ^ (k : ℤ) = (-1) ^ ρ) :
    ∃ m : ℤ, hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofCusp D.cuspOrbit) +
      automorphyDivisor ω k (ofCusp D.cuspOrbit) = ρ + 2 * m := by
  have h := hr.order_ofCusp_referenceFunction ω hΓ hω hω₀ D hs
  rw [← hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀,
    meromorphicOrderAt_automorphyDescent_mul_self hs hg
      (hkρ.trans (neg_one_pow_eq_pow_mod_two ρ)) (Nat.mod_lt ρ two_pos) hgΓ (hr.ofCusp_mem _)
      hr.isAutomorphySection] at h
  generalize _root_.meromorphicOrderAt
    (TauCeti.Subgroup.CuspDatum.automorphyDescent D s k (ρ % 2) r) 0 = m at h
  induction m with
  | top => simp at h
  | coe m =>
    refine ⟨m - (ρ / 2 : ℕ), ?_⟩
    rw [← WithTop.coe_natCast, ← WithTop.coe_ofNat, ← WithTop.coe_mul, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_inj] at h
    omega

/-- **At a regular cusp `div ψ + D_{2 k}` is even**: the lift of trace `2` of the generator is
conjugate to a translation matrix, so `ρ = 0`. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_isRegular
    {C : Γ.CuspOrbit} (hC : C.IsRegular Γ') :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofCusp C) +
      automorphyDivisor ω k (ofCusp C)) % 2 = 0 := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective C.cuspDatum.scaling
  obtain ⟨g, hgΓ, hg, h1⟩ := hC.exists_conj_eq_one C.cuspOrbit_cuspDatum hs
  obtain ⟨m, hm⟩ := hr.exists_referenceFunctionDivisor_add_automorphyDivisor_ofCusp_eq ω hΓ hω
    hω₀ C.cuspDatum hs hg hgΓ (ρ := 0) <| by rw [h1, one_zpow, pow_zero]
  rw [C.cuspOrbit_cuspDatum] at hm
  omega

/-- **At an irregular cusp `div ψ + D_{2 k}` is odd**, in odd weight: the conjugated lift of the
generator is the negative of a translation matrix, so `ρ = 1`. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_not_isRegular
    (hk : Odd k) {C : Γ.CuspOrbit} (hC : ¬C.IsRegular Γ') :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofCusp C) +
      automorphyDivisor ω k (ofCusp C)) % 2 = 1 := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective C.cuspDatum.scaling
  obtain ⟨g, hgΓ, hg⟩ := C.cuspDatum.exists_mem_coe_eq_generator hΓ
  obtain ⟨m, hm⟩ := hr.exists_referenceFunctionDivisor_add_automorphyDivisor_ofCusp_eq ω hΓ hω
    hω₀ C.cuspDatum hs hg hgΓ (ρ := 1) <| by
      rw [Subgroup.CuspOrbit.conj_eq_neg_one_of_not_isRegular hΓ hC C.cuspOrbit_cuspDatum hs hg
        hgΓ, ((Int.odd_natCast k).mpr hk).neg_one_zpow, pow_one]
  rw [C.cuspOrbit_cuspDatum] at hm
  omega

/-- **The parity at a cusp**, in odd weight: `div ψ + D_{2 k}` is even at the regular cusps and odd
at the irregular ones, `(div ψ + D_{2 k})(c) % 2 = 1 - C_reg(c)`. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two (hk : Odd k)
    (C : Γ.CuspOrbit) :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofCusp C) +
      automorphyDivisor ω k (ofCusp C)) % 2 = 1 - regularCuspDivisor Γ' (ofCusp C) := by
  by_cases hC : C.IsRegular Γ'
  · rw [hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_isRegular ω hΓ hω hω₀
      hC, regularCuspDivisor_ofCusp_of_isRegular hC, sub_self]
  · rw [hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_not_isRegular ω hΓ hω
      hω₀ hk hC, regularCuspDivisor_ofCusp_of_not_isRegular hC, sub_zero]

/-! ### The degree of the divisor of odd weight -/

/-- **Twice the divisor of odd weight.** In odd weight, `2 D_k(x)` is
`ord_x ψ + k ord_x ω`, plus twice `⌊⌊k δ(x)⌋ / 2⌋`, plus `1` at the regular cusps:
`ord ψ + D_{2 k}` is odd exactly at the irregular cusps and where `⌊k δ(x)⌋` is odd off the
cusps. -/
theorem two_mul_referenceDivisor_apply (hk : Odd k) (x : Γ.CompactifiedQuotient) :
    2 * hr.referenceDivisor ω hΓ hω hω₀ x =
      hr.referenceFunctionDivisor ω hΓ hω hω₀ x + k * ω.divisor x +
        2 * (⌊(k : ℝ) * orbifoldDefect x⌋ / 2) + regularCuspDivisor Γ' x := by
  rw [hr.referenceDivisor_apply, automorphyDivisor_apply]
  cases x with
  | ofQuotient q =>
    induction q using Quotient.inductionOn with
    | h τ =>
      have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofQuotient_emod_two ω hΓ hω hω₀ τ
      rw [automorphyDivisor_apply] at h
      rw [regularCuspDivisor_ofQuotient]
      omega
  | ofCusp C =>
    have hk2 : (k : ℤ) % 2 = 1 := Int.odd_iff.mp ((Int.odd_natCast k).mpr hk)
    have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two ω hΓ hω hω₀ hk C
    rw [automorphyDivisor_apply, floor_mul_orbifoldDefect_ofCusp] at h
    rw [floor_mul_orbifoldDefect_ofCusp]
    omega

include hω hω₀ in
/-- **The degree of the divisor of odd weight.** In odd weight,
`2 deg D_k = k (2 g - 2) + (k - 1) ε∞ + c_reg + 2 Σ_e ⌊⌊k (e - 1) / e⌋ / 2⌋`, for `ε∞` cusps of
which `c_reg` are regular, the sum running over the elliptic orbits, of orders `e`. -/
theorem two_mul_degree_referenceDivisor (hk : Odd k) :
    2 * WeilDivisor.degree (hr.referenceDivisor ω hΓ hω hω₀) =
      k * (2 * analyticGenus Γ.CompactifiedQuotient - 2) + (k - 1) * Nat.card Γ.CuspOrbit +
        Nat.card {C : Γ.CuspOrbit // C.IsRegular Γ'} +
        2 * ∑ᶠ q ∈ Γ.ellipticOrbits,
          ((k * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q / 2 := by
  have hfin : (support fun x : Γ.CompactifiedQuotient ↦ ⌊(k : ℝ) * orbifoldDefect x⌋ / 2).Finite :=
    (finite_support_floor_mul_orbifoldDefect k).subset
      (support_comp_subset (g := (· / 2 : ℤ → ℤ)) (Int.zero_ediv 2) _)
  have h : 2 • hr.referenceDivisor ω hΓ hω hω₀ = hr.referenceFunctionDivisor ω hΓ hω hω₀ +
      k • ω.divisor + 2 • Finsupp.ofSupportFinite _ hfin + regularCuspDivisor Γ' := by
    ext x
    simpa [Finsupp.ofSupportFinite_coe, WeilDivisor.coeff_eq_apply] using
      hr.two_mul_referenceDivisor_apply ω hΓ hω hω₀ hk x
  have hd := congrArg WeilDivisor.degree h
  have hk2 : 2 * ((k : ℤ) / 2) = k - 1 := by
    have := Int.odd_iff.mp ((Int.odd_natCast k).mpr hk)
    omega
  rw [map_nsmul, map_add, map_add, map_add, map_nsmul, map_nsmul,
    WeilDivisor.degree_ofSupportFinite,
    finsum_comp_floor_mul_orbifoldDefect (· / 2) (Int.zero_ediv 2) k,
    hr.degree_referenceFunctionDivisor,
    (isCanonicalDivisor_divisor hω hω₀).degree_eq_two_mul_analyticGenus_sub_two,
    degree_regularCuspDivisor] at hd
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hd
  linear_combination hd + (Nat.card Γ.CuspOrbit : ℤ) * hk2

/-! ### Sections vanishing at the cusps -/

/-- **Vanishing at a cusp in odd weight.** A global section `F` of odd weight `k`
vanishes at the cusp of `D` exactly when `F / r` has order at least `-(D_k - C_reg)` at its cusp
orbit `c`. Both say that `F ^ 2` vanishes there: at an irregular cusp this holds for every global
section, and at a regular cusp it says that `F / r` has order at least `1 - D_k(c)`. -/
theorem isZeroAt_iff_le_order_ofCusp (hk : Odd k)
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) (D : Γ.CuspDatum) :
    OnePoint.IsZeroAt D.cusp F k ↔
      ((-(hr.referenceDivisor ω hΓ hω hω₀ - regularCuspDivisor Γ' :
          WeilDivisor Γ.CompactifiedQuotient) (ofCusp D.cuspOrbit) : ℤ) : WithTop ℤ) ≤
        MeromorphicFunction.order (ofCusp D.cuspOrbit)
          (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F) := by
  rw [← OnePoint.isZeroAt_mul_self_iff]
  refine (CompactifiedQuotient.isZeroAt_iff_le_order_ofCusp ω hΓ hω hω₀
    ⟨F * F, mem_automorphySections_iff.mpr (isAutomorphySection_coe F).mul_self⟩ D).trans ?_
  rw [hr.automorphySectionsToMeromorphic_mul_self ω hΓ hω hω₀ F, sq, AddValuation.map_mul,
    AddValuation.map_mul, ← hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀,
    Finsupp.sub_apply, hr.referenceDivisor_apply]
  generalize MeromorphicFunction.order (ofCusp D.cuspOrbit)
    (hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F) = m
  induction m with
  | top => simp
  | coe m =>
    norm_cast
    have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two ω hΓ hω hω₀ hk
      D.cuspOrbit
    omega

/-- **The sections vanishing at the cusps are the sections of `𝒪(D_k - C_reg)`.** A global
section `F` of odd weight `k` vanishes at every cusp exactly when `F / r` is a global section of
`𝒪(D_k - C_reg)`, for the regular cusp divisor `C_reg`. -/
theorem forall_isZeroAt_iff (hk : Odd k)
    (F : automorphySections Γ' k (univ : Set Γ.CompactifiedQuotient)) :
    (∀ D : Γ.CuspDatum, OnePoint.IsZeroAt D.cusp F k) ↔
      hr.automorphySectionsToMeromorphic ω hΓ hω hω₀ F ∈
        LinearMap.range (divisorSections.toMeromorphic
          (hr.referenceDivisor ω hΓ hω hω₀ - regularCuspDivisor Γ')) := by
  have hF := (divisorSections.mem_range_toMeromorphic_iff _).mp
    ((hr.range_automorphySectionsToMeromorphic ω hΓ hω hω₀).le (LinearMap.mem_range_self _ F))
  rw [divisorSections.mem_range_toMeromorphic_iff]
  refine ⟨fun h x ↦ ?_, fun h D ↦ ?_⟩
  · cases x with
    | ofQuotient p => simpa using hF (ofQuotient p)
    | ofCusp C =>
      obtain ⟨D, rfl⟩ : ∃ D : Γ.CuspDatum, D.cuspOrbit = C := ⟨C.cuspDatum, C.cuspOrbit_cuspDatum⟩
      exact (hr.isZeroAt_iff_le_order_ofCusp ω hΓ hω hω₀ hk F D).mp (h D)
  · exact (hr.isZeroAt_iff_le_order_ofCusp ω hΓ hω hω₀ hk F D).mpr (h _)

/-! ### Weight one -/

/-- **The correction to squaring the weight-one descent** is the reduced irregular cusp
divisor. The principal term expresses the square in the weight-two reference frame. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_one
    (hr : IsMeromorphicReference Γ' 1 V r) :
    hr.referenceFunctionDivisor ω hΓ hω hω₀ + automorphyDivisor ω 1 =
      2 • hr.referenceDivisor ω hΓ hω hω₀ + (cuspDivisor Γ - regularCuspDivisor Γ') := by
  refine Finsupp.ext fun x ↦ ?_
  rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    Finsupp.sub_apply, hr.referenceDivisor_apply]
  cases x with
  | ofCusp C =>
    rw [cuspDivisor_ofCusp]
    have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two ω hΓ hω hω₀
      odd_one C
    omega
  | ofQuotient q =>
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep q
    rw [cuspDivisor_ofQuotient, regularCuspDivisor_ofQuotient]
    have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofQuotient_emod_two ω hΓ hω hω₀ τ
    have he := cardStabilizerOnOrbit_pos (Quotient.mk (orbitRel Γ ℍ) τ)
    rw [floor_mul_orbifoldDefect_ofQuotient, Int.ediv_eq_zero_of_lt (by positivity)
      (by push_cast; omega)] at h
    omega

/-- The square has exactly the weight-two divisor in the square reference frame if and
only if every cusp is regular. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_one_eq_iff
    (hr : IsMeromorphicReference Γ' 1 V r) :
    hr.referenceFunctionDivisor ω hΓ hω hω₀ + automorphyDivisor ω 1 =
      2 • hr.referenceDivisor ω hΓ hω hω₀ ↔ ∀ C : Γ.CuspOrbit, C.IsRegular Γ' := by
  rw [hr.referenceFunctionDivisor_add_automorphyDivisor_one ω hΓ hω hω₀,
    add_eq_left, sub_eq_zero]
  constructor
  · intro h C
    by_contra hC
    have he := DFunLike.congr_fun h (ofCusp C)
    rw [cuspDivisor_ofCusp, regularCuspDivisor_ofCusp_of_not_isRegular hC] at he
    exact one_ne_zero he
  · intro h
    refine Finsupp.ext fun x ↦ ?_
    cases x with
    | ofCusp C => rw [cuspDivisor_ofCusp, regularCuspDivisor_ofCusp_of_isRegular (h C)]
    | ofQuotient q => rw [cuspDivisor_ofQuotient, regularCuspDivisor_ofQuotient]

include hω hω₀ in
/-- **In weight one, `2 D_1 - C_reg` is a canonical divisor**: it is
`div ψ + div ω`, the divisor of the `1`-form `ψ ω`, since the floor corrections `⌊δ(x)⌋` are at
most `1`. -/
theorem isCanonicalDivisor_two_nsmul_sub (hr : IsMeromorphicReference Γ' 1 V r) :
    IsCanonicalDivisor (2 • hr.referenceDivisor ω hΓ hω hω₀ - regularCuspDivisor Γ') := by
  have h : 2 • hr.referenceDivisor ω hΓ hω hω₀ - regularCuspDivisor Γ' =
      ω.divisor + hr.referenceFunctionDivisor ω hΓ hω hω₀ := by
    ext x
    have h := hr.two_mul_referenceDivisor_apply ω hΓ hω hω₀ odd_one x
    have h0 : ⌊((1 : ℕ) : ℝ) * orbifoldDefect x⌋ / 2 = 0 := by
      cases x with
      | ofQuotient q =>
        have he := cardStabilizerOnOrbit_pos q
        have h1 : ((1 * (cardStabilizerOnOrbit q - 1) : ℕ) : ℤ) / cardStabilizerOnOrbit q = 0 :=
          Int.ediv_eq_zero_of_lt (by positivity) (by omega)
        rw [floor_mul_orbifoldDefect_ofQuotient, h1, Int.zero_ediv]
      | ofCusp C => rw [floor_mul_orbifoldDefect_ofCusp]; rfl
    rw [h0] at h
    rw [WeilDivisor.coeff_eq_apply, WeilDivisor.coeff_eq_apply, Finsupp.sub_apply,
      Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast at h ⊢
    omega
  rw [h]
  exact (isCanonicalDivisor_divisor hω hω₀).of_linearlyEquivalent
    (hr.linearlyEquivalent_add_referenceFunctionDivisor ω hΓ hω hω₀ ω.divisor)

end IsMeromorphicReference

end Subgroup.CompactifiedQuotient
