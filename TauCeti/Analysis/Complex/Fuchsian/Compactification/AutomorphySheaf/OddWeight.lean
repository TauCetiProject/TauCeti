/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.CuspDivisor
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.ReferenceDivisor
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Regular
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Canonical.Basic
import TauCeti.Analysis.Complex.Fuchsian.Compactification.AutomorphySheaf.Invertible
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Divisor
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer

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
regular cusps, and `2 deg D_k = k (2 g - 2) + (k - 1) ε∞ + c_reg + 2 Σ_e ⌊⌊k (e - 1) / e⌋ / 2⌋`,
summed over the elliptic orbits. A global section vanishes at a cusp exactly when its square
does; at an irregular cusp this always holds, and at a regular cusp it says that `F / r` has
order at least `1 - D_k`. So the global sections vanishing at the cusps are the global sections
of `𝒪(D_k - C_reg)`. In weight one, `2 D_1 - C_reg = div ψ + div ω` is a canonical divisor.

## Main definitions

* `Subgroup.CompactifiedQuotient.regularCuspDivisor`: the divisor `C_reg` of the regular cusps.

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

/-- **A function vanishes at a cusp exactly when its square does**, in twice the weight: at every
cusp `(f * f) ∣[2 k] g = |det g| • (f ∣[k] g) ^ 2`. -/
theorem OnePoint.isZeroAt_mul_self_iff {c : OnePoint ℝ} {f : ℍ → ℂ} {k : ℤ} :
    OnePoint.IsZeroAt c (f * f) (2 * k) ↔ OnePoint.IsZeroAt c f k := by
  refine forall₂_congr fun A _ ↦ ?_
  have hd : (|(A.det : ℝ)| : ℝ) ≠ 0 := abs_ne_zero.mpr A.det.ne_zero
  rw [two_mul, ModularForm.mul_slash]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : ((f ∣[k] A) ^ 2) =o[atImInfty] ((1 : ℍ → ℂ) ^ 2) := by
      rw [one_pow, sq]
      exact (Asymptotics.isLittleO_const_smul_left hd).mp
        ((Asymptotics.isLittleO_one_iff ℂ).mpr h)
    exact (Asymptotics.isLittleO_one_iff ℂ).mp (h2.of_pow two_ne_zero)
  · have h' : Tendsto (f ∣[k] A) atImInfty (𝓝 0) := h
    have h2 := (h'.mul h').const_smul |(A.det : ℝ)|
    rw [mul_zero, smul_zero] at h2
    exact h2

namespace Subgroup.CompactifiedQuotient

variable {Γ : Subgroup PSL(2, ℝ)} {Γ' : _root_.Subgroup SL(2, ℝ)}

/-! ### The regular cusp divisor -/

section RegularCuspDivisor

variable [Finite Γ.CuspOrbit]

variable (Γ') in
/-- **The regular cusp divisor** `C_reg = Σ_c [c]` of `X(Γ)`, the sum of the cusps that are
regular for `Γ'` (`Subgroup.CuspOrbit.IsRegular`). -/
def regularCuspDivisor : WeilDivisor Γ.CompactifiedQuotient :=
  WeilDivisor.ofFinset (Set.toFinite (ofCusp '' {C : Γ.CuspOrbit | C.IsRegular Γ'})).toFinset

/-- The regular cusp divisor vanishes at the points of `Γ \ ℍ`. -/
@[simp]
theorem regularCuspDivisor_ofQuotient (q : orbitRel.Quotient Γ ℍ) :
    regularCuspDivisor Γ' (ofQuotient q) = 0 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply]

/-- The regular cusp divisor is `1` at a regular cusp. -/
theorem regularCuspDivisor_ofCusp_of_isRegular {C : Γ.CuspOrbit} (hC : C.IsRegular Γ') :
    regularCuspDivisor Γ' (ofCusp C) = 1 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply, hC]

/-- The regular cusp divisor is `0` at an irregular cusp. -/
theorem regularCuspDivisor_ofCusp_of_not_isRegular {C : Γ.CuspOrbit} (hC : ¬C.IsRegular Γ') :
    regularCuspDivisor Γ' (ofCusp C) = 0 := by
  classical
  simp [regularCuspDivisor, ← WeilDivisor.coeff_eq_apply, hC]

/-- The regular cusp divisor is effective. -/
theorem regularCuspDivisor_nonneg : 0 ≤ regularCuspDivisor Γ' (Γ := Γ) :=
  WeilDivisor.ofFinset_nonneg _

/-- The degree of the regular cusp divisor is the number of regular cusps. -/
theorem degree_regularCuspDivisor :
    WeilDivisor.degree (regularCuspDivisor Γ' (Γ := Γ)) =
      Nat.card {C : Γ.CuspOrbit // C.IsRegular Γ'} := by
  rw [regularCuspDivisor, WeilDivisor.degree_ofFinset,
    ← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
    Set.ncard_image_of_injective _ fun _ _ h ↦ ofCusp.inj h, ← Nat.card_coe_set_eq]
  rfl

end RegularCuspDivisor

variable [DiscreteTopology Γ]

/-! ### The square of a section at a cusp -/

section Cusp

variable {D : Γ.CuspDatum} {s g : SL(2, ℝ)} {k ρ : ℕ}
  {V : TopologicalSpace.Opens Γ.CompactifiedQuotient} {F : ℍ → ℂ}

/-- **The coefficient of the square of a section at a cusp.** Let `F` be a local section of weight
`k` over a neighbourhood of the cusp orbit of `D`, and let `s` and `g ∈ Γ'` lift the scaling and
the generator of `D`, with `ε ^ k = (-1) ^ ρ` for the sign `ε` of `s * g * s⁻¹` and `ρ < 2`. Near
`q = 0`, the coefficient of `F ^ 2` in the frame of weight `2 k` and exponent `0` is `q ^ ρ` times
the square of the coefficient of `F` in the frame of weight `k` and exponent `ρ`. -/
theorem automorphyDescent_mul_self_eventuallyEq (hs : (s : PSL(2, ℝ)) = D.scaling)
    (hg : (g : PSL(2, ℝ)) = D.generator) (hk : ((s * g * s⁻¹) 1 1 : ℝ) ^ (k : ℤ) = (-1) ^ ρ)
    (hρ : ρ < 2) (hgΓ : g ∈ Γ') (hV : ofCusp D.cuspOrbit ∈ V)
    (hF : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) F) :
    TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * k) 0 (F * F) =ᶠ[𝓝 0]
      fun q ↦ q ^ ρ * TauCeti.Subgroup.CuspDatum.automorphyDescent D s k ρ F q ^ 2 := by
  obtain ⟨A, hA⟩ := (mem_nhds_ofCusp_iff D).mp (V.isOpen.mem_nhds hV)
  have hsub (σ : ℍ) (hσ : σ ∈ TauCeti.Subgroup.CuspDatum.horodisc D (max A 0)) :
      ofQuotient (Quotient.mk (orbitRel Γ ℍ) σ) ∈ V :=
    hA ((ofQuotient_mem_cuspNhd_iff D A).mpr
      ⟨σ, TauCeti.Subgroup.CuspDatum.horodisc_antitone D (le_max_left A 0) hσ, rfl⟩)
  have hFF := hF.mul_self
  have hd := TauCeti.Subgroup.CuspDatum.differentiableOn_automorphyDescent hs hg hk
    (fun τ _ ↦ hF.apply_smul g hgΓ τ)
    (fun σ hσ ↦ (hF.mdifferentiableAt σ (hsub σ hσ)).mdifferentiableWithinAt)
    ((OnePoint.isBoundedAt_iff (CuspDatum.mapGL_inv_smul_infty hs)).mp (hF.isBoundedAt D hV))
    (le_max_right A 0) hρ.le
  refine ((TauCeti.Subgroup.CuspDatum.eqOn_automorphyDescent hs hg
    (TauCeti.Subgroup.CuspDatum.zpow_two_mul_conj hs hg k) (fun τ _ ↦ hFF.apply_smul g hgΓ τ)
    (fun σ hσ ↦ (hFF.mdifferentiableAt σ (hsub σ hσ)).mdifferentiableWithinAt)
    ((OnePoint.isBoundedAt_iff (CuspDatum.mapGL_inv_smul_infty hs)).mp (hFF.isBoundedAt D hV))
    (le_max_right A 0) two_pos ((continuousOn_id.pow ρ).mul (hd.continuousOn.pow 2))
    fun τ hτ ↦ ?_).eventuallyEq_of_mem (ball_mem_nhds 0 (Real.exp_pos _))).symm
  -- the square of the frame of weight `k` and exponent `ρ` is `q ^ ρ` times the frame of weight
  -- `2 k` and exponent `0`
  have h := TauCeti.Subgroup.CuspDatum.automorphyFrame_mul_automorphyDescent hs hg hk
    (fun σ _ ↦ hF.apply_smul g hgΓ σ) hρ hτ
  rw [Pi.mul_apply, ← h, TauCeti.Subgroup.CuspDatum.automorphyFrame_def,
    TauCeti.Subgroup.CuspDatum.automorphyFrame_def,
    ← TauCeti.Subgroup.CuspDatum.sqrtCoordinate_sq,
    show -(2 * (k : ℤ)) = -(k : ℤ) + -(k : ℤ) by ring, zpow_add₀ (denom_ne_zero _ τ)]
  generalize denom (Matrix.SpecialLinearGroup.mapGL ℝ s) τ ^ (-(k : ℤ)) = c
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  ring

/-- **The order of the coefficient of the square of a section at a cusp** is `ρ` plus twice the
order of the coefficient of the section. -/
theorem meromorphicOrderAt_automorphyDescent_mul_self (hs : (s : PSL(2, ℝ)) = D.scaling)
    (hg : (g : PSL(2, ℝ)) = D.generator) (hk : ((s * g * s⁻¹) 1 1 : ℝ) ^ (k : ℤ) = (-1) ^ ρ)
    (hρ : ρ < 2) (hgΓ : g ∈ Γ') (hV : ofCusp D.cuspOrbit ∈ V)
    (hF : IsAutomorphySection Γ' k (V : Set Γ.CompactifiedQuotient) F) :
    _root_.meromorphicOrderAt
        (TauCeti.Subgroup.CuspDatum.automorphyDescent D s (2 * k) 0 (F * F)) 0 =
      ρ + 2 * _root_.meromorphicOrderAt
        (TauCeti.Subgroup.CuspDatum.automorphyDescent D s k ρ F) 0 := by
  have hd := (analyticAt_automorphyDescent_zero hs hg hk hρ hgΓ hV hF).meromorphicAt
  have hq : _root_.MeromorphicAt (fun q : ℂ ↦ q ^ ρ) 0 := (analyticAt_id.pow ρ).meromorphicAt
  rw [_root_.meromorphicOrderAt_congr ((automorphyDescent_mul_self_eventuallyEq hs hg hk hρ hgΓ hV
      hF).filter_mono nhdsWithin_le_nhds)]
  change _root_.meromorphicOrderAt ((fun q : ℂ ↦ q ^ ρ) *
    TauCeti.Subgroup.CuspDatum.automorphyDescent D s k ρ F ^ 2) 0 = _
  rw [_root_.meromorphicOrderAt_mul hq (hd.pow 2), _root_.meromorphicOrderAt_pow hd]
  congr 1
  simpa using fun_meromorphicOrderAt_pow_id_sub_const (x := (0 : ℂ)) (n := ρ)

end Cusp

/-! ### The parity of `div ψ + D_{2 k}` -/

variable [CompactSpace Γ.CompactifiedQuotient]

-- a compact `X(Γ)` has finitely many cusps, so its regular cusp divisor is defined
attribute [local instance] finite_cuspOrbit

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

/-- **In even weight `div ψ` is even** at the orbits of `ℍ`: for `k = 2 l`, the order of `ψ` there
is twice that of the descent `φ` of `r / f ^ l`, as the pullback of `φ` times `f ^ l` is `r` and
that of `ψ` times `f ^ (2 l)` is `r ^ 2`. -/
theorem even_referenceFunctionDivisor_ofQuotient (hk : Even k) (τ : ℍ) :
    Even (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofQuotient (Quotient.mk _ τ))) := by
  obtain ⟨l, rfl⟩ := hk
  have hl : IsAutomorphySection Γ' (2 * (l : ℤ)) (V : Set Γ.CompactifiedQuotient) r := by
    simpa [two_mul] using hr.isAutomorphySection
  have hd := OneForm.coe_coeff_divisor hω (hω₀ (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ)))
  rw [WeilDivisor.coeff] at hd
  -- `(φ ∘ π) f ^ l = r` and `(ψ ∘ π) f ^ (2 l) = r ^ 2`, read as orders at `τ`
  have h := congrArg (MeromorphicFunction.order τ)
    (comap_ofMeromorphic_descend_mul ω hΓ hω hω₀ hr.ofCusp_mem hl hr.meromorphicAt)
  rw [AddValuation.map_mul, order_compactifiedQuotientUpperHalfPlaneComap, order_pullbackCoeffPow,
    ← hd] at h
  have h2 := congrArg (MeromorphicFunction.order τ) (hr.comap_referenceFunction_mul ω hΓ hω hω₀)
  rw [AddValuation.map_mul, AddValuation.map_mul, order_compactifiedQuotientUpperHalfPlaneComap,
    ← hr.coe_referenceFunctionDivisor_apply ω hΓ hω hω₀, order_pullbackCoeffPow, ← hd, ← h] at h2
  have : Finite (stabilizer Γ τ) := (ProperlyDiscontinuousSMul.finite_stabilizer τ).to_subtype
  have he : 0 < Nat.card (stabilizer Γ τ) := Nat.card_pos
  generalize MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ))
    (MeromorphicFunction.ofMeromorphic (meromorphicAt_descend_div ω hΓ hω hr.ofCusp_mem hl
      hr.meromorphicAt)) = b at h2
  induction b with
  | top =>
    rw [WithTop.mul_top (by exact_mod_cast he.ne')] at h2
    simp only [top_add] at h2
    norm_cast at h2
  | coe b =>
    refine ⟨b, mul_left_cancel₀ (b := _) (Int.natCast_ne_zero.mpr he.ne') ?_⟩
    norm_cast at h2
    rw [nsmul_eq_mul, nsmul_eq_mul] at h2
    push_cast at h2
    linear_combination h2

/-- **The parity at an orbit of `ℍ`**: `div ψ + D_{2 k}` has the parity of the floor correction
`⌊k δ(x)⌋ = ⌊k (e - 1) / e⌋`. In odd weight `e` is odd, since `r ≠ 0` forces `-1 ∉ Γ'`; in even
weight `div ψ` and `k div ω` are even. -/
theorem referenceFunctionDivisor_add_automorphyDivisor_ofQuotient_emod_two (τ : ℍ) :
    (hr.referenceFunctionDivisor ω hΓ hω hω₀ (ofQuotient (Quotient.mk _ τ)) +
        automorphyDivisor ω k (ofQuotient (Quotient.mk _ τ))) % 2 =
      ⌊(k : ℝ) * orbifoldDefect
        (ofQuotient (Quotient.mk (orbitRel Γ ℍ) τ) : Γ.CompactifiedQuotient)⌋ % 2 := by
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨t, ht⟩ := hr.even_referenceFunctionDivisor_ofQuotient ω hΓ hω hω₀ hk τ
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
    rw [show ((ρ % 2 : ℕ) : WithTop ℤ) = (((ρ % 2 : ℕ) : ℤ) : WithTop ℤ) from rfl,
      show (2 : WithTop ℤ) = ((2 : ℤ) : WithTop ℤ) from rfl, ← WithTop.coe_mul, ← WithTop.coe_add,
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
  obtain ⟨D, rfl, hD⟩ := Subgroup.CuspOrbit.exists_conj_eq_neg_one hC
  obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective D.scaling
  obtain ⟨g, hgΓ, hg⟩ := exists_mem_coe_eq_generator hΓ D
  obtain ⟨m, hm⟩ := hr.exists_referenceFunctionDivisor_add_automorphyDivisor_ofCusp_eq ω hΓ hω
    hω₀ D hs hg hgΓ (ρ := 1) <| by
      rw [hD s g hs hg hgΓ, ((Int.odd_natCast k).mpr hk).neg_one_zpow, pow_one]
  omega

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
    rw [floor_mul_orbifoldDefect_ofCusp]
    by_cases hC : C.IsRegular Γ'
    · have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_isRegular ω
        hΓ hω hω₀ hC
      rw [automorphyDivisor_apply, floor_mul_orbifoldDefect_ofCusp] at h
      rw [regularCuspDivisor_ofCusp_of_isRegular hC]
      omega
    · have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_not_isRegular
        ω hΓ hω hω₀ hk hC
      rw [automorphyDivisor_apply, floor_mul_orbifoldDefect_ofCusp] at h
      rw [regularCuspDivisor_ofCusp_of_not_isRegular hC]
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
    by_cases hC : D.cuspOrbit.IsRegular Γ'
    · have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_isRegular ω
        hΓ hω hω₀ hC
      rw [regularCuspDivisor_ofCusp_of_isRegular hC]
      omega
    · have h := hr.referenceFunctionDivisor_add_automorphyDivisor_ofCusp_emod_two_of_not_isRegular
        ω hΓ hω hω₀ hk hC
      rw [regularCuspDivisor_ofCusp_of_not_isRegular hC]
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
