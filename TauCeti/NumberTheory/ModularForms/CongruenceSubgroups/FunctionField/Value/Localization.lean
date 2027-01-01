/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.FieldTheory.FunctionField.AffineModel.IntegralClosure.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.RingTheory.DedekindDomain.Prufer

/-!
# Functions finite at a point are quotients of functions holomorphic on `ℍ`

Let `k` be a subfield of `ℂ` and let `F` be a meromorphic function on `X(N)` with Fourier
coefficients in `k`, finite at a point `τ` of the upper half-plane. Then `F = G / H` with `G` and
`H` of the same kind, without poles on the upper half-plane, and `H(τ) ≠ 0`
(`TauCeti.exists_div_eq_of_apply_ne_infty`). In the language of algebraic curves, the local ring of
the point `τ` is the localization of the ring of functions without poles on `Y(N)` at the prime of
`τ`.

The proof is algebraic. Let `C` be the integral closure of `k[j]` in the field `L` of these
functions. Since `L` is a finite extension of the rational function field `k(j)`, the ring `C` is a
Dedekind domain with fraction field `L`, and its elements have no poles on `ℍ`. The functions in
`C` vanishing at `τ` form a prime ideal `𝔭`, and the localization `C_𝔭` is a valuation ring (a
field if `𝔭 = 0`, a discrete valuation ring otherwise). The functions of `L` finite at `τ` form a
valuation subring of `L` centred at `𝔭`, so every such function, `F` in particular, is a fraction
`a / s` with `a, s ∈ C` and `s ∉ 𝔭`, that is `s(τ) ≠ 0`
(`ValuationSubring.IsCenteredAt.exists_eq_mul_inv`).

Consequently, a law `σ(F(τ)) = F^γ(τ)` for the right action `F ↦ F^γ` of `γ ∈ GL(2, ℤ/Nℤ)` on the
field `F_N` and a ring endomorphism `σ` of `ℂ`, known for the functions of `F_N` without poles on
`ℍ`, holds for every `F ∈ F_N` finite at `τ`, and `F^γ` is then finite at `τ` as well
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty`): the action is
a field automorphism, so `F^γ = G^γ / H^γ`, and `H^γ(τ) = σ(H(τ)) ≠ 0`. For this, the quotient is
taken inside `F_N` together with the values of `G` and `H` at `τ`
(`TauCeti.exists_div_eq_of_apply_eq`). This is how the Galois
conjugation laws for the values of holomorphic modular functions at a point extend to all modular
functions finite there. Poles are handled through inverses: if `F ↦ F^γ` sends the functions
vanishing at `τ` to functions vanishing at `τ`, it sends those with a pole at `τ` to functions with
a pole at `τ` (`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_infty`).

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 6 (Proposition 6.9 and the proof of Theorem 6.31).
* J. Neukirch, *Algebraic Number Theory*, Chapter I, §§8, 11 (integral closures of Dedekind
  domains and their localizations).
-/

public section

open CongruenceSubgroup MulOpposite OnePoint Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin MatrixGroups UpperHalfPlane

namespace TauCeti

variable {N : ℕ} [NeZero N]

variable {k : Subfield ℂ}

/-- A function with Fourier coefficients in `k` that is integral over `k[j]` has no poles on the
upper half-plane. -/
private theorem apply_ne_infty_of_isIntegral {F : coeffIntermediateField (cuspDatumInftyGamma N) k}
    (hF : IsIntegral (Algebra.adjoin k {modularFunctionJ N k}) F) (τ : ℍ) :
    (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  let E := coeffIntermediateField (cuspDatumInftyGamma N) k
  -- `k[j]` maps into `ℂ[j]` under the inclusion of `E` into the meromorphic functions.
  have hle : (Algebra.adjoin k {modularFunctionJ N k}).map E.val ≤
      (jPolynomialSubalgebra N).restrictScalars k := by
    rw [AlgHom.map_adjoin, Set.image_singleton]
    exact Algebra.adjoin_le (by simp)
  let φ := (E.val.toRingHom.comp (Algebra.adjoin k {modularFunctionJ N k}).val.toRingHom)
    |>.codRestrict (jPolynomialSubalgebra N) fun a ↦ hle ⟨a, a.property, rfl⟩
  exact mem_holomorphicSubalgebra_range_ofQuotient_iff.mp
    (isIntegral_jPolynomialSubalgebra_iff_mem_holomorphicSubalgebra.mp
      (hF.map_of_comp_eq φ E.val.toRingHom rfl)) τ

/-- **Functions finite at a point are quotients of functions holomorphic on `ℍ`.** Let `F` be a
meromorphic function on `X(N)` with Fourier coefficients in a subfield `k` of `ℂ`, finite at a
point `τ` of the upper half-plane. Then `F = G / H` for functions `G` and `H` with Fourier
coefficients in `k` and without poles on the upper half-plane, with `H(τ) ≠ 0`. -/
theorem exists_div_eq_of_apply_ne_infty
    {F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (hF : F ∈ coeffSubfield (cuspDatumInftyGamma N) k) {τ : ℍ}
    (hτ : F (ofQuotient (Quotient.mk _ τ)) ≠ ∞) :
    ∃ G H : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient,
      G ∈ coeffSubfield (cuspDatumInftyGamma N) k ∧ H ∈ coeffSubfield (cuspDatumInftyGamma N) k ∧
      (∀ τ' : ℍ, G (ofQuotient (Quotient.mk _ τ')) ≠ ∞) ∧
      (∀ τ' : ℍ, H (ofQuotient (Quotient.mk _ τ')) ≠ ∞) ∧
      H (ofQuotient (Quotient.mk _ τ)) ≠ ((0 : ℂ) : OnePoint ℂ) ∧ F = G / H := by
  let E := coeffIntermediateField (cuspDatumInftyGamma N) k
  let C := integralClosure (Algebra.adjoin k {modularFunctionJ N k}) E
  -- The elements of `C` as meromorphic functions.
  let ι : C → MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    fun c ↦ (c : E)
  let x : ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient := ofQuotient (Quotient.mk _ τ)
  have hC (c : C) (τ' : ℍ) : ι c (ofQuotient (Quotient.mk _ τ')) ≠ ∞ :=
    apply_ne_infty_of_isIntegral c.property τ'
  -- `E` is a function field over `k`, so `C` is a Dedekind domain with fraction field `E`.
  have hE : IsFunctionField k E :=
    .of_finiteDimensional_adjoin (transcendental_modularFunctionJ N k)
  have := isDedekindDomain_integralClosure_adjoin hE (modularFunctionJ N k)
  have := isFractionRing_integralClosure_adjoin hE (transcendental_modularFunctionJ N k)
  -- The functions of `E` finite at `τ` form a valuation subring of `E` containing `C`, centred at
  -- its centre ideal `𝔭`, the functions of `C` vanishing at `τ`.
  let v := (order x).toValuation.comap E.val.toRingHom
  have hA := v.valuationSubring.isCenteredAt_centerIdeal (B := C) fun c ↦
    (ValuationSubring.valuation_le_one_iff _ _).mpr (mem_integer_toValuation_order_iff.mpr (hC c τ))
  have := hA.isPrime
  -- `C_𝔭` is a valuation ring (a field if `𝔭 = 0`, a DVR otherwise). The tower `C → C → E` is
  -- given explicitly: instance search for it times out looking for `SMul E C`.
  have : IsScalarTower C C E := .left C
  have := IsIntegralClosure.preValuationRing_atPrime C E E (B := C)
    (v.valuationSubring.valuation.centerIdeal C _)
  obtain ⟨a, s, hs, h⟩ := hA.exists_eq_mul_inv (x := ⟨F, mem_coeffIntermediateField.mpr hF⟩)
    (mem_integer_toValuation_order_iff.mpr hτ)
  -- `s ∉ 𝔭`, so `s` does not vanish at `τ`.
  have hs' : ι s x ≠ ((0 : ℂ) : OnePoint ℂ) := by
    refine fun h0 ↦ hs (hA.apply_algebraMap_lt_one_iff.mp ?_)
    simpa [v, ι, ← ofAdd_zero, ← toDual_zero] using order_pos_iff.mpr h0
  refine ⟨ι a, ι s, mem_coeffIntermediateField.mp (a : E).property,
    mem_coeffIntermediateField.mp (s : E).property, hC a, hC s, hs', ?_⟩
  rw [div_eq_mul_inv]
  exact congrArg Subtype.val h

/-- A function `F ∈ F_N` with finite value `z` at `τ` is a quotient `G / H` of functions of `F_N`
without poles on the upper half-plane, whose values `g = G(τ)` and `h = H(τ) ≠ 0` satisfy
`z = g / h`. -/
theorem exists_div_eq_of_apply_eq {τ : ℍ} (F : modularFunctionField N) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    ∃ G H : modularFunctionField N,
      (∀ τ' : ℍ, (G : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) ≠ ∞) ∧
      (∀ τ' : ℍ, (H : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) ≠ ∞) ∧ F = G / H ∧
      ∃ g h : ℂ, (G : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = g ∧
        (H : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = h ∧ h ≠ 0 ∧ z = g / h := by
  obtain ⟨G, H, hGk, hHk, hG, hH, hH0, hFGH⟩ := exists_div_eq_of_apply_ne_infty
    (by rw [← modularFunctionField_def]; exact F.property) (hz.trans_ne (coe_ne_infty z))
  obtain ⟨g, hg⟩ := OnePoint.ne_infty_iff_exists.mp (hG τ)
  obtain ⟨h, hh⟩ := OnePoint.ne_infty_iff_exists.mp (hH τ)
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hH0 hh.symm
  refine ⟨⟨G, by rw [modularFunctionField_def]; exact hGk⟩,
    ⟨H, by rw [modularFunctionField_def]; exact hHk⟩, hG, hH, Subtype.ext hFGH, g, h, hg.symm,
    hh.symm, hh0, OnePoint.coe_injective ?_⟩
  rw [← hz, hFGH]
  exact div_apply_of_eq_coe hg.symm hh.symm hh0

/-- **Value laws extend from holomorphic functions to functions finite at the point.** Let `σ` be a
ring endomorphism of `ℂ` and `γ ∈ GL(2, ℤ/Nℤ)` such that `σ(F(τ)) = F^γ(τ)` for every `F ∈ F_N`
without poles on the upper half-plane. Then `σ(F(τ)) = F^γ(τ)` for every `F ∈ F_N` finite at `τ`;
in particular `F^γ` is finite at `τ`. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty {τ : ℍ}
    {σ : ℂ →+* ℂ} {γ : GL (Fin 2) (ZMod N)}
    (hγ : ∀ F : modularFunctionField N,
      (∀ τ' : ℍ, (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ')) ≠ ∞) → ∀ z : ℂ,
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = z →
        (unop (modularFunctionFieldGLAction N γ) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = σ z)
    (F : modularFunctionField N) {z : ℂ}
    (hz : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = z) :
    (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = σ z := by
  obtain ⟨G, H, hG, hH, rfl, g, h, hg, hh, hh0, rfl⟩ := exists_div_eq_of_apply_eq F hz
  rw [map_div₀, map_div₀]
  exact div_apply_of_eq_coe (hγ G hG g hg) (hγ H hH h hh) ((map_ne_zero σ).mpr hh0)

/-- **A value law preserving zeros preserves poles.** If `γ ∈ GL(2, ℤ/Nℤ)` sends every function of
`F_N` vanishing at `τ` to one vanishing at `τ`, then `F^γ` has a pole at `τ` whenever `F` has: apply
the hypothesis to `F⁻¹`, which vanishes at `τ`, and use `(F⁻¹)^γ = (F^γ)⁻¹`. -/
theorem unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_infty {τ : ℍ}
    {γ : GL (Fin 2) (ZMod N)}
    (hγ : ∀ F : modularFunctionField N,
      (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) = ((0 : ℂ) : OnePoint ℂ) →
        (unop (modularFunctionFieldGLAction N γ) F :
            MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) = ((0 : ℂ) : OnePoint ℂ))
    {F : modularFunctionField N}
    (hF : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = ∞) :
    (unop (modularFunctionFieldGLAction N γ) F :
        MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = ∞ := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [ZeroMemClass.coe_zero, coe_zero] at hF
    exact OnePoint.coe_ne_infty _ hF
  have hG : unop (modularFunctionFieldGLAction N γ) F ≠ 0 := (map_ne_zero _).mpr hF0
  have hG0 : ((unop (modularFunctionFieldGLAction N γ) F :
      MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient))⁻¹ ≠ 0 :=
    inv_ne_zero fun h ↦ hG (Subtype.ext h)
  have h := hγ F⁻¹ (by rw [Subfield.coe_inv]; exact inv_apply_of_eq_infty hF)
  rw [map_inv₀, Subfield.coe_inv] at h
  rw [← inv_inv (unop (modularFunctionFieldGLAction N γ) F :
    MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient)]
  exact (inv_apply_eq_infty_iff hG0).mpr h

end TauCeti
