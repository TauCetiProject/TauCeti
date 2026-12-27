/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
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
`C` vanishing at `τ` form a prime ideal `𝔭`. If `𝔭 = 0` then every nonzero element of `C` is
nonzero at `τ`, and `F` is a quotient of two elements of `C`. Otherwise the localization `C_𝔭` is
a discrete valuation ring, so either `F` or `F⁻¹` lies in `C_𝔭`. In the second case
`F⁻¹ = a / s` with `s(τ) ≠ 0`, and `a(τ) = 0` would give `F` a pole at `τ`; so `a(τ) ≠ 0` and
`F = s / a`.

Consequently, a law `σ(F(τ)) = F^γ(τ)` for the right action `F ↦ F^γ` of `γ ∈ GL(2, ℤ/Nℤ)` on the
field `F_N` and a ring endomorphism `σ` of `ℂ`, known for the functions of `F_N` without poles on
`ℍ`, holds for every `F ∈ F_N` finite at `τ`, and `F^γ` is then finite at `τ` as well
(`TauCeti.unop_modularFunctionFieldGLAction_apply_ofQuotient_eq_of_forall_ne_infty`): the action is
a field automorphism, so `F^γ = G^γ / H^γ`, and `H^γ(τ) = σ(H(τ)) ≠ 0`. For this, the quotient is
taken inside `F_N` together with the values of `G` and `H` at `τ`
(`TauCeti.exists_div_eq_of_apply_eq`). This is how the Galois
conjugation laws for the values of holomorphic modular functions at a point extend to all modular
functions finite there.

## References

* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, §6.1 (Proposition 6.9 and the proof of Theorem 6.31).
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
  have hx : x ∈ Set.range ofQuotient := Set.mem_range_self _
  have hC (c : C) (τ' : ℍ) : ι c (ofQuotient (Quotient.mk _ τ')) ≠ ∞ :=
    apply_ne_infty_of_isIntegral c.property τ'
  -- Evaluation at `τ` on `C`, a ring homomorphism since `C` has no poles on `ℍ`.
  let ev : C →+* ℂ := (evalFiniteOn hx).toRingHom.comp
    ((E.val.toRingHom.comp C.val.toRingHom).codRestrict (holomorphicSubalgebra _).toSubring
      fun c ↦ mem_holomorphicSubalgebra_range_ofQuotient_iff.mpr (hC c))
  have hev (c : C) : ι c x = ev c :=
    (coe_evalFiniteOn hx ⟨_, mem_holomorphicSubalgebra_range_ofQuotient_iff.mpr (hC c)⟩).symm
  -- `k[j]` is a polynomial ring, so `C` is a Dedekind domain with fraction field `E`.
  have : IsPrincipalIdealRing (Algebra.adjoin k {modularFunctionJ N k}) :=
    IsPrincipalIdealRing.of_surjective _ (Polynomial.algEquivOfTranscendental k _
      (transcendental_modularFunctionJ N k)).surjective
  have : IsDedekindDomain C :=
    TauCeti.integralClosure.isDedekindDomain _ k⟮modularFunctionJ N k⟯ E
  have : IsFractionRing C E :=
    integralClosure.isFractionRing_of_finite_extension
      (A := Algebra.adjoin k {modularFunctionJ N k}) k⟮modularFunctionJ N k⟯ E
  have := RingHom.ker_isPrime ev
  -- `C_𝔭` is a valuation ring at `𝔭 = ker ev` (a field if `𝔭 = 0`, a DVR otherwise). The tower
  -- `C → C → E` is given explicitly: instance search for it times out looking for `SMul E C`.
  have : IsScalarTower C C E := .left C
  have := IsIntegralClosure.preValuationRing_atPrime C E E (B := C) (RingHom.ker ev)
  rcases Ideal.exists_mul_eq_or_exists_mul_eq (B := C) (RingHom.ker ev)
    (⟨F, mem_coeffIntermediateField.mpr hF⟩ : E) with ⟨a, s, hs, h⟩ | ⟨a, s, ha, hs, h⟩
  · rw [RingHom.mem_ker] at hs
    have hs' : ι s x ≠ ((0 : ℂ) : OnePoint ℂ) := by
      rw [hev]
      exact_mod_cast hs
    refine ⟨ι a, ι s, mem_coeffIntermediateField.mp (a : E).property,
      mem_coeffIntermediateField.mp (s : E).property, hC a, hC s, hs', ?_⟩
    have hs0 : ι s ≠ 0 := by
      rintro h0
      exact hs' (by rw [h0]; simp)
    rw [eq_div_iff hs0]
    exact congrArg Subtype.val h
  · -- Here `F a = s` with `a(τ) = 0` and `s(τ) ≠ 0`, so `F` has a pole at `τ`.
    rw [RingHom.mem_ker] at ha hs
    have h' : F * ι a = ι s := congrArg Subtype.val h
    have hpos : 0 < order x (ι a) := order_pos_iff.mpr (by rw [hev, ha])
    have hzero : order x (ι s) = 0 :=
      order_eq_zero_iff.mpr ⟨by rw [hev]; exact_mod_cast hs, by rw [hev]; exact coe_ne_infty _⟩
    have hle : order x (ι a) ≤ order x F + order x (ι a) :=
      le_add_of_nonneg_left (order_nonneg_iff.mpr hτ)
    rw [← (order x).map_mul, h', hzero] at hle
    exact absurd hpos (not_lt.mpr hle)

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

end TauCeti
