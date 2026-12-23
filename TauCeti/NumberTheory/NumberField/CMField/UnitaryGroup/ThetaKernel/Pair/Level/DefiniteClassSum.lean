/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.DefiniteQuotient.ClassSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Level.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.Rational.Equivariance

/-!
# Integrals of kernels modulo an ideal over a definite quotient as class sums

Let `E` be a CM field with Weil data `W`, `S` a hermitian space with an adelic frame of signs `s`,
`V` one with an adelic frame of signs `(1, …, 1)` on `n′`, `θ` a bounded form on the space of data
invariant under the rational vectors of `Hom(S, V)`, and `θ^{a,b}[Ψ, P]` the kernel modulo a
conjugation-free modulus `𝔪` (`TauCeti.WeilData.modKernel`) for characters `a`, `b`, with `a` of
weight `e`. Suppose that

* the real points `y` of `G(V)` fix the Fock vector of `P`: `ω_∞(1, y) v_P = v_P` for the real
  Weil action of weights `e`, `0` (only `(1, y)` acts, and on it `b` is trivial);
* `Ψ` is fixed by the integral points `k ∈ K₀(n′)`: `a(det k) Ψ([k]⁻¹ ·) = Ψ`.

Then the integral over `Γ_V \ G(V)` of `h ↦ θ^{a,b}[Ψ, P](g, h)`, for the cutoff measure of a Haar
measure `ν` on `G_∞(V)`, is `ν(G_∞(V))` times the class sum over `Γ_{V,f} \ G_f / K₀` of
`k ↦ θ^{a,b}[Ψ, P](g, k)`.

## Main results

* `TauCeti.WeilData.integral_cutoffMeasure_modKernel_eq_doubleCosetClassSum`: the integral as a
  class sum.

## Attribution

Adapted from `New.Rows.integral_modKernel_stackedDetProd` in
`src/New/Determinant/Exchange/ExplicitMatching.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There `V` is the standard definite space, `P`
is a product of stacked determinants, `Ψ` one of a pair of matched functions for a tame character
`a`, and the Haar measure at the infinite places has mass one; here the two invariances are the
hypotheses.
-/

public section

open MeasureTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped Kronecker

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ}
  {a b : normOneAutomorphicCharacters E} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) [DecidableEq (InfinitePlace E)] {𝔪 : Modulus E}
  (h𝔪 : 𝔪.IsConjFree) {e : InfinitePlace E → ℤ} {S : FramedHermitianSpace E s}
  {V : FramedHermitianSpace E (1 : n' → ℤˣ)} {θ : W.spaceOfData (pairSigns (1 : n' → ℤˣ) s) →L[ℂ] ℂ}

/-- **The integral over a definite quotient of a kernel modulo `𝔪` is a class sum.** Let `θ` be
invariant under the rational vectors of `Hom(S, V)`, let `a` have weight `e`, let the real points
of `G(V)` fix the Fock vector of `P` for the weights `e`, `0`, and let `Ψ` be fixed by the integral
points: `a(det k) Ψ([k]⁻¹ ·) = Ψ` for `k ∈ K₀(n′)`. Then for a Haar measure `ν` on `G_∞(V)` and
`g ∈ G(S)`,
`∫_{Γ_V \ G(V)} θ^{a,b}[Ψ, P](g, h) dh = ν(G_∞(V)) · S_{Γ_{V,f}, K₀}(k ↦ θ^{a,b}[Ψ, P](g, k))`. -/
theorem integral_cutoffMeasure_modKernel_eq_doubleCosetClassSum
    (hθ : IsLatticeInvariant (S.hom V).rationalVectors θ)
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter e u)
    {Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hΨ : ∀ (k : finiteAdelicUnitaryGroup E n') (hk : k ∈ integralAdelicUnitaryGroup E n'),
      ((a.val (det E 1 (ofFinite E (1 : n' → ℤˣ) k)) : ℂ) • fun r ↦ Ψ
        ((((integralAdelicUnitaryReduction E n' 𝔪.finitePart ⟨k, hk⟩)⁻¹ : GL n' _) :
          Matrix n' n' _) ⊗ₖ (1 : Matrix n n _) *ᵥ r)) = Ψ)
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ}
    (hP : ∀ y, realPairWeil Φ s 1 e 0 (1, y) (Fock.polyVector _ P) = Fock.polyVector _ P)
    (ν : Measure (infiniteAdelicUnitaryGroup E (1 : n' → ℤˣ))) [ν.IsHaarMeasure]
    (g : adelicUnitaryGroup E s) :
    ∫ h, W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) ∂V.rationalPoints.cutoffMeasure (prodHaar E 1 ν) =
      ν.real Set.univ • doubleCosetClassSum V.finiteRationalPoints
        (integralAdelicUnitaryGroup E n')
        fun k ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, ofFinite E 1 k) := by
  -- The kernel does not depend on the real part of `h`, since the real points fix `v_P`.
  have h_inf (z : infiniteAdelicUnitaryGroup E (1 : n' → ℤˣ)) (k : finiteAdelicUnitaryGroup E n') :
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, (prodEquiv E 1).symm (z, k)) =
        W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, ofFinite E 1 k) := by
    -- Only `(1, z)` acts, on which `b` is trivial: twisting `(a, 1)` by `(1, b)` multiplies both
    -- sides by `b(det g)⁻¹`, so it suffices to take `b = 1`, of weight `0`.
    have h_tw := W.modKernel_twist (a := a) (b := 1) h₄ h₇ θ h𝔪 Ψ P 1 b
    simp only [mul_one, one_mul] at h_tw
    rw [h_tw, h_tw]
    congr 1
    · simp [pairCharacter_apply]
    have h_pt : ((g, (prodEquiv E (1 : n' → ℤˣ)).symm (z, k)) :
          adelicUnitaryGroup E s × adelicUnitaryGroup E (1 : n' → ℤˣ)) =
        (g, ofFinite E 1 k) * (ofInfinite E s 1, ofInfinite E 1 z) := by
      rw [Prod.mk_mul_mk, map_one, mul_one,
        ← ofFinite_finitePart_mul_ofInfinite_infinitePart ((prodEquiv E 1).symm (z, k)),
        finitePart_prodEquiv_symm, infinitePart_prodEquiv_symm]
    rw [h_pt, modKernel_mul, W.pairWeilRep_ofInfinite_modDatum (e' := 0) h𝔪 ha (fun _ _ ↦ by simp),
      hP, ← modKernel_apply]
  -- Rational points of `V` fix the kernel on the left.
  have h_left (γ) (hγ : γ ∈ V.rationalPoints) (h : adelicUnitaryGroup E (1 : n' → ℤˣ)) :
      W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, γ * h) = W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, h) := by
    have := W.apply_pairWeilRep_mul_of_mem_rationalPoints (a := a) (b := b) (h₄ := h₄)
      (h₇ := h₇) hθ S.rationalPoints.one_mem hγ g h
      (W.modDatum (ε := pairSigns 1 s) h𝔪 Ψ (Fock.polyVector _ P))
    rwa [one_mul, ← pairTheta_apply, ← pairTheta_apply, ← modKernel_apply,
      ← modKernel_apply] at this
  -- Integral points fix the kernel on the right, since they fix `Ψ`.
  have h_right : integralAdelicUnitaryGroup E n' ≤ rightTranslationStabilizer
      (ν.real Set.univ • fun k ↦ W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (g, ofFinite E 1 k)) := by
    intro k hk
    rw [mem_rightTranslationStabilizer]
    intro x
    have h_pt : ((g, ofFinite E (1 : n' → ℤˣ) (x * k)) :
          adelicUnitaryGroup E s × adelicUnitaryGroup E (1 : n' → ℤˣ)) =
        (g, ofFinite E 1 x) * (1, ofFinite E 1 k) := by
      rw [Prod.mk_mul_mk, mul_one, map_mul]
    simp only [Pi.smul_apply]
    rw [h_pt, W.modKernel_mul_ofFinite_right a b h₄ h₇ h𝔪 θ hk, hΨ k hk]
  rw [V.integral_cutoffMeasure_eq_doubleCosetClassSum ν (by fun_prop) (h_left · ·)
    (fun k ↦ by simp only [h_inf, integral_const, Pi.smul_apply])
    (isUnitaryLevel_integralAdelicUnitaryGroup E n') h_right, Subgroup.relIndex_self,
    Nat.cast_one, inv_one, one_smul, doubleCosetClassSum_smul]

end TauCeti.WeilData
