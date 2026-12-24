/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta
public import TauCeti.RingTheory.WittVector.KisinMap
import TauCeti.FieldTheory.Finite.PowNeOne
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Checks for the Kisin maps and their specializations

Let `ι₀ = TauCeti.WittVector.kisinMap p σ ϖ : W(k)⟦u⟧ → W(R)` be the Kisin map, `u ↦ [ϖ]`, and
`ι₁ = φ ∘ ι₀` its Frobenius twist. The checks:

* `ι₁` sends `u` to `[ϖ] ^ p` and uses the Witt vector Frobenius on coefficients;
* reducing `ι₁` along a map `ρ` killing `ϖ` is the specialization `ε₁`, evaluation at `u = 0`
  followed by the Witt vector Frobenius, composed with `W(ρ ∘ σ)`;
* the twisted Fontaine map `θ' = θ ∘ φ⁻¹` turns `ι₁` into `θ ∘ ι₀`;
* for `k = 𝔽_{p²}` the specialization `ε₁` is not evaluation at `u = 0`: it moves the
  Teichmüller representative of an element outside `𝔽_p`;
* there is no ring homomorphism `W(𝔽_p^alg) → ℤ_p`, so the coefficient lift of a Breuil–Kisin ring
  over an arithmetic base cannot start from the Witt vectors of an algebraically closed residue
  field: reduction modulo `p` would embed `𝔽_p^alg` into `𝔽_p`.
-/

public section

open PowerSeries Ideal _root_.WittVector TauCeti.WittVector

namespace TauCeti.Examples.KisinMap

variable {p : ℕ} [hp : Fact p.Prime]

section Frame

variable {k R : Type*} [CommRing k] [CommRing R] [CharP R p] [PerfectRing R p] (σ : k →+* R)
  (ϖ : R) [IsAdicComplete (span {ϖ}) R]

/-- `ι₁ = φ ∘ ι₀` sends `u` to `[ϖ] ^ p`. -/
example : frobenius (kisinMap p σ ϖ X) = teichmuller p ϖ ^ p := by
  simp

/-- `ι₁` applies the Witt vector Frobenius to the coefficients. -/
example (a : WittVector p k) : frobenius (kisinMap p σ ϖ (C a)) = map σ (frobenius a) := by
  simp

/-- Reducing `ι₁` along `ρ` with `ρ ϖ = 0` is `ε₁ = F ∘ (u ↦ 0)` followed by `W(ρ ∘ σ)`. -/
example {R' : Type*} [CommRing R'] (ρ : R →+* R') (hρ : ρ ϖ = 0)
    (f : (WittVector p k)⟦X⟧) :
    map ρ (frobenius (kisinMap p σ ϖ f)) = map (ρ.comp σ) (frobenius (constantCoeff f)) := by
  rw [map_frobenius, map_kisinMap σ ϖ ρ hρ, map_frobenius]

end Frame

/-- The twisted Fontaine map `θ' = θ ∘ φ⁻¹` turns `ι₁ = φ ∘ ι₀` into `θ ∘ ι₀`. -/
example {k A : Type*} [CommRing k] [CommRing A] [Fact ¬IsUnit (p : A)]
    [IsAdicComplete (span {(p : A)}) A] (σ : k →+* PreTilt A p) (ϖ : PreTilt A p)
    [IsAdicComplete (span {ϖ}) (PreTilt A p)] (f : (WittVector p k)⟦X⟧) :
    TauCeti.WittVector.fontaineThetaShifted A p 1 (frobenius (kisinMap p σ ϖ f)) =
      fontaineTheta A p (kisinMap p σ ϖ f) :=
  TauCeti.WittVector.fontaineThetaShifted_one_frobenius _

/-- For `k = 𝔽_{p²}`, the specialization `ε₁ = F ∘ (u ↦ 0)` of `W(k)⟦u⟧` is not evaluation at
`u = 0`: it moves the Teichmüller representative of some `a ∉ 𝔽_p`. -/
example : ∃ a : GaloisField p 2, frobenius (constantCoeff
    (C (teichmuller p a) : (WittVector p (GaloisField p 2))⟦X⟧)) ≠ teichmuller p a := by
  obtain ⟨a, -, ha⟩ := TauCeti.FiniteField.exists_ne_zero_pow_ne_pow (F := GaloisField p 2)
    (m := 1) (n := p) hp.out.one_lt (by
      rw [GaloisField.card p 2 two_ne_zero]
      have := hp.out.two_le
      rw [Nat.sub_add_cancel hp.out.one_le]
      nlinarith)
  refine ⟨a, fun h ↦ ha ?_⟩
  have h0 := congrArg (WittVector.coeff · 0) h
  simp only [constantCoeff_C, frobenius_teichmuller, ← map_pow, teichmuller_coeff_zero] at h0
  rw [pow_one, h0]

/-- **There is no ring homomorphism `W(𝔽_p^alg) → ℤ_p`.** Reducing modulo `p` and restricting to
Teichmüller representatives would give a ring homomorphism from the infinite field `𝔽_p^alg` to
`𝔽_p`, which is injective. -/
theorem isEmpty_ringHom_wittVector_algebraicClosure_padicInt :
    IsEmpty (WittVector p (AlgebraicClosure (ZMod p)) →+* ℤ_[p]) := by
  refine ⟨fun f ↦ ?_⟩
  let g := PadicInt.toZMod.comp f
  -- `g` kills `p`, hence every Witt vector with vanishing zeroth coordinate.
  have hg (x : WittVector p (AlgebraicClosure (ZMod p))) (hx : x.coeff 0 = 0) : g x = 0 := by
    obtain ⟨y, rfl⟩ := mem_span_singleton.mp ((mem_span_p_iff_coeff_zero_eq_zero x).mpr hx)
    simp [g]
  let h : AlgebraicClosure (ZMod p) →+* ZMod p :=
    { toFun x := g (teichmuller p x)
      map_one' := by simp
      map_mul' := by simp
      map_zero' := by simp
      map_add' x y := by
        rw [← sub_eq_zero, sub_add_eq_sub_sub, ← map_sub, ← map_sub]
        exact hg _ (by rw [← constantCoeff_apply, map_sub, map_sub]; simp [constantCoeff_apply]) }
  have := Finite.of_injective h h.injective
  exact not_finite (AlgebraicClosure (ZMod p))

end TauCeti.Examples.KisinMap
