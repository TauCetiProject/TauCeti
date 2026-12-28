/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.ShortPair

/-!
# Absolute sums in the short pair estimate

Apply the short pair estimate to finite combinations of functionals with coefficients in the
unit circle. Choosing the phases after evaluating on the test vector gives a bound for
the absolute sum with the same moment and height exponents. In applications the functionals
are the theta values of the rational matrix slices.

## Attribution

The phase argument is motivated by the theta application in
`New.Space.Splitting.exists_tsum_thetaTerm_schrodingerOp_le` and its short pair construction
`exists_isShortPair_sum_homSlice` in `src/Lib/Weil/DualPair/ThetaIntegrals.lean` (lines 239–317)
of https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). Here the family is arbitrary, the short
pairs are inputs and the bound retains the moment and height exponents of the scalar estimate.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix MeasureTheory NumberField
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti

open ReproducingModel

namespace WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ}

variable [DecidableEq (InfinitePlace E)] {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7) (a b : normOneAutomorphicCharacters E)
  {P : Set (HeightOneSpectrum (𝓞 E))}

/-- **Short pair decay for a family of linear forms.** Suppose `ρ ≥ 1`, `H > 0`, the moment
`M_{N+A}(v)` is finite and every finite sum of `‖ℓᵢ(ω(g,h) f)‖` is at most `Y ‖f‖ (ρ H)^A`.
For `H > 2` suppose each finite combination with coefficients of modulus one admits a short
pair of size at most `2 Z ρ / H`. The pair may depend on the finite set and the coefficients.
Then the values are absolutely summable on every input, and
`(∑ᵢ ‖ℓᵢ(ω(g,h)(v ⊗ Ψ·f₀))‖) H^N ≤ C M_{N+A}(v) ρ^(N+2A)`,
where `C` is independent of `S, T, v, g, h, ℓ, ρ, H`. -/
theorem exists_tsum_norm_apply_pairWeilRep_mul_pow_le
    (hc : indicatorOne (K := E) P * star (indicatorOne (K := E) P) = 0)
    {Ψ : (n' × n → 𝔸ᶠ[E]) → ℂ} (hΨ : IsSchwartzBruhatAbove P Ψ)
    {f₀ : W.spaceOfData (pairSigns s' s)} (hf₀ : f₀ ∈ W.finitePart (pairSigns s' s)) (N A : ℕ)
    (Y Z : ℝ) (ι p q : Type*) [Finite p] [Fintype q] :
    ∃ C : ℝ, ∀ (S : FramedHermitianSpace E s) (T : FramedHermitianSpace E s')
      (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s' s)))
      (g : adelicUnitaryGroup E s) (h : adelicUnitaryGroup E s')
      (ℓ : ι → W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (ρ H : ℝ),
      Fock.moment (N + A) v ≠ ⊤ → 1 ≤ ρ → 0 < H →
      (∀ f (I : Finset ι), ∑ i ∈ I, ‖ℓ i (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖ ≤
        Y * ‖f‖ * (ρ * H) ^ A) →
      (2 < H → ∀ (I : Finset ι) (u : ι → ℂ), (∀ i, ‖u i‖ = 1) →
        ∃ (d : p → n' → E) (c : q → n → E) (x y : ℝ),
        W.IsShortPair S T g h (∑ i ∈ I, u i • ℓ i) Ψ d c x y (Z * ρ * (2 / H))) →
      (∀ f, Summable (fun i ↦ ‖ℓ i (W.pairWeilRep s s' a b h₄ h₇ (g, h) f)‖)) ∧
      (∑' i, ‖ℓ i (W.pairWeilRep s s' a b h₄ h₇ (g, h) (W.realIntegrated (pairSigns s' s) v
          (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩
            f₀)))‖) * H ^ N ≤
        C * (Fock.moment (N + A) v).toReal * ρ ^ (N + 2 * A) := by
  obtain ⟨C, hC⟩ := W.exists_norm_apply_pairWeilRep_mul_pow_le h₄ h₇ a b hc hΨ hf₀ N A Y Z p q
  refine ⟨C, ?_⟩
  intro S T v g h ℓ ρ H hv hρ hH hbound hshort
  refine ⟨fun f ↦ summable_of_sum_le (fun _ ↦ norm_nonneg _) (hbound f), ?_⟩
  set ω := W.pairWeilRep s s' a b h₄ h₇ (g, h)
  set F := W.realIntegrated (pairSigns s' s) v
    (W.schrodingerOp (pairSigns s' s) hc ⟨Ψ, W.mem_range_schrodingerCombination hc hΨ⟩ f₀)
  rw [← le_div_iff₀ (pow_pos hH N)]
  refine Real.tsum_le_of_sum_le (fun i ↦ norm_nonneg _) fun I ↦ ?_
  choose u hu hphase using fun i ↦ Complex.exists_norm_eq_mul_self (ℓ i (ω F))
  let L := ∑ i ∈ I, u i • ℓ i
  have eval (f) : L (ω f) = ∑ i ∈ I, u i * ℓ i (ω f) := by simp [L]
  have hL (f) : ‖L (ω f)‖ ≤ Y * ‖f‖ * (ρ * H) ^ A := by
    rw [eval]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans
      (hbound f I))
    rw [norm_mul, hu, one_mul]
  have he : ‖L (ω F)‖ = ∑ i ∈ I, ‖ℓ i (ω F)‖ := by
    simp only [eval, ← hphase, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  rw [le_div_iff₀ (pow_pos hH N)]
  rw [← he]
  exact hC S T v g h L ρ H hv hρ hH hL fun h₂ ↦ hshort h₂ I u hu

end WeilData

end TauCeti
