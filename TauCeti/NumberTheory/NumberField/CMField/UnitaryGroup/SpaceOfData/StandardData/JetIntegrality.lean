/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.StandardData.ThetaProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.JetIntegrality

/-!
# Integrality of the jets of standard data

Let `L` be a CM lattice with CM parameter `d` (squarefree, `d ≡ 7 mod 8`), let `conj δ` be a
self-isogeny of `L` with `δ ≠ 0`, and let `a₀` be a number such that the entries of
`a₀ • frameMatrix` are integral under `ι`. The jets of the theta functions of standard data along
polynomials with integral coefficients are then integral at the scale `conj δ * d * a₀`, under the
hypotheses of `TauCeti.WeilData.exists_map_jetSeries_eq_prod_pow_mul_of_mem_standardData`. This
follows from the expansion of their jet series as theta products given by that theorem and the
integrality of jets of products of theta functions of CM lattices
(`PeriodPair.IsCMLattice.norm_jetPairing_prod_pow_mul_subst_le_one`). When moreover `a₀ ≠ 0`,
the jet along a homogeneous polynomial of degree `l` with integral coefficients at any other scale
`c'` has norm at most `‖ι (c' / (conj δ * d * a₀))‖ ^ l`.

## Main results

* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_one_of_mem_standardData`.
* `TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_of_mem_standardData`.

## Attribution

Adapted from `New.Parameters.norm_jet_jetSeries_le_one` and
`New.Parameters.norm_jet_jetSeries_le_pow` in
`src/New/Derivatives/Vacuum/Divisibility.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Complex Matrix NumberField PowerSeries TauCeti IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq (InfinitePlace E)]
  {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation ℂ Γ₀)
  {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K)

variable {W} {I : Type*} [Fintype I] {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}
  {b : ℂ} {w : I → E} {m : I → ℕ} {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
  {F : W.spaceOfData (1 : n → ℤˣ)} {δ : ℂ} {N : ℕ}

/-- **The jets of standard data are integral.** Under the hypotheses of
`TauCeti.WeilData.exists_map_jetSeries_eq_prod_pow_mul_of_mem_standardData`, let `a₀` make the
entries of the frame matrix integral under `ι`. Then for every `f` in the standard data
`𝒟(δ₀, S)` of scale `c ^ #n` and every polynomial `Q` whose coefficients are integral under `ι`,
the jet `Q(∂) J(f)(0)` of the jet series of `f` at the scale `conj δ * (d : ℂ) * a₀` is integral
under `ι`. -/
theorem norm_map_jetPairing_jetSeries_le_one_of_mem_standardData
    (hvι : ∀ z, v z ≤ 1 → ‖ι z‖ ≤ 1) (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d)
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (m i.1) 0 0) F)
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0) {c : ℂ}
    {J : Type*} [Fintype J] {y : J → n → E} {e : J → ℂ} (he : ∀ j, v (e j) ≤ 1)
    (hexp : W.integralVacuum c 1 =
      ∑ j, e j • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y j))) F)
    {δ₀ : 𝓞 E} {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    (htors : ∀ j (γ : n → E), W.finImage γ - W.finImage (y j) ∈ integralAfter (𝓞 E) E n δ₀ S →
      ∃ k₀ : ℕ, ‖ι k₀‖ = 1 ∧
        ∀ i, (k₀ * δ) * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice)
    {a₀ : ℂ} (hframe : ∀ i p, ‖ι (a₀ * W.frameMatrix n b w i p)‖ ≤ 1)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} (hQ : ∀ s, ‖ι (Q.coeff s)‖ ≤ 1)
    {f : W.spaceOfData (1 : n → ℤˣ)} (hf : f ∈ W.standardData v 1 δ₀ S (c ^ Fintype.card n)) :
    ‖ι (MvPolynomial.jetPairing Q (W.jetSeries θ (conj δ * (d : ℂ) * a₀) f))‖ ≤ 1 := by
  obtain ⟨k, hk, H, hH⟩ := exists_map_jetSeries_eq_prod_pow_mul_of_mem_standardData v ι hvι h hd
    hsq hF hiso hδ he hexp htors (conj δ * (d : ℂ) * a₀) hf
  have hk0 : (k : ℂ) ≠ 0 := by
    rintro h0
    rw [h0, map_zero, norm_zero] at hk
    exact zero_ne_one hk
  have hcδ : conj δ ≠ 0 := (map_ne_zero _).2 hδ
  -- The forms are `d` times forms with integral coefficients.
  let ν : (Σ i : I × n, Fin (m i.1)) → InfinitePlace E × n → Subring.unitClosedBall K :=
    fun q p ↦ ⟨ι (a₀ * W.frameMatrix n b w q.1 p / k), by
      rw [Subring.mem_unitClosedBall, map_div₀, norm_div, hk, div_one]
      exact hframe q.1 p⟩
  have hB (i : I × n) :
      ∑ p, ι (conj δ * (d : ℂ) * a₀ / conj (k * δ) * W.frameMatrix n b w i p) •
          MvPowerSeries.X (R := K) p =
        ∑ p, ((d : K) * ι (a₀ * W.frameMatrix n b w i p / k)) • MvPowerSeries.X (R := K) p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1
    rw [← map_natCast ι, ← map_mul, map_mul (starRingEnd ℂ), map_natCast]
    congr 1
    field_simp
  -- The polynomial has integral coefficients.
  obtain ⟨Q', hQ'⟩ : Q.map ι ∈ Set.range (MvPolynomial.map
      (algebraMap (Subring.unitClosedBall K) K)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx ↦ ?_
    obtain ⟨s, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 (Finset.mem_coe.1 hx)
    rw [MvPolynomial.coeff_map]
    exact ⟨⟨ι (Q.coeff s), Subring.mem_unitClosedBall.2 (hQ s)⟩, rfl⟩
  have key := h.norm_jetPairing_prod_pow_mul_subst_le_one hd hsq ι ν (fun _ ↦ 1) (k ^ 2 * N) H Q'
  rw [MvPolynomial.map_jetPairing, hH, ← hQ']
  simp only [hB]
  simpa only [pow_one, ν, Fintype.prod_sigma, Fin.prod_const] using key

/-- **The jets of standard data at other scales.** Under the hypotheses of
`TauCeti.WeilData.norm_map_jetPairing_jetSeries_le_one_of_mem_standardData`, with
`conj δ * d * a₀ ≠ 0`, the jet of `f` at a scale `c'` along a homogeneous `Q` of degree `l` with
integral coefficients has norm at most `‖ι (c' / (conj δ * d * a₀))‖ ^ l`. -/
theorem norm_map_jetPairing_jetSeries_le_of_mem_standardData
    (hvι : ∀ z, v z ≤ 1 → ‖ι z‖ ≤ 1) (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7)
    (hsq : Squarefree d)
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (m i.1) 0 0) F)
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0) {c : ℂ}
    {J : Type*} [Fintype J] {y : J → n → E} {e : J → ℂ} (he : ∀ j, v (e j) ≤ 1)
    (hexp : W.integralVacuum c 1 =
      ∑ j, e j • W.dataHeisenbergRep 1 (W.finVec (W.finImage (y j))) F)
    {δ₀ : 𝓞 E} {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    (htors : ∀ j (γ : n → E), W.finImage γ - W.finImage (y j) ∈ integralAfter (𝓞 E) E n δ₀ S →
      ∃ k₀ : ℕ, ‖ι k₀‖ = 1 ∧
        ∀ i, (k₀ * δ) * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice)
    {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (hframe : ∀ i p, ‖ι (a₀ * W.frameMatrix n b w i p)‖ ≤ 1)
    {Q : MvPolynomial (InfinitePlace E × n) ℂ} {l : ℕ} (hQl : Q.IsHomogeneous l)
    (hQ : ∀ s, ‖ι (Q.coeff s)‖ ≤ 1)
    {f : W.spaceOfData (1 : n → ℤˣ)} (hf : f ∈ W.standardData v 1 δ₀ S (c ^ Fintype.card n))
    (c' : ℂ) :
    ‖ι (MvPolynomial.jetPairing Q (W.jetSeries θ c' f))‖ ≤
      ‖ι (c' / (conj δ * (d : ℂ) * a₀))‖ ^ l := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : conj δ * (d : ℂ) * a₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hδ) hd0) ha₀
  have hb := norm_map_jetPairing_jetSeries_le_one_of_mem_standardData v ι hvι h hd hsq hF hiso hδ
    he hexp htors hframe hQ hf
  rw [W.jetPairing_jetSeries_of_isHomogeneous hQl] at hb ⊢
  conv_lhs => rw [show c' = c' / (conj δ * (d : ℂ) * a₀) * (conj δ * (d : ℂ) * a₀) from
    (div_mul_cancel₀ c' hs).symm, mul_pow, mul_assoc, map_mul, norm_mul, map_pow, norm_pow]
  exact mul_le_of_le_one_right (by positivity) hb

end TauCeti.WeilData
