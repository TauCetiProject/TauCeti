/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.TightFrameProduct
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Integrality
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Jets of translates of theta resolution products

Let `F` be a resolution product of copies of the theta function of a CM lattice along a tight
frame. The jet series of a translate `ϱ(finVec (finImage γ)) F`, read through a ring map `ι`, is
a power of a product of copies of `Θ` along linear forms times a series in the substituted
coordinates `Y`, when an isogeny of degree `N` sends the frame coordinates of `γ` into the
lattice (Div §4.9 (b), `exists_prod_subst_twistedTranslate_eq_prod_pow_mul`).

## Main results

* `TauCeti.WeilData.IsResolutionProduct.exists_map_jetSeries_translate_eq_prod_pow_mul`.

## Attribution

Adapted from the product step of `New.Parameters.mem_thetaMultiples_of_jetSeries_eq_prod` in
`src/New/Derivatives/Vacuum/StandardDataProducts.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Complex Matrix NumberField PowerSeries TauCeti
open scoped ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} {W : WeilData Φ}
  {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I]

/-- A product over a sigma type `Σ i, Fin (m i)` of terms depending only on the first coordinate
is the product of the `m i`-th powers. -/
theorem prod_sigma_fin_fst {κ M : Type*} [Fintype κ] [CommMonoid M] (m : κ → ℕ) (A : κ → M) :
    ∏ q : Σ i, Fin (m i), A q.1 = ∏ i, A i ^ m i := by
  rw [Fintype.prod_sigma]
  simp

/-- A linear form `∑ p, a p • X p` has constant coefficient zero. -/
theorem constantCoeff_sum_smul_X {σ R : Type*} [CommRing R] [Fintype σ] (a : σ → R) :
    MvPowerSeries.constantCoeff (∑ p, a p • MvPowerSeries.X (R := R) p) = 0 := by
  simp [MvPowerSeries.smul_eq_C_mul]

/-- **Jets of the rational translates of a resolution product of theta powers.** Let `F` be a
resolution product of the powers `θ ^ m i.1` of the theta function of a CM lattice `L`
(squarefree `d ≡ 7 mod 8`), let `conj δ` be a degree-`N` self-isogeny of `L` with `δ ≠ 0`, and let
`γ` be a rational vector such that `δ` takes the rows of the frame matrix at the real image of `γ`
into the periods of `L`. Then the jet series at `conj δ * c` of the translate of `F` by
`finImage γ`, read through `ι`, is `(∏ᵢ Θ(Bᵢ) ^ m i.1) ^ N` times a series over `𝒪` in the
`Y(Bᵢ)`, where `Bᵢ` is the linear form of the `i`-th row of `c • frameMatrix`. -/
theorem IsResolutionProduct.exists_map_jetSeries_translate_eq_prod_pow_mul
    [DecidableEq (InfinitePlace E)] {L : PeriodPair} {d : ℕ} {t a₁ : ℂ}
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) {K : Type*} [NormedField K]
    [IsUltrametricDist K] (ι : ℂ →+* K) {b : ℂ} {w : I → E} {m : I → ℕ}
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ} {F : W.spaceOfData (1 : n → ℤˣ)}
    (hF : W.IsResolutionProduct L b w m θ (fun i ↦ L.monomialSection t a₁ (m i.1) 0 0) F)
    {δ : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0)
    {γ : n → E} (hγ : ∀ i, δ * (W.frameMatrix n b w *ᵥ W.realImage γ) i ∈ L.lattice) (c : ℂ) :
    ∃ H : MvPowerSeries (Σ i : I × n, Fin (m i.1)) (Subring.unitClosedBall K),
      (W.jetSeries θ (conj δ * c) (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) F)).map ι =
        (∏ i : I × n, (((taylorSeries (L.translatedTheta t) 0).map ι).subst
          (∑ p, ι (c * W.frameMatrix n b w i p) • MvPowerSeries.X p)) ^ m i.1) ^ N *
        MvPowerSeries.subst (fun q : Σ i : I × n, Fin (m i.1) ↦
          ((taylorSeries (L.translatedY t a₁) 0).map ι).subst
            (∑ p, ι (c * W.frameMatrix n b w q.1 p) • MvPowerSeries.X p)) H := by
  set B : I × n → MvPowerSeries (InfinitePlace E × n) K :=
    fun i ↦ ∑ p, ι (c * W.frameMatrix n b w i p) • MvPowerSeries.X p
  set D := ZLattice.sigmaSignData L.lattice
  set u : I × n → ℂ := fun i ↦ -(W.frameMatrix n b w *ᵥ W.realImage γ) i
  obtain ⟨H, hH⟩ := h.exists_prod_subst_twistedTranslate_eq_prod_pow_mul hd hsq ι hiso hδ
    (σ := Σ i : I × n, Fin (m i.1)) (v := fun q ↦ u q.1)
    (fun q ↦ by simpa only [u, mul_neg] using neg_mem (hγ q.1)) (b := fun q ↦ B q.1)
    (fun q ↦ constantCoeff_sum_smul_X _)
  refine ⟨H, ?_⟩
  have hB0 (i : I × n) : MvPowerSeries.constantCoeff (B i) = 0 := constantCoeff_sum_smul_X _
  have hfac (i : I × n) :
      ((taylorSeries ((m i.1 • D).twistedTranslate (u i)
          (fun z ↦ L.monomialSection t a₁ (m i.1) 0 0 z)) 0).subst
        (∑ p, (conj δ * c * W.frameMatrix n b w i p) • MvPowerSeries.X p)).map ι =
        (((taylorSeries (D.twistedTranslate (u i) (L.translatedTheta t)) 0).map ι).subst
          (ι (conj δ) • B i)) ^ m i.1 := by
    have hfun : (fun z ↦ L.monomialSection t a₁ (m i.1) 0 0 z) = L.translatedTheta t ^ m i.1 := by
      funext z
      simp [PeriodPair.monomialSection_apply]
    have han : AnalyticAt ℂ (D.twistedTranslate (u i) (L.translatedTheta t)) 0 :=
      (D.differentiable_twistedTranslate (u i) (L.differentiable_translatedTheta t)).analyticAt 0
    have hs : PowerSeries.HasSubst
        (∑ p, (conj δ * c * W.frameMatrix n b w i p) • MvPowerSeries.X (R := ℂ) p) :=
      PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_sum_smul_X _)
    have hlin : (∑ p, (conj δ * c * W.frameMatrix n b w i p) • MvPowerSeries.X (R := ℂ) p).map ι =
        ι (conj δ) • B i := by
      change _ = ι (conj δ) • ∑ p, ι (c * W.frameMatrix n b w i p) • MvPowerSeries.X p
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_smul, ← map_mul, ← mul_assoc, MvPowerSeries.smul_eq_C_mul,
        MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
    rw [hfun, AppellHumbertData.twistedTranslate_pow, taylorSeries_pow han,
      PowerSeries.map_subst hs, map_pow, hlin,
      subst_pow (PowerSeries.HasSubst.of_constantCoeff_zero (by
        rw [MvPowerSeries.smul_eq_C_mul, map_mul, hB0 i, mul_zero]))]
  rw [hF.jetSeries_translate, map_prod]
  refine (Finset.prod_congr rfl fun i _ ↦ hfac i).trans ?_
  have e1 := prod_sigma_fin_fst (fun i : I × n ↦ m i.1) fun i ↦
    ((taylorSeries (D.twistedTranslate (u i) (L.translatedTheta t)) 0).map ι).subst
      (ι (conj δ) • B i)
  have e2 := prod_sigma_fin_fst (fun i : I × n ↦ m i.1) fun i ↦
    ((taylorSeries (L.translatedTheta t) 0).map ι).subst (B i)
  refine e1.symm.trans (hH.trans ?_)
  rw [e2]

end TauCeti.WeilData
