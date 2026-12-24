/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.IsogenyFormalGroup
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.IntegralCoefficients
public import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Isogeny.Pullback
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Isogenies and torsion translates act integrally on CM theta series

Let `(L, t, a₁)` be a CM lattice for a squarefree `d ≡ 7 mod 8` (`PeriodPair.IsCMLattice`), and let
`ι : ℂ →+* K` be a ring homomorphism into an ultrametric normed field `K` (closed unit ball
`𝒪 = Subring.unitClosedBall K`). Write `θ = L.translatedTheta t`, `y = L.translatedY t a₁`, and
`𝒪⟦y⟧` for `PowerSeries.substSubring 𝒪 ((taylorSeries y 0).map ι)`.

* `PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul`: under a
  degree-`N` isogeny `z ↦ a * z` from `L` to a lattice `L'` with CM point `t'`, a degree-`k`
  section `g` with integral torsion values has rescaled series in `(θ ^ N) ^ k · 𝒪⟦y⟧`.
* `PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul`: rescaling
  `θ'` lies in `θ ^ N · 𝒪⟦y⟧` for any CM point `t'` of `L'`.
* `PeriodPair.IsCMLattice.rescale_map_taylorSeries_translatedY_mem_substSubring`: if `L'` is also
  a CM lattice (`PeriodPair.IsCMLattice d t' a₁'`) and `a • Λ ≤ Λ'`, rescaling `y'` lies in
  `𝒪⟦y⟧`.
* `PeriodPair.IsCMLattice.rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder`:
  rescaling `y` by a multiplier of `L` lies in `𝒪⟦y⟧`.
* `PeriodPair.IsCMLattice.norm_map_le_one_of_smul_le`: if `L'` is also a CM lattice
  (`PeriodPair.IsCMLattice d t' a₁'`) and `a • Λ ≤ Λ'`, then `‖ι a‖ ≤ 1`.

Finally,
`PeriodPair.IsCMLattice.exists_rescale_map_taylorSeries_twistedTranslate_translatedTheta_eq_pow_mul`
shows that for `δ ≠ 0`, a degree-`N` self-isogeny `conj δ` of `L`, and `δ * v ∈ Λ`, rescaling
`T_v θ` lies in `θ ^ N · 𝒪⟦y⟧`, and
`PeriodPair.IsCMLattice.exists_prod_subst_twistedTranslate_eq_prod_pow_mul` takes the product of
these statements along multivariate series `b i` without constant term:
`∏ᵢ (T_{v i} θ)(conj δ · b i)` is `(∏ᵢ θ(b i)) ^ N` times a series over `𝒪` in the `y(b i)`.

Over a field `K` of characteristic zero, let `h_c` be the homomorphism of formal group laws in
the parameter `y` from `L` to `L'` with linear coefficient `c`
(`TauCeti.FormalGroupHom.ofCoeffOne`), so that `h_c(y_L(z)) = y_{L'}(c z)`
(`PeriodPair.IsNormalizedPointed.subst_ofCoeffOne_map_taylorSeries_translatedY`). If `L` and `L'`
are CM lattices and `a • Λ ≤ Λ'`, the series of `y_{L'}(a z)` in `y_L` with coefficients in `𝒪`
is `h_{ι a}`, so `h_{ι a}` has coefficients in `𝒪`
(`PeriodPair.IsCMLattice.coeff_toPowerSeries_ofCoeffOne_mem_unitClosedBall`).

## Provenance

The underlying integrality of formal-group expansions of isogenies of elliptic curves with good
reduction is classical (see J. H. Silverman, _The Arithmetic of Elliptic Curves_, Chapter IV and
Chapter VII). The CM theta-series formulation and proofs here are adapted from
`New.CMLattice.exists_rescale_eq_theta_pow_mul`, `exists_rescale_theta_eq_theta_pow_mul`,
`rescale_translatedY_mem_integralSeriesRing`, `norm_le_one_of_mapsTo_lattice`, and
`exists_rescale_twistedTranslate_eq_theta_pow_mul` in `Lib/CM/Integrality/IsogenyIntegrality.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to `PeriodPair.IsCMLattice` (squarefree `d ≡ 7 mod 8`)
and any ultrametric normed field `K`. The integrality of `h_{ι a}` has no counterpart there: it
combines the pullback of `y` above with the uniqueness of `h_c`
(`PeriodPair.IsNormalizedPointed.toPowerSeries_ofCoeffOne_eq_of_subst_eq`). The product over
several series is adapted from `New.CMLattice.exists_prod_twistedTranslate_eq_thetaProd_mul` in
`src/New/Derivatives/Vacuum/StandardDataProducts.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), where the series `b i` are linear
forms over `ℂ_[p]`.
-/

public section

open Complex PowerSeries TauCeti
open scoped ComplexConjugate NNReal Pointwise Real

namespace PeriodPair.IsCMLattice

section Helpers

private theorem norm_twistedTranslate_translatedTheta_zero_le_one_of_isCMPoint {L' : PeriodPair}
    {d : ℕ} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    {K : Type*} [NormedField K] [IsUltrametricDist K] (ι : ℂ →+* K)
    {u : ℂ} {n : ℕ} (hn : n ≠ 0) (hnu : (n : ℂ) * u ∈ L'.lattice) :
    ‖ι ((ZLattice.sigmaSignData L'.lattice).twistedTranslate u (L'.translatedTheta t') 0)‖ ≤ 1 := by
  obtain ⟨c, t₁, a₁', hc⟩ := L'.exists_isCMLattice_smul fun _ hl ↦ h'.cmOmega_mul_mem hl
  have hsub : t₁ - (c : ℂ) * t' ∈ (c • L').lattice := hc.isCMPoint.sub_mem_lattice hd (h'.smul c)
  have hθ_eq : (c • L').translatedTheta ((c : ℂ) * t') = (c • L').translatedTheta t₁ :=
    (PeriodPair.translatedTheta_eq_of_sub_mem hsub).symm
  have hcu : (n : ℂ) * ((c : ℂ) * u) ∈ (c • L').lattice := by
    rwa [mul_left_comm, PeriodPair.mul_mem_lattice_smul_iff]
  rw [← L'.twistedTranslate_translatedTheta_smul c t' u 0, mul_zero, hθ_eq]
  exact hc.isNormalizedPointed.norm_twistedTranslate_translatedTheta_zero_le_one ι
    (hc.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hn hcu

end Helpers

variable {L : PeriodPair} {d : ℕ} {t a₁ : ℂ} {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- **Pullback of integral theta sections under a CM isogeny.** If `a` is an isogeny of degree `N`
from a CM lattice `L` to a lattice `L'` with CM point `t'` (for squarefree `d ≡ 7 mod 8`), and `g`
is a theta function of degree `k` for `(L', t')` with integral torsion values at `ι`, then the
rescaled series `((taylorSeries g 0).map ι).rescale (ι a)` lies in `(θ_L ^ N) ^ k · 𝒪⟦y_L⟧`. -/
theorem exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {a : ℂ} {N k : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N)
    {g : ℂ → ℂ}
    (hg : g ∈ (k • (ZLattice.sigmaSignData L'.lattice + AppellHumbertData.ofAddChar
      ((ZLattice.sigmaSignData L'.lattice).riemannChar t'))).thetaSpace)
    (hg_int : ∀ u : ℂ, ∀ n : ℕ, n ≠ 0 → (n : ℂ) * u ∈ L'.lattice →
      ‖ι ((k • ZLattice.sigmaSignData L'.lattice).torsionValue g u)‖ ≤ 1) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries g 0).map ι).rescale (ι a) =
        (((taylorSeries (L.translatedTheta t) 0).map ι) ^ N) ^ k * u := by
  have hmem := h.isCMPoint.comp_mul_mem_thetaSpace_of_isIsogeny h' hd hiso hg
  have hres := h.isNormalizedPointed.exists_map_taylorSeries_eq_translatedTheta_pow_mul ι
    (h.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hmem
    (fun _ _ hn hnu ↦ norm_map_torsionValue_comp_mul_le_one hiso ι hg_int hn hnu)
  have han : AnalyticAt ℂ g 0 :=
    (AppellHumbertData.differentiable_of_mem_thetaSpace hg).analyticAt 0
  simpa only [taylorSeries_comp_mul_left_zero han, ← PowerSeries.rescale_map, pow_mul'] using hres

/-- **Pullback of `θ` under a CM isogeny.** Under an isogeny `z ↦ a * z` of degree `N` from a CM
lattice `L` to a lattice `L'` with CM point `t'` (for squarefree `d ≡ 7 mod 8`), the rescaled
series of `θ_{L', t'}` lies in `θ_L ^ N · 𝒪⟦y_L⟧`. -/
theorem exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' : ℂ} (h' : L'.IsCMPoint d t') (hd : d % 8 = 7) (hsq : Squarefree d)
    (ι : ℂ →+* K) {a : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L'.lattice a N) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries (L'.translatedTheta t') 0).map ι).rescale (ι a) =
        ((taylorSeries (L.translatedTheta t) 0).map ι) ^ N * u := by
  have hres := h.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul h' hd hsq ι hiso
    (k := 1) (by rw [one_nsmul]; exact L'.translatedTheta_mem_thetaSpace t') fun _ _ hn hnu ↦ by
      rw [one_nsmul, AppellHumbertData.torsionValue_def]
      exact norm_twistedTranslate_translatedTheta_zero_le_one_of_isCMPoint h' hd hsq ι hn hnu
  simpa only [pow_one] using hres

/-- **Pullback of `y` under a CM isogeny.** If `L` and `L'` are CM lattices for squarefree
`d ≡ 7 mod 8` and `a • L.lattice ≤ L'.lattice`, then the rescaled series of `y_{L'}` lies in
`𝒪⟦y_L⟧`. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' a₁' : ℂ} (h' : L'.IsCMLattice d t' a₁') (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {a : ℂ} (ha : a • L.lattice ≤ L'.lattice) :
    ((taylorSeries (L'.translatedY t' a₁') 0).map ι).rescale (ι a) ∈
      PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  have hiso := ZLattice.isIsogeny_relIndex L.lattice ha
  have hcube_eq : (taylorSeries (L'.cubicSection t' a₁') 0).map ι =
      (taylorSeries (L'.translatedY t' a₁') 0).map ι *
        ((taylorSeries (L'.translatedTheta t') 0).map ι) ^ 3 := by
    have hm : L'.monomialSection t' a₁' 0 0 1 = L'.cubicSection t' a₁' := by
      simp [PeriodPair.monomialSection_eq_mul_pow]
    have h0 := congrArg (PowerSeries.map ι)
      (h'.isNormalizedPointed.taylorSeries_monomialSection 0 0 1)
    simpa only [hm, map_mul, map_pow, pow_zero, pow_one, one_mul, zero_mul, zero_add,
      mul_comm] using h0
  have hcube := h.exists_rescale_map_taylorSeries_eq_translatedTheta_pow_mul h'.isCMPoint hd hsq ι
    hiso (L'.cubicSection_mem_thetaSpace h'.isNormalizedPointed.two_mul_mem a₁')
    fun _ _ hn hnu ↦ by
      rw [AppellHumbertData.torsionValue_def]
      exact h'.isNormalizedPointed.norm_twistedTranslate_cubicSection_zero_le_one ι
        (h'.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι) hn hnu
  rw [hcube_eq] at hcube
  exact PowerSeries.rescale_mem_substSubring_of_mul_pow
    (L.constantCoeff_map_taylorSeries_translatedTheta h.isNormalizedPointed.notMem ι)
    (L'.constantCoeff_map_taylorSeries_translatedTheta h'.isNormalizedPointed.notMem ι)
    (h.exists_rescale_map_taylorSeries_translatedTheta_eq_pow_mul h'.isCMPoint hd hsq ι hiso) hcube

/-- For a multiplier `α` of a CM lattice `L` (squarefree `d ≡ 7 mod 8`), the rescaled series of `y`
lies in `𝒪⟦y⟧`: this is the pullback of `y` from `L` to itself. -/
theorem rescale_map_taylorSeries_translatedY_mem_substSubring_of_mem_leftOrder
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {α : ℂ}
    (hα : α ∈ L.lattice.leftOrder) :
    ((taylorSeries (L.translatedY t a₁) 0).map ι).rescale (ι α) ∈
      substSubring (Subring.unitClosedBall K) ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
          ι).constantCoeff_y := by
  refine h.rescale_map_taylorSeries_translatedY_mem_substSubring h hd hsq ι fun _ hx ↦ ?_
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
  exact Submodule.mem_leftOrder_iff.1 hα l hl

/-- **Isogeny multipliers between CM lattices are integral.** If `L` and `L'` are CM lattices for
squarefree `d ≡ 7 mod 8` and `a • L.lattice ≤ L'.lattice`, then `‖ι a‖ ≤ 1` for every ring
homomorphism `ι : ℂ →+* K` into an ultrametric normed field `K`. -/
theorem norm_map_le_one_of_smul_le (h : L.IsCMLattice d t a₁) {L' : PeriodPair} {t' a₁' : ℂ}
    (h' : L'.IsCMLattice d t' a₁') (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {a : ℂ}
    (ha : a • L.lattice ≤ L'.lattice) : ‖ι a‖ ≤ 1 :=
  Subring.mem_unitClosedBall.mp <| PowerSeries.mem_of_rescale_mem_substSubring
    (by rw [(h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y]
        exact one_mem _)
    (h'.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).coeff_one_y
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring h' hd hsq ι ha)

/-- **Pullback of a torsion translate of `θ` under a CM self-isogeny.** If `δ ≠ 0`, `conj δ` is a
degree-`N` self-isogeny of a CM lattice `L` (squarefree `d ≡ 7 mod 8`), and `δ * v ∈ L.lattice`,
then the rescaled series of `T_v θ` lies in `θ ^ N · 𝒪⟦y⟧`. -/
theorem exists_rescale_map_taylorSeries_twistedTranslate_translatedTheta_eq_pow_mul
    (h : L.IsCMLattice d t a₁) (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K)
    {δ v : ℂ} {N : ℕ} (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N)
    (hδ : δ ≠ 0) (hv : δ * v ∈ L.lattice) :
    ∃ u ∈ PowerSeries.substSubring (Subring.unitClosedBall K)
        ((taylorSeries (L.translatedY t a₁) 0).map ι)
        (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y,
      ((taylorSeries ((ZLattice.sigmaSignData L.lattice).twistedTranslate v
          (L.translatedTheta t)) 0).map ι).rescale (ι (conj δ)) =
        ((taylorSeries (L.translatedTheta t) 0).map ι) ^ N * u := by
  have hdisc := h.norm_map_pow_four_sub_sixty_four_eq_one hd hsq ι
  have hN : conj δ * δ = N := by rw [← hiso.mul_conj_eq_degree, Complex.conj_conj]
  have hN_ne : N ≠ 0 := fun h0 ↦ by simp [h0, hδ] at hN
  have hNv : (N : ℂ) * v ∈ L.lattice := by rw [← hN, mul_assoc]; exact hiso.mul_mem hv
  have hres := h.isNormalizedPointed.exists_map_taylorSeries_eq_translatedTheta_pow_mul ι hdisc
    (h.isCMPoint.comp_mul_twistedTranslate_mem_thetaSpace_of_isIsogeny hd hiso hv
      (L.translatedTheta_mem_thetaSpace t)) fun _ _ hn hnu ↦ by
      have h1 := PeriodPair.norm_map_torsionValue_comp_mul_le_one (k := 1) hiso ι
        (fun _ _ hn' hnu' ↦ by
          rw [one_nsmul]
          exact (ZLattice.sigmaSignData L.lattice).norm_map_torsionValue_twistedTranslate_le_one ι
            (fun _ _ hn'' hnu'' ↦ by
              rw [AppellHumbertData.torsionValue_def]
              exact h.isNormalizedPointed.norm_twistedTranslate_translatedTheta_zero_le_one
                ι hdisc hn'' (by rwa [nsmul_eq_mul] at hnu''))
            hN_ne (by rwa [nsmul_eq_mul]) hn' (by rwa [nsmul_eq_mul])) hn hnu
      simpa only [one_mul] using h1
  simpa only [taylorSeries_comp_mul_left_zero
    (((ZLattice.sigmaSignData L.lattice).differentiable_twistedTranslate v
      (L.differentiable_translatedTheta t)).analyticAt 0), ← PowerSeries.rescale_map] using hres

omit [IsUltrametricDist K] in
/-- Multivariate series `b i` without constant term, finitely many, substituted into the series of
`y` read through `ι`, can be substituted into multivariate power series. -/
theorem hasSubst_subst_translatedY (h : L.IsCMLattice d t a₁) (ι : ℂ →+* K) {σ τ : Type*}
    [Finite σ] {b : σ → MvPowerSeries τ K} (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    MvPowerSeries.HasSubst fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (b i) :=
  MvPowerSeries.hasSubst_powerSeries_subst
    (HasSubst.of_constantCoeff_zero'
      (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map ι).constantCoeff_y)
    fun i ↦ HasSubst.of_constantCoeff_zero (hb i)

/-- **Products of torsion translates of `θ` under a CM self-isogeny.** Let `δ ≠ 0`, let `conj δ`
be a degree-`N` self-isogeny of a CM lattice `L` (squarefree `d ≡ 7 mod 8`), and let `δ * v i ∈ Λ`
for every `i`. For multivariate series `b i` without constant term, the product over `i` of the
series of `T_{v i} θ` at `ι (conj δ) • b i` is `(∏ᵢ θ(b i)) ^ N` times a series over `𝒪` in the
`y(b i)`. -/
theorem exists_prod_subst_twistedTranslate_eq_prod_pow_mul (h : L.IsCMLattice d t a₁)
    (hd : d % 8 = 7) (hsq : Squarefree d) (ι : ℂ →+* K) {δ : ℂ} {N : ℕ}
    (hiso : ZLattice.IsIsogeny L.lattice L.lattice (conj δ) N) (hδ : δ ≠ 0) {σ τ : Type*}
    [Fintype σ] {v : σ → ℂ} (hv : ∀ i, δ * v i ∈ L.lattice) {b : σ → MvPowerSeries τ K}
    (hb : ∀ i, MvPowerSeries.constantCoeff (b i) = 0) :
    ∃ H : MvPowerSeries σ (Subring.unitClosedBall K),
      ∏ i, ((taylorSeries ((ZLattice.sigmaSignData L.lattice).twistedTranslate (v i)
          (L.translatedTheta t)) 0).map ι).subst (ι (conj δ) • b i) =
        (∏ i, ((taylorSeries (L.translatedTheta t) 0).map ι).subst (b i)) ^ N *
          MvPowerSeries.subst (fun i ↦ ((taylorSeries (L.translatedY t a₁) 0).map ι).subst (b i))
            H := by
  have hY₀ := (h.isNormalizedPointed.isNormalizedCubicParametrization_taylorSeries.map
    ι).constantCoeff_y
  have hYs : HasSubst ((taylorSeries (L.translatedY t a₁) 0).map ι) :=
    HasSubst.of_constantCoeff_zero' hY₀
  have hbs (i : σ) : HasSubst (b i) := HasSubst.of_constantCoeff_zero (hb i)
  have ha := h.hasSubst_subst_translatedY ι hb
  -- On each factor, the series of `T_{v i} θ` at `ι (conj δ) z` is `θ ^ N` times `G i (y)`.
  choose u hu heq using fun i ↦
    h.exists_rescale_map_taylorSeries_twistedTranslate_translatedTheta_eq_pow_mul hd hsq ι hiso
      hδ (hv i)
  choose G hG using fun i ↦ mem_substSubring_iff.1 (hu i)
  refine ⟨∏ i, PowerSeries.subst (MvPowerSeries.X i) (G i), ?_⟩
  rw [← MvPowerSeries.coe_substAlgHom ha, map_prod, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [MvPowerSeries.coe_substAlgHom, subst_smul_eq_subst_rescale (hbs i), heq i,
    subst_mul (hbs i), subst_pow (hbs i), ← hG i,
    ← Algebra.algebraMap_ofSubring, subst_map_algebraMap hYs, subst_comp_subst_apply hYs (hbs i),
    MvPowerSeries.subst_powerSeriesSubst ha (HasSubst.X i), MvPowerSeries.subst_X ha]

/-- The formal group law of `y² + c x y = x³ + x` in the parameter `y` at `(0, 0)`. -/
local notation "Ey[" c "]" =>
  WeierstrassCurve.formalTranslate (WeierstrassCurve.orderTwoForm c)
      (WeierstrassCurve.isUnit_orderTwoForm_a₄ c) •
    WeierstrassCurve.formalGroup (WeierstrassCurve.orderTwoForm c)

/-- **The formal homomorphism of a CM isogeny is integral.** Let `L`, `L'` be CM lattices for
squarefree `d ≡ 7 mod 8` with `a • L.lattice ≤ L'.lattice`, and `ι : ℂ →+* K` a ring homomorphism
into an ultrametric normed field `K` that is a `ℚ`-algebra. Every coefficient of the homomorphism
`h_{ι a}` of formal group laws in the parameter `y` from `L` to `L'` with linear coefficient `ι a`
has norm at most `1`: `h_{ι a}` is the series in `y_L` with coefficients in `𝒪` that gives
`y_{L'}(a z)`. -/
theorem coeff_toPowerSeries_ofCoeffOne_mem_unitClosedBall [Algebra ℚ K] (h : L.IsCMLattice d t a₁)
    {L' : PeriodPair} {t' a₁' : ℂ} (h' : L'.IsCMLattice d t' a₁') (hd : d % 8 = 7)
    (hsq : Squarefree d) (ι : ℂ →+* K) {a : ℂ} (ha : a • L.lattice ≤ L'.lattice) (n : ℕ) :
    coeff n (FormalGroupHom.ofCoeffOne Ey[ι a₁] Ey[ι a₁'] (ι a)).toPowerSeries ∈
      Subring.unitClosedBall K := by
  -- `y_{L'}(a z) = g(y_L(z))` for some `g` with coefficients in `𝒪`, and `h_{ι a}` is the only
  -- series with this property.
  obtain ⟨g, hg⟩ := PowerSeries.mem_substSubring_iff.mp
    (h.rescale_map_taylorSeries_translatedY_mem_substSubring h' hd hsq ι ha)
  rw [h.isNormalizedPointed.toPowerSeries_ofCoeffOne_eq_of_subst_eq h'.isNormalizedPointed ι hg,
    coeff_map]
  exact (coeff n g).property

end PeriodPair.IsCMLattice
