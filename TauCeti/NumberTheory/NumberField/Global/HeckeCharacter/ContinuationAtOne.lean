/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.BoundaryNonvanishing
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Basic
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.OfType
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Restriction
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.NumberTheory.NumberField.Global.Ideles.ArchimedeanZetaIntegral
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteTateIntegral
import TauCeti.NumberTheory.NumberField.Global.Ideles.Haar
import TauCeti.NumberTheory.NumberField.Global.Ideles.ThetaSum

/-!
# Analytic continuation and nonvanishing of partial Hecke `L`-functions at `s = 1`

Let `K` be a number field and `χ` a unitary Hecke character of `K` (`χ.shift = 0`) that is
nontrivial on the norm-one idele class subgroup `C_K¹` (equivalently, not a complex power of the
idele class norm). For every finite set `S` of finite places and every choice of uniformizers `ϖ`,
the partial Euler product

`L^S(s, χ) = ∏_{v ∉ S} (1 - χ_v(ϖ_v) N(v) ^ (-s))⁻¹`

admits a holomorphic continuation to a neighbourhood of `s = 1`
(`TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct`).
Consequently its Euler coefficients have prime density `-(m : ℂ)` for some natural number `m`
(`TauCeti.GlobalNumberFields.HeckeCharacter.exists_hasPrimeDensity_neg_natCast`), and if `χ ^ 2`
is also nontrivial on `C_K¹`, then the classical `3-4-1` inequality forces the continuation not to
vanish at `s = 1` or on the half-line `[1, ∞)`
(`TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ne_zero`).

The continuation avoids Poisson summation and follows the elementary Riemann-sum method: for a
modulus `𝔪` whose finite congruence subgroup lies in the kernel of `χ`, take the level finite idele
`d = (ϖ ^ 𝔪_f)⁻¹` and a small archimedean radius `r < 1` for which the archimedean tent zeta
integral `Z_∞(χ_∞, r/3, s)` is entire and positive on the real axis. Unfolding the adelic tent
integral over `Kˣ \ 𝔸_K^×` expresses `Z_∞(χ_∞, r/3, s) · L^{supp(𝔪)}(s, χ) · μ_f(Ô^× ∩ V)` as an
integral of `Θ_{d, r/3}(b) χ(b) |b| ^ s`. Translating by a norm-one idele `c` with `χ(c) ≠ 1`
cancels the main term of the theta sum up to `C |b| ^ δ (Θ_{d, r}(b) + Θ_{d, r}(b c))`, which is
integrable for `Re s > 1 - δ`, giving holomorphy on `{s | 1 - δ < Re s}`. Dividing by the nonzero
factors and adjusting the finitely many places between `supp(𝔪)` and `S` gives the continuation.

Specializing via `MonoidHom.IsHeckeOfType.toHeckeCharacter` yields the corresponding continuation,
prime density, and nonvanishing results for finite-idele Hecke characters of type `n`
(`MonoidHom.IsHeckeOfType`).

## Main results

* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct`: analytic
  continuation at `s = 1` of the partial Euler product of a unitary Hecke character nontrivial on
  `C_K¹`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_hasPrimeDensity_neg_natCast`: prime density of
  its Euler coefficients as minus a natural number.
* `TauCeti.GlobalNumberFields.HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ne_zero`:
  nonvanishing at `s = 1` and on `[1, ∞)` when `χ ^ 2` is nontrivial on `C_K¹`.
* `MonoidHom.IsHeckeOfType.exists_analyticAt_one_primeEulerProduct`,
  `MonoidHom.IsHeckeOfType.exists_hasPrimeDensity_neg_natCast`,
  `MonoidHom.IsHeckeOfType.exists_analyticAt_one_primeEulerProduct_ne_zero`: analytic continuation,
  prime density, and nonvanishing for `IsHeckeOfType`.

## Provenance

The continuation, density, and nonvanishing arguments correspond to
`New.IsHeckeOfType.exists_analyticAt_one_eulerProd`,
`New.IsHeckeOfType.exists_hasPrimeDensity_neg_natCast`, and `New.IsHeckeOfType.eulerProd_ne_zero`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead102f` (Apache 2.0,
Copyright 2026 Anthropic, PBC), file `src/Lib/ClassField/HeckeL/ContinuationAtOne.lean`. Here the
continuation is proved for complex `s` and for arbitrary unitary `HeckeCharacter K` nontrivial on
`C_K¹`, then specialized to `MonoidHom.IsHeckeOfType`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter XV, §4.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §6–8.
-/

public section
noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Measure
  NumberField NumberField.InfinitePlace NumberField.mixedEmbedding ProbabilityTheory Topology
open scoped NNReal nonZeroDivisors NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

local notation "𝕀" => IdeleGroup (𝓞 K) K

/-- The normalized Haar measure on the finite ideles giving `Ô^×` mass one. -/
private abbrev finiteIdeleHaar (K : Type*) [Field K] [NumberField K] : Measure 𝔸ᶠ[K]ˣ :=
  haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)

/-! ### Adelic tent integral and unfolding -/

section AdelicIntegral

private theorem finiteTateIntegral_levelFiniteIdele
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {𝔪 : Modulus K}
    (h𝔪 : ∀ x ∈ ideleCongruenceSubgroup 𝔪,
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K x))) = 1)
    {s : ℂ} (hs : 1 < s.re) :
    let d := levelFiniteIdele ϖ 𝔪
    let V : Set 𝔸ᶠ[K]ˣ := {x | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}
    Integrable (fun y : 𝔸ᶠ[K]ˣ ↦ V.indicator (fun _ ↦ (1 : ℂ)) y * (χ.finitePart y : ℂ) *
        ((distribHaarChar 𝔸ᶠ[K] y : ℝ) : ℂ) ^ s) (finiteIdeleHaar K) ∧
      ∫ y : 𝔸ᶠ[K]ˣ, V.indicator (fun _ ↦ (1 : ℂ)) y * (χ.finitePart y : ℂ) *
          ((distribHaarChar 𝔸ᶠ[K] y : ℝ) : ℂ) ^ s ∂finiteIdeleHaar K =
        primeEulerProduct ((𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator
            fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s *
          (finiteIdeleHaar K).real ((integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ V) := by
  classical
  set d := levelFiniteIdele ϖ 𝔪
  set V : Set 𝔸ᶠ[K]ˣ := {x | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}
  have hψ : ∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))),
      ‖(χ.finitePart : 𝔸ᶠ[K]ˣ →* ℂˣ).heckeCoeff ϖ v‖ ≤ 1 := fun v _ ↦ by
    rw [heckeCoeff_finitePart, norm_finiteComponent_eq_one_of_shift_eq_zero hχ₀]
  have hf₀ : ∀ x, V.indicator (fun _ ↦ (1 : ℂ)) x ≠ 0 →
      (∀ v ∉ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))),
        (x : 𝔸ᶠ[K]) v ∈ v.adicCompletionIntegers K) ∧
      ∀ v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))), Valued.v ((x : 𝔸ᶠ[K]) v) = 1 :=
    fun x hx ↦ mem_level_support_and_units hϖ 𝔪 (Set.mem_of_indicator_ne_zero (s := V) hx)
  have hf₁ : ∀ u ∈ integralUnits (𝓞 K) K,
      V.indicator (fun _ ↦ (1 : ℂ)) u * (χ.finitePart u : ℂ) = V.indicator 1 u := fun u hu ↦ by
    by_cases hV : u ∈ V
    · have h1 := h𝔪 _ (ofFiniteIdele_mem_ideleCongruenceSubgroup_of_level hϖ 𝔪 hu hV)
      rw [IdeleGroup.toFiniteIdele_ofFiniteIdele] at h1
      simp [Set.indicator_of_mem hV, finitePart_apply, h1]
    · simp [Set.indicator_of_notMem hV]
  have hf₂ : ∀ x : 𝔸ᶠ[K]ˣ, (x : 𝔸ᶠ[K]) ∈ integralAdeles (𝓞 K) K →
      ∀ u ∈ integralUnits (𝓞 K) K,
      (∀ v ∈ (𝔪.support : Set (HeightOneSpectrum (𝓞 K))), (x : 𝔸ᶠ[K]) v = (u : 𝔸ᶠ[K]) v) →
      V.indicator (fun _ ↦ (1 : ℂ)) x = V.indicator (fun _ ↦ (1 : ℂ)) u := fun x hx u hu heq ↦ by
    by_cases hV : x ∈ V
    · have huV : u ∈ V := (level_mem_iff_of_eq_on_support hϖ 𝔪 hx hu heq).mp hV
      rw [Set.indicator_of_mem hV, Set.indicator_of_mem huV]
    · have huV : u ∉ V := (level_mem_iff_of_eq_on_support hϖ 𝔪 hx hu heq).not.mp hV
      rw [Set.indicator_of_notMem hV, Set.indicator_of_notMem huV]
  refine ⟨TauCeti.integrable_mul_distribHaarChar_cpow hϖ hψ (isOpen_levelSet d).measurableSet
      hf₀ hf₁ hf₂ hs, ?_⟩
  have h := TauCeti.integral_mul_distribHaarChar_cpow_eq_primeEulerProduct_mul
    (μ := finiteIdeleHaar K) hϖ hψ (isOpen_levelSet d).measurableSet hf₀ hf₁ hf₂ hs
  have hcoeff : (χ.finitePart : 𝔸ᶠ[K]ˣ →* ℂˣ).heckeCoeff ϖ =
      fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ) :=
    funext (heckeCoeff_finitePart χ ϖ)
  exact h.trans (by rw [hcoeff])

open scoped Classical in
private theorem adelicTent_mul_hecke_mul_ideleNorm_prodUnits_symm
    (χ : HeckeCharacter K) (d : 𝔸ᶠ[K]ˣ) (ρ : ℝ) (s : ℂ) (p : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ) :
    (adelicTent d ρ ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm p) : ℂ) *
        (χ (QuotientGroup.mk
          ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm p)) : ℂ) *
        (((ideleNorm ((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm p) : ℝ≥0) :
          ℝ) : ℂ) ^ s =
      ((max (ρ - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K p.1) 1) 0 : ℝ) *
          (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1)) : ℂ) *
          (mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K p.1) : ℂ) ^ s) *
        ({x : 𝔸ᶠ[K]ˣ | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}.indicator
            (fun _ ↦ (1 : ℂ)) p.2 *
          (χ.finitePart p.2 : ℂ) * ((distribHaarChar 𝔸ᶠ[K] p.2 : ℝ) : ℂ) ^ s) := by
  set e : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ ≃ₜ* 𝕀 :=
    (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm
  set V : Set 𝔸ᶠ[K]ˣ := {x | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}
  have he_val : (e p : 𝔸[K]) = ((p.1 : InfiniteAdeleRing K), (p.2 : 𝔸ᶠ[K])) :=
    ContinuousMulEquiv.val_prodUnits_symm_apply _ _ p
  have he : e p =
      IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1 * IdeleGroup.ofFiniteIdele (𝓞 K) K p.2 :=
    Units.ext (Prod.ext (by simp [he_val]) (by simp [he_val]))
  have hχ_split : χ (QuotientGroup.mk (e p)) =
      χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K p.1)) * χ.finitePart p.2 := by
    rw [he, QuotientGroup.mk_mul, map_mul, finitePart_apply]
  have hnorm : (((ideleNorm (e p) : ℝ≥0) : ℝ) : ℂ) ^ s =
      (mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K p.1) : ℂ) ^ s *
        ((distribHaarChar 𝔸ᶠ[K] p.2 : ℝ) : ℂ) ^ s := by
    rw [coe_ideleNorm_prodUnits_symm p, Complex.ofReal_mul,
      Complex.ofReal_mul_cpow (mixedEmbedding.norm_nonneg _)]
  rw [hχ_split, Units.val_mul, hnorm]
  by_cases hp : p.2 ∈ V
  · have hmem : (d : 𝔸ᶠ[K]) * ((e p : 𝔸[K]).2 - 1) ∈ integralAdeles (𝓞 K) K := by
      rw [he_val]; simpa only [V, Set.mem_ofPred_eq] using hp
    simp only [adelicTent_of_mem hmem, he_val, Set.indicator_of_mem hp, one_mul]
    ring
  · have hnot : (d : 𝔸ᶠ[K]) * ((e p : 𝔸[K]).2 - 1) ∉ integralAdeles (𝓞 K) K := by
      rw [he_val]; simpa only [V, Set.mem_ofPred_eq] using hp
    simp [adelicTent_of_notMem hnot, Set.indicator_of_notMem hp]

open scoped Classical in
private theorem adelicTent_integrable_and_integral_eq
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {𝔪 : Modulus K}
    (h𝔪 : ∀ x ∈ ideleCongruenceSubgroup 𝔪,
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K x))) = 1)
    {ρ : ℝ} {s : ℂ} (hs : 1 < s.re)
    (hinf : Integrable (fun x : (InfiniteAdeleRing K)ˣ ↦
      (max (ρ - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K x) 1) 0 : ℝ) *
        (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K x)) : ℂ) *
        (mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x) : ℂ) ^ s)
      (infiniteIdeleHaar K)) :
    let d := levelFiniteIdele ϖ 𝔪
    let V : Set 𝔸ᶠ[K]ˣ := {x | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}
    Integrable (fun x : 𝕀 ↦ (adelicTent d ρ x : ℂ) * (χ (QuotientGroup.mk x) : ℂ) *
        (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ s) (ideleHaar K) ∧
      ∫ x : 𝕀, (adelicTent d ρ x : ℂ) * (χ (QuotientGroup.mk x) : ℂ) *
          (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ s ∂ideleHaar K =
        archimedeanTentZetaIntegral
            (fun x : (InfiniteAdeleRing K)ˣ ↦
              (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K x)) : ℂ)) ρ s *
          (primeEulerProduct ((𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator
              fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s *
            (finiteIdeleHaar K).real ((integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ V)) := by
  set d := levelFiniteIdele ϖ 𝔪
  let e : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ ≃ₜ* 𝕀 :=
    (ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm
  have hprod := adelicTent_mul_hecke_mul_ideleNorm_prodUnits_symm χ d ρ s
  have hfin := finiteTateIntegral_levelFiniteIdele hχ₀ hϖ h𝔪 hs
  have hme : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hcomp : Integrable (fun p : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ ↦
      (adelicTent d ρ (e p) : ℂ) * (χ (QuotientGroup.mk (e p)) : ℂ) *
        (((ideleNorm (e p) : ℝ≥0) : ℝ) : ℂ) ^ s)
      ((infiniteIdeleHaar K).prod (finiteIdeleHaar K)) := by
    simpa only [e, hprod] using hinf.mul_prod hfin.1
  refine ⟨?_, ?_⟩
  · rw [ideleHaar_def]
    exact hme.integrable_map_iff.mpr hcomp
  · rw [ideleHaar_def, hme.integral_map]
    dsimp only [e]
    simp_rw [hprod]
    rw [integral_prod_mul (f := fun x : (InfiniteAdeleRing K)ˣ ↦
          (max (ρ - dist (InfiniteAdeleRing.ringEquiv_mixedSpace K x) 1) 0 : ℝ) *
            (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K x)) : ℂ) *
            (mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x) : ℂ) ^ s)
        (g := fun y : 𝔸ᶠ[K]ˣ ↦
          {x : 𝔸ᶠ[K]ˣ | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}.indicator
              (fun _ ↦ (1 : ℂ)) y *
            (χ.finitePart y : ℂ) * ((distribHaarChar 𝔸ᶠ[K] y : ℝ) : ℂ) ^ s),
      hfin.2, archimedeanTentZetaIntegral_def]

private theorem thetaSum_unfolding
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0) (d : 𝔸ᶠ[K]ˣ) (ρ : ℝ) {s : ℂ}
    (hint : Integrable (fun x : 𝕀 ↦ (adelicTent d ρ x : ℂ) * (χ (QuotientGroup.mk x) : ℂ) *
      (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ s) (ideleHaar K)) :
    let Γ := IdeleGroup.principalSubgroup (𝓞 K) K
    let ν := Γ.cutoffMeasure (ideleHaar K)
    Integrable (fun b : 𝕀 ↦ (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
        (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s) ν ∧
      ∫ b : 𝕀, (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
          (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s ∂ν =
        ∫ x : 𝕀, (adelicTent d ρ x : ℂ) * (χ (QuotientGroup.mk x) : ℂ) *
          (((ideleNorm x : ℝ≥0) : ℝ) : ℂ) ^ s ∂ideleHaar K ∧
      Integrable (fun b : 𝕀 ↦ thetaSum d ρ b * ((ideleNorm b : ℝ≥0) : ℝ) ^ s.re) ν := by
  set Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  set ν := Γ.cutoffMeasure (ideleHaar K)
  have htsum (b : 𝕀) :
      (∑' γ : Γ, (adelicTent d ρ ((γ : 𝕀) * b) : ℂ) * (χ (QuotientGroup.mk ((γ : 𝕀) * b)) : ℂ) *
          (((ideleNorm ((γ : 𝕀) * b) : ℝ≥0) : ℝ) : ℂ) ^ s) =
        (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
          (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s := by
    have hγ (γ : Γ) :
        (adelicTent d ρ ((γ : 𝕀) * b) : ℂ) * (χ (QuotientGroup.mk ((γ : 𝕀) * b)) : ℂ) *
            (((ideleNorm ((γ : 𝕀) * b) : ℝ≥0) : ℝ) : ℂ) ^ s =
          (adelicTent d ρ ((γ : 𝕀) * b) : ℂ) *
            ((χ (QuotientGroup.mk b) : ℂ) * (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s) := by
      rw [IdeleClassGroup.mk_principal_mul γ b, ideleNorm_principal_mul γ b, mul_assoc]
    simp_rw [hγ]
    rw [tsum_mul_right, ← Complex.ofReal_tsum, tsum_principalSubgroup_adelicTent, mul_assoc]
  have hunf := Γ.integral_cutoffMeasure_tsum hint
  simp_rw [htsum] at hunf
  refine ⟨hunf.1, hunf.2, ?_⟩
  have hnorm_eq : (fun b : 𝕀 ↦ ‖(thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
      (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s‖) =
      fun b : 𝕀 ↦ thetaSum d ρ b * ((ideleNorm b : ℝ≥0) : ℝ) ^ s.re := by
    funext b
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (thetaSum_nonneg d ρ b),
      (HeckeCharacter.shift_eq_zero_iff χ).mp hχ₀ _, mul_one,
      Complex.norm_cpow_eq_rpow_re_of_pos (coe_ideleNorm_pos b)]
  exact hnorm_eq ▸ hunf.1.norm

/-! ### Holomorphic continuation via theta-sum cancellation -/

private theorem integrable_thetaSum_diff_mul_rpow
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0) (d : 𝔸ᶠ[K]ˣ) {r δ C : ℝ} {c : 𝕀}
    (hcnorm : ideleNorm c = 1)
    (hdiff : ∀ b b' : 𝕀, ideleNorm b = ideleNorm b' →
      |thetaSum d (r / 3) b - thetaSum d (r / 3) b'| ≤
        C * ((ideleNorm b : ℝ≥0) : ℝ) ^ δ * (thetaSum d r b + thetaSum d r b'))
    {σ : ℝ} (hint_r : Integrable (fun b : 𝕀 ↦
      thetaSum d r b * ((ideleNorm b : ℝ≥0) : ℝ) ^ (σ + δ))
      ((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K))) :
    Integrable (fun b : 𝕀 ↦
      ‖((thetaSum d (r / 3) b - thetaSum d (r / 3) (b * c) : ℝ) : ℂ) *
          (χ (QuotientGroup.mk b) : ℂ)‖ *
        ((ideleNorm b : ℝ≥0) : ℝ) ^ σ)
      ((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K)) := by
  set Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  set ν := Γ.cutoffMeasure (ideleHaar K)
  have hmeas_r : Measurable (fun b : 𝕀 ↦ thetaSum d r b * ((ideleNorm b : ℝ≥0) : ℝ) ^ (σ + δ)) :=
    (measurable_thetaSum d r).mul ((continuous_coe_ideleNorm (K := K)).measurable.pow_const _)
  have hinv_r (γ : Γ) (b : 𝕀) :
      thetaSum d r ((γ : 𝕀) * b) * ((ideleNorm ((γ : 𝕀) * b) : ℝ≥0) : ℝ) ^ (σ + δ) =
        thetaSum d r b * ((ideleNorm b : ℝ≥0) : ℝ) ^ (σ + δ) := by
    obtain ⟨γ₀, hγ₀⟩ := γ.property
    rw [ideleNorm_principal_mul γ b, ← hγ₀, thetaSum_unitEmbedding_mul]
  have hint_rc : Integrable (fun b : 𝕀 ↦
      thetaSum d r (b * c) * ((ideleNorm (b * c) : ℝ≥0) : ℝ) ^ (σ + δ)) ν :=
    (integrable_and_integral_mul_right_cutoffMeasure c hmeas_r hinv_r).1.mpr hint_r
  have hH_meas : Measurable (fun b : 𝕀 ↦
      ((thetaSum d (r / 3) b - thetaSum d (r / 3) (b * c) : ℝ) : ℂ) *
        (χ (QuotientGroup.mk b) : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_thetaSum d (r / 3)).sub
        ((measurable_thetaSum d (r / 3)).comp (continuous_id.mul continuous_const).measurable))).mul
      χ.continuous_coe_apply_mk.measurable
  refine ((hint_r.add hint_rc).const_mul C).mono'
    ((hH_meas.norm.mul
      ((continuous_coe_ideleNorm (K := K)).measurable.pow_const σ)).aestronglyMeasurable)
    (ae_of_all _ fun b ↦ ?_)
  have hbn : ideleNorm b = ideleNorm (b * c) := by rw [map_mul, hcnorm, mul_one]
  have hbd := hdiff b (b * c) hbn
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (coe_ideleNorm_pos b).le _)),
    norm_mul, Complex.norm_real, Real.norm_eq_abs,
    (HeckeCharacter.shift_eq_zero_iff χ).mp hχ₀ _, mul_one]
  calc |thetaSum d (r / 3) b - thetaSum d (r / 3) (b * c)| * ((ideleNorm b : ℝ≥0) : ℝ) ^ σ
      ≤ C * ((ideleNorm b : ℝ≥0) : ℝ) ^ δ * (thetaSum d r b + thetaSum d r (b * c)) *
          ((ideleNorm b : ℝ≥0) : ℝ) ^ σ := by gcongr
    _ = C * (thetaSum d r b * ((ideleNorm b : ℝ≥0) : ℝ) ^ (σ + δ) +
          thetaSum d r (b * c) * ((ideleNorm (b * c) : ℝ≥0) : ℝ) ^ (σ + δ)) := by
        rw [← hbn, Real.rpow_add (coe_ideleNorm_pos b)]; ring

private theorem integral_thetaSum_diff_eq
    {χ : HeckeCharacter K} (d : 𝔸ᶠ[K]ˣ) (ρ : ℝ) {c : 𝕀} (hcnorm : ideleNorm c = 1) {s : ℂ}
    (hF1_int : Integrable (fun b : 𝕀 ↦
      (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
        (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s)
      ((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K))) :
    let ν := (IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K)
    ∫ b : 𝕀, ((thetaSum d ρ b - thetaSum d ρ (b * c) : ℝ) : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
        (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s ∂ν =
      (1 - (χ (QuotientGroup.mk c) : ℂ)⁻¹) *
        ∫ b : 𝕀, (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
          (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s ∂ν := by
  set Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  set ν := Γ.cutoffMeasure (ideleHaar K)
  let F₁ (b : 𝕀) : ℂ :=
    (thetaSum d ρ b : ℂ) * (χ (QuotientGroup.mk b) : ℂ) * (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s
  have hF1_meas : Measurable F₁ :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_thetaSum d ρ)).mul
      χ.continuous_coe_apply_mk.measurable).mul
      ((Complex.continuous_ofReal.measurable.comp
        (continuous_coe_ideleNorm (K := K)).measurable).pow_const s)
  have hF1_inv (γ : Γ) (b : 𝕀) : F₁ ((γ : 𝕀) * b) = F₁ b := by
    obtain ⟨γ₀, hγ₀⟩ := γ.property
    simp only [F₁, IdeleClassGroup.mk_principal_mul γ b, ideleNorm_principal_mul γ b]
    rw [← hγ₀, thetaSum_unitEmbedding_mul]
  have htr := integrable_and_integral_mul_right_cutoffMeasure c hF1_meas hF1_inv
  have hsplit (b : 𝕀) :
      ((thetaSum d ρ b - thetaSum d ρ (b * c) : ℝ) : ℂ) * (χ (QuotientGroup.mk b) : ℂ) *
          (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s =
        F₁ b - (χ (QuotientGroup.mk c) : ℂ)⁻¹ * F₁ (b * c) := by
    have hbn : ideleNorm (b * c) = ideleNorm b := by rw [map_mul, hcnorm, mul_one]
    have hχb : (χ (QuotientGroup.mk c) : ℂ)⁻¹ * (χ (QuotientGroup.mk (b * c)) : ℂ) =
        (χ (QuotientGroup.mk b) : ℂ) := by
      rw [QuotientGroup.mk_mul, map_mul, Units.val_mul, mul_comm (χ (QuotientGroup.mk b) : ℂ),
        inv_mul_cancel_left₀ (Units.ne_zero _)]
    simp only [F₁, Complex.ofReal_sub, hbn]
    linear_combination (thetaSum d ρ (b * c) : ℂ) * (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s * hχb
  simp_rw [hsplit]
  dsimp only [ν] at htr ⊢
  rw [integral_sub hF1_int ((htr.1.mpr hF1_int).const_mul _), integral_const_mul, htr.2]
  dsimp only [F₁]
  ring

private theorem analyticAt_one_thetaSum_diff
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0) (d : 𝔸ᶠ[K]ˣ) {r : ℝ} (hr₁ : r ≤ 1)
    {c : 𝕀} (hcnorm : ideleNorm c = 1)
    (hint_r : ∀ σ : ℝ, 1 < σ → Integrable (fun b : 𝕀 ↦
      thetaSum d r b * ((ideleNorm b : ℝ≥0) : ℝ) ^ σ)
      ((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K))) :
    AnalyticAt ℂ (fun s : ℂ ↦
      ∫ b : 𝕀, ((thetaSum d (r / 3) b - thetaSum d (r / 3) (b * c) : ℝ) : ℂ) *
        (χ (QuotientGroup.mk b) : ℂ) * (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s
        ∂(IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K)) 1 := by
  obtain ⟨δ, hδ, C, _, hdiff⟩ := exists_abs_thetaSum_sub_thetaSum_le_mul_rpow d hr₁
  have hdiff_on := TauCeti.differentiableOn_integral_mul_cpow
    ((IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K))
    coe_ideleNorm_pos (continuous_coe_ideleNorm (K := K)).measurable.aemeasurable
    (α := 1 - δ) fun σ hσ ↦
      integrable_thetaSum_diff_mul_rpow hχ₀ d hcnorm hdiff (hint_r (σ + δ) (by linarith))
  exact hdiff_on.analyticAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [hδ]))

private theorem exists_analyticAt_one_primeEulerProduct_of_modulus
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0) (hχ : ∃ c : IdeleClassGroup.normOne K, χ c ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {𝔪 : Modulus K}
    (h𝔪 : ∀ x ∈ ideleCongruenceSubgroup 𝔪,
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K
        (IdeleGroup.toFiniteIdele (𝓞 K) K x))) = 1) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = primeEulerProduct ((𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator
          fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = primeEulerProduct ((𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator
          fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) := by
  obtain ⟨⟨c₀, hc₀⟩, hχc₀⟩ := hχ
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective c₀
  have hcnorm : ideleNorm c = 1 := by
    simpa [IdeleClassGroup.mem_normOne_iff, ideleClassNorm_mk] using hc₀
  set d := levelFiniteIdele ϖ 𝔪
  set ν := (IdeleGroup.principalSubgroup (𝓞 K) K).cutoffMeasure (ideleHaar K)
  set V : Set 𝔸ᶠ[K]ˣ := {x | (d : 𝔸ᶠ[K]) * ((x : 𝔸ᶠ[K]) - 1) ∈ integralAdeles (𝓞 K) K}
  let χInf : (InfiniteAdeleRing K)ˣ → ℂ := fun x ↦
    (χ (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 K) K x)) : ℂ)
  have hχInf_cont : Continuous χInf :=
    Units.continuous_val.comp (χ.continuous.comp
      (QuotientGroup.continuous_mk.comp (IdeleGroup.continuous_ofInfiniteIdele (𝓞 K) K)))
  obtain ⟨r, hr, hr₁, hrad⟩ := exists_radius_archimedeanTentZetaIntegral hχInf_cont (by simp [χInf])
  have hunf {ρ : ℝ} (hρ : ρ ≤ r) {s : ℂ} (hs : 1 < s.re) :=
    thetaSum_unfolding hχ₀ d ρ
      (adelicTent_integrable_and_integral_eq hχ₀ hϖ h𝔪 hs ((hrad ρ hρ).1 s)).1
  let G (s : ℂ) : ℂ :=
    ∫ b : 𝕀, ((thetaSum d (r / 3) b - thetaSum d (r / 3) (b * c) : ℝ) : ℂ) *
      (χ (QuotientGroup.mk b) : ℂ) * (((ideleNorm b : ℝ≥0) : ℝ) : ℂ) ^ s ∂ν
  have hG_ana : AnalyticAt ℂ G 1 :=
    analyticAt_one_thetaSum_diff hχ₀ d hr₁.le hcnorm fun σ hσ ↦ by
      simpa using (hunf le_rfl (show 1 < (σ : ℂ).re by simpa using hσ)).2.2
  set κ : ℂ := (1 - (χ (QuotientGroup.mk c) : ℂ)⁻¹) *
    ((finiteIdeleHaar K).real ((integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ V) : ℂ)
  have hκ_ne : κ ≠ 0 := mul_ne_zero
    (by rw [sub_ne_zero, ne_comm]; exact fun h ↦ hχc₀ (Units.ext (inv_eq_one.mp h)))
    (Complex.ofReal_ne_zero.mpr (measureReal_integralUnits_inter_levelSet_ne_zero d))
  let Z : ℂ → ℂ := archimedeanTentZetaIntegral χInf (r / 3)
  have hZ_ana : AnalyticAt ℂ Z 1 := (hrad (r / 3) (by linarith)).2.1 1
  have hZ_ne_real (s : ℝ) : Z s ≠ 0 :=
    fun h ↦ ((hrad (r / 3) (by linarith)).2.2 (by positivity) s).ne' (by simp [Z, h])
  have hF_eq {s : ℂ} (hs : 1 < s.re) (hZ : Z s ≠ 0) :
      G s / (κ * Z s) = primeEulerProduct ((𝔪.support : Set (HeightOneSpectrum (𝓞 K)))ᶜ.indicator
        fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s := by
    have hG := integral_thetaSum_diff_eq d (r / 3) hcnorm (hunf (by linarith) hs).1
    have hI := (hunf (by linarith) hs).2.1.trans
      (adelicTent_integrable_and_integral_eq hχ₀ hϖ h𝔪 hs ((hrad (r / 3) (by linarith)).1 s)).2
    rw [div_eq_iff (mul_ne_zero hκ_ne hZ)]
    dsimp only [G, Z, κ]; rw [hG, hI]; dsimp only [χInf, V, d]; ring
  refine ⟨fun s ↦ G s / (κ * Z s),
    hG_ana.div (analyticAt_const.mul hZ_ana) (mul_ne_zero hκ_ne (by simpa using hZ_ne_real 1)),
    ?_, fun s hs ↦ hF_eq (by simpa using hs) (hZ_ne_real s)⟩
  filter_upwards [hZ_ana.continuousAt.eventually_ne (by simpa using hZ_ne_real 1)] with s hZs hs
  exact hF_eq hs hZs

end AdelicIntegral

/-! ### Main results for unitary Hecke characters -/

section MainHecke

/-- **Analytic continuation at `s = 1` of a partial Hecke `L`-function.** Let `χ` be a unitary
Hecke character of a number field `K` (`χ.shift = 0`) that is nontrivial on the norm-one idele
class subgroup `C_K¹` (equivalently, not a complex power of the idele class norm), `ϖ` a choice of
uniformizers at all finite places, and `S` a finite set of finite places. Then the partial Euler
product `L^S(s, χ) = ∏_{v ∉ S} (1 - χ_v(ϖ_v) N(v) ^ (-s))⁻¹` continues holomorphically at `s = 1`,
agreeing with the Euler product near `1` on `{s | 1 < Re s}` and on the entire real half-line
`(1, ∞)`. -/
theorem exists_analyticAt_one_primeEulerProduct
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    (hχ : ∃ c : IdeleClassGroup.normOne K, χ c ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = primeEulerProduct (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = primeEulerProduct (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) := by
  obtain ⟨𝔪, h𝔪⟩ := χ.exists_modulus_finitePart_eq_one
  obtain ⟨F₀, hF₀_ana, hF₀_nhds, hF₀_real⟩ :=
    exists_analyticAt_one_primeEulerProduct_of_modulus hχ₀ hχ hϖ h𝔪
  obtain ⟨R, hR_ana, hR_eq⟩ := TauCeti.primeEulerProduct_swap_finset
    (a := fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ))
    (fun v ↦ (norm_finiteComponent_eq_one_of_shift_eq_zero hχ₀ v (ϖ v)).le)
    𝔪.support hS.toFinset (s₀ := 1) (by simp)
  have hS_eq : (hS.toFinset : Set (HeightOneSpectrum (𝓞 K))) = S := hS.coe_toFinset
  refine ⟨fun s ↦ F₀ s * R s, hF₀_ana.mul hR_ana, ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hF₀_nhds] with s hFs hs
    rw [hFs hs, ← hR_eq s hs, hS_eq]
  · dsimp only
    rw [hF₀_real s hs, ← hR_eq s (by simpa using hs), hS_eq]

private theorem norm_indicator_finiteComponent_le_one
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (S : Set (HeightOneSpectrum (𝓞 K))) (v : HeightOneSpectrum (𝓞 K)) :
    ‖Sᶜ.indicator (fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) v‖ ≤ 1 :=
  (norm_indicator_le_norm_self _ v).trans
    (norm_finiteComponent_eq_one_of_shift_eq_zero hχ₀ v (ϖ v)).le

/-- **Prime density of Euler coefficients of a unitary Hecke character.** For a unitary Hecke
character `χ` nontrivial on `C_K¹`, the Euler coefficients outside any finite set `S` have prime
density `-(m : ℂ)` for some natural number `m`. -/
theorem exists_hasPrimeDensity_neg_natCast
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    (hχ : ∃ c : IdeleClassGroup.normOne K, χ c ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ m : ℕ, HasPrimeDensity
      (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) (-(m : ℂ)) := by
  obtain ⟨F, hF, -, hF_real⟩ := exists_analyticAt_one_primeEulerProduct hχ₀ hχ hϖ hS
  refine ⟨analyticOrderNatAt (fun s : ℝ ↦ F s) 1,
    TauCeti.hasPrimeDensity_of_analyticAt_primeEulerProduct
      (norm_indicator_finiteComponent_le_one hχ₀ ϖ S)
      ((Complex.ofReal_one ▸ hF).comp_ofReal) ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with s (hs : 1 < s)
  exact (hF_real s hs).symm

/-- **Nonvanishing at `s = 1` of a partial Hecke `L`-function.** If `χ` is a unitary Hecke
character whose square is nontrivial on `C_K¹`, then for every finite set `S` of finite places and
every choice of uniformizers `ϖ`, the partial Euler product `L^S(s, χ)` continues holomorphically
at `s = 1` and does not vanish at `s = 1` or at any real `s ≥ 1`. -/
theorem exists_analyticAt_one_primeEulerProduct_ne_zero
    {χ : HeckeCharacter K} (hχ₀ : χ.shift = 0)
    (hχ₂ : ∃ c : IdeleClassGroup.normOne K, χ c ^ 2 ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = primeEulerProduct (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = primeEulerProduct (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) s) ∧
      (∀ s : ℝ, 1 ≤ s → F s ≠ 0) := by
  have hχ₁ : ∃ c : IdeleClassGroup.normOne K, χ c ≠ 1 :=
    let ⟨c, hc⟩ := hχ₂; ⟨c, fun h ↦ hc (by simp [h])⟩
  have hχ₂₀ : (χ ^ 2).shift = 0 := by rw [sq, shift_mul, hχ₀, add_zero]
  have hχ₂' : ∃ c : IdeleClassGroup.normOne K, (χ ^ 2) c ≠ 1 := by
    simpa only [pow_apply] using hχ₂
  obtain ⟨F, hF_ana, hF_nhds, hF_real⟩ := exists_analyticAt_one_primeEulerProduct hχ₀ hχ₁ hϖ hS
  obtain ⟨G, hG_ana, -, hG_real⟩ := exists_analyticAt_one_primeEulerProduct hχ₂₀ hχ₂' hϖ hS
  have ha := norm_indicator_finiteComponent_le_one hχ₀ ϖ S
  have hsq : (Sᶜ.indicator fun v ↦ (χ.finiteComponent v (ϖ v) : ℂ)) ^ 2 =
      Sᶜ.indicator fun v ↦ ((χ ^ 2).finiteComponent v (ϖ v) : ℂ) := by
    funext v
    by_cases hv : v ∈ Sᶜ <;> simp [hv, finiteComponent_pow]
  have hF1 : F 1 ≠ 0 := by
    have h := TauCeti.primeEulerProduct_boundary_ne_zero ha
      ((Complex.ofReal_one ▸ hF_ana).comp_ofReal)
      ((Complex.ofReal_one ▸ hG_ana).comp_ofReal)
      (eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) ↦ (hF_real s hs).symm)
      (eventually_mem_nhdsWithin.mono fun s (hs : 1 < s) ↦ by
        dsimp only
        rw [hsq, ← hG_real s hs])
    simpa using h
  refine ⟨F, hF_ana, hF1, hF_nhds, hF_real, fun s hs ↦ ?_⟩
  rcases hs.eq_or_lt with rfl | hlt
  · simpa using hF1
  · rw [hF_real s hlt]
    exact TauCeti.primeEulerProduct_ne_zero ha (by simpa using hlt)

end MainHecke

end TauCeti.GlobalNumberFields.HeckeCharacter

/-! ### Corollaries for `MonoidHom.IsHeckeOfType` -/

namespace MonoidHom.IsHeckeOfType

open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

/-- **Analytic continuation at `s = 1` for `MonoidHom.IsHeckeOfType`.** If `ψ` is a nontrivial
Hecke character of type `n`, then for every finite set `S` of finite places and every choice of
uniformizers `ϖ`, the partial Euler product `L^S(s, ψ)` continues holomorphically at `s = 1`. -/
theorem exists_analyticAt_one_primeEulerProduct {ψ : 𝔸ᶠ[K]ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}
    (hψ : ψ.IsHeckeOfType n) (hψ₁ : ψ ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = TauCeti.primeEulerProduct (Sᶜ.indicator (ψ.heckeCoeff ϖ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = TauCeti.primeEulerProduct (Sᶜ.indicator (ψ.heckeCoeff ϖ)) s) := by
  simpa only [hψ.finiteComponent_toHeckeCharacter] using
    HeckeCharacter.exists_analyticAt_one_primeEulerProduct hψ.shift_toHeckeCharacter
      (hψ.exists_toHeckeCharacter_normOne_ne_one hψ₁) hϖ hS

/-- **Prime density for `MonoidHom.IsHeckeOfType`.** If `ψ` is a nontrivial Hecke character of
type `n`, then its Euler coefficients outside any finite set `S` have prime density `-(m : ℂ)` for
some natural number `m`. -/
theorem exists_hasPrimeDensity_neg_natCast {ψ : 𝔸ᶠ[K]ˣ →* ℂˣ} {n : InfinitePlace K → ℤ}
    (hψ : ψ.IsHeckeOfType n) (hψ₁ : ψ ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ m : ℕ, TauCeti.HasPrimeDensity (Sᶜ.indicator (ψ.heckeCoeff ϖ)) (-(m : ℂ)) := by
  simpa only [hψ.finiteComponent_toHeckeCharacter] using
    HeckeCharacter.exists_hasPrimeDensity_neg_natCast hψ.shift_toHeckeCharacter
      (hψ.exists_toHeckeCharacter_normOne_ne_one hψ₁) hϖ hS

/-- **Nonvanishing at `s = 1` for `MonoidHom.IsHeckeOfType`.** If `ψ` is a Hecke character of type
`n` with `ψ ^ 2 ≠ 1`, then for every finite set `S` of finite places and every choice of
uniformizers `ϖ`, the partial Euler product `L^S(s, ψ)` continues holomorphically at `s = 1` and
does not vanish at `s = 1` or at any real `s ≥ 1`. -/
theorem exists_analyticAt_one_primeEulerProduct_ne_zero {ψ : 𝔸ᶠ[K]ˣ →* ℂˣ}
    {n : InfinitePlace K → ℤ} (hψ : ψ.IsHeckeOfType n) (hψ₂ : ψ ^ 2 ≠ 1)
    {ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ}
    (hϖ : ∀ v, Valued.v (ϖ v : v.adicCompletion K) = WithZero.exp (-1))
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧ F 1 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (1 : ℂ), 1 < s.re →
        F s = TauCeti.primeEulerProduct (Sᶜ.indicator (ψ.heckeCoeff ϖ)) s) ∧
      (∀ s : ℝ, 1 < s →
        F s = TauCeti.primeEulerProduct (Sᶜ.indicator (ψ.heckeCoeff ϖ)) s) ∧
      (∀ s : ℝ, 1 ≤ s → F s ≠ 0) := by
  have hnorm₂ : ∃ c : IdeleClassGroup.normOne K, hψ.toHeckeCharacter c ^ 2 ≠ 1 := by
    obtain ⟨c, hc⟩ := (hψ.pow 2).exists_toHeckeCharacter_normOne_ne_one hψ₂
    rw [hψ.toHeckeCharacter_pow 2, sq] at hc
    exact ⟨c, by rwa [sq]⟩
  simpa only [hψ.finiteComponent_toHeckeCharacter] using
    HeckeCharacter.exists_analyticAt_one_primeEulerProduct_ne_zero hψ.shift_toHeckeCharacter
      hnorm₂ hϖ hS

end MonoidHom.IsHeckeOfType
