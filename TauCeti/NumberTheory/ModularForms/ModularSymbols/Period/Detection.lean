/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EichlerIntegral.Mixed

import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.NumberTheory.ModularForms.LevelOne.FundamentalDomainBoundary.Stokes
import TauCeti.NumberTheory.ModularForms.STransform

/-!
# Petersson detection of period cocycles

Let `Γ ≤ SL(2, ℤ)` be of finite index, `k = w + 2`, and `f`, `g` cusp forms of weight `k` on `Γ`.
The period cocycle of `f` at the base cusp `∞` is `γ ↦ (P ↦ ⟨f, {γ • ∞, ∞} ⊗ P⟩)`, a cocycle of
`Γ` with values in the dual of the binary forms `V_w`, with `periodMap` the pairing. If the period
cocycle of `f` plus the complex conjugate of the period cocycle of `g`, conjugation acting through
the real structure of `V_w`, is a coboundary, then `f = g = 0`
(`CuspForm.eq_zero_of_periodMap_add_conj_eq`). This is the injectivity of
`S_k(Γ) ⊕ conj S_k(Γ) → H¹(Γ, V_w(ℂ)ᵛ)`, `(f, conj g) ↦ [δ(ψ_f) + conj (δ(ψ_g))]`, the analytic
half of the Eichler–Shimura isomorphism.

The proof is Stokes' theorem on the mixed Eichler integrand `G` of `TauCeti.mixedEichlerIntegrand`.
If the cocycle is the coboundary of `c`, the integrand `G` of `(f, g)` with the functionals
`(c, 0)` is invariant in weight two under `Γ` (`CuspForm.mixedEichlerIntegrand_slash_of_mem`);
its trace to level one, `T = ∑ G ∣[2] δ_q⁻¹` over the cosets `q = Γ δ_q`, is invariant under
`SL(2, ℤ)`, real `C¹`, tends to `0` at `i∞`, and has `\bar∂T = -(-2i)ʷ ψ` with
`ψ = (∑_q |f ∣[k] δ_q⁻¹|²) (Im τ)ʷ ≥ 0`. Stokes' theorem on the truncated fundamental domain makes
the integral of `ψ` over it vanish (`TauCeti.ModularForm.eqOn_zero_of_conjWirtingerDeriv_eq_mul`),
so `f ∣[k] δ_q⁻¹` vanishes on an open set, and `f = 0` by the identity theorem
(`CuspForm.eq_zero_of_mixedEichlerIntegrand_slash_eq`). Exchanging the roles of `f` and `g`, with
the functionals `(0, c)`, gives `g = 0`. No hypothesis on torsion in `Γ` is needed.

## Main results

* `CuspForm.eq_zero_of_mixedEichlerIntegrand_slash_eq`: if the mixed integrand of `(f, g)` is
  invariant in weight two under `Γ`, then `f = 0`.
* `CuspForm.mixedEichlerIntegrand_slash_of_mem`: the mixed integrand is invariant under `γ ∈ Γ`
  when the periods of `(f, conj g)` at `γ` are the coboundary of `(a, b)`.
* `CuspForm.eq_zero_of_periodMap_add_conj_eq`: **Petersson detection of period cocycles.**

## References

* Wiese, *Computational arithmetic of modular forms*, Proposition 6.14 and the proof of
  Theorem 6.15, pp. 69–71, where the same positivity is reached through a cup pairing.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §8.2.
-/

public section

open Complex Filter MeasureTheory MvPolynomial Set Matrix Matrix.SpecialLinearGroup MulOpposite
open TauCeti.ModularSymbols
open UpperHalfPlane hiding I
open scoped Real Topology Manifold MatrixGroups ModularForm Modular OnePoint ComplexConjugate

namespace TauCeti

variable {w : ℕ} {k : ℤ}

section Trace

/-- A function invariant in weight two under a finite-index subgroup `Γ` of `SL(2, ℤ)` has a
trace to level one: there are finitely many, and at least one, `δ i ∈ SL(2, ℤ)` such that
`∑ G ∣[2] δ i` is invariant under `SL(2, ℤ)`. -/
private theorem exists_sum_slash_eq {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {G : ℍ → ℂ}
    (hG : ∀ γ ∈ Γ, G ∣[(2 : ℤ)] γ = G) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (δ : ι → SL(2, ℤ))
      (T : SlashInvariantForm 𝒮ℒ 2), ∀ τ, T τ = ∑ i, (G ∣[(2 : ℤ)] δ i) τ := by
  let G' : SlashInvariantForm (Γ.map (mapGL ℝ)) 2 := .mk G fun γ hγ ↦ by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.mp hγ
    rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
    exact hG γ' hγ'
  let 𝒬 := 𝒮ℒ ⧸ (Γ.map (mapGL ℝ)).subgroupOf 𝒮ℒ
  have hrep (q : 𝒬) : ∃ δ : SL(2, ℤ), mapGL ℝ δ = (q.out : GL (Fin 2) ℝ) :=
    MonoidHom.mem_range.mp q.out.property
  choose δ hδ using hrep
  refine ⟨𝒬, Fintype.ofFinite 𝒬, inferInstance, fun q ↦ (δ q)⁻¹,
    SlashInvariantForm.trace 𝒮ℒ G', fun τ ↦ ?_⟩
  rw [SlashInvariantForm.coe_trace, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ congrFun ?_ τ
  conv_lhs => rw [← Quotient.out_eq q]
  rw [SlashInvariantForm.quotientFunc_mk, ← hδ q, ← map_inv,
    ← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  simp only [G', SlashInvariantForm.coe_mk]

end Trace

section Density

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F 𝒢 k]
  [𝒢.IsArithmetic]

/-- The `\bar∂` of a sum of slashes of the mixed integrand is `-(-2i)ʷ` times the density
`(∑ |f ∣[k] δ i|²) (Im z)ʷ`. -/
private theorem conjWirtingerDeriv_sum_mixedEichlerIntegrand_slash (hk : k = w + 2) (f g : F)
    (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ) {ι : Type*} [Fintype ι]
    (δ : ι → SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    conjWirtingerDeriv
        (fun z ↦ ∑ i, (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] δ i) (ofComplex z)) z 1 =
      -((-2 * I) ^ w) * (((∑ i, ‖(⇑f ∣[k] δ i) (ofComplex z)‖ ^ 2) * z.im ^ w : ℝ) : ℂ) := by
  have hd (i : ι) : DifferentiableAt ℝ
      (fun z ↦ (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] δ i) (ofComplex z)) z :=
    ((contDiffOn_mixedEichlerIntegrand_slash hk f g a b _).differentiableOn one_ne_zero z
      hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  rw [conjWirtingerDeriv_fun_sum
      (g := fun i z ↦ (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] δ i) (ofComplex z))
      fun i _ ↦ hd i,
    sum_apply,
    Finset.sum_congr rfl fun i _ ↦ conjWirtingerDeriv_mixedEichlerIntegrand_slash hk f g a b _ hz]
  have hc : conj z - z = (-2 * I) * (z.im : ℂ) := by
    rw [← neg_sub, Complex.sub_conj]
    push_cast
    ring
  simp only [hc, mul_pow, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end Density

section Detection

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

/-- **Positivity.** If the mixed integrand of `(f, g)` with the functionals `(a, b)` is invariant in
weight two under `Γ`, then `f = 0`: the trace to level one of the integrand is a one-form on
`SL(2, ℤ) \ ℍ` whose `\bar∂` is the nonzero multiple `-(-2i)ʷ` of the Petersson density of `f`,
and it decays
at `i∞`, so by Stokes' theorem that density vanishes. -/
theorem _root_.CuspForm.eq_zero_of_mixedEichlerIntegrand_slash_eq (hk : k = w + 2)
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    (h : ∀ γ ∈ Γ, mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] γ = mixedEichlerIntegrand w f g a b) :
    f = 0 := by
  obtain ⟨ι, _, ⟨i₀⟩, δ, T, hT⟩ := exists_sum_slash_eq h
  set ψ : ℂ → ℝ := fun z ↦ (∑ i, ‖(⇑f ∣[k] δ i) (ofComplex z)‖ ^ 2) * z.im ^ w with hψ
  have hTc : (fun z ↦ T (ofComplex z)) =
      fun z ↦ ∑ i, (mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] δ i) (ofComplex z) :=
    funext fun z ↦ hT _
  have hW := ModularForm.eqOn_zero_of_conjWirtingerDeriv_eq_mul (G := fun z ↦ T (ofComplex z))
    (hTc ▸ ContDiffOn.sum fun i _ ↦ contDiffOn_mixedEichlerIntegrand_slash hk f g a b _)
    (SlashInvariantFormClass.periodic_comp_ofComplex T one_mem_strictPeriods_SL)
    (fun z hz ↦ by
      simpa using ModularForm.comp_ofComplex_S_transform (Γ := 𝒮ℒ) T
        ⟨ModularGroup.S, (Matrix.SpecialLinearGroup.coe_GL_eq_mapGL _).symm⟩ hz)
    (by simpa [ofComplex_apply, hT] using tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_mixedEichlerIntegrand_slash hk f g a b (δ i) (-1 / 2) (1 / 2))
    (c := -((-2 * I) ^ w)) (by simp) (ψ := ψ)
    (fun z hz ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (pow_nonneg hz.le _))
    fun z hz ↦ hTc ▸ conjWirtingerDeriv_sum_mixedEichlerIntegrand_slash hk f g a b δ hz
  have hU : UpperHalfPlane.coe '' 𝒟ᵒ ⊆ {z | 0 < z.im} :=
    (image_subset_range _ _).trans range_coe.subset
  have h0 : (⟨2 * I, by simp⟩ : ℍ) ∈ 𝒟ᵒ := ⟨by simp [Complex.normSq_apply]; norm_num, by simp⟩
  refine CuspForm.ext fun τ ↦ congrFun (ModularFormClass.eq_zero_of_slash_eqOn_zero f (δ i₀)
    (isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo) hU ⟨_, _, h0, rfl⟩
    fun z hz ↦ ?_) τ
  rw [Function.comp_apply, ← ModularForm.SL_slash, Pi.zero_apply]
  have h1 := hW hz
  simp only [hψ, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff', ne_eq] at h1
  rcases h1 with h1 | h1
  · simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp h1 i₀
      (Finset.mem_univ _)
  · exact absurd h1.1 (hU hz).ne'

/-- The mixed integrand of `(f, g)` with the functionals `(a, b)` is invariant under `γ ∈ Γ` when
the periods of `f` and `g` at `γ`, those of `f` conjugated through the real structure of the
binary forms, are the coboundary of `(a, b)` at `γ`. -/
theorem _root_.CuspForm.mixedEichlerIntegrand_slash_of_mem (hk : k = w + 2)
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) (a b : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (hab : ∀ R : homogeneousSubmodule (Fin 2) ℂ w,
      conj (periodMap ℂ Γ hk f (symbol Γ (mapGL ℚ γ • ∞) ∞
          (mapHomogeneousSubmodule (starRingEnd ℂ) w R)) +
        a (mapHomogeneousSubmodule (starRingEnd ℂ) w R)) +
      (periodMap ℂ Γ hk g (symbol Γ (mapGL ℚ γ • ∞) ∞ R) + b R) =
        conj (a (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ))
          (mapHomogeneousSubmodule (starRingEnd ℂ) w R))) +
        b (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) R)) :
    mixedEichlerIntegrand w f g a b ∣[(2 : ℤ)] γ = mixedEichlerIntegrand w f g a b := by
  have hf : ⇑f = ⇑f ∣[k] γ := by
    rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]
  have hK (h : CuspForm (Γ.map (mapGL ℝ)) k) (τ : ℍ) (P : homogeneousSubmodule (Fin 2) ℂ w) :
      eichlerFunctional ℂ w h τ (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) =
        eichlerFunctional ℂ w h (γ • τ) P +
          periodMap ℂ Γ hk h (symbol Γ (mapGL ℚ γ • ∞) ∞ P) := by
    rw [ModularGroup.sl_moeb, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL,
      CuspForm.eichlerFunctional_mapGL_smul_of_mem hk h hγ τ P]
    ring
  funext τ
  rw [mixedEichlerIntegrand_slash_apply hk f g a b γ f g hf _ _ (hK f) (hK g) τ,
    mixedEichlerIntegrand_apply]
  congr 1
  have h1 := hab (binaryFormRep ℂ w (op ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
    (linearFormPow ℂ w (-(τ : ℂ)) (-1)))
  have hinv (P : homogeneousSubmodule (Fin 2) ℂ w) :
      binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ))
        (binaryFormRep ℂ w (op ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) P) = P := by
    simpa only [binaryFormSLRep_apply] using binaryFormRep_binaryFormSLRep (R := ℂ) γ P
  rw [mapHomogeneousSubmodule_binaryFormRep, mapHomogeneousSubmodule_linearFormPow, hinv,
    hinv] at h1
  simp only [map_neg, map_one, map_add, map_sub] at h1 ⊢
  linear_combination -h1

/-- **Petersson detection of period cocycles.** Let `f`, `g` be cusp forms of weight `k = w + 2`
on a finite-index subgroup `Γ` of `SL(2, ℤ)`. If the period cocycle of `f` plus the conjugate of
the period cocycle of `g` is a coboundary, that is, for some functional `c` on the binary forms of
degree `w`,

`⟨f, {γ • ∞, ∞} ⊗ P⟩ + conj ⟨g, {γ • ∞, ∞} ⊗ conj P⟩ = c(P ∣ γ) - c(P)`

for every `γ ∈ Γ` and every binary form `P`, where `conj P` has the conjugate coefficients, then
`f = 0` and `g = 0`. -/
theorem _root_.CuspForm.eq_zero_of_periodMap_add_conj_eq (hk : k = w + 2)
    (f g : CuspForm (Γ.map (mapGL ℝ)) k) (c : homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ℂ)
    (h : ∀ γ ∈ Γ, ∀ P : homogeneousSubmodule (Fin 2) ℂ w,
      periodMap ℂ Γ hk f (symbol Γ (mapGL ℚ γ • ∞) ∞ P) +
        conj (periodMap ℂ Γ hk g (symbol Γ (mapGL ℚ γ • ∞) ∞
          (mapHomogeneousSubmodule (starRingEnd ℂ) w P))) =
      c (binaryFormRep ℂ w (op (γ : Matrix (Fin 2) (Fin 2) ℤ)) P) - c P) :
    f = 0 ∧ g = 0 := by
  have hconj (P : homogeneousSubmodule (Fin 2) ℂ w) :
      mapHomogeneousSubmodule (starRingEnd ℂ) w (mapHomogeneousSubmodule (starRingEnd ℂ) w P) =
        P := by
    rw [mapHomogeneousSubmodule_mapHomogeneousSubmodule, RingHomInvPair.comp_eq₂,
      mapHomogeneousSubmodule_id_apply]
  refine ⟨f.eq_zero_of_mixedEichlerIntegrand_slash_eq hk g c 0 fun γ hγ ↦
      f.mixedEichlerIntegrand_slash_of_mem hk g c 0 hγ fun R ↦ ?_,
    g.eq_zero_of_mixedEichlerIntegrand_slash_eq hk f 0 c fun γ hγ ↦
      g.mixedEichlerIntegrand_slash_of_mem hk f 0 c hγ fun R ↦ ?_⟩
  · have h1 := congrArg conj (h γ hγ (mapHomogeneousSubmodule (starRingEnd ℂ) w R))
    rw [hconj] at h1
    simp only [map_add, map_sub, conj_conj, LinearMap.zero_apply, add_zero] at h1 ⊢
    linear_combination h1
  · have h1 := h γ hγ R
    simp only [map_add, LinearMap.zero_apply, map_zero, zero_add] at h1 ⊢
    linear_combination h1

end Detection

end TauCeti
