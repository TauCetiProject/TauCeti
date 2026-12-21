/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.FundamentalChain
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedCochainComplex
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.Morse.Boundary.DegreeZero
import TauCeti.Geometry.Manifold.Morse.Boundary.DualOrientation

/-!
# Morse cycles and cocycles of top degree on a connected oriented manifold

Let `f` be a Morse function on a compact connected boundaryless manifold `M` of dimension `n`,
oriented by `oM`, `X` a Morse–Smale pseudo-gradient adapted to `f`, and `𝔬` orientation data for
the integral Morse complex. The fundamental chain `[M]`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseFundamentalChain`), the critical points of index `n`
weighted by their fundamental signs, is a cycle. This file shows that it spans the cycles of top
degree, with coefficients in any commutative ring `R`: a chain `z` supported on the critical points
of index `n` with `∂ z = 0` is the multiple `(ε_{p₀} z(p₀)) • [M]` of the fundamental chain, for
every critical point `p₀` of index `n`, where `ε_{p₀} = ±1` is its fundamental sign
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_smul_signedMorseFundamentalChain`). This is the
Morse-theoretic form of `H_n(M; R) = R [M]` for connected oriented `M`.

**Duality with degree zero.** The proof is dual to the description of the cocycles of degree zero
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.eq_smul_signedMorseAugmentation`). The critical
points of index `n` for `f` are those of index `0` for `-f`, and with the dual orientation data
(`TauCeti.MorseOrientation.dual`) the boundary coefficients of `-f` are those of `f`, transposed, up
to the sign `(-1) ^ ind_f p` of the target
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_dual_single_apply`). So the
coefficients of a cycle `z` of top degree form a cocycle of degree zero for `-f`, which is a
multiple of the augmentation of `-f`. Applied to `z` and to `[M]`, which both have coefficients
`±1` times that augmentation, this gives the proportionality of `z` and `[M]`, without comparing the
augmentation signs of `-f` with the fundamental signs of `f`.

**Top-degree Morse cohomology.** Over a field `K`, a Morse cochain of degree `n` is a coboundary
exactly when it vanishes on the fundamental chain
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.mem_range_signedMorseCochainComplex_d_finrank_iff`):
a coboundary vanishes on the cycle `[M]`, and conversely a cochain vanishing on `[M]` vanishes on
every cycle of top degree, hence lies in the range of the dual of the boundary, the annihilator of
its kernel (`LinearMap.range_dualMap_eq_dualAnnihilator_ker`). So evaluation on `[M]` identifies the
Morse cohomology of top degree with `K`, the Morse-theoretic form of `H^n(M; K) = K`. Over a
general commutative ring this last step would also need the Morse homology of degree `n - 1` to be
torsion-free, which is not shown here.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.signedMorseCochainExtension_signedMorseFundamentalChain`: a
  cochain, extended to all Morse chains, takes on `[M]` its value on the integral fundamental chain.

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `eq_smul_signedMorseFundamentalChain`: a cycle of top degree is
  `(ε_{p₀} z(p₀)) • [M]` for every critical point `p₀` of top index.
* `exists_eq_smul_signedMorseFundamentalChain`: every cycle of top degree is a multiple of `[M]`.
* `mem_range_signedMorseCochainComplex_d_finrank_iff`: over a field, a cochain of top degree is a
  coboundary exactly when it vanishes on `[M]`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 5 (the Morse complex of `-f` and Poincaré
  duality).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4.
-/

public section

open Function Module Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

omit [ConnectedSpace M] in
/-- **A cochain on the fundamental chain.** The extension to all Morse chains with coefficients in a
commutative ring `R` of an integral cochain `b` of index `i` takes on the fundamental chain `[M]`
with coefficients in `R` the value of `b` on the part of index `i` of the integral fundamental
chain. -/
theorem signedMorseCochainExtension_signedMorseFundamentalChain {hX : IsAdaptedPseudoGradient f X}
    (𝔬 : MorseOrientation f X) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))
    (hf : IsMorse 𝓘(ℝ, E) f) {R : Type*} [CommRing R] (i : ℕ)
    (b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = i} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension f R i b (hX.signedMorseFundamentalChain 𝔬 oM hf R) =
      b ((hX.signedMorseFundamentalChain 𝔬 oM hf ℤ).subtypeDomain
        fun p : criticalPoints 𝓘(ℝ, E) f ↦ manifoldMorseIndex 𝓘(ℝ, E) f p = i) := by
  rw [signedMorseCochainExtension_apply, ← Finsupp.intLinearMapEquiv_apply_mapRange (R := R)]
  congr 1
  ext p
  simp

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (𝔬 : MorseOrientation f X) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E)))

include h hf

/-! ### Cycles of top degree -/

omit [ConnectedSpace M] in
/-- **A cycle of top degree is a cocycle of degree zero for `-f`.** For the dual orientation data,
the linear form on the chains of `-f` whose values on the critical points are the coefficients of a
chain `z` of `f` supported on the critical points of top index, with `∂ z = 0`, vanishes on the
boundaries of `-f`: on the boundary of `r` it is `(-1) ^ n` times the coefficient of `r` in `∂ z`,
by the transposition of the boundary coefficients. -/
private theorem linearCombination_comp_signedMorseBoundary_dual_eq_zero {R : Type*} [CommRing R]
    {z : criticalPoints 𝓘(ℝ, E) f →₀ R}
    (hz : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ finrank ℝ E → z p = 0)
    (hz₀ : hX.signedMorseBoundary 𝔬 hf R z = 0) :
    Finsupp.linearCombination R (fun q ↦ z (Set.equivOfEq criticalPoints_neg q)) ∘ₗ
      (hX.neg hf).signedMorseBoundary (𝔬.dual hX hf oM) hf.neg R = 0 := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  set e : criticalPoints 𝓘(ℝ, E) (-f) ≃ criticalPoints 𝓘(ℝ, E) f :=
    Set.equivOfEq criticalPoints_neg
  refine Finsupp.lhom_ext' fun r ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_comp,
    LinearMap.zero_apply]
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp_rw [smul_eq_mul, h.signedMorseBoundary_dual_single_apply 𝔬 hf oM]
  have hz₀r := congr($hz₀ (e r))
  rw [signedMorseBoundary_apply, Finsupp.sum_fintype _ _ (by simp), zero_apply] at hz₀r
  refine (Fintype.sum_equiv e _ (fun p ↦ (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f p *
    hX.signedMorseBoundary 𝔬 hf R (Finsupp.single p 1) (e r) * z p) fun _ ↦ rfl).trans ?_
  rw [← mul_zero ((-1 : R) ^ finrank ℝ E), ← hz₀r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [signedMorseBoundary_single_apply, one_mul]
  by_cases hp : manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E
  · rw [hp]
    ring
  · rw [hz p hp]
    ring

/-- **A cycle of top degree, read through the dual orientation data.** The coefficients of a chain
`z` supported on the critical points of top index with `∂ z = 0` are proportional to the
augmentation signs of `-f` for the dual orientation data: `z(p) = ε(p₀) z(p₀) ε(p)` for every
critical point `p₀` of top index, where `ε` is the augmentation sign of `-f`. -/
private theorem apply_eq_augmentationSign_dual_mul {R : Type*} [CommRing R]
    {z : criticalPoints 𝓘(ℝ, E) f →₀ R}
    (hz : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ finrank ℝ E → z p = 0)
    (hz₀ : hX.signedMorseBoundary 𝔬 hf R z = 0) {p₀ : criticalPoints 𝓘(ℝ, E) f}
    (hp₀ : manifoldMorseIndex 𝓘(ℝ, E) f p₀ = finrank ℝ E) (p : criticalPoints 𝓘(ℝ, E) f) :
    z p = (𝔬.dual hX hf oM).augmentationSign ((Set.equivOfEq criticalPoints_neg).symm p₀) *
      z p₀ * (𝔬.dual hX hf oM).augmentationSign ((Set.equivOfEq criticalPoints_neg).symm p) := by
  classical
  have := hf.finite_criticalPoints.to_subtype
  have := hf.neg.finite_criticalPoints.to_subtype
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) f)
  have := Fintype.ofFinite (criticalPoints 𝓘(ℝ, E) (-f))
  set e : criticalPoints 𝓘(ℝ, E) (-f) ≃ criticalPoints 𝓘(ℝ, E) f :=
    Set.equivOfEq criticalPoints_neg
  -- The bijection `e` does not move the points of `M`.
  have hcoe (q : criticalPoints 𝓘(ℝ, E) (-f)) : ((e q : criticalPoints 𝓘(ℝ, E) f) : M) = q := rfl
  have hcoe' (p : criticalPoints 𝓘(ℝ, E) f) : ((e.symm p : criticalPoints 𝓘(ℝ, E) (-f)) : M) = p :=
    rfl
  -- The indices of a critical point for `f` and `-f` add up to the dimension.
  have hidx (q : criticalPoints 𝓘(ℝ, E) (-f)) :
      manifoldMorseIndex 𝓘(ℝ, E) (-f) q + manifoldMorseIndex 𝓘(ℝ, E) f q = finrank ℝ E :=
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (e q).property).manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank
  -- The coefficients of `z`, as a linear form on the chains of `-f`.
  let η : (criticalPoints 𝓘(ℝ, E) (-f) →₀ R) →ₗ[R] R :=
    Finsupp.linearCombination R fun q ↦ z (e q)
  have hη_single (q : criticalPoints 𝓘(ℝ, E) (-f)) (a : R) :
      η (Finsupp.single q a) = a * z (e q) := by
    simp [η, Finsupp.linearCombination_single, smul_eq_mul]
  -- It vanishes off the critical points of index `0` for `-f`, those of top index for `f`, and it
  -- is a cocycle for `-f`.
  have hη (q : criticalPoints 𝓘(ℝ, E) (-f)) (hq : manifoldMorseIndex 𝓘(ℝ, E) (-f) q ≠ 0) :
      η (Finsupp.single q 1) = 0 := by
    rw [hη_single, one_mul]
    exact hz _ fun h' ↦ hq (by have := hidx q; rw [hcoe] at h'; omega)
  have hη₀ : η ∘ₗ (hX.neg hf).signedMorseBoundary (𝔬.dual hX hf oM) hf.neg R = 0 :=
    h.linearCombination_comp_signedMorseBoundary_dual_eq_zero hf 𝔬 oM hz hz₀
  have hq₀ : manifoldMorseIndex 𝓘(ℝ, E) (-f) (e.symm p₀) = 0 := by
    have := hidx (e.symm p₀)
    rw [hcoe'] at this ⊢
    omega
  have hη_eq := (h.neg hf).eq_smul_signedMorseAugmentation hf.neg (𝔬.dual hX hf oM) hη hη₀ hq₀
  have hp := congr($hη_eq (Finsupp.single (e.symm p) 1))
  rw [LinearMap.smul_apply, MorseOrientation.signedMorseAugmentation_single, hη_single,
    hη_single, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hp
  linear_combination hp

/-- **The cycles of top degree are the multiples of the fundamental chain.** On a compact connected
manifold oriented by `oM`, let `f` be a Morse function, `X` a Morse–Smale pseudo-gradient adapted
to `f` and `𝔬` orientation data. A chain `z` with coefficients in a commutative ring `R`, supported
on the critical points of top index, with `∂ z = 0`, is the multiple `(ε_{p₀} z(p₀)) • [M]` of the
fundamental chain, for every critical point `p₀` of top index, where `ε_{p₀}` is its fundamental
sign. So the Morse homology of top degree is spanned by `[M]`. -/
theorem eq_smul_signedMorseFundamentalChain {R : Type*} [CommRing R]
    {z : criticalPoints 𝓘(ℝ, E) f →₀ R}
    (hz : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ finrank ℝ E → z p = 0)
    (hz₀ : hX.signedMorseBoundary 𝔬 hf R z = 0) {p₀ : criticalPoints 𝓘(ℝ, E) f}
    (hp₀ : manifoldMorseIndex 𝓘(ℝ, E) f p₀ = finrank ℝ E) :
    z = ((hX.fundamentalSign 𝔬 oM p₀ : R) * z p₀) •
      hX.signedMorseFundamentalChain 𝔬 oM hf R := by
  -- Both `z` and `[M]` are proportional to the augmentation signs of `-f`, with the factors
  -- `ε(p₀) z(p₀)` and `ε(p₀) ε_{p₀}`.
  have hM := h.apply_eq_augmentationSign_dual_mul hf 𝔬 oM
    (z := hX.signedMorseFundamentalChain 𝔬 oM hf R)
    (fun p hp ↦ by rw [signedMorseFundamentalChain_apply, fundamentalSign_of_morseIndex_ne hp,
      Int.cast_zero])
    (h.signedMorseBoundary_signedMorseFundamentalChain hf) hp₀
  have hz' := h.apply_eq_augmentationSign_dual_mul hf 𝔬 oM hz hz₀ hp₀
  have hσ := fundamentalSign_mul_self (hX := hX) (𝔬 := 𝔬) (oM := oM) (R := R) hp₀
  ext p
  rw [smul_apply, smul_eq_mul, hz' p, hM p]
  simp only [signedMorseFundamentalChain_apply]
  linear_combination (-(((𝔬.dual hX hf oM).augmentationSign
    ((Set.equivOfEq criticalPoints_neg).symm p₀) : R) * z p₀ *
    (𝔬.dual hX hf oM).augmentationSign ((Set.equivOfEq criticalPoints_neg).symm p))) * hσ

/-- **Every cycle of top degree is a multiple of the fundamental chain.** On a compact connected
oriented manifold, a chain with coefficients in a commutative ring, supported on the critical
points of top index, with vanishing Morse boundary, is a multiple of `[M]`. -/
theorem exists_eq_smul_signedMorseFundamentalChain {R : Type*} [CommRing R]
    {z : criticalPoints 𝓘(ℝ, E) f →₀ R}
    (hz : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ finrank ℝ E → z p = 0)
    (hz₀ : hX.signedMorseBoundary 𝔬 hf R z = 0) :
    ∃ s : R, z = s • hX.signedMorseFundamentalChain 𝔬 oM hf R := by
  by_cases hp : ∃ p₀ : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p₀ = finrank ℝ E
  · obtain ⟨p₀, hp₀⟩ := hp
    exact ⟨_, h.eq_smul_signedMorseFundamentalChain hf 𝔬 oM hz hz₀ hp₀⟩
  · push Not at hp
    exact ⟨0, Finsupp.ext fun p ↦ by simp [hz p (hp p)]⟩

/-! ### Cocycles of top degree -/

/-- A linear form of top degree `n` vanishing on `[M]` vanishes on every cycle of top degree. -/
private theorem signedMorseCochainExtension_eq_zero_of_signedMorseBoundary_eq_zero {K : Type*}
    [Field K] {n : ℕ} (hn : n = finrank ℝ E)
    {b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] K}
    (hb : signedMorseCochainExtension f K n b (hX.signedMorseFundamentalChain 𝔬 oM hf K) = 0)
    {z : criticalPoints 𝓘(ℝ, E) f →₀ K}
    (hz : ∀ p : criticalPoints 𝓘(ℝ, E) f, manifoldMorseIndex 𝓘(ℝ, E) f p ≠ n → z p = 0)
    (hz₀ : hX.signedMorseBoundary 𝔬 hf K z = 0) :
    signedMorseCochainExtension f K n b z = 0 := by
  obtain ⟨s, rfl⟩ := h.exists_eq_smul_signedMorseFundamentalChain hf 𝔬 oM (hn ▸ hz) hz₀
  rw [map_smul, hb, smul_zero]

/-- Over a field, a cochain of degree `m + 1 = dim M` vanishing on `[M]` is a coboundary. -/
private theorem exists_comp_signedMorseBoundaryAt_eq {K : Type*} [Field K] {m : ℕ}
    (hn : m + 1 = finrank ℝ E)
    {b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1} →₀ ℤ) →ₗ[ℤ] K}
    (hb : signedMorseCochainExtension f K (m + 1) b
      (hX.signedMorseFundamentalChain 𝔬 oM hf K) = 0) :
    ∃ a, a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ m = b := by
  -- `b` vanishes on the cycles of top degree with coefficients in `K`, so over the field `K` it
  -- is a linear form composed with the boundary.
  have hker : Finsupp.intLinearMapEquiv _ K K b ∈
      (LinearMap.ker (hX.signedMorseBoundaryAt 𝔬 hf K m)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro c hc
    rw [← signedMorseCochainExtension_mapDomain]
    refine h.signedMorseCochainExtension_eq_zero_of_signedMorseBoundary_eq_zero hf 𝔬 oM hn hb
      (fun p hp ↦ Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.property))
      ?_
    rw [← mapDomain_signedMorseBoundaryAt, LinearMap.mem_ker.1 hc, Finsupp.mapDomain_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨aK, haK⟩ := hker
  have hab : (Finsupp.intLinearMapEquiv _ K K).symm aK ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ m =
      b := by
    apply (Finsupp.intLinearMapEquiv _ K K).injective
    refine LinearMap.ext fun c ↦ ?_
    rw [← intLinearMapEquiv_signedMorseBoundaryAt, LinearEquiv.apply_symm_apply, ← haK,
      LinearMap.dualMap_apply]
  exact ⟨_, hab⟩

/-- The criterion `mem_range_signedMorseCochainComplex_d_finrank_iff`, for a degree `n` equal to
the dimension, so that the cases `n = 0` and `n = m + 1` can be told apart. -/
private theorem mem_range_signedMorseCochainComplex_d_iff_of_eq {K : Type*} [Field K] (n : ℕ)
    (hn : n = finrank ℝ E)
    (b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = n} →₀ ℤ) →ₗ[ℤ] K) :
    b ∈ LinearMap.range ((h.signedMorseCochainComplex 𝔬 hf K).d (n - 1) n).hom ↔
      signedMorseCochainExtension f K n b (hX.signedMorseFundamentalChain 𝔬 oM hf K) = 0 := by
  rcases n with _ | m
  · -- There is no coboundary into degree `0`, and every chain of index `0` is a cycle.
    have hd : (h.signedMorseCochainComplex 𝔬 hf K).d (0 - 1) 0 = 0 :=
      (h.signedMorseCochainComplex 𝔬 hf K).shape _ _ (by simp)
    constructor
    · rintro ⟨a, rfl⟩
      rw [hd]
      -- The zero morphism of the complex acts as the zero additive map, by definition of the terms
      -- of the complex (`signedMorseCochainComplex_X`).
      exact LinearMap.congr_fun (map_zero (signedMorseCochainExtension f K 0)) _
    · intro hb
      have hb0 : b = 0 := by
        refine Finsupp.lhom_ext fun p k ↦ ?_
        have hp := h.signedMorseCochainExtension_eq_zero_of_signedMorseBoundary_eq_zero hf 𝔬 oM
          hn hb (z := Finsupp.single p.val 1)
          (fun q hq ↦ Finsupp.single_eq_of_ne fun hqp ↦ hq (hqp ▸ p.property))
          (signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hf p.property 1)
        rw [signedMorseCochainExtension_single_of_eq _ _ p.property, one_mul] at hp
        rw [Finsupp.map_single_int, hp, smul_zero, LinearMap.zero_apply]
      exact ⟨0, (map_zero _).trans hb0.symm⟩
  · -- The coboundary into degree `m + 1` is the transpose of the boundary from index `m + 1`;
    -- here `m + 1 - 1` reduces to `m`. The terms of the complex are the modules of additive maps
    -- only by definition (`signedMorseCochainComplex_X`), so the computations below are stated for
    -- additive maps and applied to the elements of the terms.
    have hd : (h.signedMorseCochainComplex 𝔬 hf K).d (m + 1 - 1) (m + 1) =
        (h.signedMorseCochainComplex 𝔬 hf K).d m (m + 1) := rfl
    rw [hd]
    constructor
    · -- A coboundary `a ∘ ∂` vanishes on the cycle `[M]`.
      rintro ⟨a, rfl⟩
      have key (a : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = m} →₀ ℤ)
          →ₗ[ℤ] K) : signedMorseCochainExtension f K (m + 1)
            (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ m) (hX.signedMorseFundamentalChain 𝔬 oM hf K) =
            0 := by
        rw [signedMorseCochainExtension_comp_signedMorseBoundaryAt, LinearMap.comp_apply,
          h.signedMorseBoundary_signedMorseFundamentalChain hf, map_zero]
      rw [h.signedMorseCochainComplex_d_apply m a]
      exact key a
    · intro hb
      obtain ⟨a, ha⟩ := h.exists_comp_signedMorseBoundaryAt_eq hf 𝔬 oM hn hb
      refine ⟨a, ?_⟩
      rw [h.signedMorseCochainComplex_d_apply]
      exact ha

/-- **Top-degree Morse cohomology is detected by the fundamental chain.** On a compact connected
manifold oriented by `oM`, for a Morse–Smale pseudo-gradient adapted to a Morse function and
orientation data, a Morse cochain `b` of top degree with values in a field `K` is a coboundary
exactly when its value on the fundamental chain `[M]` vanishes. So evaluation on `[M]` identifies
the Morse cohomology of top degree with `K`. -/
theorem mem_range_signedMorseCochainComplex_d_finrank_iff {K : Type*} [Field K]
    (b : ({p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E} →₀ ℤ) →ₗ[ℤ]
      K) :
    b ∈ LinearMap.range
        ((h.signedMorseCochainComplex 𝔬 hf K).d (finrank ℝ E - 1) (finrank ℝ E)).hom ↔
      signedMorseCochainExtension f K (finrank ℝ E) b
        (hX.signedMorseFundamentalChain 𝔬 oM hf K) = 0 :=
  h.mem_range_signedMorseCochainComplex_d_iff_of_eq hf 𝔬 oM _ rfl b

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
