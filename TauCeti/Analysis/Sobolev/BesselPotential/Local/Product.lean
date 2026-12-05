/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Local
import TauCeti.Analysis.Distribution.TestFunction.SmulLeft
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.InterpolatedMultiplication
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier

/-!
# Products of locally `H^{s,p}` functions

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` of dimension `n`.
This file proves the product rules for the local Bessel-potential regularity
`Distribution.IsLocallyMemSobolevAt` that a bootstrap argument for a nonlinear elliptic equation
uses, besides elliptic regularity itself and the local embeddings of
`TauCeti/Analysis/Sobolev/BesselPotential/Local/Embedding.lean`.

Let `a : E → A` and `b : E → B` be locally integrable functions with values in finite-dimensional
real spaces, read through their real components `ℓ ∘ a`, and let `g : E → A →L[ℝ] B →L[ℝ] ℝ` be a
family of bilinear forms smooth on `Ω`. If the components of `a` are `L^p` near `x` and those of
`b` are `L^q` near `x`, then `y ↦ g y (a y) (b y)` is `L^r` near `x` for `1 / r = 1 / p + 1 / q`
(`Distribution.isLocallyMemSobolevAt_ofFun_bilin_zero`, Hölder's inequality). If `k p > n` for an
integer `k` and the components of `a` and `b` are `H^{k,p}` near `x`, then so is
`y ↦ g y (a y) (b y)` (`Distribution.isLocallyMemSobolevAt_ofFun_bilin`): these spaces are
algebras (`TemperedDistribution.MemSobolev.exists_memSobolev_bilin`). The same holds for a real
order `s ≥ 1` with `s p > n`
(`Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_one_le`), since `H^{s,p}(E)` is then an
algebra as well (`TemperedDistribution.MemSobolev.exists_memSobolev_bilin_of_one_le`); when
`p ≤ n` this covers every order `s > n / p`. On the `L²` scale every real order `s > n / 2` is
allowed: if `n < 2 s` and the components of `a` and `b` are `H^s` near `x`, then
so is `y ↦ g y (a y) (b y)`
(`Distribution.isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_two_mul`), since `H^s(E)` is an
algebra for `s > n / 2` (`TemperedDistribution.MemSobolev.mul`).

The products are stated for the regular distributions `Distribution.ofFun` of `volume`. Local
regularity of `Distribution.ofFun` does not depend on the add Haar measure
(`Distribution.isLocallyMemSobolevAt_ofFun_iff_volume`), which carries them over to any add Haar
measure. This is how they apply to the components of a section of a vector bundle read in a chart
and a frame, where the measure is the Haar measure of a fixed basis of the model.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.39 (products).
* M. E. Taylor, *Partial Differential Equations III: Nonlinear Equations*, 2nd ed., Applied
  Mathematical Sciences 117, Springer, 2011, Chapter 13, Proposition 3.7 (the algebra `H^s(ℝⁿ)`,
  `s > n / 2`).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II, (5.1)–(5.8) (the bootstrap for nonlinear elliptic equations).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TestFunction Module
open scoped ENNReal NNReal Topology SchwartzMap Distributions ContDiff

namespace TauCeti

/-- An integer order `k` with `k p > n` for a natural number `n`, such as the dimension, is at
least one: it is not zero, since `0 · p = 0 ≤ n`. -/
theorem one_le_of_natCast_lt_mul {n k : ℕ} {p : ℝ} (h : (n : ℝ) < k * p) : (1 : ℝ) ≤ k :=
  Nat.one_le_cast.2 <| Nat.pos_of_ne_zero <| by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at h
    exact (Nat.cast_nonneg n).not_gt h

end TauCeti

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T : 𝓓'(Ω, ℂ)} {x : E} {s : ℝ}

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The pointwise identity behind the local products: `ψ L(u, v)` is the sum over two bases of the
coefficients of `L` times `ψ`, times the coordinates of `u` and `v` cut off by `χ`, provided that
`χ = 1` where `ψ ≠ 0`. -/
private theorem mul_apply_eq_sum_finBasis {ψ χ : ℂ} (h : ψ ≠ 0 → χ = 1)
    (L : A →L[ℝ] B →L[ℝ] ℝ) (u : A) (v : B) :
    ∑ ij : Fin (finrank ℝ A) × Fin (finrank ℝ B),
      (L (finBasis ℝ A ij.1) (finBasis ℝ B ij.2) : ℂ) * ψ *
        (χ * ((finBasis ℝ A).repr u ij.1 : ℂ) * (χ * ((finBasis ℝ B).repr v ij.2 : ℂ))) =
      ψ * (L u v : ℂ) := by
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  have hL := LinearMap.sum_repr_mul_repr_mul (finBasis ℝ A) (finBasis ℝ B)
    (B := L.toLinearMap₁₂) u v
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, smul_eq_mul, zero_mul,
    mul_zero, implies_true, Finsupp.sum_fintype, Finset.sum_const_zero] at hL
  rw [h hψ, ← hL, Fintype.sum_prod_type]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **The product rule behind both local product theorems.** Assume a product rule
`H^{s,p} × H^{s,q} → H^{s,r}` for `Lᵖ` and `L^q` functions and that Schwartz multipliers preserve
`H^{s,r}`. If the components of `a` are `H^{s,p}` near `x` and those of `b` are `H^{s,q}` near
`x`, then `y ↦ g y (a y) (b y)` is `H^{s,r}` near `x`, for a family `g` of bilinear forms smooth
on `Ω`. -/
private theorem isLocallyMemSobolevAt_ofFun_bilin_of {p q r : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [Fact (1 ≤ r)] (hs : 0 ≤ s)
    (hmul : ∀ (α : Lp ℂ p (volume : Measure E)) (β : Lp ℂ q (volume : Measure E)),
      TemperedDistribution.MemSobolev s p (α : 𝓢'(E, ℂ)) →
        TemperedDistribution.MemSobolev s q (β : 𝓢'(E, ℂ)) →
          ∃ w : Lp ℂ r (volume : Measure E), (w =ᵐ[volume] fun y ↦ α y * β y) ∧
            TemperedDistribution.MemSobolev s r (w : 𝓢'(E, ℂ)))
    (hsmul : ∀ (φ : 𝓢(E, ℂ)) (w v : Lp ℂ r (volume : Measure E)),
      TemperedDistribution.MemSobolev s r (w : 𝓢'(E, ℂ)) →
        (v : 𝓢'(E, ℂ)) = TemperedDistribution.smulLeftCLM ℂ (φ : E → ℂ) (w : 𝓢'(E, ℂ)) →
          TemperedDistribution.MemSobolev s r (v : 𝓢'(E, ℂ)))
    {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s q x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s r x := by
  have hx : x ∈ Ω := (ha' 0).mem
  by_cases hgab : LocallyIntegrableOn (fun y ↦ (g y (a y) (b y) : ℂ)) Ω
  swap
  · rw [ofFun_eq_zero hgab]
    exact isLocallyMemSobolevAt_zero_iff.2 hx
  set eA := finBasis ℝ A
  set eB := finBasis ℝ B
  let cA (i) : A →L[ℝ] ℝ := (eA.coord i).toContinuousLinearMap
  let cB (j) : B →L[ℝ] ℝ := (eB.coord j).toContinuousLinearMap
  -- A cutoff `χ`, equal to one on a neighbourhood `V` of `x`, under which the components of `a`
  -- and `b` are `Lᵖ` and `L^q` functions `α i` and `β j`, in `H^{s,p}` and `H^{s,q}`.
  obtain ⟨U, hU, hUa⟩ := exists_nhds_forall_memSobolev_cutoffTempered fun i ↦ ha' (cA i)
  obtain ⟨U', hU', hUb⟩ := exists_nhds_forall_memSobolev_cutoffTempered fun j ↦ hb' (cB j)
  obtain ⟨χ, V, hV, hxV, hχ1, hχU⟩ :=
    exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (inter_mem hU hU') hx
  choose α hα hαS using fun i ↦ exists_lp_ae_eq_mul_of_memSobolev_cutoffTempered hs
    ((Complex.ofRealCLM.comp (cA i)).locallyIntegrableOn_comp ha)
    (hUa χ (hχU.trans inter_subset_left) i)
  choose β hβ hβS using fun j ↦ exists_lp_ae_eq_mul_of_memSobolev_cutoffTempered hs
    ((Complex.ofRealCLM.comp (cB j)).locallyIntegrableOn_comp hb)
    (hUb χ (hχU.trans inter_subset_right) j)
  choose w hw hwS using fun ij : Fin (finrank ℝ A) × Fin (finrank ℝ B) ↦
    hmul (α ij.1) (β ij.2) (hαS ij.1) (hβS ij.2)
  refine isLocallyMemSobolevAt_iff.2 ⟨V ∩ Ω, inter_mem (hV.mem_nhds hxV)
    (Ω.isOpen.mem_nhds hx), inter_subset_right, fun ψ hψ ↦ ?_⟩
  -- The coefficients of `g` in the two bases, times `ψ`, are Schwartz functions `φ ij`.
  have hgij (ij : Fin (finrank ℝ A) × Fin (finrank ℝ B)) :
      ContDiffOn ℝ ∞ (fun y ↦ g y (eA ij.1) (eB ij.2)) Ω :=
    (hg.clm_apply contDiffOn_const).clm_apply contDiffOn_const
  let φ (ij : Fin (finrank ℝ A) × Fin (finrank ℝ B)) : 𝓢(E, ℂ) :=
    toSchwartzMapCLM ℂ (TestFunction.smulLeftCLMOfContDiffOn (hgij ij) ψ)
  have hφ (ij) (y : E) : φ ij y = (g y (eA ij.1) (eB ij.2) : ℂ) * ψ y := by
    simp [φ, TestFunction.smulLeftCLMOfContDiffOn_apply, Complex.real_smul]
  choose v hv using fun ij ↦ Lp.exists_smulLeftCLM_toTemperedDistribution_eq_and_norm_le
    (.of_forall fun y ↦ (φ ij).norm_le_seminorm ℝ y) (w ij)
  have hvw (ij) := (Lp.toTemperedDistribution_eq_smulLeftCLM_iff (φ ij).hasTemperateGrowth (v ij)
    (w ij)).1 (hv ij).1.symm
  -- `ψ g (a, b) = ∑ φ ij α i β j` almost everywhere, since `χ = 1` on the support of `ψ`.
  rw [cutoffTempered_ofFun_eq hgab ψ (g := ∑ ij, v ij) ?_, Lp.toTemperedDistribution_sum]
  · exact TemperedDistribution.MemSobolev.sum fun ij _ ↦
      hsmul (φ ij) (w ij) (v ij) (hwS ij) (hv ij).1.symm
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, ae_all_iff.2 hvw, ae_all_iff.2 hw,
    ae_all_iff.2 hα, ae_all_iff.2 hβ] with y hsum hvy hwy hαy hβy
  rw [hsum]
  simp only [hvy, hwy, hαy, hβy, hφ, smul_eq_mul, Function.comp_apply,
    ContinuousLinearMap.coe_comp, Complex.ofRealCLM_apply, cA, cB,
    LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
  exact mul_apply_eq_sum_finBasis (fun h ↦ hχ1 (hψ (subset_tsupport _ h)).1) (g y) (a y) (b y)

/-- **Products of locally `Lᵖ` functions** (Hölder's inequality). Let `1 / r = 1 / p + 1 / q`. If
the real components of `a` are `L^p` near `x` and those of `b` are `L^q` near `x`, then for a
family `g` of bilinear forms smooth on `Ω` the function `y ↦ g y (a y) (b y)` is `L^r` near
`x`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin_zero {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ r)] [p.HolderTriple q r] {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 q x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt 0 r x := by
  refine isLocallyMemSobolevAt_ofFun_bilin_of le_rfl (fun α β _ _ ↦ ?_)
    (fun _ _ v _ _ ↦ TemperedDistribution.memSobolev_zero_iff.2 ⟨v, rfl⟩) ha hb hg ha' hb'
  have h := (ContinuousLinearMap.mul ℝ ℂ).memLp_of_bilin r (Lp.memLp α) (Lp.memLp β)
  exact ⟨h.toLp _, h.coeFn_toLp, TemperedDistribution.memSobolev_zero_iff.2 ⟨_, rfl⟩⟩

/-- **Products of locally `H^{s,p}` functions of real order above the critical exponent.** Let
`1 < p < ∞` and let `s ≥ 1` be a real order with `s p > n`, where `n` is the dimension of `E`. If
the real components of `a` and of `b` are `H^{s,p}` near `x`, then for a family `g` of bilinear
forms smooth on `Ω` the function `y ↦ g y (a y) (b y)` is `H^{s,p}` near `x`. When `p ≤ n` every
order `s > n / p` satisfies `s ≥ 1`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin_of_one_le {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : 1 < p) (hs : 1 ≤ s) (hsp : (finrank ℝ E : ℝ) < s * p) {a : E → A} {b : E → B}
    {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s p x :=
  isLocallyMemSobolevAt_ofFun_bilin_of (zero_le_one.trans hs)
    (fun α β hα hβ ↦
      hα.exists_memSobolev_bilin_of_one_le hp hs hsp (ContinuousLinearMap.mul ℂ ℂ) hβ)
    (fun φ w v hw hv ↦ hv ▸ hw.smulLeftCLM_schwartzMap (by exact_mod_cast hp) ENNReal.coe_ne_top φ)
    ha hb hg ha' hb'

/-- **Products of locally `H^{k,p}` functions above the critical exponent.** Let `1 < p < ∞` and
let `k` be an integer with `k p > n`, where `n` is the dimension of `E`. If the real components of
`a` and of `b` are `H^{k,p}` near `x`, then for a family `g` of bilinear forms smooth on `Ω` the
function `y ↦ g y (a y) (b y)` is `H^{k,p}` near `x`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    {k : ℕ} (hkp : (finrank ℝ E : ℝ) < k * p) {a : E → A} {b : E → B}
    {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x :=
  isLocallyMemSobolevAt_ofFun_bilin_of_one_le hp (TauCeti.one_le_of_natCast_lt_mul hkp) hkp ha hb
    hg ha' hb'

/-- **Products of locally `H^s` functions above half the dimension.** Let `n < 2 s`, where `n` is
the dimension of `E`, for a real order `s`. If the real components of `a` and of `b` are `H^s`
near `x`, then for a family `g` of bilinear forms smooth on `Ω` the function
`y ↦ g y (a y) (b y)` is `H^s` near `x`: `H^s(E)` is an algebra for `s > n / 2`
(`TemperedDistribution.MemSobolev.mul`). -/
theorem isLocallyMemSobolevAt_ofFun_bilin_of_finrank_lt_two_mul (hs : finrank ℝ E < 2 * s)
    {a : E → A} {b : E → B} {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt s 2 x :=
  isLocallyMemSobolevAt_ofFun_bilin_of (TauCeti.nonneg_of_finrank_lt_two_mul hs)
    (fun _ β hα hβ ↦ ⟨_, (hα.memLp_mul hs β).coeFn_toLp, hα.mul hs hβ⟩)
    (fun φ _ _ hw hv ↦ hv ▸ hw.smulLeftCLM φ) ha hb hg ha' hb'

end Distribution
