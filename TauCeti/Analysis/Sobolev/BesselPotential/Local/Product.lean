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
import TauCeti.Analysis.Sobolev.BesselPotential.Besov
import TauCeti.Analysis.Sobolev.BesselPotential.LowerExponent
import TauCeti.Analysis.Sobolev.BesselPotential.SobolevEmbedding
import TauCeti.Analysis.Sobolev.BesselPotential.SupercriticalMultiplication

/-!
# Embeddings and products of locally `H^{s,p}` functions

Let `Ω` be an open subset of a finite-dimensional real inner product space `E` of dimension `n`.
This file collects the rules for the local Bessel-potential regularity
`Distribution.IsLocallyMemSobolevAt` that a bootstrap argument for a nonlinear elliptic equation
uses, besides elliptic regularity itself.

* **Sobolev embedding** (`Distribution.IsLocallyMemSobolevAt.of_add_of_inv_eq`): a distribution
  `H^{s + δ,p}` near `x` is `H^{s,q}` near `x` when `1 / q = 1 / p - δ / n`.
* **Lower exponents** (`Distribution.IsLocallyMemSobolevAt.of_le_exponent`): for
  `1 < q ≤ p < ∞`, a distribution `H^{s,p}` near `x` is `H^{s,q}` near `x`. Unlike the global
  spaces `H^{s,p}(E)`, the local ones decrease as `p` grows.
* **Products.** Let `a : E → A` and `b : E → B` be locally integrable functions with values in
  finite-dimensional real spaces, read through their real components `ℓ ∘ a`, and let
  `g : E → A →L[ℝ] B →L[ℝ] ℝ` be a family of bilinear forms smooth on `Ω`. If the components of `a`
  are `L^p` near `x` and those of `b` are `L^q` near `x`, then `y ↦ g y (a y) (b y)` is `L^r` near
  `x` for `1 / r = 1 / p + 1 / q` (`Distribution.isLocallyMemSobolevAt_ofFun_bilin_zero`, Hölder's
  inequality). If `n < p` and the components of `a` and `b` are `H^{k,p}` near `x` for an integer
  `k ≥ 1`, then so is `y ↦ g y (a y) (b y)` (`Distribution.isLocallyMemSobolevAt_ofFun_bilin`):
  these spaces are algebras (`TemperedDistribution.MemSobolev.exists_memSobolev_bilin`).

The products are stated for the regular distributions `Distribution.ofFun` of an add Haar measure
`μ`; local regularity does not depend on which one
(`Distribution.isLocallyMemSobolevAt_ofFun_iff_volume`). In this form they apply to the
components of a section of a vector bundle read in a chart and a frame, where the measure is the
Haar measure of a fixed basis of the model.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, Theorem 4.12 (Sobolev embeddings) and Theorem 4.39 (products).
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture II, (5.1)–(5.8) (the bootstrap for nonlinear elliptic equations).
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TestFunction Module
open scoped ENNReal NNReal Topology SchwartzMap Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {T : 𝓓'(Ω, ℂ)} {x : E} {s : ℝ}

/-! ### Embeddings -/

/-- **Local Sobolev embedding.** If `1 / q = 1 / p - δ / n` with `δ > 0`, where `n` is the
dimension of `E`, a distribution `H^{s + δ,p}` near `x` is `H^{s,q}` near `x`. -/
theorem IsLocallyMemSobolevAt.of_add_of_inv_eq {δ : ℝ} (hδ : 0 < δ) {p q : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ (q : ℝ≥0∞))] (hp : 1 < p)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - δ / finrank ℝ E)
    (h : T.IsLocallyMemSobolevAt (s + δ) p x) : T.IsLocallyMemSobolevAt s q x :=
  let ⟨U, hU, hUΩ, hT⟩ := isLocallyMemSobolevAt_iff.1 h
  isLocallyMemSobolevAt_iff.2 ⟨U, hU, hUΩ, fun φ hφ ↦ (hT φ hφ).of_add_of_inv_eq hδ hp hpq⟩

/-- **Local `H^{s,p}` regularity decreases with the exponent.** For `1 < q ≤ p < ∞`, a
distribution `H^{s,p}` near `x` is `H^{s,q}` near `x`: a cut-off distribution has compact
support, and Schwartz multipliers lower the exponent
(`TemperedDistribution.MemSobolev.of_smulLeftCLM_schwartzMap_eq`). -/
theorem IsLocallyMemSobolevAt.of_le_exponent {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (h : T.IsLocallyMemSobolevAt s p x) :
    T.IsLocallyMemSobolevAt s q x := by
  obtain ⟨U, hU, hUΩ, hT⟩ := isLocallyMemSobolevAt_iff.1 h
  refine isLocallyMemSobolevAt_iff.2 ⟨U, hU, hUΩ, fun φ hφ ↦ ?_⟩
  -- A cutoff `χ` equal to one near the support of `φ`, so that `χ (φ T) = φ T`.
  obtain ⟨χ, hχ1, -⟩ := exists_complex_cutoff_tsupport_subset (n := ⊤) φ.hasCompactSupport
    Ω.isOpen φ.tsupport_subset subset_rfl
  refine (hT φ hφ).of_smulLeftCLM_schwartzMap_eq hp_top hq hqp
    (φ := TestFunction.toSchwartzMapCLM ℂ χ) ?_
  simpa using smulLeftCLM_cutoffTempered_of_eqOn_one T φ
    (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff) fun y hy ↦ hχ1.self_of_nhdsSet y hy

/-! ### Products -/

/-- Local `H^{s,p}` regularity of a regular distribution does not depend on the add Haar measure
defining it. -/
theorem isLocallyMemSobolevAt_ofFun_iff_volume (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {f : E → ℂ} :
    (ofFun Ω f μ ⊤).IsLocallyMemSobolevAt s p x ↔
      (ofFun Ω f volume ⊤).IsLocallyMemSobolevAt s p x := by
  have hc := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (volume : Measure E)
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, ENNReal.smul_def, ofFun_smul_measure,
    ← Complex.coe_smul]
  exact isLocallyMemSobolevAt_smul_iff (by exact_mod_cast hc.ne')

/-- Finitely many distributions `H^{s,p}` near `x` have a common neighbourhood of `x` on which all
their cut-off distributions are `H^{s,p}`. -/
private theorem exists_nhds_forall_memSobolev {ι : Type*} [Finite ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {T : ι → 𝓓'(Ω, ℂ)} (h : ∀ i, (T i).IsLocallyMemSobolevAt s p x) :
    ∃ U ∈ 𝓝 x, ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → ∀ i,
      TemperedDistribution.MemSobolev s p ((T i).cutoffTempered φ) := by
  choose U hU _ hT using fun i ↦ isLocallyMemSobolevAt_iff.1 (h i)
  exact ⟨⋂ i, U i, iInter_mem.2 hU, fun φ hφ i ↦ hT i φ (hφ.trans (iInter_subset _ i))⟩

/-- A cut-off `φ f` of a locally integrable function with `φ f ∈ H^{s,p}`, `s ≥ 0`, is an `Lᵖ`
function. -/
private theorem exists_lp_ae_eq_cutoff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hs : 0 ≤ s) {f : E → ℂ}
    (hf : LocallyIntegrableOn f Ω) {φ : 𝓓(Ω, ℂ)}
    (h : TemperedDistribution.MemSobolev s p ((ofFun Ω f volume ⊤).cutoffTempered φ)) :
    ∃ F : Lp ℂ p (volume : Measure E), (F =ᵐ[volume] fun y ↦ φ y * f y) ∧
      TemperedDistribution.MemSobolev s p (F : 𝓢'(E, ℂ)) := by
  obtain ⟨F, hF⟩ := TemperedDistribution.memSobolev_zero_iff.1 (h.of_le hs)
  exact ⟨F, ae_eq_of_cutoffTempered_ofFun_eq hf φ hF, hF ▸ h⟩

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- A real bilinear form is the sum of its values on two bases weighted by the coordinates. -/
private theorem apply_eq_sum_finBasis (L : A →L[ℝ] B →L[ℝ] ℝ) (u : A) (v : B) :
    L u v = ∑ ij : Fin (finrank ℝ A) × Fin (finrank ℝ B),
      L (finBasis ℝ A ij.1) (finBasis ℝ B ij.2) *
        ((finBasis ℝ A).repr u ij.1 * (finBasis ℝ B).repr v ij.2) := by
  conv_lhs => rw [← (finBasis ℝ A).sum_repr u, ← (finBasis ℝ B).sum_repr v]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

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
  rw [h hψ, apply_eq_sum_finBasis L u v]
  simp only [one_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by ring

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
  obtain ⟨U, hU, hUa⟩ := exists_nhds_forall_memSobolev fun i ↦ ha' (cA i)
  obtain ⟨U', hU', hUb⟩ := exists_nhds_forall_memSobolev fun j ↦ hb' (cB j)
  obtain ⟨χ, V, hV, hxV, hχ1, hχU⟩ :=
    exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) (inter_mem hU hU') hx
  choose α hα hαS using fun i ↦ exists_lp_ae_eq_cutoff hs
    ((Complex.ofRealCLM.comp (cA i)).locallyIntegrableOn_comp ha)
    (hUa χ (hχU.trans inter_subset_left) i)
  choose β hβ hβS using fun j ↦ exists_lp_ae_eq_cutoff hs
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

/-- **Products of locally `H^{k,p}` functions above the critical exponent.** Let `n < p`, where
`n` is the dimension of `E`, `1 < p < ∞` and `k ≥ 1` an integer. If the real components of `a` and
of `b` are `H^{k,p}` near `x`, then for a family `g` of bilinear forms smooth on `Ω` the function
`y ↦ g y (a y) (b y)` is `H^{k,p}` near `x`. -/
theorem isLocallyMemSobolevAt_ofFun_bilin {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (hpn : (finrank ℝ E : ℝ≥0) < p) {k : ℕ} (hk : k ≠ 0) {a : E → A} {b : E → B}
    {g : E → A →L[ℝ] B →L[ℝ] ℝ}
    (ha : LocallyIntegrableOn a Ω) (hb : LocallyIntegrableOn b Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (ha' : ∀ ℓ : A →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (a y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x)
    (hb' : ∀ ℓ : B →L[ℝ] ℝ,
      (ofFun Ω (fun y ↦ (ℓ (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x) :
    (ofFun Ω (fun y ↦ (g y (a y) (b y) : ℂ)) volume ⊤).IsLocallyMemSobolevAt k p x :=
  isLocallyMemSobolevAt_ofFun_bilin_of k.cast_nonneg
    (fun α β hα hβ ↦ hα.exists_memSobolev_bilin hp hpn hk (ContinuousLinearMap.mul ℝ ℂ) hβ)
    (fun φ w v hw hv ↦ hv ▸ hw.smulLeftCLM_schwartzMap (by exact_mod_cast hp) ENNReal.coe_ne_top φ)
    ha hb hg ha' hb'

end Distribution
