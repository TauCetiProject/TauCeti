/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.SobolevEmbedding
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# Products of a bounded map and a `W^{1,r}_loc` map

Let `B : F × G → H` be continuous bilinear, let `f` be a locally bounded map with weak derivative
`Df`, and let `g ∈ W^{1,r}_loc` with weak derivative `Dg`, where `1 < r`. In the Leibniz formula
`B(Df, g) + B(f, Dg)` the second term is locally `Lʳ` since `f` is bounded, and the first one is
locally `Lʳ` by Hölder's inequality when `Df ∈ Lˢ_loc` and `g ∈ Lᵗ_loc` with `1/s + 1/t = 1/r`. In
that case the formula is the weak derivative of `B(f, g)`, and `B(f, g) ∈ W^{1,r}_loc`.

The main instance is the critical one. In dimension `d ≥ 3`, a bounded `f ∈ W^{1,d}_loc` acts by
multiplication on `W^{1,d/2}_loc`: here `r = d/2`, `s = t = d`, and `g ∈ L^d_loc` is the critical
Sobolev embedding. The map `f` need not be continuous. Boundedness cannot be dropped, since
`W^{1,d}_loc` contains unbounded functions. This is the multiplication by which gauge
transformations of class `W^{2,d/2}_loc`, which are bounded because their values are unitary
matrices, act on connections of class `W^{1,d/2}_loc`.

## Main results

* `TauCeti.HasWeakFDerivOn.bilin_of_holderTriple`: the Leibniz rule.
* `TauCeti.MemW1pLoc.bilin_of_holderTriple`: the product is in `W^{1,r}_loc`.
* `TauCeti.MemW1pLoc.bilin_of_finrank`: multiplication by bounded `W^{1,d}_loc` maps preserves
  `W^{1,d/2}_loc`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 3 (Lemma 3.4).
-/

public section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal

namespace TauCeti

/-- The exponents `d`, `d` and `d/2` satisfy Hölder's relation. -/
private theorem holderTriple_natCast_div_two (d : ℕ) : ENNReal.HolderTriple d d (d / 2) :=
  ⟨by rw [ENNReal.inv_div (by simp) (by simp), ENNReal.div_eq_inv_mul, mul_two]⟩

private theorem one_lt_natCast_div_two {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ≥0∞) < d / 2 := by
  rw [ENNReal.lt_div_iff_mul_lt (by simp) (by simp), one_mul]
  exact_mod_cast hd

variable {E F G H : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {μ : Measure E} {Ω : Opens E}
  {f : E → F} {g : E → G}

section NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r] {Df : E → E →L[ℝ] F} {Dg : E → E →L[ℝ] G}

/-- **The weak Leibniz rule with a locally bounded factor.** Let `f` be locally bounded with weak
derivative `Df ∈ Lˢ_loc(Ω)`, and let `g ∈ Lᵗ_loc(Ω)` have weak derivative `Dg ∈ Lʳ_loc(Ω)`, where
`1/s + 1/t = 1/r` and `1 < r`. Then `B(f, g)` has weak derivative `B(Df, g) + B(f, Dg)` on `Ω`. -/
theorem HasWeakFDerivOn.bilin_of_holderTriple (B : F →L[ℝ] G →L[ℝ] H) (hr : 1 < r)
    (hf : HasWeakFDerivOn μ Ω f Df) (hg : HasWeakFDerivOn μ Ω g Dg) (hfi : MemLpLoc ∞ Ω f μ)
    (hDf : MemLpLoc s Ω Df μ) (hgt : MemLpLoc t Ω g μ) (hDg : MemLpLoc r Ω Dg μ) :
    HasWeakFDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B.precompL E (Df x) (g x) + B.precompR E (f x) (Dg x)) := by
  -- The exponents are lowered to finite ones: `Dg` to `r₀ = min r 2`, `f` to the conjugate
  -- exponent `a ≥ 2` of `r₀`, and `Df`, `g` to `min s a`, `min t a`.
  set r₀ := min r 2
  set a := r₀.conjExponent
  have hr₀1 : 1 < r₀ := lt_min hr ENNReal.one_lt_two
  have hr₀ : r₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (min_le_right r 2)
  have : Fact (1 ≤ r₀) := ⟨hr₀1.le⟩
  have ha : a ≠ ⊤ := (ENNReal.HolderConjugate.ne_top_iff_ne_one a r₀).2 hr₀1.ne'
  have ha1 : 1 ≤ a := ENNReal.HolderConjugate.one_le a r₀
  have : Fact (1 ≤ a) := ⟨ha1⟩
  have har₀ : a⁻¹ + r₀⁻¹ = 1 := ENNReal.HolderConjugate.inv_add_inv_eq_one a r₀
  have ha2 : a⁻¹ ≤ 2⁻¹ := by
    rw [← ENNReal.HolderConjugate.one_sub_inv r₀ a, ← ENNReal.one_sub_inv_two]
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.2 (min_le_right r 2)) 1
  have hst : s⁻¹ + t⁻¹ = r⁻¹ := ENNReal.HolderTriple.inv_add_inv_eq_inv s t r
  have hsr : s⁻¹ ≤ r₀⁻¹ :=
    (le_self_add.trans hst.le).trans (ENNReal.inv_le_inv.2 (min_le_left r 2))
  have htr : t⁻¹ ≤ r₀⁻¹ :=
    (le_add_self.trans hst.le).trans (ENNReal.inv_le_inv.2 (min_le_left r 2))
  have hs1 : 1 ≤ s := (ENNReal.inv_le_inv.1 (le_self_add.trans hst.le)).trans' hr.le
  have ht1 : 1 ≤ t := (ENNReal.inv_le_inv.1 (le_add_self.trans hst.le)).trans' hr.le
  have : Fact (1 ≤ min s a) := ⟨le_min hs1 ha1⟩
  have : Fact (1 ≤ min t a) := ⟨le_min ht1 ha1⟩
  have haa : a⁻¹ + a⁻¹ ≤ 1 := (add_le_add ha2 ha2).trans ENNReal.inv_two_add_inv_two.le
  have hat : a⁻¹ + t⁻¹ ≤ 1 := (add_le_add le_rfl htr).trans har₀.le
  have hsa : s⁻¹ + a⁻¹ ≤ 1 := (add_comm _ _).trans_le ((add_le_add le_rfl hsr).trans har₀.le)
  have hst1 : s⁻¹ + t⁻¹ ≤ 1 := hst.trans_le (ENNReal.inv_le_one.2 hr.le)
  have hfin {K : Set E} (hK : IsCompact K) : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine hf.bilin_of_memLp B (p := a) (p' := min s a) (q := min t a) (q' := r₀) ha
    (ne_top_of_le_ne_top ha (min_le_right _ _)) (ne_top_of_le_ne_top ha (min_le_right _ _)) hr₀
    ?_ ?_ har₀.le hg
    (fun K hK hKΩ => have := hfin hK; (memLpLoc_iff.1 hfi K hKΩ hK).mono_exponent le_top)
    (fun K hK hKΩ => have := hfin hK;
      (memLpLoc_iff.1 hDf K hKΩ hK).mono_exponent (min_le_left _ _))
    (fun K hK hKΩ => have := hfin hK;
      (memLpLoc_iff.1 hgt K hKΩ hK).mono_exponent (min_le_left _ _))
    (fun K hK hKΩ => have := hfin hK;
      (memLpLoc_iff.1 hDg K hKΩ hK).mono_exponent (min_le_left _ _))
  · rcases min_choice t a with h | h <;> rw [h] <;> assumption
  · rcases min_choice s a with h | h <;> rcases min_choice t a with h' | h' <;> rw [h, h'] <;>
      assumption

/-- **Products with a locally bounded factor in `W^{1,r}_loc`.** Let `f` be locally bounded with
weak derivative `Df ∈ Lˢ_loc(Ω)`, and let `g ∈ W^{1,r}_loc(Ω) ∩ Lᵗ_loc(Ω)`, where
`1/s + 1/t = 1/r` and `1 < r`. Then `B(f, g) ∈ W^{1,r}_loc(Ω)`. -/
theorem MemW1pLoc.bilin_of_holderTriple (B : F →L[ℝ] G →L[ℝ] H) (hr : 1 < r)
    (hf : HasWeakFDerivOn μ Ω f Df) (hfi : MemLpLoc ∞ Ω f μ) (hDf : MemLpLoc s Ω Df μ)
    (hg : MemW1pLoc r Ω g μ) (hgt : MemLpLoc t Ω g μ) :
    MemW1pLoc r Ω (fun x => B (f x) (g x)) μ := by
  obtain ⟨Dg, hDg, hDgr⟩ := hg.exists_hasWeakFDerivOn
  refine memW1pLoc_iff.2 ⟨memLpLoc_iff.2 fun K hKΩ hK => ?_, _,
    hf.bilin_of_holderTriple B hr hDg hfi hDf hgt hDgr, memLpLoc_iff.2 fun K hKΩ hK => ?_⟩
  · exact B.memLp_of_bilin r (memLpLoc_iff.1 hfi K hKΩ hK) (memLpLoc_iff.1 hg.memLpLoc K hKΩ hK)
  · exact ((B.precompL E).memLp_of_bilin r (memLpLoc_iff.1 hDf K hKΩ hK)
      (memLpLoc_iff.1 hgt K hKΩ hK)).add ((B.precompR E).memLp_of_bilin r
        (memLpLoc_iff.1 hfi K hKΩ hK) (memLpLoc_iff.1 hDgr K hKΩ hK))

end NormedSpace

section Critical

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  [FiniteDimensional ℝ G]

/-- **The critical weak Leibniz rule.** In dimension `d ≥ 3`, let `f ∈ W^{1,d}_loc(Ω)` be locally
bounded and let `g ∈ W^{1,d/2}_loc(Ω)`, with weak derivatives `Df` and `Dg`. Then `B(f, g)` has weak
derivative `B(Df, g) + B(f, Dg)` on `Ω`. -/
theorem HasWeakFDerivOn.bilin_of_finrank (B : F →L[ℝ] G →L[ℝ] H) (hd : 3 ≤ finrank ℝ E)
    {Df : E → E →L[ℝ] F} {Dg : E → E →L[ℝ] G} (hDf : HasWeakFDerivOn μ Ω f Df)
    (hDg : HasWeakFDerivOn μ Ω g Dg) (hf : MemW1pLoc (finrank ℝ E) Ω f μ)
    (hfi : MemLpLoc ∞ Ω f μ) (hg : MemW1pLoc (finrank ℝ E / 2) Ω g μ) :
    HasWeakFDerivOn μ Ω (fun x => B (f x) (g x))
      (fun x => B.precompL E (Df x) (g x) + B.precompR E (f x) (Dg x)) :=
  have := holderTriple_natCast_div_two (finrank ℝ E)
  hDf.bilin_of_holderTriple B (one_lt_natCast_div_two hd) hDg hfi
    (hf.memLpLoc_of_hasWeakFDerivOn hDf) hg.memLpLoc_finrank (hg.memLpLoc_of_hasWeakFDerivOn hDg)

/-- **Bounded `W^{1,d}_loc` maps multiply `W^{1,d/2}_loc`.** In dimension `d ≥ 3`, if
`f ∈ W^{1,d}_loc(Ω)` is locally bounded and `g ∈ W^{1,d/2}_loc(Ω)`, then
`B(f, g) ∈ W^{1,d/2}_loc(Ω)`. -/
theorem MemW1pLoc.bilin_of_finrank (B : F →L[ℝ] G →L[ℝ] H) (hd : 3 ≤ finrank ℝ E)
    (hf : MemW1pLoc (finrank ℝ E) Ω f μ) (hfi : MemLpLoc ∞ Ω f μ)
    (hg : MemW1pLoc (finrank ℝ E / 2) Ω g μ) :
    MemW1pLoc (finrank ℝ E / 2) Ω (fun x => B (f x) (g x)) μ :=
  have := holderTriple_natCast_div_two (finrank ℝ E)
  let ⟨_, hDf, hDfd⟩ := hf.exists_hasWeakFDerivOn
  hg.bilin_of_holderTriple B (one_lt_natCast_div_two hd) hDf hfi hDfd hg.memLpLoc_finrank

end Critical

end TauCeti
