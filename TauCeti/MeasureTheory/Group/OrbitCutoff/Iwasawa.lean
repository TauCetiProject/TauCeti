/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Algebra.Group.Subgroup.SubgroupOf
import TauCeti.MeasureTheory.Constructions.BorelSpace.Real
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Bochner.SMulMeasure

/-!
# Integration in Iwasawa coordinates

Let `G` be a unimodular second countable locally compact group, `N ⊂ G` a closed unimodular
subgroup, `K ⊂ G` a compact subgroup and `i : M → G` a continuous homomorphism from a unimodular
group `M`, with `G = N · i(M) · K`, and suppose that conjugation by `i(m)` multiplies the Haar
measure of `N` by `w(m) > 0`. Then the measure `dn dm dk` in the coordinates `i(m) n k` is a
multiple of the Haar measure of `G` (`MeasureTheory.exists_lintegral_iwasawa_eq_mul`). The constant
may be infinite; it is computed for open `K` whose elements `i(m) n` have both factors in `K`
(`MeasureTheory.lintegral_iwasawa_eq_of_isOpen`). For open `K` the formula holds for left Haar
measures, and none of the groups has to be unimodular.

Combined with a discrete subgroup `Γ` with `Γ ∩ N` cocompact in `N` and `Γ = (Γ ∩ N) · i(Δ)`, the
integral over `Γ \ G` of a function `F` left invariant under `N` and `Γ` is
`c ∫_{Δ\M} ∫_K w(m) F(i(m) k) dk dm` for a constant `c ≠ 0`
(`MeasureTheory.exists_integral_cutoffMeasure_iwasawa`). Here unimodularity of `N` is not assumed:
it follows from cocompactness of `Γ ∩ N`. The quotient `Δ \ M` is described by a measure `α` on `M`
whose unfolding along `Δ` is the Haar measure of `M`.

## Main results

* `MeasureTheory.exists_lintegral_iwasawa_eq_mul`: the Iwasawa integration formula, up to a
  constant.
* `MeasureTheory.lintegral_iwasawa_eq_of_isOpen`: the constant, if `K` is open and `i(m) n ∈ K`
  implies `i(m) ∈ K`.
* `MeasureTheory.lintegral_mul_iwasawa_eq_of_isOpen`,
  `MeasureTheory.integral_smul_iwasawa_eq_of_isOpen`: the same formula in the coordinates
  `n i(m) k`, where the weight `w(m)` appears, for nonnegative and for integrable functions.
* `MeasureTheory.measure_lt_top_of_iwasawa`: a criterion for a set to have finite Haar measure, such
  as a Siegel set.
* `MeasureTheory.exists_integral_cutoffMeasure_iwasawa`: integration over `Γ \ G` in Iwasawa
  coordinates.

The proofs use the measurable choice of rescaling factors
(`MeasureTheory.exists_measurable_mul_eq_of_scale`), the division of an integral formula by a factor
`c ∈ (0, ∞]` of the measure (`MeasureTheory.exists_integral_eq_mul_of_smul_measure`), the splitting
`D × (Γ ∩ N) ≃ Γ` of a subgroup along a complement (`Subgroup.exists_equiv_prod_subgroupOf`), and
the averaged change of variables `x = b(p) y k⁻¹` for a two-sided invariant measure
(`MeasureTheory.lintegral_mul_lintegral_translate`).

## References

* A. W. Knapp, *Lie groups beyond an introduction*, second edition, Birkhäuser, 2002, Proposition
  8.43, for the Iwasawa integration formula of a reductive group.

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean`
(`New.ofReal_mul_lintegral_iwasawa_translate`, `New.lintegral_iwasawa_inv_mul_translate`,
`New.lintegral_iwasawa`, `New.ofReal_mul_lintegral_quotMeasure_tsum`,
`New.integral_quotMeasure_iwasawa`).
-/

public section

open MeasureTheory Measure Set Function ProbabilityTheory

open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M] [IsTopologicalGroup M]
  [MeasurableSpace M] [BorelSpace M] {w : M → ℝ}
  {ν : Measure M} [ν.IsMulRightInvariant] {N K : Subgroup G} [CompactSpace K]
  {κ : Measure K} [κ.IsHaarMeasure] {lam : Measure N} {i : M →* G}

omit [CompactSpace K] [κ.IsHaarMeasure] in
/-- Moving `n i(m) k` through the Iwasawa coordinates multiplies the integral by `w(m)`. -/
private theorem ofReal_mul_lintegral_iwasawa_translate [lam.IsMulRightInvariant]
    [κ.IsMulRightInvariant]
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {f : G → ℝ≥0∞} (hf : Measurable f) (n : N) (m : M) (k : K) :
    .ofReal (w m) * ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * (n * i m * k) * l⁻¹) ∂lam ∂ν ∂κ =
      ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * l⁻¹) ∂lam ∂ν ∂κ := by
  -- Absorb `n` into `u`, move `i(m)` past `u`, then absorb `m` into `a` and `k` into `l`.
  have h_move (x z : G) : .ofReal (w m) * ∫⁻ u : N, f (x * u * (n * i m * k) * z) ∂lam =
      ∫⁻ u : N, f (x * i m * u * (k * z)) ∂lam :=
    calc .ofReal (w m) * ∫⁻ u : N, f (x * u * (n * i m * k) * z) ∂lam
      _ = .ofReal (w m) * ∫⁻ u : N, f (x * u * i m * (k * z)) ∂lam := by
        rw [← lintegral_mul_right_eq_self (fun u : N ↦ f (x * u * i m * (k * z))) n]
        simp [mul_assoc]
      _ = ∫⁻ u : N, f (x * (i m * u * (i m)⁻¹) * i m * (k * z)) ∂lam :=
        (h_conj m (fun y ↦ f (x * y * i m * (k * z))) (by fun_prop)).symm
      _ = ∫⁻ u : N, f (x * i m * u * (k * z)) ∂lam := by simp [mul_assoc]
  calc
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i (a * m) * u * (k * l⁻¹)) ∂lam ∂ν ∂κ := by
      simp only [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, map_mul, ← h_move]
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * (k * l⁻¹)) ∂lam ∂ν ∂κ :=
      lintegral_congr fun l ↦
        lintegral_mul_right_eq_self (fun a : M ↦ ∫⁻ u : N, f (i a * u * (k * l⁻¹)) ∂lam) m
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * l⁻¹) ∂lam ∂ν ∂κ := by
      rw [← lintegral_mul_right_eq_self _ k]
      simp

omit [ν.IsMulRightInvariant] in
/-- The measure `dm dn` in the coordinates `i(m) n` is invariant under left translation by elements
`n₀ i(m₀)`. -/
private theorem lintegral_lintegral_mul_left [ν.IsMulLeftInvariant] [lam.IsMulLeftInvariant]
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {f : G → ℝ≥0∞} (hf : Measurable f) (n₀ : N) (m₀ : M) :
    ∫⁻ m : M, ∫⁻ n : N, f (n₀ * i m₀ * (i m * n)) ∂lam ∂ν =
      ∫⁻ m : M, ∫⁻ n : N, f (i m * n) ∂lam ∂ν := by
  -- Absorb `m₀` into `m`; then move `i(m)` past `n` and absorb `n₀` into `n`.
  have h_move {g : G → ℝ≥0∞} (hg : Measurable g) (m : M) :
      ∫⁻ n : N, g (i m * n) ∂lam = .ofReal (w m) * ∫⁻ n : N, g (n * i m) ∂lam := by
    simpa using h_conj m (fun x ↦ g (x * i m)) (by fun_prop)
  calc
    _ = ∫⁻ m : M, ∫⁻ n : N, f (n₀ * (i m * n)) ∂lam ∂ν := by
      simpa [mul_assoc] using
        lintegral_mul_left_eq_self (fun m : M ↦ ∫⁻ n : N, f (n₀ * (i m * n)) ∂lam) m₀
    _ = _ := by
      refine lintegral_congr fun m ↦ ?_
      rw [h_move hf, h_move (g := fun x ↦ f (n₀ * x)) (by fun_prop),
        ← lintegral_mul_left_eq_self (fun n : N ↦ f (n * i m)) n₀]
      simp [mul_assoc]

omit [ν.IsMulRightInvariant] [CompactSpace K] [κ.IsHaarMeasure] in
/-- Translating the argument by `n i(m) k` does not change the integral of `g ((i(a) u)⁻¹ x l)` in
the Iwasawa coordinates. -/
private theorem lintegral_iwasawa_inv_mul_translate [ν.IsMulLeftInvariant]
    [κ.IsMulLeftInvariant] [lam.IsMulLeftInvariant]
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {g : G → ℝ≥0∞} (hg : Measurable g) (n : N) (m : M) (k : K) :
    ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (n * i m * k * l)) ∂lam ∂ν ∂κ =
      ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν ∂κ := by
  calc
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (k * l)) ∂lam ∂ν ∂κ := by
      refine lintegral_congr fun l ↦ ?_
      rw [← lintegral_lintegral_mul_left h_conj
        (f := fun x ↦ g (x⁻¹ * (n * i m * k * l))) (by fun_prop) n m]
      simp [mul_assoc]
    _ = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν ∂κ :=
      lintegral_mul_left_eq_self (fun l : K ↦ ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν) k

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace M]
  [SecondCountableTopology M] [ν.IsHaarMeasure] [lam.IsHaarMeasure]

/-- **The Iwasawa integration formula**, up to a constant. Let `G` and `M` be unimodular, `N ⊂ G`
closed and unimodular, `K ⊂ G` compact, `i : M → G` a continuous homomorphism with `G = N i(M) K`,
and let conjugation by `i(m)` multiply integrals over `N` by `w(m) > 0`. Then there is
`d ∈ [0, ∞]` with `∫_K ∫_M ∫_N f(i(m) n k) dn dm dk = d ∫_G f dμ` for every measurable `f ≥ 0`. -/
theorem exists_lintegral_iwasawa_eq_mul (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [lam.IsMulRightInvariant] (hN : IsClosed (N : Set G))
    (hw_pos : ∀ m, 0 < w m) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam) :
    ∃ d : ℝ≥0∞, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ = d * ∫⁻ g, f g ∂μ := by
  -- Let `J f y` be the integral of `f (i(m) n y k⁻¹)`; the left side is `J f 1`. Moving `y` only
  -- divides `J f y` by `w`, so `J f 1 = ∫ g(y) J f y dμ(y)` for a suitable weight `g`. After
  -- Fubini and a translation of `y`, this is `∫ d(x) f(x) dμ(x)`, and `d` is constant.
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  have : κ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure κ
  have : κ.IsInvInvariant := isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure κ
  obtain ⟨β, hβ⟩ := (inferInstance : HasOrbitCutoff μ G).exists_isOrbitCutoff
  have hβ_one : ∫⁻ x, β x ∂μ = 1 := by simpa using hβ.lintegral_smul 1
  let π : Measure ((M × N) × K) := (ν.prod lam).prod κ
  let b (p : M × N) : G := i p.1 * p.2
  have hπ (φ : G → K → ℝ≥0∞) (hφ : Measurable (uncurry φ)) :
      ∫⁻ h, φ (b h.1) h.2 ∂π = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, φ (i m * n) k ∂lam ∂ν ∂κ := by
    rw [lintegral_prod_symm _ (by fun_prop)]
    exact lintegral_congr fun k ↦ lintegral_prod _ (by fun_prop)
  let J (f : G → ℝ≥0∞) (y : G) : ℝ≥0∞ := ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π
  have hJ (f : G → ℝ≥0∞) (hf : Measurable f) (y : G) :
      J f y = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * y * k⁻¹) ∂lam ∂ν ∂κ :=
    hπ (fun x k ↦ f (x * y * k⁻¹)) (by fun_prop)
  have h_scale (y : G) : ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      ∀ f : G → ℝ≥0∞, Measurable f → r * J f y = J f 1 := by
    obtain ⟨n, m, k, rfl⟩ := h_dec y
    refine ⟨.ofReal (w m), (ENNReal.ofReal_pos.2 (hw_pos m)).ne', ENNReal.ofReal_ne_top,
      fun f hf ↦ ?_⟩
    simpa only [hJ f hf, mul_one] using
      ofReal_mul_lintegral_iwasawa_translate (ν := ν) (κ := κ) h_conj hf n m k
  have hJ_meas (f : G → ℝ≥0∞) (hf : Measurable f) : Measurable (J f) :=
    Measurable.lintegral_prod_right (f := fun (y : G) (h : (M × N) × K) ↦ f (b h.1 * y * h.2⁻¹))
      (by fun_prop)
  obtain ⟨g, hg, hgJ⟩ := exists_measurable_mul_eq_of_scale hJ_meas h_scale hβ.measurable
  let d (x : G) : ℝ≥0∞ := ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π
  have hd (x : G) : d x = d 1 := by
    obtain ⟨n, m, k, rfl⟩ := h_dec x
    have hd_eq (z : G) := hπ (fun y l ↦ g (y⁻¹ * (z * l))) (by fun_prop)
    simpa only [d, hd_eq, one_mul] using
      lintegral_iwasawa_inv_mul_translate (ν := ν) (κ := κ) h_conj hg n m k
  refine ⟨d 1, fun f hf ↦ ?_⟩
  calc ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ
    _ = J f 1 := by
      rw [hJ f hf, ← lintegral_inv_eq_self]
      simp
    _ = ∫⁻ y, g y * J f y ∂μ := by simp [hgJ _ f hf, lintegral_mul_const _ hβ.measurable, hβ_one]
    _ = ∫⁻ x, d x * f x ∂μ :=
      lintegral_mul_lintegral_translate μ (b := b) (by fun_prop) hg hf
    _ = d 1 * ∫⁻ x, f x ∂μ := by simp_rw [hd, lintegral_const_mul _ hf]

/-- **Sets of finite measure in Iwasawa coordinates.** In the setting of
`MeasureTheory.exists_lintegral_iwasawa_eq_mul`, let `S ⊂ G` be measurable and suppose that the
coordinates of every `n i(m) k ∈ S` satisfy `n ∈ ω` and `m ∈ C`, where `ω` has finite measure and
`w` has finite integral over `C`. Then `S` has finite Haar measure. The coordinates need not be
unique, and `ω` and `C` need not be measurable. -/
theorem measure_lt_top_of_iwasawa (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [lam.IsMulRightInvariant] (hN : IsClosed (N : Set G))
    (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {S : Set G} (hS : MeasurableSet S) {ω : Set N} (hω : lam ω ≠ ∞) {C : Set M}
    (hC : ∫⁻ m in C, .ofReal (w m) ∂ν ≠ ∞)
    (hSωC : ∀ (n : N) (m : M) (k : K), n * i m * k ∈ S → n ∈ ω ∧ m ∈ C) : μ S < ∞ := by
  have hw_pos (m : M) : 0 < w m := by
    by_contra! hw
    simpa [ENNReal.ofReal_of_nonpos hw, NeZero.ne lam] using h_conj m 1 measurable_one
  let κ : Measure K := haar
  obtain ⟨d, hd⟩ := exists_lintegral_iwasawa_eq_mul (ν := ν) (κ := κ) (lam := lam) μ hN hw_pos hi
    h_dec h_conj
  have hd₀ : d ≠ 0 := fun h ↦ by simpa [h, NeZero.ne] using hd 1 measurable_one
  -- For fixed `m` and `k` the integral over `N` is at most `w(m) λ(ω)`, and it vanishes off `C`.
  have h_le (k : K) (m : M) : ∫⁻ n : N, S.indicator 1 (i m * n * k) ∂lam ≤
      C.indicator (fun m ↦ .ofReal (w m)) m * lam ω := by
    have h (n : N) : S.indicator (1 : G → ℝ≥0∞) (n * i m * k) ≤
        C.indicator 1 m * ω.indicator 1 n := by
      by_cases hn : (n : G) * i m * k ∈ S
      · simp [hn, hSωC n m k hn]
      · simp [hn]
    calc ∫⁻ n : N, S.indicator 1 (i m * n * k) ∂lam
      _ = ∫⁻ n : N, S.indicator 1 (i m * n * (i m)⁻¹ * i m * k) ∂lam := by simp
      _ = .ofReal (w m) * ∫⁻ n : N, S.indicator 1 (n * i m * k) ∂lam :=
        h_conj m (fun x ↦ S.indicator 1 (x * i m * k))
          ((measurable_one.indicator hS).comp (by fun_prop))
      _ ≤ .ofReal (w m) * (C.indicator 1 m * lam ω) := by
        gcongr
        refine (lintegral_mono h).trans ?_
        rw [lintegral_const_mul' _ _ (by by_cases hm : m ∈ C <;> simp [hm])]
        gcongr
        exact lintegral_indicator_one_le ω
      _ = C.indicator (fun m ↦ .ofReal (w m)) m * lam ω := by
        by_cases hm : m ∈ C <;> simp [hm]
  have h_fin : d * μ S < ∞ := calc
    d * μ S = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, S.indicator 1 (i m * n * k) ∂lam ∂ν ∂κ := by
      rw [hd _ (measurable_one.indicator hS), lintegral_indicator_one hS]
    _ ≤ ∫⁻ _ : K, (∫⁻ m in C, .ofReal (w m) ∂ν) * lam ω ∂κ := by
      refine lintegral_mono fun k ↦ (lintegral_mono (h_le k)).trans ?_
      rw [lintegral_mul_const' _ _ hω]
      exact mul_le_mul_left (lintegral_indicator_le _ _) _
    _ < ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hC.lt_top hω.lt_top) (measure_lt_top κ univ)
  exact ENNReal.lt_top_of_mul_ne_top_right h_fin.ne hd₀

omit [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [ν.IsHaarMeasure] in
/-- `w(m)` times the integral over `(Γ ∩ N) \ N` of a sum over `Γ` unfolds to a sum over `d` of
integrals over `N`. -/
private theorem ofReal_mul_lintegral_cutoffMeasure_tsum {Γ : Subgroup G} [DiscreteTopology Γ]
    (hN : IsClosed (N : Set G)) [lam.IsMulRightInvariant]
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {D : Type*} [Countable D] {δ : D → M} (hδ : δ.Injective)
    (hδ_mem : ∀ d, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d, g * i (δ d) ∈ N) {f : G → ℝ≥0∞}
    (hf : Measurable f) (m : M) (k : G) :
    .ofReal (w m) *
        ∫⁻ n : N, ∑' γ : Γ, f (γ * (n * (i m * k))) ∂(Γ.subgroupOf N).cutoffMeasure lam =
      ∑' d, ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam := by
  -- Write `Γ = {i(δ d) γ}` with `γ ∈ Γ ∩ N`, unfold over `Γ ∩ N`, and move `i(m)` past `n`.
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  have : lam.IsInvInvariant := isInvInvariant_of_isMulRightInvariant lam
  obtain ⟨e, he⟩ := Subgroup.exists_equiv_prod_subgroupOf h_triv hδ hδ_mem hΓ
  simp only [← e.tsum_eq, tsum_prod', he]
  have : Countable (Γ.subgroupOf N) := countable_of_Lindelof_of_discrete
  rw [lintegral_tsum fun d ↦ (Measurable.tsum fun γ ↦ by fun_prop).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  calc ENNReal.ofReal (w m) * ∫⁻ n : N, ∑' γ : Γ.subgroupOf N,
        f (i (δ d) * (γ : N) * (n * (i m * k))) ∂(Γ.subgroupOf N).cutoffMeasure lam
    _ = ENNReal.ofReal (w m) * ∫⁻ n : N, f (i (δ d) * n * i m * k) ∂lam := by
      rw [← lintegral_cutoffMeasure_lintegral (ν := (count : Measure (Γ.subgroupOf N)))
        (f := fun n : N ↦ f (i (δ d) * n * i m * k)) (by fun_prop)]
      simp [lintegral_count, Subgroup.smul_def, mul_assoc]
    _ = ∫⁻ n : N, f (i (δ d) * (i m * n * (i m)⁻¹) * i m * k) ∂lam :=
      (h_conj m (fun y ↦ f (i (δ d) * y * i m * k)) (by fun_prop)).symm
    _ = ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam := by simp [mul_assoc]

omit [IsTopologicalGroup M] [CompactSpace K] [LocallyCompactSpace G] [T2Space G]
  [LocallyCompactSpace M] [SecondCountableTopology M] in
/-- The factor by which conjugation by `i(m)` multiplies integrals over `N` is measurable in `m`,
by evaluation at the indicator function of an open subgroup `K` with `N ∩ K` of finite volume. -/
private theorem measurable_ofReal_of_lintegral_conj [SFinite lam] (hK : IsOpen (K : Set G))
    (hi : Continuous i)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (hlam : lam (K.subgroupOf N) ≠ ∞) : Measurable fun m ↦ ENNReal.ofReal (w m) := by
  have hKN : IsOpen (K.subgroupOf N : Set N) := hK.preimage continuous_subtypeVal
  have hlam₀ : lam (K.subgroupOf N) ≠ 0 := (hKN.measure_pos lam ⟨1, K.one_mem⟩).ne'
  have hg : Measurable ((K : Set G).indicator (1 : G → ℝ≥0∞)) :=
    measurable_one.indicator hK.measurableSet
  have h_eq : ∫⁻ n : N, (K : Set G).indicator 1 (n : G) ∂lam = lam (K.subgroupOf N) :=
    lintegral_indicator_one hKN.measurableSet
  have h (m : M) : ENNReal.ofReal (w m) =
      (∫⁻ n : N, (K : Set G).indicator 1 (i m * n * (i m)⁻¹) ∂lam) / lam (K.subgroupOf N) := by
    rw [h_conj m _ hg, h_eq, ENNReal.mul_div_cancel_right hlam₀ hlam]
  simp only [h]
  fun_prop

omit [IsTopologicalGroup G] [IsTopologicalGroup M] [ν.IsMulRightInvariant] [CompactSpace K]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace M]
  [SecondCountableTopology M] [ν.IsHaarMeasure] [lam.IsHaarMeasure] in
/-- The volume, for `dm dn`, of the set of all `(m, n)` with `i(m) n ∈ K`. -/
private theorem lintegral_indicator_mul (hK : IsOpen (K : Set G)) (hi : Continuous i)
    (h_int : ∀ (m : M) (n : N), i m * n ∈ K → i m ∈ K) :
    ∫⁻ m : M, ∫⁻ n : N, (K : Set G).indicator 1 (i m * n) ∂lam ∂ν =
      ν (K.comap i) * lam (K.subgroupOf N) := by
  have hM : MeasurableSet (K.comap i : Set M) := (hK.preimage hi).measurableSet
  have hN : MeasurableSet (K.subgroupOf N : Set N) :=
    (hK.preimage continuous_subtypeVal).measurableSet
  have h (m : M) (n : N) : (K : Set G).indicator (1 : G → ℝ≥0∞) (i m * n) =
      (K.comap i : Set M).indicator 1 m * (K.subgroupOf N : Set N).indicator 1 n := by
    have : i m * n ∈ K ↔ i m ∈ K ∧ (n : G) ∈ K :=
      ⟨fun h ↦ ⟨h_int m n h, (K.mul_mem_cancel_left (h_int m n h)).1 h⟩,
        fun h ↦ K.mul_mem h.1 h.2⟩
    by_cases hm : i m ∈ K <;> by_cases hn : (n : G) ∈ K <;>
      simp [indicator, this, hm, hn, Subgroup.mem_subgroupOf]
  simp_rw [h, lintegral_const_mul _ (measurable_one.indicator hN),
    lintegral_indicator_one hN, lintegral_mul_const _ (measurable_one.indicator hM),
    lintegral_indicator_one hM]

omit [ν.IsMulRightInvariant] [κ.IsHaarMeasure] [LocallyCompactSpace G] [T2Space G]
  [LocallyCompactSpace M] [SecondCountableTopology M] [ν.IsHaarMeasure] [lam.IsHaarMeasure] in
/-- **The Iwasawa integration formula** for an open compact subgroup `K`, such as `GL_n` of the
integers of a local field, with its constant. Let `i : M → G` be a continuous homomorphism and `N` a
subgroup with `G = N i(M) K`, let conjugation by `i(m)` multiply integrals over `N` by `w(m)`, and
suppose that `i(m) n ∈ K` with `n ∈ N` implies `i(m) ∈ K`. Let `μ` be a left Haar measure on `G`,
and let `κ`, `ν` and `λ` be s-finite left-invariant measures on `K`, `M` and `N`, with `κ` finite.
Then `∫_K ∫_M ∫_N f(i(m) n k) dn dm dk` is `∫_G f dμ` times `κ(K) ν(i⁻¹(K)) λ(N ∩ K) / μ(K)`. In
contrast to `MeasureTheory.exists_lintegral_iwasawa_eq_mul`, no group has to be unimodular. -/
theorem lintegral_iwasawa_eq_of_isOpen (μ : Measure G) [μ.IsHaarMeasure]
    [κ.IsMulLeftInvariant] [IsFiniteMeasure κ] [ν.IsMulLeftInvariant] [SFinite ν]
    [lam.IsMulLeftInvariant] [SFinite lam] (hK : IsOpen (K : Set G)) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_int : ∀ (m : M) (n : N), i m * n ∈ K → i m ∈ K) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ =
      κ univ * ν (K.comap i) * lam (K.subgroupOf N) / μ K * ∫⁻ g, f g ∂μ := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : LocallyCompactSpace G :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
  have hμ₀ : μ K ≠ 0 := (hK.measure_pos μ ⟨1, K.one_mem⟩).ne'
  have hμ₁ : μ K ≠ ∞ := hKc.measure_lt_top.ne
  let φ : G → ℝ≥0∞ := (K : Set G).indicator 1
  have hφ : Measurable φ := measurable_one.indicator hK.measurableSet
  -- Integrate `f(x) φ(x⁻¹ i(m) n)` over `x`, `m` and `n`, in both orders.
  let b (p : M × N) : G := i p.1 * p.2
  have hL {g : G → ℝ≥0∞} (hg : Measurable g) :
      ∫⁻ p, g (b p) ∂ν.prod lam = ∫⁻ m : M, ∫⁻ n : N, g (i m * n) ∂lam ∂ν :=
    lintegral_prod _ (by fun_prop)
  have h_left (x : G) : ∫⁻ p, φ (x⁻¹ * b p) ∂ν.prod lam = ν (K.comap i) * lam (K.subgroupOf N) := by
    obtain ⟨n, m, k, rfl⟩ := h_dec x
    have hg : Measurable fun y ↦ φ ((n * i m * k)⁻¹ * y) := by fun_prop
    rw [hL hg, ← lintegral_indicator_mul hK hi h_int, ← lintegral_lintegral_mul_left h_conj hg n m]
    refine lintegral_congr fun a ↦ lintegral_congr fun u ↦ ?_
    have : (k : G)⁻¹ * (i a * u) ∈ K ↔ i a * u ∈ K :=
      K.mul_mem_cancel_left (K.inv_mem k.property)
    by_cases h : i a * u ∈ K <;> simp [φ, mul_assoc, this, h]
  have h_right (y : G) : ∫⁻ x, f x * φ (x⁻¹ * y) ∂μ = ∫⁻ x in K, f (y * x) ∂μ := by
    rw [← lintegral_mul_left_eq_self _ y, ← lintegral_indicator hK.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ K <;> simp [φ, indicator, hx]
  have key : μ K * ∫⁻ k : K, ∫⁻ p, f (b p * k) ∂ν.prod lam ∂κ =
      κ univ * (ν (K.comap i) * lam (K.subgroupOf N) * ∫⁻ g, f g ∂μ) :=
    calc
      _ = ∫⁻ p, κ univ * ∫⁻ x, f x * φ (x⁻¹ * b p) ∂μ ∂ν.prod lam := by
        rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_const_mul' _ _ hμ₁]
        exact lintegral_congr fun p ↦ by
          rw [measure_mul_lintegral_subgroup_eq hK.measurableSet fun x ↦ f (b p * x), h_right]
      _ = κ univ * ∫⁻ x, f x * ∫⁻ p, φ (x⁻¹ * b p) ∂ν.prod lam ∂μ := by
        rw [lintegral_const_mul' _ _ (measure_ne_top _ _), lintegral_lintegral_swap (by fun_prop)]
        exact congrArg _ (lintegral_congr fun x ↦ lintegral_const_mul _ (by fun_prop))
      _ = _ := by
        simp_rw [h_left]
        rw [lintegral_mul_const _ hf, mul_comm (∫⁻ x, f x ∂μ)]
  have hJ : ∫⁻ k : K, ∫⁻ p, f (b p * k) ∂ν.prod lam ∂κ =
      ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ :=
    lintegral_congr fun k ↦ hL (g := fun y ↦ f (y * k)) (by fun_prop)
  rw [← hJ, (ENNReal.eq_div_iff hμ₀ hμ₁).2 key, div_eq_mul_inv, div_eq_mul_inv]
  ring

omit [ν.IsMulRightInvariant] [κ.IsHaarMeasure] [LocallyCompactSpace G] [T2Space G]
  [LocallyCompactSpace M] [SecondCountableTopology M] [ν.IsHaarMeasure] [lam.IsHaarMeasure] in
/-- **The Iwasawa integration formula in the coordinates `n i(m) k`**, for an open compact subgroup
`K`, with its constant. In the setting of `MeasureTheory.lintegral_iwasawa_eq_of_isOpen`,
`∫_K ∫_M w(m) ∫_N f(n i(m) k) dn dm dk` is `∫_G f dμ` times `κ(K) ν(i⁻¹(K)) λ(N ∩ K) / μ(K)`. -/
theorem lintegral_mul_iwasawa_eq_of_isOpen (μ : Measure G) [μ.IsHaarMeasure]
    [κ.IsMulLeftInvariant] [IsFiniteMeasure κ] [ν.IsMulLeftInvariant] [SFinite ν]
    [lam.IsMulLeftInvariant] [SFinite lam] (hK : IsOpen (K : Set G)) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_int : ∀ (m : M) (n : N), i m * n ∈ K → i m ∈ K) {f : G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k : K, ∫⁻ m : M, .ofReal (w m) * ∫⁻ n : N, f (n * i m * k) ∂lam ∂ν ∂κ =
      κ univ * ν (K.comap i) * lam (K.subgroupOf N) / μ K * ∫⁻ g, f g ∂μ := by
  rw [← lintegral_iwasawa_eq_of_isOpen μ hK hi h_dec h_conj h_int hf]
  refine lintegral_congr fun k ↦ lintegral_congr fun m ↦ ?_
  simpa [mul_assoc] using (h_conj m (fun x ↦ f (x * i m * k)) (by fun_prop)).symm

omit [ν.IsMulRightInvariant] [κ.IsHaarMeasure] [LocallyCompactSpace G] [T2Space G]
  [LocallyCompactSpace M] [SecondCountableTopology M] [ν.IsHaarMeasure] in
/-- **The Iwasawa integration formula for integrable functions.** In the setting of
`MeasureTheory.lintegral_iwasawa_eq_of_isOpen`, let `N` be closed, `λ` a Haar measure and
`ν(i⁻¹(K))` finite. For every `f` from `G` to a real normed space that is integrable for `μ`,
`∫_K ∫_M w(m) ∫_N f(n i(m) k) dn dm dk` is `∫_G f dμ` times `κ(K) ν(i⁻¹(K)) λ(N ∩ K) / μ(K)`. -/
theorem integral_smul_iwasawa_eq_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure G) [μ.IsHaarMeasure] [κ.IsMulLeftInvariant] [IsFiniteMeasure κ]
    [ν.IsMulLeftInvariant] [SFinite ν] (hN : IsClosed (N : Set G)) (hK : IsOpen (K : Set G))
    (hi : Continuous i) (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_int : ∀ (m : M) (n : N), i m * n ∈ K → i m ∈ K) (hν : ν (K.comap i) ≠ ∞) {f : G → E}
    (hf : Integrable f μ) :
    ∫ k : K, ∫ m : M, w m • ∫ n : N, f (n * i m * k) ∂lam ∂ν ∂κ =
      (κ univ * ν (K.comap i) * lam (K.subgroupOf N) / μ K).toReal • ∫ g, f g ∂μ := by
  have hw_pos (m : M) : 0 < w m := by
    by_contra! hw
    simpa [ENNReal.ofReal_of_nonpos hw, NeZero.ne lam] using h_conj m 1 measurable_one
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  have : LocallyCompactSpace G :=
    hKc.locallyCompactSpace_of_mem_nhds_of_group (hK.mem_nhds K.one_mem)
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  have hlam : lam (K.subgroupOf N) ≠ ∞ :=
    (hN.isClosedEmbedding_subtypeVal.isCompact_preimage hKc).measure_lt_top.ne
  have hW := measurable_ofReal_of_lintegral_conj hK hi h_conj hlam
  set c := κ univ * ν (K.comap i) * lam (K.subgroupOf N) / μ K with hc_def
  have hc : c ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (measure_ne_top _ _) hν) hlam) (hK.measure_pos μ ⟨1, K.one_mem⟩).ne'
  -- The product measure `w(m) dk dm dn` is carried to `c • μ` by `(k, m, n) ↦ n i(m) k`.
  have h_pres : MeasurePreserving (fun p : K × M × N ↦ (p.2.2 * i p.2.1 * p.1 : G))
      (κ.prod ((ν.withDensity fun m ↦ .ofReal (w m)).prod lam)) (c • μ) := by
    refine ⟨by fun_prop, ext_of_lintegral _ fun g hg ↦ ?_⟩
    rw [lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop), lintegral_smul_measure,
      smul_eq_mul, hc_def, ← lintegral_mul_iwasawa_eq_of_isOpen μ hK hi h_dec h_conj h_int hg]
    refine lintegral_congr fun k ↦ ?_
    rw [lintegral_prod _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hW (by fun_prop)]
    simp only [Pi.mul_apply]
  have hf' : Integrable f (c • μ) := hf.smul_measure hc
  have h_int' : Integrable (fun p : K × M × N ↦ f (p.2.2 * i p.2.1 * p.1)) _ :=
    h_pres.integrable_comp_of_integrable hf'
  rw [← integral_smul_measure, ← h_pres.map_eq, integral_map (by fun_prop)
    (h_pres.map_eq ▸ hf'.aestronglyMeasurable), integral_prod _ h_int']
  refine integral_congr_ae (h_int'.prod_right_ae.mono fun k hk ↦ ?_)
  dsimp only
  rw [integral_prod _ hk, integral_withDensity_eq_integral_toReal_smul hW (by simp)]
  simp [hw_pos, le_of_lt]

/-- **Unfolding in Iwasawa coordinates.** In the setting of
`MeasureTheory.exists_lintegral_iwasawa_eq_mul`, let moreover `i(a) ∈ N` only for `a = 1`, and let
`Γ ⊂ G` be discrete with `Γ ∩ N` cocompact in `N` and `Γ = (Γ ∩ N) · i(δ(D))` for an injective
`δ : D → M` from a countable set. Let `α` be a measure on `M` that unfolds to `ν` along `δ`,
standing for the quotient `δ(D) \ M`. Let `w` be measurable. There is `c ≠ 0` such that for every
measurable `F` from `G` to a real normed space, left invariant under `N` and under `Γ`, with
`(m, k) ↦ w(m) F(i(m) k)` integrable for `α × κ`, `F` is integrable over `Γ \ G` and
`∫_{Γ\G} F = c ∫∫ w(m) F(i(m) k) dα(m) dκ(k)`. -/
theorem exists_integral_cutoffMeasure_iwasawa {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {Γ : Subgroup G} [DiscreteTopology Γ] (hN : IsClosed (N : Set G))
    (hw : Measurable w) (hw_pos : ∀ m, 0 < w m) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ m (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = .ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {D : Type*} [Countable D] {δ : D → M} (hδ : δ.Injective)
    (α : Measure M) [SFinite α]
    (hα : ∀ f : M → ℝ≥0∞, Measurable f → ∫⁻ m, f m ∂ν = ∫⁻ m, ∑' d, f (δ d * m) ∂α)
    (hδ_mem : ∀ d, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d, g * i (δ d) ∈ N)
    {C : Set N} (hC : IsCompact C) (hΓC : ((Γ.subgroupOf N : Set N)) * C = univ) :
    ∃ c ≠ (0 : ℝ), ∀ F : G → E, Measurable F → (∀ n ∈ N, ∀ g, F (n * g) = F g) →
      (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      Integrable (fun p : M × K ↦ w p.1 • F (i p.1 * p.2)) (α.prod κ) →
      Integrable F (Γ.cutoffMeasure μ) ∧
        ∫ g, F g ∂Γ.cutoffMeasure μ = c • ∫ p : M × K, w p.1 • F (i p.1 * p.2) ∂α.prod κ := by
  -- By the Iwasawa formula, `w (α × κ) × (Γ ∩ N) \ N` in the coordinates `n i(m) k` unfolds to
  -- `r • μ` along `Γ`; `(Γ ∩ N) \ N` has finite volume, so `N` is unimodular.
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology (N : Set G)
  let lam' : Measure N := (Γ.subgroupOf N).cutoffMeasure lam
  have : IsFiniteMeasure lam' := Subgroup.isFiniteMeasure_cutoffMeasure_of_isCompact _ hC hΓC
  have : lam.IsMulRightInvariant := Subgroup.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure
    (Γ.subgroupOf N)
  obtain ⟨r, h_iwa⟩ := exists_lintegral_iwasawa_eq_mul (ν := ν) (κ := κ) (lam := lam) μ hN hw_pos hi
    h_dec h_conj
  have hr : r ≠ 0 := fun h ↦ by simpa [h, NeZero.ne] using h_iwa 1 measurable_one
  have hw_meas : Measurable fun p : M × K ↦ ENNReal.ofReal (w p.1) := by fun_prop
  let ρ : Measure (M × K) := (α.prod κ).withDensity fun p ↦ .ofReal (w p.1)
  let σ (p : M × K) : G := i p.1 * p.2
  let τ (p : (M × K) × N) : G := p.2 * σ p.1
  have : Countable Γ := countable_of_Lindelof_of_discrete
  have h_unfold : MeasurePreserving (fun p : ((M × K) × N) × Γ ↦ p.2 • τ p.1)
      ((ρ.prod lam').prod count) (r • μ) := by
    refine ⟨by fun_prop, ext_of_lintegral _ fun f hf ↦ ?_⟩
    calc
      _ = ∫⁻ p : M × K, ∫⁻ n : N, ∑' γ : Γ, f (γ * (n * (i p.1 * p.2))) ∂lam' ∂ρ := by
        simp (disch := fun_prop) only [lintegral_map, lintegral_prod, lintegral_count,
          Subgroup.smul_def, smul_eq_mul, τ, σ]
      _ = ∫⁻ k : K, ∫⁻ m : M, ∑' d, ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam ∂α ∂κ := by
        rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas (by fun_prop),
          lintegral_prod_symm _ (by fun_prop)]
        simp only [Pi.mul_apply, lam',
          ofReal_mul_lintegral_cutoffMeasure_tsum hN h_conj h_triv hδ hδ_mem hΓ hf]
      _ = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ :=
        lintegral_congr fun k ↦ (hα (fun m ↦ ∫⁻ n : N, f (i m * n * k) ∂lam) (by fun_prop)).symm
      _ = ∫⁻ g, f g ∂(r • μ) := by rw [h_iwa f hf, lintegral_smul_measure, smul_eq_mul]
  obtain ⟨c, hc, h_div⟩ := exists_integral_eq_mul_of_smul_measure (E := E) (Γ.cutoffMeasure μ) hr
    (NeZero.ne (lam' univ)) (measure_ne_top lam' univ)
  refine ⟨c, hc, fun F hF hFN hFΓ h_weighted ↦ ?_⟩
  -- By `h_unfold`, `F` on `Γ \ G` has the law of `F ∘ τ`, which does not depend on `n`.
  have hFτ (p : (M × K) × N) : F (τ p) = F (σ p.1) := hFN p.2 p.2.property (σ p.1)
  have h_law : IdentDistrib F (fun p : M × K ↦ F (σ p)) (r • Γ.cutoffMeasure μ)
      (lam' univ • ρ) := by
    rw [Subgroup.cutoffMeasure, cutoffMeasure_def, ← withDensity_smul_measure]
    refine ((isOrbitCutoff_orbitCutoff _).identDistrib_withDensity_of_measurePreserving (T := τ)
      (.id (count : Measure Γ)) h_unfold hF (by fun_prop)
      fun γ x ↦ hFΓ γ γ.property x).trans ⟨by fun_prop, by fun_prop, ?_⟩
    simp (disch := fun_prop) only [hFτ, ← map_fst_prod, map_map, comp_def]
  have h_int : Integrable (fun p : M × K ↦ F (σ p)) ρ := by
    simpa [ρ, σ, integrable_withDensity_iff_integrable_smul' hw_meas, hw_pos, le_of_lt]
      using h_weighted
  refine h_div F _ (h_law.integrable_iff.2 (h_int.smul_measure (measure_ne_top lam' univ))) ?_
  rw [h_law.integral_eq, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw_meas (by simp)]
  simp [σ, hw_pos, le_of_lt]

end MeasureTheory
