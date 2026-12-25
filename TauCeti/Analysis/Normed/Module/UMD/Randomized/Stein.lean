/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.MeasureTheory.Function.Lorentz
import Mathlib.Data.Nat.Cast.SetInterval
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Module.UMD.Predictable.TwoSided
import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
import TauCeti.Probability.Independence.Centered
import TauCeti.Probability.Martingale.Transform.Boundedness
import TauCeti.Probability.Martingale.Transform.Maximal.WeakOne.TwoSided
import TauCeti.Probability.Process.Filtration.Comp
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Order.CompleteLattice.Basic
import TauCeti.Probability.Process.Filtration.Comap
import TauCeti.Topology.Instances.RealVectorSpace
import TauCeti.Probability.Process.Filtration.Interleave
import TauCeti.Probability.Process.Filtration.TruncTop

/-!
# Stein's inequality for randomized conditional expectations

Let `F` be a σ-finite filtration on a measure space and, for `i < n`, let `gᵢ` be a relative
conditional expectation of `fᵢ ∈ Lᵖ` given `F i`. **Stein's inequality** bounds the Lᵖ norm of
`∑ rᵢ gᵢ`, randomized by independent fair real signs `rᵢ`, by the Lᵖ norm of `∑ rᵢ fᵢ` times any
upper randomized UMD bound of the target space at the same exponent `1 ≤ p < ∞`
(`TauCeti.UMD.RandomBound.rademacherELpNorm_le_of_isRelativeCondExp`). The ambient measure may be
infinite; only the filtration needs to be σ-finite.

For the coordinates `ω₀, …, ω_{k-1}` of a product of a centred probability law with finite
`p`-th moment, conditioning the `i`-th random sum `∑ j, ωⱼ • y (i, j)` on `ω₀, …, ωᵢ` truncates
it to `j ≤ i`, so Stein's inequality bounds these truncations of `k` sums randomized by
independent fair real signs (`TauCeti.UMD.RandomBound.rademacherELpNorm_sum_Iic_le`).

A cube bound `C` at a single exponent `1 ≤ q < ∞` controls the maximal partial sums
`max_{k ≤ n} ‖∑_{i < k} rᵢ gᵢ‖` (`TauCeti.prefixSum`) in every Lʳ with `1 < r < ∞`, and in weak
L¹ for integrable inputs, by extrapolation of martingale transforms:

* `TauCeti.UMD.CubeBound.eLpNorm_iSup_eNorm_prefixSum_smul_le_of_isRelativeCondExp`: for
  `1 < r < ∞` and `fᵢ ∈ Lʳ`, the strong bound with constant `113 r (1 + r / q) r' C`, where
  `r' = r / (r - 1)`;
* `TauCeti.UMD.CubeBound.eLorentzNorm_iSup_eNorm_prefixSum_smul_le_of_isRelativeCondExp`: for
  integrable `fᵢ`, the weak type `(1, 1)` bound with constant `48 C` if `q = 1` and `1632 C`
  otherwise;
* `TauCeti.UMD.CubeBound.eLpNorm_iSup_eNorm_prefixSum_smul_le_eLpNorm_iSup_of_isRelativeCondExp`:
  for `1 ≤ r < ∞` and `fᵢ ∈ Lʳ`, the strong Hardy form with constant `113 r (1 + r / q) C`, whose
  right side is the Lʳ norm of the maximal function of the martingale that conditions `∑ rᵢ fᵢ`
  on the successive levels of `F` and signs, stopped at time `2 n`; at `r = 1` this is the Hardy
  space endpoint.

## Implementation notes

On the product of the uniform sign cube with the original space, the pullback of `F` along the
second projection is interleaved (`MeasureTheory.Filtration.interleave`) with the σ-algebras of
the individual signs: at time `2i` it knows level `i` of `F` and the signs of index below `i`,
and at time `2i + 1` also the sign of index `i`. Conditioning `∑ rᵢ fᵢ` along it gives a
zero-start Lᵖ path whose increments have zero integral over every finite-measure event of the
preceding level, and whose increments at the sign steps are `rᵢ gᵢ`. The upper randomized bound
on general filtrations, `TauCeti.UMD.RandomBound.le_of_lpDifferences`, controls the randomized
sum of all increments by the terminal value, which is `∑ rᵢ fᵢ` once `F` is ended at the full
σ-algebra at time `n` (`MeasureTheory.Filtration.truncTop`); dropping the increments at the
information steps decreases it.

For the extrapolated forms, the same path stopped at time `2 n` is read along `Int.toNat` as a
martingale on a cover indexed by `ℤ`; for a filtration that is not ended at time `n`, the path
itself may keep changing after `2 n`, and the martingale agrees with it almost everywhere only up
to that time. Keeping its differences at odd times, the sign steps, is a martingale transform
with deterministic coefficients `0` and `1`, whose partial sums are the partial randomized sums
`∑_{i < k} rᵢ gᵢ`. On every finite window the cube bound controls this transform at the exponent
`q`, which is the hypothesis of the extrapolation theorems
`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy`,
`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy`
and `TauCeti.MartingaleOnCover.eLorentzNorm_iSup_transform_le`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, 4.2.23–4.2.24, pp. 298–300, and Theorem 3.5.4, pp. 223–234.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ}

/-! ### The sign-revealing filtration on the product with the sign cube -/

/-- Keep the signs with index below `a` and replace the others by `1`. -/
private def signTrunc (a : ℕ) (ε : Fin n → ℤˣ) : Fin n → ℤˣ :=
  fun j ↦ if j.val < a then ε j else 1

private theorem signTrunc_signTrunc (a : ℕ) (ε : Fin n → ℤˣ) :
    signTrunc a (signTrunc a ε) = signTrunc a ε := by
  funext j
  simp only [signTrunc]
  split_ifs <;> rfl

/-- The σ-algebra on the product generated by the sign of index `i`; it is trivial if `n ≤ i`. -/
private abbrev signSigma (i : ℕ) : MeasurableSpace ((Fin n → ℤˣ) × Ω) :=
  MeasurableSpace.comap (fun z (j : {j : Fin n // j.val = i}) ↦ z.1 j) inferInstance

private theorem signSigma_le (i : ℕ) :
    signSigma (n := n) (Ω := Ω) i ≤ (inferInstance : MeasurableSpace ((Fin n → ℤˣ) × Ω)) :=
  ((Measurable.of_discrete (f := fun (ε : Fin n → ℤˣ) (j : {j : Fin n // j.val = i}) ↦ ε j)).comp
    measurable_fst).comap_le

/-- At time `2i` the product knows level `i` of `F` and the signs of index below `i`; at time
`2i + 1` it also knows the sign of index `i`. -/
private def steinFiltration (F : Filtration ℕ m) :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin n → ℤˣ) × Ω)) :=
  (F.comap measurable_snd).interleave signSigma signSigma_le

/-- The sections of a set known at time `k` are known at level `k / 2` of `F`, and they depend
only on the signs of index below `(k + 1) / 2`. -/
private theorem measurableSet_preimage_prodMk {k j a : ℕ} (hj : k / 2 = j) (ha : (k + 1) / 2 = a)
    {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[steinFiltration F k] A)
    (ε : Fin n → ℤˣ) :
    MeasurableSet[F j] (Prod.mk ε ⁻¹' A) ∧ Prod.mk ε ⁻¹' A = Prod.mk (signTrunc a ε) ⁻¹' A := by
  subst hj ha
  -- `A` is the preimage, under the map forgetting the signs of index at least `(k + 1) / 2`, of
  -- a set that is measurable for the product with level `k / 2` of `F`.
  let mP : MeasurableSpace ((Fin n → ℤˣ) × Ω) := @Prod.instMeasurableSpace _ _ _ (F (k / 2))
  let φ : (Fin n → ℤˣ) × Ω → (Fin n → ℤˣ) × Ω := fun z ↦ (signTrunc ((k + 1) / 2) z.1, z.2)
  have hle : steinFiltration F k ≤ mP.comap φ := by
    refine Filtration.interleave_le_iff.2 ⟨?_, fun l hl ↦ ?_⟩
    · -- The second projection factors through `φ`.
      have hsnd : (Prod.snd : (Fin n → ℤˣ) × Ω → Ω) = Prod.snd ∘ φ := rfl
      rw [Filtration.comap_apply, hsnd, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (@measurable_snd _ _ _ (F (k / 2))).comap_le
    · -- So do the revealed signs.
      have hsign : (fun (z : (Fin n → ℤˣ) × Ω) (i : {i : Fin n // i.val = l}) ↦ z.1 i) =
          (fun (z : (Fin n → ℤˣ) × Ω) (i : {i : Fin n // i.val = l}) ↦ z.1 i) ∘ φ := by
        funext z i
        simp [φ, signTrunc, i.property ▸ hl]
      rw [signSigma, hsign, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((Measurable.of_discrete (f := fun (ε : Fin n → ℤˣ)
        (i : {i : Fin n // i.val = l}) ↦ ε i)).comp (@measurable_fst _ _ _ (F (k / 2)))).comap_le
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 (hle A hA)
  refine ⟨@measurable_prodMk_left _ _ _ (F (k / 2)) (signTrunc _ ε) _ hB, ?_⟩
  ext ω
  simp [φ, signTrunc_signTrunc]

/-! ### The sign-revealing path -/

/-- The path that conditions `∑ rⱼ fⱼ` along the sign-revealing filtration, given conditional
expectations `G i j` of `fⱼ` at level `i`: at time `k` it keeps the signs of index below
`(k + 1) / 2` and conditions at level `k / 2`. -/
private def steinPath (G : ℕ → Fin n → Ω → E) (k : ℕ) (z : (Fin n → ℤˣ) × Ω) : E :=
  ∑ j : Fin n, if j.val < (k + 1) / 2 then z.1 j • G (k / 2) j z.2 else 0

private theorem steinPath_zero (G : ℕ → Fin n → Ω → E) : steinPath G 0 = 0 := by
  funext z
  simp [steinPath]

private theorem steinPath_two_mul (G : ℕ → Fin n → Ω → E) (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * n) z = ∑ j, z.1 j • G n j z.2 := by
  have h₁ : (2 * n + 1) / 2 = n := by omega
  have h₂ : 2 * n / 2 = n := by omega
  simp [steinPath, h₁, h₂]

/-- The value of the sign-revealing path at time `k` is the partial randomized sum, up to index
`(k + 1) / 2`, of the conditional expectations at level `k / 2`. -/
private theorem steinPath_eq_prefixSum (G : ℕ → Fin n → Ω → E) (k : ℕ) (z : (Fin n → ℤˣ) × Ω) :
    steinPath G k z = prefixSum ((k + 1) / 2) fun j ↦ z.1 j • G (k / 2) j z.2 := by
  rw [prefixSum_def, Finset.sum_filter, steinPath]

/-- The increment at a sign step is the new sign times the conditional expectation of its
function at its own level. -/
private theorem steinPath_two_mul_add_one_sub (G : ℕ → Fin n → Ω → E) (i : Fin n)
    (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * i + 1) z - steinPath G (2 * i) z = z.1 i • G i i z.2 := by
  have h₁ : (2 * (i : ℕ) + 1 + 1) / 2 = i + 1 := by omega
  have h₂ : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have h₃ : 2 * (i : ℕ) / 2 = i := by omega
  simp only [steinPath, h₁, h₂, h₃, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
  · simp
  · have hji : j.val ≠ i := fun h ↦ hj (Fin.ext h)
    split_ifs <;> first | omega | simp

/-- The increment at an information step changes the conditioning level of the revealed signs. -/
private theorem steinPath_two_mul_add_two_sub (G : ℕ → Fin n → Ω → E) (i : ℕ)
    (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * i + 1 + 1) z - steinPath G (2 * i + 1) z =
      ∑ j : Fin n, if j.val < i + 1 then z.1 j • (G (i + 1) j z.2 - G i j z.2) else 0 := by
  have h₁ : (2 * i + 1 + 1 + 1) / 2 = i + 1 := by omega
  have h₂ : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have h₃ : (2 * i + 1) / 2 = i := by omega
  simp only [steinPath, h₁, h₂, h₃, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_sub]

/-- The increments of the sign-revealing path sum to the randomized family it conditions. -/
private theorem sum_steinPath_sub {G : ℕ → Fin n → Ω → E} {f : Fin n → Ω → E}
    (hGf : ∀ j, G n j = f j) (z : (Fin n → ℤˣ) × Ω) :
    ∑ k : Fin (2 * n), (steinPath G (k + 1) z - steinPath G k z) = ∑ j, z.1 j • f j z.2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ steinPath G (k + 1) z - steinPath G k z),
    Finset.sum_range_sub (fun k ↦ steinPath G k z), steinPath_zero, Pi.zero_apply, sub_zero,
    steinPath_two_mul]
  simp only [hGf]

private theorem aestronglyMeasurable_steinPath [SFinite μ] {G : ℕ → Fin n → Ω → E}
    (hG : ∀ i j, AEStronglyMeasurable[F i] (G i j) μ) (k : ℕ) :
    AEStronglyMeasurable[steinFiltration F k] (steinPath G k) ((uniformOn univ).prod μ) := by
  -- Sums of a.e. strongly measurable functions for a sub-σ-algebra are taken on versions.
  have hterm (j : Fin n) : AEStronglyMeasurable[steinFiltration F k]
      (fun z : (Fin n → ℤˣ) × Ω ↦ if j.val < (k + 1) / 2 then z.1 j • G (k / 2) j z.2 else 0)
      ((uniformOn univ).prod μ) := by
    split_ifs with hj
    · -- The sign of index `j` is revealed at time `k`, and so is level `k / 2` of `F`.
      have hs : StronglyMeasurable[steinFiltration F k] fun z : (Fin n → ℤˣ) × Ω ↦ z.1 j :=
        ((StronglyMeasurable.of_discrete (f := fun v : {l : Fin n // l.val = j.val} → ℤˣ ↦
          v ⟨j, rfl⟩)).comp_measurable (comap_measurable fun (z : (Fin n → ℤˣ) × Ω)
            (l : {l : Fin n // l.val = j.val}) ↦ z.1 l)).mono
          (Filtration.le_interleave_of_lt (ℱ := F.comap measurable_snd) (h𝓛 := signSigma_le) hj)
      obtain ⟨g', hg', hae⟩ := hG (k / 2) j
      have hGk : AEStronglyMeasurable[steinFiltration F k]
          (fun z : (Fin n → ℤˣ) × Ω ↦ G (k / 2) j z.2) ((uniformOn univ).prod μ) :=
        ⟨fun z ↦ g' z.2, (hg'.comp_measurable (comap_measurable Prod.snd)).mono
          ((F.comap_apply measurable_snd _).ge.trans
            (Filtration.le_interleave (h𝓛 := signSigma_le) k)),
          measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp hae⟩
      exact hs.aestronglyMeasurable.smul hGk
    · exact aestronglyMeasurable_const
  choose t ht hte using hterm
  unfold steinPath
  exact ⟨fun z ↦ ∑ j, t j z, Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ ht j,
    by simpa only [Finset.sum_fn] using eventuallyEq_sum (s := Finset.univ) fun j _ ↦ hte j⟩

private theorem memLp_steinPath [SFinite μ] {G : ℕ → Fin n → Ω → E}
    (hG : ∀ i j, MemLp (G i j) p μ) (k : ℕ) :
    MemLp (steinPath G k) p ((uniformOn univ).prod μ) := by
  unfold steinPath
  refine memLp_finsetSum _ fun j _ ↦ ?_
  split_ifs
  · have hGs := (hG (k / 2) j).comp_measurePreserving
      (measurePreserving_snd (μ := uniformOn (univ : Set (Fin n → ℤˣ))) (ν := μ))
    refine hGs.of_le (((StronglyMeasurable.of_discrete : StronglyMeasurable
      fun ε : Fin n → ℤˣ ↦ ε j).comp_measurable measurable_fst).aestronglyMeasurable.smul
        hGs.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp [norm_units_zsmul]
  · exact MemLp.zero

variable [NormedSpace ℝ E] [CompleteSpace E]

/-! ### The difference sequence -/

/-- At an information step the increment has zero integral over every finite-measure set known
at the earlier time: its sections are known at the earlier level of `F`, where consecutive
conditional expectations have the same integrals. -/
private theorem setIntegral_steinPath_two_mul_add_two_sub [SFinite μ] (hp : 1 ≤ p)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ j, MemLp (f j) p μ)
    (hG : ∀ i j, IsRelativeCondExp (F.le i) μ (f j) (G i j)) (hGL : ∀ i j, MemLp (G i j) p μ)
    {i : ℕ} {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[steinFiltration F (2 * i + 1)] A)
    (hνA : (uniformOn univ).prod μ A < ∞)
    (hint : IntegrableOn (steinPath G (2 * i + 1 + 1) - steinPath G (2 * i + 1)) A
      ((uniformOn univ).prod μ)) :
    ∫ z in A, (steinPath G (2 * i + 1 + 1) - steinPath G (2 * i + 1)) z
      ∂(uniformOn univ).prod μ = 0 := by
  have hA' : MeasurableSet A := (steinFiltration F).le _ A hA
  rw [Probability.setIntegral_uniformOn_univ_prod hA' hint]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ?_)
  have hAε := (measurableSet_preimage_prodMk (j := i) (a := i + 1) (by omega) (by omega) hA ε).1
  -- Every sign vector has positive mass, so every section of `A` has finite measure.
  have hfin : μ (Prod.mk ε ⁻¹' A) < ∞ :=
    ae_iff_of_countable.1 (Measure.ae_measure_lt_top hA' hνA.ne) ε (by simp [uniformOn_univ])
  have hIO {u : Ω → E} (hu : MemLp u p μ) : IntegrableOn u (Prod.mk ε ⁻¹' A) μ :=
    (hu.restrict univ).integrableOn_of_subset hp (subset_univ _) hfin.ne
  simp only [Pi.sub_apply, steinPath_two_mul_add_two_sub, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · rw [integral_smul, integral_sub (hIO (hGL _ _)) (hIO (hGL _ _)),
        (hG (i + 1) j).setIntegral_eq_of_integrableOn (F.mono i.le_succ _ hAε) (hIO (hf j)),
        (hG i j).setIntegral_eq_of_integrableOn hAε (hIO (hf j)), sub_self, smul_zero]
    · exact integral_zero _ _
  · split_ifs
    · exact ((hIO (hGL _ _)).sub (hIO (hGL _ _))).smul _
    · exact integrableOn_zero

/-- At a sign step the increment has zero integral over every finite-measure set known at the
earlier time: flipping the new sign leaves the sections unchanged and negates the increment. -/
private theorem setIntegral_steinPath_two_mul_add_one_sub [SFinite μ] {G : ℕ → Fin n → Ω → E}
    {i : Fin n} {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[steinFiltration F (2 * i)] A)
    (hint : IntegrableOn (steinPath G (2 * i + 1) - steinPath G (2 * i)) A
      ((uniformOn univ).prod μ)) :
    ∫ z in A, (steinPath G (2 * i + 1) - steinPath G (2 * i)) z ∂(uniformOn univ).prod μ = 0 := by
  classical
  rw [Probability.setIntegral_uniformOn_univ_prod ((steinFiltration F).le _ A hA) hint]
  refine smul_eq_zero_of_right _ ?_
  simp only [Pi.sub_apply, steinPath_two_mul_add_one_sub, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ, integral_smul]
  -- The sections depend only on the signs of index below `i`.
  let v : (Fin n → ℤˣ) → E := fun η ↦ ∫ ω in Prod.mk η ⁻¹' A, G i i ω ∂μ
  have hS : ∑ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) • v ε =
      ∑ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) • v (signTrunc i ε) :=
    Finset.sum_congr rfl fun ε _ ↦ by
      simp only [v, ← (measurableSet_preimage_prodMk (j := i) (a := i) (by omega) (by omega)
        hA ε).2]
  -- Flipping the sign of index `i` keeps the signs of smaller index.
  let δ : Fin n → ℤˣ := Pi.mulSingle i (-1)
  have hflip : ∑ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) • v (signTrunc i ε) =
      -∑ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) • v (signTrunc i ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ε ↦ ?_
    have h₁ : (((ε * δ) i : ℤ) : ℝ) = -((ε i : ℤ) : ℝ) := by simp [δ]
    have h₂ : signTrunc i (ε * δ) = signTrunc i ε := by
      funext j
      simp only [signTrunc, Pi.mul_apply, δ]
      split_ifs with hj
      · rw [Pi.mulSingle_eq_of_ne (fun h ↦ by simp [h] at hj), mul_one]
      · rfl
    simp only [Equiv.coe_mulRight, h₁, h₂, neg_smul, neg_neg]
  have h2 : (2 : ℝ) • ∑ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) • v (signTrunc i ε) = 0 := by
    rw [two_smul]
    nth_rw 1 [hflip]
    exact neg_add_cancel _
  exact hS.trans ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The sign-revealing filtration is σ-finite on the product with the uniform sign cube. -/
private theorem sigmaFiniteFiltration_steinFiltration [SigmaFiniteFiltration μ F] :
    SigmaFiniteFiltration ((uniformOn univ).prod μ) (steinFiltration (n := n) F) := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  have := ‹SigmaFiniteFiltration μ F›.comap_of_measurePreserving
    (measurePreserving_snd (μ := uniformOn (univ : Set (Fin n → ℤˣ))) (ν := μ))
  exact inferInstanceAs (SigmaFiniteFiltration _ ((F.comap measurable_snd).interleave _ _))

/-- The increments of the sign-revealing path form a finite Lᵖ difference sequence on the
product with the uniform sign cube. -/
private theorem lpDifferences_steinPath [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ j, MemLp (f j) p μ)
    (hG : ∀ i j, IsRelativeCondExp (F.le i) μ (f j) (G i j)) :
    LpDifferences ((uniformOn univ).prod μ) (steinFiltration F) p
      (fun k : Fin (2 * n) ↦ steinPath G (k + 1) - steinPath G k) := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  have hGL (i : ℕ) (j : Fin n) : MemLp (G i j) p μ := (hG i j).memLp hp (hf j)
  have := sigmaFiniteFiltration_steinFiltration (n := n) (μ := μ) (F := F)
  rw [lpDifferences_iff]
  intro k
  have hmeas := aestronglyMeasurable_steinPath (fun i j ↦ (hG i j).aestronglyMeasurable)
  have hmem := memLp_steinPath hGL
  refine ⟨(hmeas (k + 1)).sub ((hmeas k).mono ((steinFiltration F).mono k.val.le_succ)),
    (hmem _).sub (hmem _), fun A hA hνA ↦ ?_⟩
  have hint := (((hmem (k + 1)).sub (hmem k)).restrict univ).integrableOn_of_subset hp
    (subset_univ A) hνA.ne
  refine ⟨hint, ?_⟩
  obtain ⟨i, hi | hi⟩ := Nat.even_or_odd' k.val
  · have hin : i < n := by omega
    rw [hi] at hA hint ⊢
    exact setIntegral_steinPath_two_mul_add_one_sub (i := ⟨i, hin⟩) hA hint
  · rw [hi] at hA hint ⊢
    exact setIntegral_steinPath_two_mul_add_two_sub hp hf hG hGL hA hνA hint

/-! ### Conditional expectations at every level -/

/-- Relative conditional expectations of an `Lᵖ` family at every level of the filtration ended at
the full σ-algebra at time `n`, equal to prescribed ones on the diagonal and to the family itself
from time `n` on. -/
private theorem exists_isRelativeCondExp_truncTop [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f g : Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    ∃ G : ℕ → Fin n → Ω → E,
      (∀ i j, IsRelativeCondExp ((F.truncTop n).le i) μ (f j) (G i j)) ∧
      (∀ j : Fin n, G j j = g j) ∧ ∀ j, G n j = f j := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  -- Relative conditional expectations do not see a change of the name of the σ-algebra.
  have hcongr {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ = m₂) (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m)
      {u w : Ω → E} (huw : IsRelativeCondExp h₂ μ u w) : IsRelativeCondExp h₁ μ u w := by
    subst h₁₂
    exact huw
  have : SigmaFinite (μ.trim (le_rfl : m ≤ m)) := by rw [trim_eq_self]; infer_instance
  have hex (i : ℕ) (j : Fin n) : ∃ G : Ω → E,
      IsRelativeCondExp ((F.truncTop n).le i) μ (f j) G ∧
      (i = j.val → G = g j) ∧ (n ≤ i → G = f j) := by
    by_cases hij : i = j.val
    · subst hij
      exact ⟨g j, hcongr (Filtration.truncTop_of_lt j.isLt) _ _ (hg j), fun _ ↦ rfl,
        fun h ↦ (by omega : False).elim⟩
    by_cases hni : n ≤ i
    · have hσ := (hf j).sigmaIntegrable (le_rfl : m ≤ m) hp
      exact ⟨f j, hcongr (Filtration.truncTop_of_le hni) _ le_rfl
        (hσ.isRelativeCondExp_self (hf j).aestronglyMeasurable), fun h ↦ (hij h).elim,
        fun _ ↦ rfl⟩
    · obtain ⟨G, hG⟩ := ((hf j).sigmaIntegrable _ hp).exists_isRelativeCondExp
        ((F.truncTop n).le i)
      exact ⟨G, hG, fun h ↦ (hij h).elim, fun h ↦ (hni h).elim⟩
  choose G hG hGg hGf using hex
  exact ⟨G, hG, fun j ↦ hGg j j rfl, fun j ↦ hGf n j le_rfl⟩

/-! ### Stein's inequality -/

/-- **Stein's inequality.** Let `F` be a σ-finite filtration and, for `i < n`, let `g i` be a
relative conditional expectation of `f i ∈ Lᵖ` given `F i`. If `C` is an upper randomized UMD
bound of the target space at the exponent `1 ≤ p < ∞`, then randomizing the conditional
expectations by independent fair real signs gives at most `C` times the randomized Lᵖ seminorm
of the original family. The ambient measure may be infinite. -/
theorem RandomBound.rademacherELpNorm_le_of_isRelativeCondExp [SigmaFiniteFiltration μ F]
    {C : ℝ≥0} (h : RandomBound E true p C) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f g : Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    rademacherELpNorm g p μ ≤ C * rademacherELpNorm f p μ := by
  classical
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  obtain ⟨G, hG, hGg, hGf⟩ := exists_isRelativeCondExp_truncTop hp hf hg
  let d : Fin (2 * n) → (Fin n → ℤˣ) × Ω → E := fun k ↦ steinPath G (k + 1) - steinPath G k
  have hbound := h.le_of_lpDifferences (lpDifferences_steinPath hp hf hG) hp hp_top
  simp only [↓reduceIte] at hbound
  -- The increments sum to the randomized original family.
  have hsum : (fun z ↦ ∑ k, d k z) = fun z : (Fin n → ℤˣ) × Ω ↦ ∑ j, z.1 j • f j z.2 :=
    funext fun z ↦ by simpa only [d, Pi.sub_apply] using sum_steinPath_sub hGf z
  -- The increments at the sign steps are the randomized conditional expectations.
  let e : Fin n ↪ Fin (2 * n) :=
    ⟨fun i ↦ ⟨2 * i, by omega⟩, by
      intro i j hij
      exact Fin.ext (by simpa using hij)⟩
  have he (i : Fin n) : ((e i : Fin (2 * n)) : ℕ) = 2 * i := rfl
  have hsign : d ∘ e = fun i z ↦ z.1 i • g i z.2 := by
    funext i z
    simp only [Function.comp_apply, d, Pi.sub_apply, he, steinPath_two_mul_add_one_sub, hGg]
  calc rademacherELpNorm g p μ = rademacherELpNorm (d ∘ e) p ((uniformOn univ).prod μ) := by
        rw [hsign, rademacherELpNorm_units_smul_prod _ _ _ fun i ↦
          ((hg i).memLp hp (hf i)).aestronglyMeasurable]
    _ ≤ rademacherELpNorm d p ((uniformOn univ).prod μ) :=
        rademacherELpNorm_comp_embedding_le _ _ d e hp
    _ ≤ C * eLpNorm (fun z ↦ ∑ k, d k z) p ((uniformOn univ).prod μ) := hbound
    _ = C * rademacherELpNorm f p μ := by
        rw [hsum, rademacherELpNorm_eq_eLpNorm_prod f p μ fun j ↦ (hf j).aestronglyMeasurable]

/-! ### Coordinate random sums -/

section Coordinates

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsProbabilityMeasure ν]
  {C : ℝ≥0} {k : ℕ}

/-- **Stein's inequality for coordinate random sums.** Let the coordinates `ω₀, …, ω_{k-1}` be
independent with a centred law and finite `p`-th moment. Truncating the `i`-th random sum
`∑ j, ωⱼ • y (i, j)` to the indices `j ≤ i` costs at most an upper randomized UMD bound when the
`k` sums are randomized by independent fair real signs, for `1 ≤ p < ∞`. -/
theorem RandomBound.rademacherELpNorm_sum_Iic_le (h : RandomBound E true p C) (hp : 1 ≤ p)
    (hp_top : p ≠ ∞) (hν : MemLp id p ν) (h0 : ∫ z, z ∂ν = 0) (y : Fin k × Fin k → E) :
    rademacherELpNorm (fun i (ω : Fin k → 𝕜) ↦ ∑ j ∈ Finset.Iic i, ω j • y (i, j)) p
        (Measure.pi fun _ ↦ ν) ≤
      C * rademacherELpNorm (fun i (ω : Fin k → 𝕜) ↦ ∑ j, ω j • y (i, j)) p
        (Measure.pi fun _ ↦ ν) := by
  set P := Measure.pi fun _ : Fin k ↦ ν
  -- The filtration of the coordinates with index at most `n`.
  let F : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (Fin k → 𝕜)) :=
    { seq := fun n ↦ cylinderEvents {l : Fin k | l.val ≤ n}
      mono' := fun _ _ hab ↦ cylinderEvents_mono fun _ hl ↦ le_trans hl hab
      le' := fun _ ↦ cylinderEvents_le_pi }
  have hf (i : Fin k) : MemLp (fun ω : Fin k → 𝕜 ↦ ∑ j, ω j • y (i, j)) p P :=
    memLp_finsetSum _ fun j _ ↦
      (hν.comp_measurePreserving (measurePreserving_eval _ j)).smul (memLp_top_const (y (i, j)))
  have hstein := h.rademacherELpNorm_le_of_isRelativeCondExp hp hp_top hf
    (fun i ↦ ((hf i).integrable hp).isRelativeCondExp_condExp (m := F i.val) (hm := F.le i.val))
  refine le_of_eq_of_le (rademacherELpNorm_congr_ae _ _ _ fun i ↦ ?_) hstein
  -- Conditioning on the coordinates `ωₗ` with `l ≤ i` keeps exactly the terms with `j ≤ i`,
  -- because the coordinates are independent and centred.
  have hF : F i.val = ⨆ l ∈ Finset.Iic i,
      MeasurableSpace.comap (fun ω : Fin k → 𝕜 ↦ ω l) inferInstance := by
    simp only [F, cylinderEvents, Finset.mem_Iic, Fin.le_def, Set.mem_ofPred_eq]
    rfl
  have hindep :
      iIndep (fun l ↦ MeasurableSpace.comap (fun ω : Fin k → 𝕜 ↦ ω l) inferInstance) P :=
    (iIndepFun_iff_iIndep _ _ _).1
      (iIndepFun_pi (μ := fun _ : Fin k ↦ ν) (X := fun _ z ↦ z) fun _ ↦ aemeasurable_id)
  have hmean (j : Fin k) : ∫ ω, ω j • y (i, j) ∂P = 0 := by
    have hj : ∫ ω, ω j ∂P = ∫ z, z ∂ν :=
      integral_comp_eval (μ := fun _ : Fin k ↦ ν) (i := j) (f := fun z : 𝕜 ↦ z)
        aestronglyMeasurable_id
    rw [integral_smul_const, hj, h0, zero_smul]
  have hcond := hindep.condExp_sum_eq_finsetSum_of_integral_eq_zero
    (Z := fun j ω ↦ ω j • y (i, j)) (fun l ↦ (measurable_pi_apply l).comap_le)
    (fun j ↦ (continuous_id.smul continuous_const).stronglyMeasurable.comp_measurable
      (comap_measurable fun ω : Fin k → 𝕜 ↦ ω j))
    (fun j ↦ (integrable_eval (μ := fun _ ↦ ν) (hν.integrable hp)).smul_const (y (i, j)))
    (Finset.Iic i) fun j _ ↦ hmean j
  rw [hF]
  simpa only [Finset.sum_fn] using hcond.symm

end Coordinates

/-! ### Extrapolated forms -/

section Extrapolation

/-- A cube bound controls the selection of the differences at odd times on every window. -/
private theorem CubeBound.eLpNorm_sum_oddSelection_le {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {α : Type*} {mα : MeasurableSpace α} {ν : Measure α} {ℱ : Filtration ℤ mα}
    [SigmaFiniteFiltration ν ℱ] {q : ℝ≥0∞} {C : ℝ≥0} (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q)
    (hq_top : q ≠ ∞) {a b : ℤ} (hab : a ≤ b) {u : ℤ → α → E} (hu : MartingaleOnCover u ℱ ν) :
    eLpNorm (fun x ↦ ∑ j ∈ Finset.Ioc a b,
      ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0) (u j x - u (j - 1) x)) q ν ≤
      C * eLpNorm (u b) q ν := by
  -- Constant coefficients bounded by one are predictable contractions.
  have hle (c : 𝕜) (hc : ‖c‖ ≤ 1) : eLpNorm (fun _ : α ↦ c) ∞ ν ≤ 1 := by
    rw [eLpNorm_exponent_top]
    · exact (eLpNormEssSup_le_of_ae_bound (C := 1) (.of_forall fun _ ↦ hc)).trans_eq
        ENNReal.ofReal_one
    · exact aestronglyMeasurable_const
  have h := hC.eLpNorm_add_sum_Ioc_smul_predictable_le hu hq hq_top hab (fun _ ↦ 0)
    (fun j _ ↦ if Odd j then (1 : 𝕜) else 0) aestronglyMeasurable_const (hle 0 (by simp))
    (fun _ _ ↦ aestronglyMeasurable_const) fun j _ ↦ hle _ (by split_ifs <;> simp)
  refine le_of_eq_of_le (congrArg (eLpNorm · q ν) (funext fun x ↦ ?_)) h
  simp only [zero_smul, zero_add, ContinuousLinearMap.lsmulReal_apply, ite_smul, one_smul]

/-- Given relative conditional expectations of an `Lᵖ` family at every level of the filtration,
a version of the sign-revealing path stopped at time `2 n`, read along `Int.toNat`, is a
martingale on a cover. It vanishes up to time `0`, is constant from time `2 n` on and agrees
almost everywhere with the sign-revealing path up to time `2 n` (after which the path itself may
keep changing), and the partial transforms keeping its odd differences are the partial
randomized sums of the conditional expectations on the diagonal. -/
private theorem exists_steinMartingale_ae_eq_steinPath [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hG : ∀ i j, IsRelativeCondExp (F.le i) μ (f j) (G i j)) :
    ∃ Z : ℤ → (Fin n → ℤˣ) × Ω → E,
      MartingaleOnCover Z (steinFiltration F).compToNat ((uniformOn univ).prod μ) ∧
      (∀ j ≤ 0, Z j = 0) ∧ (∀ j, 2 * (n : ℤ) ≤ j → Z j = Z (2 * n)) ∧
      MemLp (Z (2 * n)) p ((uniformOn univ).prod μ) ∧
      (∀ k : ℕ, k ≤ 2 * n → Z k =ᵐ[(uniformOn univ).prod μ] steinPath G k) ∧
      ∀ m : ℤ, martingaleTransform (fun _ ↦ 0) (fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E
        (if Odd j then 1 else 0)) 0 Z m =ᵐ[(uniformOn univ).prod μ]
        fun z ↦ prefixSum ((m.toNat + 1) / 2) fun i ↦ z.1 i • G i i z.2 := by
  obtain ⟨Y, hY, hY0, hYL, hYn, hdY, -⟩ :=
    (lpDifferences_steinPath hp hf hG).exists_martingaleOnCover hp
  have hn2 : (2 * (n : ℤ)).toNat = 2 * n := by omega
  -- Up to time `2 n` the martingale is the sign-revealing path, by summing increments.
  have hYpath (k : ℕ) (hk : k ≤ 2 * n) : Y k =ᵐ[(uniformOn univ).prod μ] steinPath G k := by
    filter_upwards [ae_all_iff.2 hdY] with z hz
    rw [Finset.eq_sum_range_sub (Y · z), Finset.eq_sum_range_sub (steinPath G · z)]
    simp only [hY0, steinPath_zero, Pi.zero_apply, zero_add]
    exact Finset.sum_congr rfl fun i hi ↦ by
      simpa only [Pi.sub_apply] using hz ⟨i, (Finset.mem_range.1 hi).trans_le hk⟩
  refine ⟨fun j ↦ Y j.toNat, hY.comp fun _ _ h ↦ Int.toNat_le_toNat h, fun j hj ↦ ?_,
    fun j hj ↦ ?_, by simpa only [hn2] using hYL (2 * n), fun k hk ↦ ?_, fun m ↦ ?_⟩
  · simp [Int.toNat_eq_zero.2 hj, hY0]
  · simp only [hn2]
    exact hYn _ (by omega)
  · simpa only [Int.toNat_natCast] using hYpath k hk
  filter_upwards [ae_all_iff.2 hdY] with z hz
  -- The odd differences are the sign steps; past time `2 n` the path is constant.
  have hstep (i : ℕ) : Y (2 * i + 1) z - Y (2 * i) z =
      if hi : i < n then z.1 ⟨i, hi⟩ • G i ⟨i, hi⟩ z.2 else 0 := by
    split_ifs with hi
    · have h := hz ⟨2 * i, by omega⟩
      simp only [Pi.sub_apply] at h
      rw [h, steinPath_two_mul_add_one_sub G ⟨i, hi⟩]
    · rw [hYn (2 * i + 1) (by omega), hYn (2 * i) (by omega), sub_self]
  have hodd (k : ℕ) : Odd ((k : ℤ) + 1) ↔ Even k := by
    rw [Int.odd_iff, Nat.even_iff]
    omega
  rw [martingaleTransform_apply, show Finset.Ioc 0 m = Finset.Ioc 0 (m.toNat : ℤ) by
      ext; simp only [Finset.mem_Ioc]; omega, Finset.sum_Ioc_zero_eq_sum_range,
    prefixSum_eq_sum_range_dite, ← Finset.sum_range_ite_even]
  simp only [zero_apply, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.lsmulReal_apply, ite_smul, one_smul, zero_smul,
    show ((k : ℤ) + 1).toNat = k + 1 by omega,
    show ((k : ℤ) + 1 - 1).toNat = k by omega]
  by_cases hk : Even k
  · obtain ⟨i, rfl⟩ := hk
    rw [ite_eq_left ((hodd _).2 ⟨i, rfl⟩), ite_eq_left ⟨i, rfl⟩, show (i + i) / 2 = i by omega,
      show i + i = 2 * i by omega, ← hstep]
  · rw [ite_eq_right (mt (hodd k).1 hk), ite_eq_right hk]

/-- The sign-revealing path read along `Int.toNat` is a martingale on a cover. It vanishes up to
time `0` and is constant from time `2 n` on, with terminal value the randomized family, and the
partial transforms keeping its odd differences are the partial randomized sums of the
conditional expectations. -/
private theorem exists_steinMartingale [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f g : Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    ∃ Z : ℤ → (Fin n → ℤˣ) × Ω → E,
      MartingaleOnCover Z (steinFiltration (F.truncTop n)).compToNat ((uniformOn univ).prod μ) ∧
      (∀ j ≤ 0, Z j = 0) ∧ (∀ j, 2 * (n : ℤ) ≤ j → Z j = Z (2 * n)) ∧
      MemLp (Z (2 * n)) p ((uniformOn univ).prod μ) ∧
      Z (2 * n) =ᵐ[(uniformOn univ).prod μ] (fun z ↦ ∑ i, z.1 i • f i z.2) ∧
      ∀ m : ℤ, martingaleTransform (fun _ ↦ 0) (fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E
        (if Odd j then 1 else 0)) 0 Z m =ᵐ[(uniformOn univ).prod μ]
        fun z ↦ prefixSum ((m.toNat + 1) / 2) fun i ↦ z.1 i • g i z.2 := by
  obtain ⟨G, hG, hGg, hGf⟩ := exists_isRelativeCondExp_truncTop hp hf hg
  obtain ⟨Z, hZ, hZ0, hZn, hZL, hZpath, hZT⟩ := exists_steinMartingale_ae_eq_steinPath hp hf hG
  refine ⟨Z, hZ, hZ0, hZn, hZL, ?_, by simpa only [hGg] using hZT⟩
  filter_upwards [hZpath (2 * n) le_rfl] with z hz
  rw [Nat.cast_mul, Nat.cast_ofNat] at hz
  rw [hz, steinPath_two_mul]
  simp only [hGf]

omit [CompleteSpace E] in
/-- The maximal transform keeping the odd differences of the sign-revealing martingale up to
time `2 n` is the maximal partial randomized sum of the conditional expectations. -/
private theorem ae_iSup_eNorm_prefixSum_smul_eq {ν : Measure ((Fin n → ℤˣ) × Ω)}
    {Z : ℤ → (Fin n → ℤˣ) × Ω → E} {g : Fin n → Ω → E}
    (hZT : ∀ m : ℤ, martingaleTransform (fun _ ↦ 0)
      (fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0)) 0 Z m =ᵐ[ν]
      fun z ↦ prefixSum ((m.toNat + 1) / 2) fun i ↦ z.1 i • g i z.2) :
    (fun z : (Fin n → ℤˣ) × Ω ↦ ⨆ k ≤ n, ‖prefixSum k fun i ↦ z.1 i • g i z.2‖ₑ) =ᵐ[ν]
      fun z ↦ ⨆ j ≤ 2 * (n : ℤ), ‖martingaleTransform (fun _ ↦ 0)
        (fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0)) 0 Z j z‖ₑ := by
  filter_upwards [ae_all_iff.2 hZT] with z hz
  simp only [hz]
  exact (iSup_le_two_mul_toNat_add_one_div_two fun k ↦
    ‖prefixSum k fun i ↦ z.1 i • g i z.2‖ₑ).symm

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SigmaFiniteFiltration μ F]
  {q : ℝ≥0∞} {C : ℝ≥0}

/-- On every window, a cube bound gives the weak Hardy bound for keeping the differences at odd
times, the hypothesis of the extrapolation theorems. -/
private theorem CubeBound.eLorentzNorm_sum_oddSelection_le {α : Type*} {mα : MeasurableSpace α}
    {ν : Measure α} {ℱ : Filtration ℤ mα} [SigmaFiniteFiltration ν ℱ]
    (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q) (hq_top : q ≠ ∞) {a b : ℤ} (hab : a ≤ b)
    {u : ℤ → α → E} (hu : MartingaleOnCover u ℱ ν) :
    eLorentzNorm (fun x ↦ ∑ j ∈ Finset.Ioc a b,
      ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0) (u j x - u (j - 1) x)) q ∞ ν ≤
      C * eLpNorm (u b) q ν :=
  eLorentzNorm_top_le_eLpNorm.trans (hC.eLpNorm_sum_oddSelection_le hq hq_top hab hu)

/-- On every window, a cube bound gives the weak Hardy bound, against the running maximum, for
the transform keeping the differences at odd times. -/
private theorem CubeBound.eLorentzNorm_oddSelection_le_runningMax {α : Type*}
    {mα : MeasurableSpace α} {ν : Measure α} {ℱ : Filtration ℤ mα} [SigmaFiniteFiltration ν ℱ]
    (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q) (hq_top : q ≠ ∞) {a b : ℤ} (hab : a ≤ b)
    {u : ℤ → α → E} (hu : MartingaleOnCover u ℱ ν) :
    eLorentzNorm (martingaleTransform (fun _ ↦ 0)
      (fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0)) a u b) q ∞ ν ≤
      C * eLpNorm (runningMax u b) q ν := by
  refine le_of_eq_of_le (congrArg (eLorentzNorm · q ∞ ν) (funext fun x ↦ by
    rw [martingaleTransform_apply, zero_apply, zero_add]))
    ((hC.eLorentzNorm_sum_oddSelection_le hq hq_top hab hu).trans ?_)
  gcongr
  exact eLpNorm_le_eLpNorm_runningMax le_rfl
    ((hu.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable

/-- **Stein's inequality by extrapolation, strong maximal form.** Let `F` be a σ-finite
filtration and, for `i < n`, let `g i` be a relative conditional expectation of `f i ∈ Lʳ` given
`F i`, where `1 < r < ∞`. If `C` is a cube bound of the target space at some exponent
`1 ≤ q < ∞`, then the maximal partial sum of the conditional expectations randomized by
independent fair real signs, `max_{k ≤ n} ‖∑_{i < k} rᵢ gᵢ‖`, has Lʳ norm at most
`113 r (1 + r / q) r' C` times the randomized Lʳ seminorm of the original family, where
`r' = r / (r - 1)`. The ambient measure may be infinite. -/
theorem CubeBound.eLpNorm_iSup_eNorm_prefixSum_smul_le_of_isRelativeCondExp
    (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q) (hq_top : q ≠ ∞) {r : ℝ} (hr : 1 < r)
    {f g : Fin n → Ω → E} (hf : ∀ i, MemLp (f i) (.ofReal r) μ)
    (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    eLpNorm (fun z : (Fin n → ℤˣ) × Ω ↦
        ⨆ k ≤ n, ‖prefixSum k fun i ↦ z.1 i • g i z.2‖ₑ)
        (.ofReal r) ((uniformOn univ).prod μ) ≤
      ENNReal.ofReal (113 * r * (1 + r / q.toReal) * (r / (r - 1))) * C *
        rademacherELpNorm f (.ofReal r) μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  have := sigmaFiniteFiltration_steinFiltration (n := n) (μ := μ) (F := F.truncTop n)
  obtain ⟨Z, hZ, hZ0, hZn, hZL, hZf, hZT⟩ :=
    exists_steinMartingale (ENNReal.one_le_ofReal.2 hr.le) hf hg
  -- Extrapolate the weak Hardy bound on all windows, and apply Doob's inequality.
  have hmax := hZ.eLpNorm_iSup_eNorm_martingaleTransform_le_eLpNorm_terminal_of_weak_hardy
    (z := fun _ ↦ 0) (v := fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0))
    (K := C) hq hq_top hr
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ hab _ hu _ _ _ ↦ hC.eLorentzNorm_oddSelection_le_runningMax hq hq_top hab hu)
    (by positivity : (0 : ℤ) ≤ 2 * n) (fun j hj ↦ by rw [hZ0 j hj, hZ0 0 le_rfl])
    (fun j hj ↦ by rw [hZn j hj]) hZL
  -- The maximal transform is the maximal partial randomized sum.
  have hlhs := ae_iSup_eNorm_prefixSum_smul_eq hZT
  rw [iSup_le_eNorm_martingaleTransform_eq_iSup_Icc (by positivity)] at hlhs
  rw [eLpNorm_congr_ae hlhs, rademacherELpNorm_eq_eLpNorm_prod f _ μ fun i ↦
    (hf i).aestronglyMeasurable, ← eLpNorm_congr_ae hZf]
  exact hmax

/-- **Stein's inequality by extrapolation, weak type `(1, 1)`.** Let `F` be a σ-finite filtration
and, for `i < n`, let `g i` be a relative conditional expectation of an integrable `f i` given
`F i`. If `C` is a cube bound of the target space at some exponent `1 ≤ q < ∞`, then the maximal
partial sum of the conditional expectations randomized by independent fair real signs,
`max_{k ≤ n} ‖∑_{i < k} rᵢ gᵢ‖`, has weak `L¹` quasinorm at most `C_q C` times the randomized
`L¹` seminorm of the original family, with `C₁ = 48` and `C_q = 1632` for `q > 1`. The ambient
measure may be infinite. -/
theorem CubeBound.eLorentzNorm_iSup_eNorm_prefixSum_smul_le_of_isRelativeCondExp
    (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q) (hq_top : q ≠ ∞) {f g : Fin n → Ω → E}
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    eLorentzNorm (fun z : (Fin n → ℤˣ) × Ω ↦
        ⨆ k ≤ n, ‖prefixSum k fun i ↦ z.1 i • g i z.2‖ₑ)
        1 ∞ ((uniformOn univ).prod μ) ≤
      (if q = 1 then 48 else 1632) * C * rademacherELpNorm f 1 μ := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  have := sigmaFiniteFiltration_steinFiltration (n := n) (μ := μ) (F := F.truncTop n)
  have hf1 (i : Fin n) : MemLp (f i) 1 μ := memLp_one_iff_integrable.2 (hf i)
  obtain ⟨Z, hZ, hZ0, -, hZL, hZf, hZT⟩ := exists_steinMartingale le_rfl hf1 hg
  have hqr : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
  have hZi : Integrable (Z (2 * n)) ((uniformOn univ).prod μ) := memLp_one_iff_integrable.1 hZL
  have h := hZ.eLorentzNorm_iSup_transform_le (z := fun _ ↦ 0)
    (v := fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0))
    (by positivity : (0 : ℤ) ≤ 2 * n) (fun j hj ↦ by rw [hZ0 j hj, hZ0 0 le_rfl]) hZi
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (q := q.toReal) (by simpa [hqr] using ENNReal.toReal_mono hq_top hq) (K := C)
    (fun a b hab u hu _ _ _ ↦ by
      simpa only [hqr, zero_apply, zero_add] using
        hC.eLorentzNorm_sum_oddSelection_le hq hq_top hab hu)
  -- The maximal transform is the maximal partial randomized sum.
  rw [eLorentzNorm_congr_ae (ae_iSup_eNorm_prefixSum_smul_eq hZT)]
  simp only [martingaleTransform_apply]
  refine h.trans_eq ?_
  simp only [ENNReal.toReal_eq_one_iff]
  rw [eLpNorm_congr_ae hZf, ← rademacherELpNorm_eq_eLpNorm_prod f _ μ fun i ↦
    (hf i).aestronglyMeasurable]

/-- **Stein's inequality by extrapolation, strong Hardy form.** Let `F` be a σ-finite filtration,
let `f i ∈ Lᵖ` for `i < n`, where `1 ≤ p < ∞`, and, for `j ≤ k ≤ n`, let `G k j` be a relative
conditional expectation of `f j` given `F k`; other entries of `G` are not used. If `C` is a
cube bound of the target space at some exponent `1 ≤ q < ∞`, then the maximal partial sum of the
diagonal conditional expectations randomized by independent fair real signs,
`max_{k ≤ n} ‖∑_{i < k} rᵢ G i i‖`, has `Lᵖ` norm at most `113 p (1 + p / q) C` times the `Lᵖ`
norm of the maximal function, up to time `2 n`, of the martingale that conditions `∑ rᵢ fᵢ` on
level `⌊k / 2⌋` of `F` and the signs of index below `⌈k / 2⌉`, stopped at time `2 n`, whose value
at time `k ≤ 2 n` is `∑_{j < ⌈k / 2⌉} rⱼ G ⌊k / 2⌋ j`. At `p = 1` this is the Hardy space
endpoint. The ambient measure may be infinite. -/
theorem CubeBound.eLpNorm_iSup_eNorm_prefixSum_smul_le_eLpNorm_iSup_of_isRelativeCondExp
    (hC : CubeBound 𝕜 E q C) (hq : 1 ≤ q) (hq_top : q ≠ ∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hG : ∀ k ≤ n, ∀ j : Fin n, (j : ℕ) ≤ k → IsRelativeCondExp (F.le k) μ (f j) (G k j)) :
    eLpNorm (fun z : (Fin n → ℤˣ) × Ω ↦
        ⨆ k ≤ n, ‖prefixSum k fun i ↦ z.1 i • G i i z.2‖ₑ) p ((uniformOn univ).prod μ) ≤
      ENNReal.ofReal (113 * p.toReal * (1 + p.toReal / q.toReal)) * C *
        eLpNorm (fun z : (Fin n → ℤˣ) × Ω ↦
          ⨆ k ≤ 2 * n, ‖prefixSum ((k + 1) / 2) fun j ↦ z.1 j • G (k / 2) j z.2‖ₑ) p
          ((uniformOn univ).prod μ) := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  have := sigmaFiniteFiltration_steinFiltration (n := n) (μ := μ) (F := F)
  -- Fill the entries of `G` that the inequality does not use.
  have hex (k : ℕ) (j : Fin n) : ∃ G' : Ω → E,
      IsRelativeCondExp (F.le k) μ (f j) G' ∧ (k ≤ n → (j : ℕ) ≤ k → G' = G k j) := by
    by_cases hkj : k ≤ n ∧ (j : ℕ) ≤ k
    · exact ⟨G k j, hG k hkj.1 j hkj.2, fun _ _ ↦ rfl⟩
    · obtain ⟨G', hG'⟩ := ((hf j).sigmaIntegrable (F.le k) hp).exists_isRelativeCondExp (F.le k)
      exact ⟨G', hG', fun h₁ h₂ ↦ (hkj ⟨h₁, h₂⟩).elim⟩
  choose G' hG' hG'G using hex
  obtain ⟨Z, hZ, hZ0, hZn, hZL, hZpath, hZT⟩ := exists_steinMartingale_ae_eq_steinPath hp hf hG'
  have hmax := hZ.eLpNorm_iSup_eNorm_martingaleTransform_le_of_weak_hardy
    (z := fun _ ↦ 0) (v := fun j _ ↦ ContinuousLinearMap.lsmulReal ℝ E (if Odd j then 1 else 0))
    (K := C) hq hq_top hp hp_top
    (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ hab _ hu _ _ _ ↦ hC.eLorentzNorm_oddSelection_le_runningMax hq hq_top hab hu)
    (by positivity : (0 : ℤ) ≤ 2 * n) (fun j hj ↦ by rw [hZ0 j hj, hZ0 0 le_rfl])
    (fun j hj ↦ by rw [hZn j hj]) hZL
  -- The maximal transform is the maximal partial randomized sum.
  have hlhs := ae_iSup_eNorm_prefixSum_smul_eq hZT
  rw [iSup_le_eNorm_martingaleTransform_eq_iSup_Icc (by positivity)] at hlhs
  have hdiag (i : Fin n) : G' i i = G i i := hG'G i i i.is_lt.le le_rfl
  simp only [hdiag] at hlhs
  -- On the window the martingale is the sign-revealing path.
  have hrhs : (fun z ↦ ⨆ j ∈ Finset.Icc 0 (2 * (n : ℤ)), ‖Z j z‖ₑ) =ᵐ[(uniformOn univ).prod μ]
      fun z ↦ ⨆ k ≤ 2 * n, ‖prefixSum ((k + 1) / 2) fun j ↦ z.1 j • G (k / 2) j z.2‖ₑ := by
    filter_upwards [ae_all_iff.2 fun k : Fin (2 * n + 1) ↦ hZpath k (by omega)] with z hz
    rw [← Finset.iSup_coe, Finset.coe_Icc, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; rfl,
      ← Nat.image_cast_int_Iic, iSup_image]
    exact biSup_congr fun k hk ↦ by
      rw [hz ⟨k, Nat.lt_succ_of_le hk⟩, steinPath_eq_prefixSum,
        prefixSum_congr fun j hj ↦ by rw [hG'G _ _ (by omega) (by omega)]]
  rw [eLpNorm_congr_ae hlhs, ← eLpNorm_congr_ae hrhs]
  exact hmax

end Extrapolation

end TauCeti.UMD
