/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Basic
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.Analysis.Normed.Module.UMD.Randomized.OnCover
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Stein's inequality for randomized conditional expectations

Let `F` be a σ-finite filtration on a measure space and, for `i < n`, let `gᵢ` be a relative
conditional expectation of `fᵢ ∈ Lᵖ` given `F i`. **Stein's inequality** bounds the Lᵖ norm of
`∑ rᵢ gᵢ`, randomized by independent fair real signs `rᵢ`, by the Lᵖ norm of `∑ rᵢ fᵢ` times any
upper randomized UMD bound of the target space at the same exponent `1 ≤ p < ∞`
(`TauCeti.UMD.RandomBound.rademacherELpNorm_le_of_isRelativeCondExp`). The ambient measure may be
infinite; only the filtration needs to be σ-finite.

## Implementation notes

On the product of the uniform sign cube with the original space, the interleaved filtration
reveals level `i` of `F` together with the signs of index below `i` at time `2i + 1`, and then
also the sign of index `i` at time `2i + 2`. After the last sign it reveals the full σ-algebra.
Conditioning `∑ rᵢ fᵢ` along it gives a martingale that starts at zero and whose increments at
the sign steps are `rᵢ gᵢ`. The upper randomized bound on general filtrations,
`TauCeti.UMD.RandomBound.le_of_lpDifferences`, controls the randomized sum of all increments by
the terminal value; dropping the increments at the information steps decreases it.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, 4.2.23–4.2.24, pp. 298–300.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {E Ω : Type*} [NormedAddCommGroup E]
  {m : MeasurableSpace Ω} {μ : Measure Ω} {F : Filtration ℕ m} {p : ℝ≥0∞} {n : ℕ}

/-! ### The interleaved filtration on the product with the sign cube -/

/-- Keep the signs with index below `a` and replace the others by `1`. -/
private def signTrunc (a : ℕ) (ε : Fin n → ℤˣ) : Fin n → ℤˣ :=
  fun j ↦ if j.val < a then ε j else 1

private theorem signTrunc_signTrunc_of_le {a b : ℕ} (hab : a ≤ b) (ε : Fin n → ℤˣ) :
    signTrunc a (signTrunc b ε) = signTrunc a ε := by
  funext j
  simp only [signTrunc]
  split_ifs <;> first | rfl | omega

/-- The σ-algebra on the product that knows the original σ-algebra `m'` and the signs of index
below `a`. -/
private abbrev prodLevel (a : ℕ) (m' : MeasurableSpace Ω) :
    MeasurableSpace ((Fin n → ℤˣ) × Ω) :=
  m'.comap Prod.snd ⊔
    (inferInstance : MeasurableSpace (Fin n → ℤˣ)).comap fun z ↦ signTrunc a z.1

private theorem prodLevel_mono {a b : ℕ} {m₁ m₂ : MeasurableSpace Ω} (hab : a ≤ b)
    (hm : m₁ ≤ m₂) : prodLevel (n := n) a m₁ ≤ prodLevel b m₂ := by
  refine sup_le_sup (MeasurableSpace.comap_mono hm) ?_
  -- The signs of index below `a` are a function of those of index below `b`.
  have h : (fun z : (Fin n → ℤˣ) × Ω ↦ signTrunc a z.1) =
      signTrunc a ∘ fun z ↦ signTrunc b z.1 := by
    funext z
    exact (signTrunc_signTrunc_of_le hab z.1).symm
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono Measurable.of_discrete.comap_le

private theorem prodLevel_le {a : ℕ} {m' : MeasurableSpace Ω} (hm : m' ≤ m) :
    prodLevel (n := n) a m' ≤ @Prod.instMeasurableSpace (Fin n → ℤˣ) Ω _ m :=
  sup_le ((MeasurableSpace.comap_mono hm).trans (@measurable_snd _ _ _ m).comap_le)
    (Measurable.comp (Measurable.of_discrete (f := signTrunc a))
      (@measurable_fst _ _ _ m)).comap_le

/-- The sections of a set known at a product level are known at the original level, and they
depend only on the revealed signs. -/
private theorem measurableSet_preimage_prodMk {a : ℕ} {m' : MeasurableSpace Ω}
    {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[prodLevel a m'] A) (ε : Fin n → ℤˣ) :
    MeasurableSet[m'] (Prod.mk ε ⁻¹' A) ∧ Prod.mk ε ⁻¹' A = Prod.mk (signTrunc a ε) ⁻¹' A := by
  let mP : MeasurableSpace ((Fin n → ℤˣ) × Ω) := @Prod.instMeasurableSpace _ _ _ m'
  have hle : prodLevel a m' ≤ mP.comap (Prod.map (signTrunc a) id) := by
    simp only [mP, Prod.instMeasurableSpace, MeasurableSpace.prod, MeasurableSpace.comap_sup,
      MeasurableSpace.comap_comp]
    exact (sup_comm _ _).le
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.1 (hle A hA)
  refine ⟨@measurable_prodMk_left _ _ _ m' (signTrunc a ε) _ hB, ?_⟩
  ext ω
  simp [signTrunc_signTrunc_of_le le_rfl]

/-- At time `2i + 1` the product knows level `i` of `F` and the signs of index below `i`; at time
`2i + 2` it also knows the sign of index `i`. -/
private def steinFiltration (F : Filtration ℕ m) :
    Filtration ℕ (inferInstance : MeasurableSpace ((Fin n → ℤˣ) × Ω)) where
  seq k := prodLevel (k / 2) (F ((k - 1) / 2))
  mono' _ _ hkl := prodLevel_mono (Nat.div_le_div_right hkl)
    (F.mono (Nat.div_le_div_right (Nat.sub_le_sub_right hkl 1)))
  le' _ := prodLevel_le (F.le _)

private theorem steinFiltration_apply (k : ℕ) :
    steinFiltration (n := n) F k = prodLevel (k / 2) (F ((k - 1) / 2)) := (rfl)

/-! ### The interleaved martingale -/

/-- The path that conditions `∑ rⱼ fⱼ` along the interleaved filtration, given conditional
expectations `G i j` of `fⱼ` at level `i`. -/
private def steinPath (G : ℕ → Fin n → Ω → E) (k : ℕ) (z : (Fin n → ℤˣ) × Ω) : E :=
  ∑ j : Fin n, if j.val < k / 2 then z.1 j • G ((k - 1) / 2) j z.2 else 0

private theorem steinPath_zero (G : ℕ → Fin n → Ω → E) : steinPath G 0 = 0 := by
  funext z
  simp [steinPath]

private theorem steinPath_two_mul_add_one (G : ℕ → Fin n → Ω → E) (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * n + 1) z = ∑ j, z.1 j • G n j z.2 := by
  have h₁ : (2 * n + 1) / 2 = n := by omega
  simp [steinPath, h₁]

/-- The increment at an information step changes the conditioning level of the revealed signs. -/
private theorem steinPath_succ_sub_of_even (G : ℕ → Fin n → Ω → E) (i : ℕ)
    (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * i + 1) z - steinPath G (2 * i) z =
      ∑ j : Fin n, if j.val < i then z.1 j • (G i j z.2 - G (i - 1) j z.2) else 0 := by
  have h₁ : (2 * i + 1) / 2 = i := by omega
  have h₂ : (2 * i + 1 - 1) / 2 = i := by omega
  have h₃ : 2 * i / 2 = i := by omega
  have h₄ : (2 * i - 1) / 2 = i - 1 := by omega
  simp only [steinPath, h₁, h₂, h₃, h₄, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [smul_sub]

/-- The increment at a sign step is the new sign times the conditional expectation of its
function at its own level. -/
private theorem steinPath_succ_sub_of_odd (G : ℕ → Fin n → Ω → E) (i : ℕ)
    (z : (Fin n → ℤˣ) × Ω) :
    steinPath G (2 * i + 1 + 1) z - steinPath G (2 * i + 1) z =
      ∑ j : Fin n, if j.val = i then z.1 j • G i j z.2 else 0 := by
  have h₁ : (2 * i + 1 + 1) / 2 = i + 1 := by omega
  have h₂ : (2 * i + 1 + 1 - 1) / 2 = i := by omega
  have h₃ : (2 * i + 1) / 2 = i := by omega
  have h₄ : (2 * i + 1 - 1) / 2 = i := by omega
  simp only [steinPath, h₁, h₂, h₃, h₄, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> first | omega | simp

private theorem aestronglyMeasurable_steinPath [SFinite μ] {G : ℕ → Fin n → Ω → E}
    (hG : ∀ i j, AEStronglyMeasurable[F i] (G i j) μ) (k : ℕ) :
    AEStronglyMeasurable[steinFiltration F k] (steinPath G k) ((uniformOn univ).prod μ) := by
  -- Sums of a.e. strongly measurable functions for a sub-σ-algebra are taken on versions.
  have hterm (j : Fin n) : AEStronglyMeasurable[steinFiltration F k]
      (fun z : (Fin n → ℤˣ) × Ω ↦ if j.val < k / 2 then z.1 j • G ((k - 1) / 2) j z.2 else 0)
      ((uniformOn univ).prod μ) := by
    split_ifs with hj
    · -- The sign of index `j` is revealed and the conditional expectation is known.
      have hsign : (fun z : (Fin n → ℤˣ) × Ω ↦ z.1 j) = fun z ↦ signTrunc (k / 2) z.1 j := by
        funext z
        simp [signTrunc, hj]
      have hs : StronglyMeasurable[steinFiltration F k] fun z : (Fin n → ℤˣ) × Ω ↦ z.1 j := by
        rw [hsign, steinFiltration_apply]
        exact ((StronglyMeasurable.of_discrete (f := fun ε : Fin n → ℤˣ ↦ ε j)).comp_measurable
          (comap_measurable fun z : (Fin n → ℤˣ) × Ω ↦ signTrunc (k / 2) z.1)).mono le_sup_right
      obtain ⟨g', hg', hae⟩ := hG ((k - 1) / 2) j
      have hGk : AEStronglyMeasurable[steinFiltration F k]
          (fun z : (Fin n → ℤˣ) × Ω ↦ G ((k - 1) / 2) j z.2) ((uniformOn univ).prod μ) :=
        ⟨fun z ↦ g' z.2, (hg'.comp_measurable
          (comap_measurable (Prod.snd : (Fin n → ℤˣ) × Ω → Ω))).mono le_sup_left,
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
  · have hGs := (hG ((k - 1) / 2) j).comp_measurePreserving
      (measurePreserving_snd (μ := uniformOn (univ : Set (Fin n → ℤˣ))) (ν := μ))
    refine hGs.of_le (((StronglyMeasurable.of_discrete : StronglyMeasurable
      fun ε : Fin n → ℤˣ ↦ ε j).comp_measurable measurable_fst).aestronglyMeasurable.smul
        hGs.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
    simp [norm_units_zsmul]
  · exact MemLp.zero

/-- Multiplying each summand by its own coordinate of an independent uniform sign and
randomizing again gives the original randomized seminorm. -/
private theorem rademacherELpNorm_units_smul_prod [SFinite μ] {g : Fin n → Ω → E}
    (hg : ∀ i, AEStronglyMeasurable (g i) μ) :
    rademacherELpNorm (fun i (z : (Fin n → ℤˣ) × Ω) ↦ z.1 i • g i z.2) p
      ((uniformOn univ).prod μ) = rademacherELpNorm g p μ := by
  have hsnd := measurePreserving_snd (μ := uniformOn (univ : Set (Fin n → ℤˣ))) (ν := μ)
  rw [rademacherELpNorm_eq_of_ae_eq_or_eq_neg (fun i (z : (Fin n → ℤˣ) × Ω) ↦ g i z.2) p _
    (d' := fun i (z : (Fin n → ℤˣ) × Ω) ↦ z.1 i • g i z.2)
    (fun i ↦ (hg i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving)
    (fun i ↦ ((StronglyMeasurable.of_discrete (f := fun ε : Fin n → ℤˣ ↦ ε i)).comp_measurable
      measurable_fst).aestronglyMeasurable.smul
      ((hg i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving))
    (.of_forall fun z i ↦ by rcases Int.units_eq_one_or (z.1 i) with h | h <;> simp [h])]
  simp only [rademacherELpNorm_def]
  congr 1
  funext ε
  exact eLpNorm_comp_measurePreserving (Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ (hg i).const_smul (ε i)) hsnd

/-! ### Integration over the product with the sign cube -/

variable [NormedSpace ℝ E] [CompleteSpace E]

private theorem measure_preimage_prodMk_lt_top [SFinite μ] {A : Set ((Fin n → ℤˣ) × Ω)}
    (hA : MeasurableSet A) (hνA : (uniformOn univ).prod μ A < ∞) (ε : Fin n → ℤˣ) :
    μ (Prod.mk ε ⁻¹' A) < ∞ := by
  rw [Measure.prod_apply hA] at hνA
  have hle := setLIntegral_le_lintegral (μ := uniformOn univ) {ε}
    fun x : Fin n → ℤˣ ↦ μ (Prod.mk x ⁻¹' A)
  rw [lintegral_singleton] at hle
  have hpos : uniformOn (univ : Set (Fin n → ℤˣ)) {ε} ≠ 0 := by
    simp [uniformOn_univ]
  exact ENNReal.lt_top_of_mul_ne_top_left (hle.trans_lt hνA).ne hpos

/-- A set integral on the product with the uniform sign cube is the average of the integrals
over the sections. -/
private theorem setIntegral_prod_eq_sum [SFinite μ] {h : (Fin n → ℤˣ) × Ω → E}
    {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet A)
    (hh : IntegrableOn h A ((uniformOn univ).prod μ)) :
    ∫ z in A, h z ∂(uniformOn univ).prod μ =
      (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ • ∑ ε, ∫ ω in Prod.mk ε ⁻¹' A, h (ε, ω) ∂μ := by
  rw [← integral_indicator hA, integral_prod _ (hh.integrable_indicator hA),
    Probability.integral_uniformOn_univ]
  congr 1
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← integral_indicator (measurable_prodMk_left hA)]
  rfl

/-! ### The difference sequence -/

/-- The interleaved filtration is σ-finite: already its initial level contains the pullback of
the σ-finite level `F 0`. -/
private theorem sigmaFiniteFiltration_steinFiltration [SigmaFiniteFiltration μ F] :
    SigmaFiniteFiltration ((uniformOn univ).prod μ) (steinFiltration (n := n) F) := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  refine ⟨fun k ↦ ?_⟩
  have h0 : (F 0).comap Prod.snd ≤ steinFiltration (n := n) F k :=
    (MeasurableSpace.comap_mono (F.mono (Nat.zero_le _))).trans le_sup_left
  have hsnd := measurePreserving_snd (μ := uniformOn (univ : Set (Fin n → ℤˣ))) (ν := μ)
  have htrim := hsnd.trim_comap (F.le 0)
  have : SigmaFinite (((uniformOn univ).prod μ).trim
      ((MeasurableSpace.comap_mono (F.le 0)).trans hsnd.measurable.comap_le)) := by
    -- `trim_comap` is stated for the pulled-back σ-algebras as ambient instances.
    let : MeasurableSpace ((Fin n → ℤˣ) × Ω) := (F 0).comap Prod.snd
    let : MeasurableSpace Ω := F 0
    exact htrim.sigmaFinite
  exact sigmaFiniteTrim_mono _ h0

/-- At an information step the increment has zero integral over every finite-measure set known
at the earlier time: its sections are known at the earlier level of `F`, where consecutive
conditional expectations have the same integrals. -/
private theorem setIntegral_steinPath_succ_sub_of_even [SFinite μ] (hp : 1 ≤ p)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ j, MemLp (f j) p μ)
    (hG : ∀ i j, IsRelativeCondExp (F.le i) μ (f j) (G i j)) (hGL : ∀ i j, MemLp (G i j) p μ)
    {i : ℕ} {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[steinFiltration F (2 * i)] A)
    (hνA : (uniformOn univ).prod μ A < ∞)
    (hint : IntegrableOn (steinPath G (2 * i + 1) - steinPath G (2 * i)) A
      ((uniformOn univ).prod μ)) :
    ∫ z in A, (steinPath G (2 * i + 1) - steinPath G (2 * i)) z ∂(uniformOn univ).prod μ =
      0 := by
  have hA' : MeasurableSet A := (steinFiltration F).le _ A hA
  rw [setIntegral_prod_eq_sum hA' hint]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun ε _ ↦ ?_)
  rw [steinFiltration_apply] at hA
  have hAε := (measurableSet_preimage_prodMk hA ε).1
  rw [show (2 * i - 1) / 2 = i - 1 by omega] at hAε
  have hIO {u : Ω → E} (hu : MemLp u p μ) : IntegrableOn u (Prod.mk ε ⁻¹' A) μ :=
    (hu.restrict univ).integrableOn_of_subset hp (subset_univ _)
      (measure_preimage_prodMk_lt_top hA' hνA ε).ne
  simp only [Pi.sub_apply, steinPath_succ_sub_of_even, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℝ]
  rw [integral_finsetSum _ fun j _ ↦ ?_]
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · rw [integral_smul, integral_sub (hIO (hGL _ _)) (hIO (hGL _ _)),
        (hG i j).setIntegral_eq_of_integrableOn (F.mono (Nat.sub_le i 1) _ hAε) (hIO (hf j)),
        (hG (i - 1) j).setIntegral_eq_of_integrableOn hAε (hIO (hf j)), sub_self, smul_zero]
    · exact integral_zero _ _
  · split_ifs
    · exact ((hIO (hGL _ _)).sub (hIO (hGL _ _))).smul _
    · exact integrableOn_zero

/-- At a sign step the increment has zero integral over every finite-measure set known at the
earlier time: flipping the new sign leaves the sections unchanged and negates the increment. -/
private theorem setIntegral_steinPath_succ_sub_of_odd [SFinite μ] {G : ℕ → Fin n → Ω → E}
    {i : ℕ} {A : Set ((Fin n → ℤˣ) × Ω)} (hA : MeasurableSet[steinFiltration F (2 * i + 1)] A)
    (hint : IntegrableOn (steinPath G (2 * i + 1 + 1) - steinPath G (2 * i + 1)) A
      ((uniformOn univ).prod μ)) :
    ∫ z in A, (steinPath G (2 * i + 1 + 1) - steinPath G (2 * i + 1)) z
      ∂(uniformOn univ).prod μ = 0 := by
  classical
  rw [setIntegral_prod_eq_sum ((steinFiltration F).le _ A hA) hint]
  refine smul_eq_zero_of_right _ ?_
  rw [steinFiltration_apply, show (2 * i + 1) / 2 = i by omega,
    show (2 * i + 1 - 1) / 2 = i by omega] at hA
  simp only [Pi.sub_apply, steinPath_succ_sub_of_odd]
  by_cases hin : i < n
  swap
  · have h0 (ε : Fin n → ℤˣ) (ω : Ω) :
        (∑ j : Fin n, if j.val = i then ε j • G i j ω else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.2 fun h ↦ by omega
    simp [h0]
  set i' : Fin n := ⟨i, hin⟩
  have hcol (ε : Fin n → ℤˣ) (ω : Ω) :
      (∑ j : Fin n, if j.val = i then ε j • G i j ω else 0) = ((ε i' : ℤ) : ℝ) • G i i' ω := by
    rw [Finset.sum_eq_single i' (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ (hj (Fin.ext h)).elim)
      (by simp)]
    simp [i', Units.smul_def, Int.cast_smul_eq_zsmul]
  simp only [hcol, integral_smul]
  -- The sections depend only on the signs of index below `i`.
  let v : (Fin n → ℤˣ) → E := fun η ↦ ∫ ω in Prod.mk η ⁻¹' A, G i i' ω ∂μ
  have hS : ∑ ε : Fin n → ℤˣ, ((ε i' : ℤ) : ℝ) • v ε =
      ∑ ε : Fin n → ℤˣ, ((ε i' : ℤ) : ℝ) • v (signTrunc i ε) :=
    Finset.sum_congr rfl fun ε _ ↦ by simp only [v, ← (measurableSet_preimage_prodMk hA ε).2]
  -- Flipping the sign of index `i` keeps the signs of smaller index.
  let δ : Fin n → ℤˣ := Pi.mulSingle i' (-1)
  have hflip : ∑ ε : Fin n → ℤˣ, ((ε i' : ℤ) : ℝ) • v (signTrunc i ε) =
      -∑ ε : Fin n → ℤˣ, ((ε i' : ℤ) : ℝ) • v (signTrunc i ε) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight δ) _ _ fun ε ↦ ?_
    have h₁ : (((ε * δ) i' : ℤ) : ℝ) = -((ε i' : ℤ) : ℝ) := by simp [δ]
    have h₂ : signTrunc i (ε * δ) = signTrunc i ε := by
      funext j
      simp only [signTrunc, Pi.mul_apply, δ]
      split_ifs with hj
      · rw [Pi.mulSingle_eq_of_ne (fun h ↦ by simp [h, i'] at hj), mul_one]
      · rfl
    simp only [Equiv.coe_mulRight, h₁, h₂, neg_smul, neg_neg]
  have h2 : (2 : ℝ) • ∑ ε : Fin n → ℤˣ, ((ε i' : ℤ) : ℝ) • v (signTrunc i ε) = 0 := by
    rw [two_smul]
    nth_rw 1 [hflip]
    exact neg_add_cancel _
  exact hS.trans ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The increments of the interleaved path form a finite Lᵖ difference sequence on the product
with the uniform sign cube. -/
private theorem lpDifferences_steinPath [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f : Fin n → Ω → E} {G : ℕ → Fin n → Ω → E} (hf : ∀ j, MemLp (f j) p μ)
    (hG : ∀ i j, IsRelativeCondExp (F.le i) μ (f j) (G i j)) (N : ℕ) :
    LpDifferences ((uniformOn univ).prod μ) (steinFiltration F) p
      (fun k : Fin N ↦ steinPath G (k + 1) - steinPath G k) := by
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
  · rw [hi] at hA hint ⊢
    exact setIntegral_steinPath_succ_sub_of_even hp hf hG hGL hA hνA hint
  · rw [hi] at hA hint ⊢
    exact setIntegral_steinPath_succ_sub_of_odd hA hint

/-! ### Conditional expectations at every level -/

/-- The filtration that agrees with `F` before time `n` and is the full σ-algebra from then on. -/
private def truncTop (F : Filtration ℕ m) (n : ℕ) : Filtration ℕ m where
  seq i := if i < n then F i else m
  mono' i j hij := by
    beta_reduce
    split_ifs <;> first | exact F.mono hij | exact F.le _ | exact le_rfl | omega
  le' i := by
    split_ifs
    exacts [F.le i, le_rfl]

private theorem truncTop_of_lt {i : ℕ} (hi : i < n) : truncTop F n i = F i := by
  simp [truncTop, hi]

private theorem truncTop_of_le {i : ℕ} (hi : n ≤ i) : truncTop F n i = m := by
  simp [truncTop, show ¬ i < n by omega]

/-- Relative conditional expectations of an `Lᵖ` family at every level of the truncated
filtration, equal to prescribed ones on the diagonal and to the family itself from time `n` on. -/
private theorem exists_isRelativeCondExp_truncTop [SigmaFiniteFiltration μ F] (hp : 1 ≤ p)
    {f g : Fin n → Ω → E} (hf : ∀ i, MemLp (f i) p μ)
    (hg : ∀ i, IsRelativeCondExp (F.le i.val) μ (f i) (g i)) :
    SigmaFiniteFiltration μ (truncTop F n) ∧ ∃ G : ℕ → Fin n → Ω → E,
      (∀ i j, IsRelativeCondExp ((truncTop F n).le i) μ (f j) (G i j)) ∧
      (∀ j : Fin n, G j j = g j) ∧ ∀ j, G n j = f j := by
  have : SigmaFinite μ := SigmaFinite.of_trim (F.le 0)
  -- Relative conditional expectations do not see a change of the name of the σ-algebra.
  have hcongr {m₁ m₂ : MeasurableSpace Ω} (h₁₂ : m₁ = m₂) (h₁ : m₁ ≤ m) (h₂ : m₂ ≤ m)
      {u w : Ω → E} (huw : IsRelativeCondExp h₂ μ u w) : IsRelativeCondExp h₁ μ u w := by
    subst h₁₂
    exact huw
  have : SigmaFinite (μ.trim (le_rfl : m ≤ m)) := by rw [trim_eq_self]; infer_instance
  have hL : SigmaFiniteFiltration μ (truncTop F n) := by
    refine ⟨fun i ↦ ?_⟩
    by_cases hi : i < n
    · exact sigmaFiniteTrim_mono _ (truncTop_of_lt hi).ge
    · exact sigmaFiniteTrim_mono _ (truncTop_of_le (F := F) (by omega)).ge
  have hex (i : ℕ) (j : Fin n) : ∃ G : Ω → E, IsRelativeCondExp ((truncTop F n).le i) μ (f j) G ∧
      (i = j.val → G = g j) ∧ (n ≤ i → G = f j) := by
    by_cases hij : i = j.val
    · subst hij
      exact ⟨g j, hcongr (truncTop_of_lt j.isLt) _ _ (hg j), fun _ ↦ rfl,
        fun h ↦ (by omega : False).elim⟩
    by_cases hni : n ≤ i
    · have hσ := (hf j).sigmaIntegrable (le_rfl : m ≤ m) hp
      exact ⟨f j, hcongr (truncTop_of_le hni) _ le_rfl
        (hσ.isRelativeCondExp_self (hf j).aestronglyMeasurable), fun h ↦ (hij h).elim,
        fun _ ↦ rfl⟩
    · obtain ⟨G, hG⟩ := ((hf j).sigmaIntegrable _ hp).exists_isRelativeCondExp
        ((truncTop F n).le i)
      exact ⟨G, hG, fun h ↦ (hij h).elim, fun h ↦ (hni h).elim⟩
  choose G hG hGg hGf using hex
  exact ⟨hL, G, hG, fun j ↦ hGg j j rfl, fun j ↦ hGf n j le_rfl⟩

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
  obtain ⟨hL, G, hG, hGg, hGf⟩ := exists_isRelativeCondExp_truncTop hp hf hg
  let d : Fin (2 * n + 1) → (Fin n → ℤˣ) × Ω → E := fun k ↦ steinPath G (k + 1) - steinPath G k
  have hbound := h.le_of_lpDifferences (lpDifferences_steinPath hp hf hG (2 * n + 1)) hp hp_top
  simp only [↓reduceIte] at hbound
  -- The increments sum to the randomized original family.
  have hsum : (fun z ↦ ∑ k, d k z) = fun z : (Fin n → ℤˣ) × Ω ↦ ∑ j, z.1 j • f j z.2 := by
    funext z
    simp only [d, Pi.sub_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ steinPath G (k + 1) z - steinPath G k z),
      Finset.sum_range_sub (fun k ↦ steinPath G k z), steinPath_zero, Pi.zero_apply, sub_zero,
      steinPath_two_mul_add_one]
    simp only [hGf]
  -- The increments at the sign steps are the randomized conditional expectations.
  let e : Fin n ↪ Fin (2 * n + 1) :=
    ⟨fun i ↦ ⟨2 * i + 1, by omega⟩, by
      intro i j hij
      exact Fin.ext (by simpa using hij)⟩
  have he (i : Fin n) : ((e i : Fin (2 * n + 1)) : ℕ) = 2 * i + 1 := rfl
  have hodd : d ∘ e = fun i z ↦ z.1 i • g i z.2 := by
    funext i z
    simp only [Function.comp_apply, d, Pi.sub_apply, he]
    rw [steinPath_succ_sub_of_odd, Finset.sum_eq_single i
      (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ (hj (Fin.ext h)).elim) (by simp), hGg i]
    simp
  calc rademacherELpNorm g p μ = rademacherELpNorm (d ∘ e) p ((uniformOn univ).prod μ) := by
        rw [hodd, rademacherELpNorm_units_smul_prod fun i ↦
          ((hg i).memLp hp (hf i)).aestronglyMeasurable]
    _ ≤ rademacherELpNorm d p ((uniformOn univ).prod μ) :=
        rademacherELpNorm_comp_embedding_le _ _ d e hp
    _ ≤ C * eLpNorm (fun z ↦ ∑ k, d k z) p ((uniformOn univ).prod μ) := hbound
    _ = C * rademacherELpNorm f p μ := by
        rw [hsum, rademacherELpNorm_eq_eLpNorm_prod f p μ fun j ↦ (hf j).aestronglyMeasurable]

end TauCeti.UMD
