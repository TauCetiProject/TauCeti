/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Endpoints
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Function.Lp.Product
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.FiniteSum
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi

/-!
# Random norms of arrays with product coefficients

For a finite array `x : ι × κ → E`, `MeasureTheory.Measure.doubleNorm ν s x` is the extended
Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)`, where `(εᵢ)` and `(ε'ⱼ)` are two
independent families of independent coefficients of law `ν`. The products `εᵢ ε'ⱼ` are not
independent in general, so this norm differs in general from the random norm
`MeasureTheory.Measure.lawNorm ν s x` with one independent coefficient per entry. Comparing the
two norms defines the constants `αₚ⁺` and `αₚ⁻` of a normed space.

For coefficients of modulus at most one the double norm is finite and bounded by the sum of the
entry norms (`MeasureTheory.Measure.doubleNorm_le_sum_norm_of_ae_norm_le_one`). For a
sign-symmetric unimodular law, such as real signs or complex phases, the double norm at a
nonzero moment vanishes only at the zero array
(`MeasureTheory.Measure.doubleNorm_eq_zero_iff_of_ae_norm_eq_one`). Inserting zero rows and
columns preserves the double norm of a probability law
(`MeasureTheory.Measure.doubleNorm_extend_zero`).

Conditioning on the column coefficients writes the double norm for a σ-finite law as the Lˢ
average of the random norms of the resulting combinations of columns
(`MeasureTheory.Measure.doubleNorm_eq_eLpNorm_lawNorm_left`), so estimates for single random sums
can be applied for each fixed value of the column coefficients. For such a law, transposing the
array preserves the double norm (`MeasureTheory.Measure.doubleNorm_comp_swap`), which exchanges the
roles of rows and columns. A measure-preserving change of coefficients preserves the double norm if
the new coefficients act on the vectors in the same way as the original ones
(`MeasureTheory.MeasurePreserving.doubleNorm_eq_of_smul`). In particular, pushing a σ-finite real
coefficient law into the scalar field of a real or complex space leaves the double norm unchanged
(`MeasureTheory.Measure.doubleNorm_map_ofReal`).

For a sigma-finite law `g` invariant under every scalar of norm one and a unimodular probability
law `u`, the random norm with independent `g`-distributed entry coefficients is the Lˢ average
of the double `u`-random norms of the array multiplied entrywise by independent `g`-distributed
coefficients (`MeasureTheory.Measure.lawNorm_eq_eLpNorm_doubleNorm_smul`): given the row and
column coefficients, the products `εᵢ ε'ⱼ θᵢⱼ` are again independent with law `g`. This
compares the two random norms through entrywise multipliers; the integrand depends measurably on
the multipliers (`MeasureTheory.Measure.measurable_doubleNorm_smul`). In the same way, the double
`g`-random norm is the Lˢ average of the double `u`-random norms of the arrays whose rows and
columns are multiplied by independent `g`-distributed coefficients
(`MeasureTheory.Measure.doubleNorm_eq_eLpNorm_doubleNorm_smul`). More generally, the double
random norm is lower semicontinuous in the array for every coefficient law, by Fatou's lemma
(`MeasureTheory.Measure.lowerSemicontinuous_doubleNorm`), so the double random norms of the values
of strongly measurable functions depend measurably on the point
(`MeasureTheory.Measure.measurable_doubleNorm_apply`), which allows pointwise estimates to be
integrated in Bochner spaces. For a finite measure with a finite scalar moment of the same order,
the double random norm is finite and continuous in the array
(`MeasureTheory.MemLp.doubleNorm_ne_top`, `MeasureTheory.MemLp.continuous_doubleNorm`).

A linear map with an upper or a lower norm bound transfers that bound to double random norms
(`LinearMap.doubleNorm_comp_le`, `LinearMap.doubleNorm_le_mul_comp`), for every coefficient law
and at every exponent. A linear isometry preserves these norms (`LinearIsometry.doubleNorm_comp`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.5.a, pp. 130–135.
-/

public noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace MeasureTheory.Measure

section NormedField

variable {𝕜 E ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι] [Fintype κ]
  {ν : Measure 𝕜} {s : ℝ≥0∞}

/-- The extended Lˢ norm of the double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array,
where the row coefficients `εᵢ` and the column coefficients `ε'ⱼ` are two independent families of
independent coefficients of law `ν`. -/
def doubleNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) : ℝ≥0∞ :=
  eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
    ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν))

/-- The product-measure formula for the double random norm. -/
theorem doubleNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι × κ → E) :
    doubleNorm ν s x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) s
        ((Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν)) := (rfl)

/-- The double random norm as a synthesis norm of the products of row and column coefficients. -/
theorem doubleNorm_eq_eLpNorm_sum (x : ι × κ → E) :
    doubleNorm ν s x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2) • x ij) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  simp only [doubleNorm_def, Fintype.sum_prod_type]

/-- Entrywise multipliers of an array can be absorbed in the products of row and column
coefficients. -/
theorem doubleNorm_smul_eq_eLpNorm_sum (x : ι × κ → E) (a : ι × κ → 𝕜) :
    doubleNorm ν s (a • x) =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2 * a ij) • x ij) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  simp only [doubleNorm_eq_eLpNorm_sum, Pi.smul_apply', smul_smul]

/-- The zero array has double random norm zero at every exponent. -/
@[simp]
theorem doubleNorm_zero : doubleNorm ν s (0 : ι × κ → E) = 0 := by
  simp [doubleNorm_def]

/-- Transposing an array preserves its double random norm, for every σ-finite coefficient law and
at every exponent. -/
@[simp]
theorem doubleNorm_comp_swap [SigmaFinite ν] (x : ι × κ → E) :
    doubleNorm ν s (x ∘ Prod.swap) = doubleNorm ν s x := by
  have hswap : MeasurableEmbedding (Prod.swap : (κ → 𝕜) × (ι → 𝕜) → (ι → 𝕜) × (κ → 𝕜)) :=
    MeasurableEquiv.prodComm.measurableEmbedding
  rw [doubleNorm_def, doubleNorm_def, ← Measure.prod_swap (μ := Measure.pi fun _ : κ ↦ ν),
    hswap.eLpNorm_map_measure]
  congr 1
  funext z
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  rw [Finset.sum_comm]
  simp only [mul_comm]

/-- The products of the row and column coefficients have a finite moment if the coefficient law
has. -/
private theorem memLp_fst_mul_snd [IsFiniteMeasure ν] (hν : MemLp id s ν) (ij : ι × κ) :
    MemLp (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ z.1 ij.1 * z.2 ij.2) s
      ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) :=
  (TauCeti.memLp_comp_eval (fun _ : ι ↦ ν) (fun _ _ ↦ inferInstance) hν).mul_prod
    (TauCeti.memLp_comp_eval (fun _ : κ ↦ ν) (fun _ _ ↦ inferInstance) hν)

/-- For a finite measure with a finite scalar moment of order `s`, every array has a finite double
random norm of order `s`. The exponent is arbitrary, including `s < 1` and `s = ∞`. -/
theorem _root_.MeasureTheory.MemLp.doubleNorm_ne_top [IsFiniteMeasure ν] (hν : MemLp id s ν)
    (x : ι × κ → E) : doubleNorm ν s x ≠ ∞ := by
  rw [doubleNorm_eq_eLpNorm_sum]
  exact (memLp_finsetSum _ fun ij _ ↦ (memLp_fst_mul_snd hν ij).of_eNorm_le_mul (c := ‖x ij‖₊)
    ((memLp_fst_mul_snd hν ij).aestronglyMeasurable.smul_const (x ij))
    (.of_forall fun z ↦ by rw [eNorm_smul, mul_comm, eNorm_eq_nnNorm (x ij)])).eLpNorm_ne_top

/-- For a finite measure with a finite scalar moment of order `s`, the double random norm of order
`s` is continuous in the array. The exponent is arbitrary, including `s < 1` and `s = ∞`. -/
theorem _root_.MeasureTheory.MemLp.continuous_doubleNorm [IsFiniteMeasure ν] (hν : MemLp id s ν) :
    Continuous fun x : ι × κ → E ↦ doubleNorm ν s x := by
  simp only [doubleNorm_eq_eLpNorm_sum]
  exact TauCeti.continuous_eLpNorm_sum_smul (memLp_fst_mul_snd hν)

section Bounded

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- The double random sum `∑ i, ∑ j, εᵢ ε'ⱼ • x (i, j)` of an array is strongly measurable as a
function of the row and column coefficients. -/
theorem _root_.MeasureTheory.stronglyMeasurable_sum_sum_mul_smul (x : ι × κ → E) :
    StronglyMeasurable (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
    (((measurable_pi_apply i).comp measurable_fst).stronglyMeasurable.mul
      ((measurable_pi_apply j).comp measurable_snd).stronglyMeasurable).smul_const _

/-- The double random norm at the exponent zero vanishes. -/
@[simp]
theorem doubleNorm_exponent_zero (x : ι × κ → E) : doubleNorm ν 0 x = 0 := by
  rw [doubleNorm_def,
    eLpNorm_exponent_zero (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]

/-- Conditioning on the column coefficients: the double random norm of an array is the Lˢ norm,
over the column coefficients `w`, of the random norms of the tuples `i ↦ ∑ j, wⱼ • x (i, j)`. This
holds for every σ-finite coefficient law and at every exponent. -/
theorem doubleNorm_eq_eLpNorm_lawNorm_left [SigmaFinite ν] (x : ι × κ → E) :
    doubleNorm ν s x = eLpNorm (fun w : κ → 𝕜 ↦ lawNorm ν s fun i ↦ ∑ j, w j • x (i, j)) s
      (Measure.pi fun _ : κ ↦ ν) := by
  rw [doubleNorm_def, TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable]
  simp only [lawNorm_def, Finset.smul_sum, smul_smul]

/-- The double random norm of an array is lower semicontinuous in the array, for every
coefficient law and every exponent, including laws without finite moments. -/
theorem lowerSemicontinuous_doubleNorm (ν : Measure 𝕜) (s : ℝ≥0∞) :
    LowerSemicontinuous fun x : ι × κ → E ↦ doubleNorm ν s x := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun b ↦ IsSeqClosed.isClosed
    fun {x y} hx hxy ↦ ?_
  have hlim : ∀ z : (ι → 𝕜) × (κ → 𝕜), Tendsto (fun n ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • x n (i, j))
      atTop (𝓝 (∑ i, ∑ j, (z.1 i * z.2 j) • y (i, j))) := fun z ↦
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((continuous_apply (i, j)).tendsto y |>.comp hxy).const_smul _
  calc doubleNorm ν s y ≤ atTop.liminf fun n ↦ doubleNorm ν s (x n) := by
        simp only [doubleNorm_def]
        exact Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun n ↦ (stronglyMeasurable_sum_sum_mul_smul (x n)).aestronglyMeasurable) _
          (stronglyMeasurable_sum_sum_mul_smul y).aestronglyMeasurable (.of_forall hlim)
    _ ≤ b := liminf_le_of_frequently_le' (.of_forall hx)

/-- The double random norms of the values of an array of strongly measurable functions depend
measurably on the point, for every coefficient law and every exponent. -/
theorem measurable_doubleNorm_apply {T : Type*} [MeasurableSpace T]
    {f : ι × κ → T → E} (hf : ∀ ij, StronglyMeasurable (f ij)) :
    Measurable fun t ↦ doubleNorm ν s fun ij ↦ f ij t := by
  borelize (ι × κ → E)
  -- Elaborating the composition before matching it with the goal avoids a slow unification.
  have h := (lowerSemicontinuous_doubleNorm (ι := ι) (κ := κ) (E := E) ν s).measurable.comp
    (StronglyMeasurable.of_eval hf).measurable
  exact h

/-- The double random norms of an array multiplied entrywise by scalar coefficients depend
measurably on those coefficients, at every exponent. -/
theorem measurable_doubleNorm_smul (x : ι × κ → E) :
    Measurable fun θ : ι × κ → 𝕜 ↦ doubleNorm ν s (θ • x) := by
  simp only [Pi.smul_def']
  exact measurable_doubleNorm_apply fun ij ↦
    (measurable_pi_apply ij).stronglyMeasurable.smul_const (x ij)

variable [IsProbabilityMeasure ν]

/-- Coefficients of modulus at most one bound the double random norm by the sum of the entry
norms, at every moment, including infinity. -/
theorem doubleNorm_le_sum_norm_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1)
    (x : ι × κ → E) : doubleNorm ν s x ≤ ENNReal.ofReal (∑ ij, ‖x ij‖) := by
  have h₁ : ∀ᵐ z ∂Measure.pi (fun _ : ι ↦ ν), ∀ i, ‖z i‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have h₂ : ∀ᵐ z ∂Measure.pi (fun _ : κ ↦ ν), ∀ j, ‖z j‖ ≤ 1 :=
    Measure.ae_pi_of_ae (p := fun _ z ↦ ‖z‖ ≤ 1) fun _ ↦ hν
  have hbound : ∀ᵐ z ∂(Measure.pi fun _ : ι ↦ ν).prod (Measure.pi fun _ : κ ↦ ν),
      ‖∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j)‖ ≤ ∑ ij, ‖x ij‖ := by
    filter_upwards [quasiMeasurePreserving_fst.ae h₁, quasiMeasurePreserving_snd.ae h₂]
      with z h₁ h₂
    rw [Fintype.sum_prod_type]
    exact norm_sum_le_of_le _ fun i _ ↦ norm_sum_le_of_le _ fun j _ ↦
      TauCeti.norm_smul_le_of_norm_le_one ((norm_mul_le_of_le (h₁ i) (h₂ j)).trans_eq (one_mul 1)) _
  rw [doubleNorm_def]
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := s)
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable
    (hbound.mono fun _ hz ↦ (ofReal_norm _).symm.trans_le (ENNReal.ofReal_le_ofReal hz))

/-- Inserting zero rows and columns along injections of the row and column index types
preserves the double random norm of a probability coefficient law, at every exponent. -/
@[simp]
theorem doubleNorm_extend_zero {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] (e₁ : ι ↪ ι')
    (e₂ : κ ↪ κ') (x : ι × κ → E) :
    doubleNorm ν s (Function.extend (Prod.map e₁ e₂) x 0) = doubleNorm ν s x := by
  classical
  have he : Function.Injective (Prod.map e₁ e₂) := e₁.injective.prodMap e₂.injective
  have hsum (z : (ι' → 𝕜) × (κ' → 𝕜)) :
      ∑ i, ∑ j, (z.1 i * z.2 j) • Function.extend (Prod.map e₁ e₂) x 0 (i, j) =
        ∑ i, ∑ j, (z.1 (e₁ i) * z.2 (e₂ j)) • x (i, j) := by
    simp only [← Fintype.sum_prod_type']
    refine (Fintype.sum_of_injective (Prod.map e₁ e₂) he _ _ ?_ ?_).symm
    · intro ij hij
      rw [Function.extend_apply' _ _ _ hij, Pi.zero_apply, smul_zero]
    · intro ij
      rw [he.extend_apply, Prod.map_fst, Prod.map_snd]
  have hφ := (TauCeti.measurePreserving_pi_comp_embedding (fun _ : ι' ↦ ν) e₁).prod
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : κ' ↦ ν) e₂)
  have h := eLpNorm_comp_measurePreserving (p := s)
    (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) x).aestronglyMeasurable hφ
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd] at h
  rw [doubleNorm_def, doubleNorm_def]
  simp_rw [hsum]
  exact h

/-- Coefficients of modulus at most one give every array a finite double random norm. -/
theorem doubleNorm_ne_top_of_ae_norm_le_one (hν : ∀ᵐ z ∂ν, ‖z‖ ≤ 1) (x : ι × κ → E) :
    doubleNorm ν s x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (doubleNorm_le_sum_norm_of_ae_norm_le_one hν x)

end Bounded

/-- An infinite scalar moment makes the double random norm of every nonzero array infinite. -/
theorem doubleNorm_eq_top {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] [IsFiniteMeasure ν]
    (hν : eLpNorm id s ν = ∞) {x : ι × κ → F} (hx : x ≠ 0) : doubleNorm ν s x = ∞ := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp [eLpNorm_exponent_zero aestronglyMeasurable_id] at hν
  obtain ⟨⟨i, j⟩, hij⟩ := Function.ne_iff.mp hx
  have hi : (fun k ↦ x (i, k)) ≠ 0 := fun h ↦ hij (congrFun h j)
  rw [doubleNorm_eq_eLpNorm_lawNorm_left]
  by_contra hfin
  -- Almost every column combination must vanish, contradicting the nonzero row.
  have hrow : lawNorm ν s (fun k ↦ x (i, k)) = 0 := by
    rw [lawNorm_def]
    refine eLpNorm_eq_zero_of_ae_zero ?_
    filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hs hfin] with w hw
    have hz : (fun l ↦ ∑ k, w k • x (l, k)) = 0 := by
      by_contra h
      exact hw.ne (lawNorm_eq_top hν h)
    exact congrFun hz i
  exact ENNReal.zero_ne_top (hrow.symm.trans (lawNorm_eq_top hν hi))

end NormedField

/-- A measure-preserving change of coefficients preserves every double random norm when the new
coefficients act on the vectors in the same way as the original ones. -/
theorem _root_.MeasureTheory.MeasurePreserving.doubleNorm_eq_of_smul
    {𝕜 𝕜' E ι κ : Type*} [NormedField 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜]
    [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜'] [SecondCountableTopology 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E] [Fintype ι] [Fintype κ]
    {μ : Measure 𝕜} {ν : Measure 𝕜'} [SigmaFinite ν] {e : 𝕜 → 𝕜'}
    (he : MeasurePreserving e μ ν) (h : ∀ a (v : E), e a • v = a • v) (s : ℝ≥0∞)
    (x : ι × κ → E) : doubleNorm ν s x = doubleNorm μ s x := by
  have := he.sigmaFinite
  have hp := (measurePreserving_pi (fun _ : ι ↦ μ) (fun _ ↦ ν) (f := fun _ ↦ e) fun _ ↦ he).prod
    (measurePreserving_pi (fun _ : κ ↦ μ) (fun _ ↦ ν) (f := fun _ ↦ e) fun _ ↦ he)
  rw [doubleNorm_def, doubleNorm_def, ← eLpNorm_comp_measurePreserving
    (stronglyMeasurable_sum_sum_mul_smul x).aestronglyMeasurable hp]
  simp only [Function.comp_def, Prod.map, mul_smul, h]

/-- On a real or complex normed space, a σ-finite real coefficient law and its image in the scalar
field give the same double random norms, at every exponent. -/
@[simp]
theorem doubleNorm_map_ofReal {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [Fintype ι] [Fintype κ]
    (μ : Measure ℝ) [SigmaFinite μ] (s : ℝ≥0∞) (x : ι × κ → E) :
    (μ.map (RCLike.ofReal : ℝ → 𝕜)).doubleNorm s x = μ.doubleNorm s x := by
  have hm : Measurable (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal.measurable
  have : SigmaFinite (μ.map (RCLike.ofReal : ℝ → 𝕜)) :=
    (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).isometry.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  exact (hm.measurePreserving μ).doubleNorm_eq_of_smul
    (fun a v ↦ (RCLike.real_smul_eq_coe_smul (K := 𝕜) a v).symm) s x

section Lower

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [IsProbabilityMeasure ν] [ν.IsNegInvariant]
  {s : ℝ≥0∞}

/-- For a sign-symmetric unimodular law, the double random norm at a nonzero moment, possibly
infinite, vanishes only at the zero array. -/
theorem doubleNorm_eq_zero_iff_of_ae_norm_eq_one (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hs : s ≠ 0)
    {x : ι × κ → E} : doubleNorm ν s x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ doubleNorm_zero⟩
  rw [doubleNorm_def, eLpNorm_eq_zero_iff hs] at h
  -- For almost every choice of row coefficients, the column random sum of the row random sums
  -- vanishes almost surely, so each row random sum vanishes.
  have hrow : ∀ᵐ z₁ ∂Measure.pi (fun _ : ι ↦ ν), (fun j ↦ ∑ i, z₁ i • x (i, j)) = 0 := by
    filter_upwards [ae_ae_of_ae_prod h] with z₁ hz₁
    refine eq_zero_of_ae_sum_smul_eq_zero hν ?_
    filter_upwards [hz₁] with z₂ hz₂
    rw [Pi.zero_apply] at hz₂
    rw [← hz₂, Finset.sum_comm]
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  funext ij
  have hcol : (fun i ↦ x (i, ij.2)) = 0 :=
    eq_zero_of_ae_sum_smul_eq_zero hν (hrow.mono fun z₁ hz₁ ↦ congrFun hz₁ ij.2)
  exact congrFun hcol ij.1

end Lower

section UnitLaw

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {g u : Measure 𝕜} [SigmaFinite g] [IsProbabilityMeasure u]
  {s : ℝ≥0∞}

/-- **Independent entries as an average of product randomizations.** For a sigma-finite law `g`
invariant under every scalar of norm one and a unimodular probability law `u`, the random norm
with independent `g`-distributed entry coefficients is the Lˢ norm, over independent
`g`-distributed entry coefficients `θ`, of the double `u`-random norms of the arrays `θ • x`.
This holds at every exponent, including infinity. -/
theorem lawNorm_eq_eLpNorm_doubleNorm_smul (hsymm : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (x : ι × κ → E) :
    lawNorm g s x = eLpNorm (fun θ : ι × κ → 𝕜 ↦ doubleNorm u s (θ • x)) s
      (Measure.pi fun _ : ι × κ ↦ g) := by
  set P := Measure.pi fun _ : ι × κ ↦ g
  set Q := (Measure.pi fun _ : ι ↦ u).prod (Measure.pi fun _ : κ ↦ u)
  -- Given the row and column coefficients, multiplying the entry coefficients by their products
  -- preserves the law of the entry coefficients.
  set c : (ι → 𝕜) × (κ → 𝕜) → ι × κ → 𝕜 := fun z ij ↦ z.1 ij.1 * z.2 ij.2
  have hc : ∀ᵐ z ∂Q, ∀ ij, ‖c z ij‖ = 1 := by
    filter_upwards [quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae fun _ : ι ↦ hu),
      quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ : κ ↦ hu)] with z h₁ h₂ ij
    simp [c, h₁ ij.1, h₂ ij.2]
  have hΦ : MeasurePreserving (fun w : ((ι → 𝕜) × (κ → 𝕜)) × (ι × κ → 𝕜) ↦
      (w.1, fun ij ↦ c w.1 ij * w.2 ij)) (Q.prod P) (Q.prod P) := by
    refine (MeasurePreserving.id Q).skew_product
      (g := fun (z : (ι → 𝕜) × (κ → 𝕜)) (θ : ι × κ → 𝕜) ij ↦ c z ij * θ ij)
      (Measurable.of_eval fun ij ↦ by fun_prop) ?_
    filter_upwards [hc] with z hz
    refine (measurePreserving_pi (fun _ ↦ g) (fun _ ↦ g) fun ij ↦ ⟨by fun_prop, ?_⟩).map_eq
    simpa using (TauCeti.symmetricLaw_iff.1 hsymm (c z ij) (hz ij)).map_eq
  have hmeas : Continuous fun θ : ι × κ → 𝕜 ↦ ∑ ij, θ ij • x ij := by fun_prop
  -- The random sum does not depend on the row and column coefficients.
  have hsnd := eLpNorm_comp_measurePreserving (p := s) hmeas.aestronglyMeasurable
    (measurePreserving_snd (μ := Q) (ν := P))
  rw [lawNorm_def, ← hsnd, ← eLpNorm_comp_measurePreserving (p := s)
    (hmeas.comp continuous_snd).aestronglyMeasurable hΦ,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left (by fun_prop)]
  congr 1
  funext θ
  rw [doubleNorm_def]
  congr 1
  funext z
  simp only [Function.comp_apply, Pi.smul_apply', smul_smul, c, Fintype.sum_prod_type]

/-- **Changing the coefficient law by rotating rows and columns.** For a sigma-finite law `g`
invariant under every scalar of norm one and a unimodular probability law `u`, the double
`g`-random norm of an array is the Lˢ norm, over independent `g`-distributed coefficients of the
rows and columns, of the double `u`-random norms of the array multiplied by these coefficients.
This holds at every exponent, including infinity. -/
theorem doubleNorm_eq_eLpNorm_doubleNorm_smul (hsymm : TauCeti.SymmetricLaw 𝕜 id g)
    (hu : ∀ᵐ z ∂u, ‖z‖ = 1) (x : ι × κ → E) :
    doubleNorm g s x = eLpNorm (fun w : (ι → 𝕜) × (κ → 𝕜) ↦
      doubleNorm u s ((fun ij : ι × κ ↦ w.1 ij.1 * w.2 ij.2) • x)) s
        ((Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : κ ↦ g)) := by
  set P := (Measure.pi fun _ : ι ↦ g).prod (Measure.pi fun _ : κ ↦ g)
  set Q := (Measure.pi fun _ : ι ↦ u).prod (Measure.pi fun _ : κ ↦ u)
  -- Unimodular multipliers of the rows and columns preserve the joint law of the coefficients.
  have hΦ : MeasurePreserving (fun w : ((ι → 𝕜) × (κ → 𝕜)) × ((ι → 𝕜) × (κ → 𝕜)) ↦
      (w.1, (w.1.1 • w.2.1, w.1.2 • w.2.2))) (Q.prod P) (Q.prod P) := by
    refine (MeasurePreserving.id Q).skew_product
      (g := fun (z w : (ι → 𝕜) × (κ → 𝕜)) ↦ (z.1 • w.1, z.2 • w.2)) (by fun_prop) ?_
    filter_upwards [quasiMeasurePreserving_fst.ae (Measure.ae_pi_of_ae fun _ : ι ↦ hu),
      quasiMeasurePreserving_snd.ae (Measure.ae_pi_of_ae fun _ : κ ↦ hu)] with z h₁ h₂
    exact ((hsymm.measurePreserving_smul_pi h₁).prod (hsymm.measurePreserving_smul_pi h₂)).map_eq
  have hS := stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) x
  rw [doubleNorm_def, ← eLpNorm_comp_measurePreserving (p := s) hS.aestronglyMeasurable
      (measurePreserving_snd (μ := Q) (ν := P)),
    ← eLpNorm_comp_measurePreserving (p := s)
      (hS.comp_measurable measurable_snd).aestronglyMeasurable hΦ,
    TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left
      ((hS.comp_measurable measurable_snd).comp_measurable hΦ.measurable).aestronglyMeasurable]
  congr 1
  funext w
  rw [doubleNorm_def]
  congr 1
  funext z
  simp only [Function.comp_apply, Pi.smul_apply', smul_eq_mul, smul_smul, Pi.mul_apply,
    mul_mul_mul_comm]

end UnitLaw

end MeasureTheory.Measure

namespace LinearMap

open MeasureTheory.Measure

variable {𝕜 E F ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} {s : ℝ≥0∞} {C : ℝ}

/-- An upper norm bound on a linear map bounds the double random norm of every array by the same
factor, at every exponent and for every coefficient law. -/
theorem doubleNorm_comp_le (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖f v‖ ≤ C * ‖v‖) (x : ι × κ → E) :
    doubleNorm ν s (fun ij ↦ f (x ij)) ≤ ENNReal.ofReal C * doubleNorm ν s x := by
  rw [doubleNorm_def, doubleNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) fun ij ↦ f (x ij)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_) s
  simpa only [_root_.map_sum, map_smul] using hf (∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j))

/-- A lower norm bound on a linear map recovers the double random norm of every array in its
domain, at every exponent and for every coefficient law. -/
theorem doubleNorm_le_mul_comp (f : E →ₗ[𝕜] F) (hf : ∀ v, ‖v‖ ≤ C * ‖f v‖) (x : ι × κ → E) :
    doubleNorm ν s x ≤ ENNReal.ofReal C * doubleNorm ν s (fun ij ↦ f (x ij)) := by
  rw [doubleNorm_def, doubleNorm_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) x).aestronglyMeasurable
    (.of_forall fun z ↦ ?_) s
  simpa only [_root_.map_sum, map_smul] using hf (∑ i, ∑ j, (z.1 i * z.2 j) • x (i, j))

end LinearMap

/-- A linear isometry preserves the double random norm of every array, at every exponent and for
every coefficient law. -/
@[simp]
theorem LinearIsometry.doubleNorm_comp {𝕜 E F ι κ : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    [Fintype ι] [Fintype κ] {ν : Measure 𝕜} {s : ℝ≥0∞} (f : E →ₗᵢ[𝕜] F) (x : ι × κ → E) :
    ν.doubleNorm s (fun ij ↦ f (x ij)) = ν.doubleNorm s x := by
  rw [Measure.doubleNorm_def, Measure.doubleNorm_def, ← f.eLpNorm_comp]
  simp only [_root_.map_sum, map_smul]
