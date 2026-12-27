/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm.Endpoints
public import TauCeti.Probability.RandomSums.Symmetry
public import TauCeti.MeasureTheory.Function.LpSeminorm.Rademacher
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Iterated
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

For a law invariant under negation, the row coefficients can additionally be multiplied by
independent fair real signs without changing the law of the double random sum. The double norm
is therefore the Lˢ norm, over the row coefficients `ε`, of the sign-randomized norm
`TauCeti.rademacherELpNorm` of the rows `∑ j, (εᵢ ε'ⱼ) • x (i, j)`
(`MeasureTheory.Measure.doubleNorm_eq_eLpNorm_rademacherELpNorm`). With the row coefficients
fixed, this exposes the double sum to estimates for sign-randomized families, such as Stein's
inequality in UMD spaces.

For a sigma-finite law `g` invariant under every scalar of norm one and a unimodular probability
law `u`, the random norm with independent `g`-distributed entry coefficients is the Lˢ average
of the double `u`-random norms of the array multiplied entrywise by independent `g`-distributed
coefficients (`MeasureTheory.Measure.lawNorm_eq_eLpNorm_doubleNorm_smul`): given the row and
column coefficients, the products `εᵢ ε'ⱼ θᵢⱼ` are again independent with law `g`. This
compares the two random norms through entrywise multipliers; the integrand depends measurably on
the multipliers (`MeasureTheory.Measure.measurable_doubleNorm_smul`). More generally, the double
random norm is lower semicontinuous in the array for every coefficient law, by Fatou's lemma
(`MeasureTheory.Measure.lowerSemicontinuous_doubleNorm`), so the double random norms of the values
of strongly measurable functions depend measurably on the point
(`MeasureTheory.Measure.measurable_doubleNorm_apply`), which allows pointwise estimates to be
integrated in Bochner spaces.

A linear map with an upper or a lower norm bound transfers that bound to double random norms
(`LinearMap.doubleNorm_comp_le`, `LinearMap.doubleNorm_le_mul_comp`), for every coefficient law
and at every exponent.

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

/-- The zero array has double random norm zero at every exponent. -/
@[simp]
theorem doubleNorm_zero : doubleNorm ν s (0 : ι × κ → E) = 0 := by
  simp [doubleNorm_def]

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

end NormedField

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

section RowNorms

open ProbabilityTheory TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [SigmaFinite ν] {s : ℝ≥0∞}

/-- The norms of the rows `∑ j, (εᵢ ωⱼ) • y (i, j)`, randomized by independent fair real signs,
depend a.e. strongly measurably on the row coefficients `ε`, for every sigma-finite coefficient
law. -/
theorem _root_.MeasureTheory.aestronglyMeasurable_rademacherELpNorm_sum_mul_smul
    (y : ι × κ → E) :
    AEStronglyMeasurable (fun ε : ι → 𝕜 ↦ rademacherELpNorm
        (fun i (ω : κ → 𝕜) ↦ ∑ j, (ε i * ω j) • y (i, j)) s (Measure.pi fun _ ↦ ν))
      (Measure.pi fun _ ↦ ν) := by
  -- For fixed signs, the section norms depend measurably on the row coefficients.
  have hsec (r : ι → ℤˣ) : Measurable fun ε : ι → 𝕜 ↦
      eLpNorm (fun ω : κ → 𝕜 ↦ ∑ i, r i • ∑ j, (ε i * ω j) • y (i, j)) s
        (Measure.pi fun _ ↦ ν) := by
    have hc : Continuous fun z : (ι → 𝕜) × (κ → 𝕜) ↦
        ∑ i, r i • ∑ j, (z.1 i * z.2 j) • y (i, j) := by fun_prop
    -- The section seminorm of a function is that of its pointwise extended norm.
    convert hc.eNorm.measurable.eLpNorm_prod_right (p := s) (ν := Measure.pi fun _ ↦ ν)
      using 2 with ε
    exact (eLpNorm_eNorm _ (Continuous.aestronglyMeasurable (by fun_prop))).symm
  -- There are only finitely many sign vectors, so the section norms are jointly measurable.
  have hjoint : Measurable fun q : (ι → 𝕜) × (ι → ℤˣ) ↦
      eLpNorm (fun ω : κ → 𝕜 ↦ ∑ i, q.2 i • ∑ j, (q.1 i * ω j) • y (i, j)) s
        (Measure.pi fun _ ↦ ν) :=
    measurable_from_prod_countable_left hsec
  simp only [rademacherELpNorm_def]
  exact (hjoint.eLpNorm_prod_right (p := s) (ν := uniformOn Set.univ)).aestronglyMeasurable

end RowNorms

section RowSigns

open ProbabilityTheory TauCeti

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [Fintype κ] {ν : Measure 𝕜} [SigmaFinite ν] [ν.IsNegInvariant] {s : ℝ≥0∞}

/-- **Row randomization of double random sums.** For a law invariant under negation, the double
random norm of an array is the `Lˢ` norm, over the row coefficients `ε`, of the norms of the rows
`∑ j, (εᵢ ωⱼ) • y (i, j)` randomized by independent fair real signs. This holds at every exponent,
including infinity. -/
theorem doubleNorm_eq_eLpNorm_rademacherELpNorm (y : ι × κ → E) :
    doubleNorm ν s y = eLpNorm (fun ε : ι → 𝕜 ↦ rademacherELpNorm
      (fun i (ω : κ → 𝕜) ↦ ∑ j, (ε i * ω j) • y (i, j)) s (Measure.pi fun _ ↦ ν)) s
      (Measure.pi fun _ ↦ ν) := by
  set P₁ := Measure.pi fun _ : ι ↦ ν
  set P₂ := Measure.pi fun _ : κ ↦ ν
  set U := (uniformOn Set.univ : Measure (ι → ℤˣ))
  -- The double random sum, and the `Lˢ` norm `G` of its section at fixed row coefficients.
  set S : (ι → 𝕜) × (κ → 𝕜) → E := fun z ↦ ∑ i, ∑ j, (z.1 i * z.2 j) • y (i, j)
  obtain ⟨G, hGdef⟩ : ∃ G : (ι → 𝕜) → ℝ≥0∞, G = fun ε ↦ eLpNorm (fun ω ↦ S (ε, ω)) s P₂ :=
    ⟨_, rfl⟩
  have hG : AEStronglyMeasurable G P₁ :=
    hGdef ▸ (stronglyMeasurable_sum_sum_mul_smul y).aestronglyMeasurable.eLpNorm_prod_right
  have hGsnd : AEStronglyMeasurable (fun z : (ι → ℤˣ) × (ι → 𝕜) ↦ G z.2) (U.prod P₁) :=
    hG.comp_measurePreserving measurePreserving_snd
  -- Acting by a sign vector on the row coefficients preserves the product with the sign cube.
  have hskew : MeasurePreserving (fun z : (ι → ℤˣ) × (ι → 𝕜) ↦ (z.1, fun i ↦ z.1 i • z.2 i))
      (U.prod P₁) (U.prod P₁) :=
    (MeasurePreserving.id U).skew_product measurable_units_smul_pi
      (.of_forall fun r ↦ (measurePreserving_units_smul_pi (fun _ ↦ ν) r).map_eq)
  have hGσ : AEStronglyMeasurable (fun z : (ι → ℤˣ) × (ι → 𝕜) ↦ G fun i ↦ z.1 i • z.2 i)
      (U.prod P₁) :=
    hGsnd.comp_measurePreserving hskew
  -- A randomized row norm is the sign-cube norm of `G` at the sign-flipped row coefficients.
  have hrad (ε : ι → 𝕜) : rademacherELpNorm
      (fun i (ω : κ → 𝕜) ↦ ∑ j, (ε i * ω j) • y (i, j)) s P₂ =
        eLpNorm (fun r : ι → ℤˣ ↦ G fun i ↦ r i • ε i) s U := by
    rw [rademacherELpNorm_def, hGdef]
    congr 1
    funext r
    congr 1
    funext ω
    simp only [S, Finset.smul_sum, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul,
      smul_eq_mul, mul_assoc]
  simp_rw [hrad]
  calc doubleNorm ν s y = eLpNorm G s P₁ := by
        rw [hGdef, doubleNorm_def]
        exact TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm
          (stronglyMeasurable_sum_sum_mul_smul (𝕜 := 𝕜) y).aestronglyMeasurable
    _ = eLpNorm (fun z : (ι → ℤˣ) × (ι → 𝕜) ↦ G z.2) s (U.prod P₁) :=
        (eLpNorm_comp_measurePreserving hG measurePreserving_snd).symm
    _ = eLpNorm (fun z : (ι → ℤˣ) × (ι → 𝕜) ↦ G fun i ↦ z.1 i • z.2 i) s (U.prod P₁) :=
        (eLpNorm_comp_measurePreserving hGsnd hskew).symm
    _ = _ := TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm_left hGσ

end RowSigns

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
