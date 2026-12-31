/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Norm
public import TauCeti.Analysis.Fourier.BooleanCube.Observation
public import TauCeti.Probability.Distributions.Rademacher.Observation
public import TauCeti.Probability.RandomSums.FirstChaos.Truncation
public import TauCeti.Probability.RandomSums.Duality
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.Analysis.Normed.Module.RademacherSum.Projection
import TauCeti.Data.ENNReal.Mul

/-!
# Exact projection bounds for independent real signs

For any finite family of independent fair signs on a probability space, the norm of the
projection onto their vector-valued sums is exactly the least bound for the first-order
Rademacher projection on the uniform Boolean cube. The comparison includes both endpoints
and applies to signs that are only a.e. measurable.

The signs determine a uniform Boolean observation. Pulling back a cube function preserves
its norm and intertwines the two projections. In the other direction, conditioning on the
observation retains all singleton Walsh coefficients and can only decrease the input norm.
Thus a uniform estimate on cubes controls projections on arbitrary probability spaces,
including functions depending on more randomness than the signs.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.4, pp. 109–113.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal

variable {ι Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure Ω} {ξ : ι → Ω → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The singleton Walsh characters are their own biorthogonal tests on the uniform cube
at every exponent. -/
theorem ENNReal.biorthogonalAt_walsh_singleton [Finite ι] (s : ℝ≥0∞) :
    BiorthogonalAt (fun i : ι ↦ walsh {i}) (fun i ↦ walsh {i}) s (uniformOn Set.univ) := by
  let := Fintype.ofFinite ι
  have hw := measurePreserving_walsh_singleton (ι := ι)
  have hl (i : ι) : HasLaw (walsh {i}) rademacherMeasure (uniformOn Set.univ) :=
    ((measurePreserving_eval _ i).comp hw).hasLaw
  have hi := (iIndepFun_iff_hasLaw_pi_pi hl).mpr hw.hasLaw
  exact Measure.isUnitLaw_rademacherMeasure.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hl s

variable [Fintype ι]

/-- For signs read from a Boolean observation, the projection is the observed Walsh sum
with coefficients computed on the original probability space. -/
private theorem TauCeti.BiorthogonalAt.coeFn_truncation_of_ae_eq_walsh
    (h : BiorthogonalAt ξ ξ p μ)
    {r : Ω → (ι → ZMod 2)} (hr : ∀ᵐ ω ∂μ, ∀ i, ξ i ω = walsh {i} (r ω))
    {f : Lp E p μ} {g : Ω → E} (hf : ⇑f =ᵐ[μ] g) :
    ⇑(h.truncation E Finset.univ f : Lp E p μ) =ᵐ[μ]
      fun ω ↦ ∑ i, walsh {i} (r ω) • ∫ η, walsh {i} (r η) • g η ∂μ := by
  refine (h.coeFn_truncation Finset.univ f).trans ?_
  filter_upwards [hr] with ω hω
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hω i]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hr, hf] with η hη heq
  simp only [hη i, heq, conj_trivial]

variable [DecidableEq ι]

/-- On the uniform cube the projection onto the singleton Walsh characters agrees pointwise
with the first-order Rademacher projection. -/
@[simp] theorem MeasureTheory.Lp.truncation_walsh_singleton_apply
    (f : Lp E p (uniformOn (Set.univ : Set (ι → ZMod 2)))) (x : ι → ZMod 2) :
    (p.biorthogonalAt_walsh_singleton.truncation E Finset.univ f :
      Lp E p (uniformOn Set.univ)) x =
      rademacherProjection (⇑f) x := by
  have he := p.biorthogonalAt_walsh_singleton.coeFn_truncation_of_ae_eq_walsh
    (r := id) (.of_forall fun _ _ ↦ rfl) (f := f) ae_eq_rfl
  rw [ae_eq_top.mpr uniformOn_univ_singleton_ne_zero, Filter.eventuallyEq_top] at he
  rw [he, rademacherProjection_apply]
  simp only [walshCoeff_eq_integral, id_eq]

namespace ProbabilityTheory.iIndepFun

/-- The projection associated with any finite independent family of real signs has norm at
most `C` exactly when `C` bounds the Rademacher projection on the uniform Boolean cube.
The exponents one and infinity are included. -/
theorem eNorm_truncation_le_iff_rademacherProjection (hi : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) rademacherMeasure μ) {C : ℝ≥0∞} :
    ‖(Measure.isUnitLaw_rademacherMeasure.biorthogonalAt_self
      (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation E Finset.univ‖ₑ ≤ C ↔
      ∀ g : (ι → ZMod 2) → E, eLpNorm (rademacherProjection g) p (uniformOn Set.univ) ≤
        C * eLpNorm g p (uniformOn Set.univ) := by
  have h := Measure.isUnitLaw_rademacherMeasure.biorthogonalAt_self
    (fun _ _ hij ↦ hi.indepFun hij) hξ p
  have := hi.isProbabilityMeasure
  obtain ⟨r, hr, hsign⟩ := hi.exists_measurePreserving_walsh_singleton hξ
  rw [ContinuousLinearMap.opENorm_le_iff]
  constructor
  · intro hC g
    have hg : MemLp (g ∘ r) p μ := MemLp.of_discrete.comp_measurePreserving hr
    have he := h.coeFn_truncation_of_ae_eq_walsh hsign hg.coeFn_toLp
    have hpull : ⇑(h.truncation E Finset.univ (hg.toLp _) : Lp E p μ) =ᵐ[μ]
        rademacherProjection g ∘ r :=
      he.trans (.of_forall (hr.hasLaw.sum_walsh_smul_integral_comp_eq_rademacherProjection g))
    have hb := hC (hg.toLp _)
    rw [Lp.eNorm_toLp, ← Submodule.eNorm_coe, Lp.eNorm_def, eLpNorm_congr_ae hpull] at hb
    simp only [eLpNorm_comp_measurePreserving .of_discrete hr] at hb
    exact hb
  · intro hC f
    rw [← Submodule.eNorm_coe, Lp.eNorm_def,
      eLpNorm_congr_ae (h.coeFn_truncation_of_ae_eq_walsh hsign (f := f) ae_eq_rfl),
      Lp.eNorm_def]
    exact hr.eLpNorm_sum_walsh_smul_integral_le_of_rademacherProjection_bound Fact.out hC
      ((Lp.memLp f).integrable Fact.out)

/-- At finite exponents the projection norm bound is equivalently the inequality for
normalized power means of the pointwise norms on the Boolean cube. -/
theorem eNorm_truncation_le_iff_cubeNorm_rademacherProjection (hi : iIndepFun ξ μ)
    (hξ : ∀ i, HasLaw (ξ i) rademacherMeasure μ) (hp : p ≠ ∞) {C : ℝ≥0} :
    ‖(Measure.isUnitLaw_rademacherMeasure.biorthogonalAt_self
      (fun _ _ hij ↦ hi.indepFun hij) hξ p).truncation E Finset.univ‖ₑ ≤ C ↔
      ∀ g : (ι → ZMod 2) → E, cubeNorm p.toReal (fun x ↦ ‖rademacherProjection g x‖) ≤
        C * cubeNorm p.toReal (fun x ↦ ‖g x‖) := by
  have hp₀ := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [hi.eNorm_truncation_le_iff_rademacherProjection hξ]
  refine forall_congr' fun g ↦ ?_
  have hnorm (f : (ι → ZMod 2) → E) := eLpNorm_uniformOn_univ_eq_ofReal_cubeNorm hp₀ f
  simp only [ENNReal.ofReal_toReal hp] at hnorm
  rw [hnorm, hnorm, ENNReal.ofReal_le_coe_mul_ofReal_iff (cubeNorm_nonneg _ _)]

end ProbabilityTheory.iIndepFun

omit [Fact (1 ≤ p)] in
/-- Uniform boundedness of the sign projections in one interior exponent is equivalent to
a uniform Rademacher projection bound on Boolean cubes in any other interior exponent.
The signs for different dimensions can live on different probability spaces. -/
theorem TauCeti.iSup_eNorm_truncation_lt_top_iff_exists_uniform_rademacherProjection_bound
    {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)] {P : ∀ n, Measure (S n)}
    {X : ∀ n, Fin n → S n → ℝ} (hi : ∀ n, iIndepFun (X n) (P n))
    (hX : ∀ n i, HasLaw (X n i) rademacherMeasure (P n))
    {q : ℝ≥0∞} (hp : 1 < p) (hq : 1 < q) (hptop : p ≠ ∞) (hqtop : q ≠ ∞) :
    have : Fact (1 ≤ p) := ⟨hp.le⟩
    (⨆ n, ‖(Measure.isUnitLaw_rademacherMeasure.biorthogonalAt_self
      (fun _ _ hij ↦ (hi n).indepFun hij) (hX n) p).truncation E Finset.univ‖ₑ) < ∞ ↔
      ∃ C : ℝ≥0, ∀ (n : ℕ) (g : (Fin n → ZMod 2) → E),
        eLpNorm (rademacherProjection g) q (uniformOn Set.univ) ≤
          C * eLpNorm g q (uniformOn Set.univ) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  rw [← exists_uniform_rademacherProjection_bound_iff hp hq hptop hqtop]
  constructor
  · intro h
    obtain ⟨C, hC, -⟩ := ENNReal.lt_iff_exists_coe.mp h
    refine ⟨C, fun n ↦ ((hi n).eNorm_truncation_le_iff_rademacherProjection (hX n)).mp ?_⟩
    exact (le_iSup _ n).trans_eq hC
  · rintro ⟨C, hC⟩
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) (ENNReal.coe_lt_top (r := C))
    exact ((hi n).eNorm_truncation_le_iff_rademacherProjection (hX n)).mpr (hC n)
