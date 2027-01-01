/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomSums.Norm
public import TauCeti.Probability.Independence.Biorthogonal
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.Norm.Double
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.Fintype.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# Pairing finite random sums

Biorthogonal scalar coordinates recover the diagonal pairing of vector and dual-vector
tuples. Hölder's inequality bounds this pairing by the two conjugate random moments,
including the exponents one and infinity. For independent centered coefficients with
second absolute moment one, the dual sum uses conjugated coefficients. Its coefficient
law is the conjugate pushforward of the primal law. The same change of law conjugates the products
of row and column coefficients in a double random sum
(`MeasureTheory.Measure.doubleNorm_map_star`), and independent coordinates that are their own
biorthogonal tests keep this property at the conjugate exponent under it
(`TauCeti.BiorthogonalAt.map_star`).

Independent coordinates with a common unit probability law, such as real signs or uniform
complex phases, are their own biorthogonal tests at every exponent, including both endpoints
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`). Independent coordinates with a common
standard Gaussian law are their own tests for `1 < p < ∞`
(`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`); at either endpoint one of
the two exponents is infinite, and a Gaussian coordinate is not essentially bounded.

Products of independent coordinates with a common unit law over distinct finite sets of indices
are also their own tests at every exponent
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_finsetProd`), in particular the products
`∏ j, z (j, i j)` of one coordinate from each of finitely many families
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_prod_apply`).

For `1 ≤ p` and a Banach target, the finite coordinate operator
`TauCeti.finiteCoordinateOperator` with such unit probability law coordinates as their own
tests is a bounded projection onto the finite coefficient sums, the Rademacher projection over
the reals; `TauCeti.BiorthogonalAt.integral_toLp_mul_conj` supplies its biorthogonality
hypothesis.

The bound holds more generally for the diagonal pairing `∑ i, fᵢ (xᵢ)` of a tuple of operators with
a tuple of vectors: test the sum against a norming functional and pair the composed functionals.
For a centered unimodular law the operator side is at most the supremum of the norms
`‖∑ i, aᵢ • fᵢ‖` over unimodular coefficients
(`MeasureTheory.Measure.enorm_sum_apply_le_mul_lawNorm`).

These estimates give dual cotype from primal type without assuming completeness or
norm attainment by the dual functionals.

A unit probability law is invariant under conjugation, so for it the dual side carries the same
law (`MeasureTheory.Measure.IsUnitLaw.enorm_sum_apply_le_lawNorm_mul`). For uniform phases this
is the Steinhaus form `|∑ᵢ fᵢ (xᵢ)| ≤ steinhausMoment q f * steinhausMoment p x`
(`TauCeti.norm_sum_apply_le_steinhausMoment_mul`), the phase analogue of
`TauCeti.norm_sum_apply_le_rademacherMoment_mul`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, p. 56, dual cotype inequality.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti.BiorthogonalAt

variable {Ω ι 𝕜 E : Type*} [MeasurableSpace Ω] [Fintype ι] [RCLike 𝕜]
  {μ : Measure Ω} {a b : ι → Ω → 𝕜} {r : ℝ≥0∞} [Fact (1 ≤ r)]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Integrating two finite sums against biorthogonal scalar coordinates recovers their
diagonal dual pairing. The dual sum uses conjugated tests. -/
theorem integral_sum_apply (h : BiorthogonalAt a b r μ)
    (f : ι → StrongDual 𝕜 E) (x : ι → E) :
    (∫ ω, (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) ∂μ) = ∑ i, f i (x i) := by
  classical
  have hint (j i : ι) : Integrable
      (fun ω ↦ (a i ω * conj (b j ω)) * f j (x i)) μ :=
    ((h.memLp_left i).integrable_mul (h.memLp_right j).star).mul_const _
  have hexpand (ω : Ω) :
      (∑ j, conj (b j ω) • f j) (∑ i, a i ω • x i) =
        ∑ j, ∑ i, (a i ω * conj (b j ω)) * f j (x i) := by
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [integral_congr_ae (.of_forall hexpand),
    integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hint j i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hint j i]
  simp_rw [integral_mul_const, h.integral_mul_conj]
  simp

end Seminormed

variable {F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Hölder's inequality for the diagonal pairing of a tuple of operators with a tuple of vectors,
by biorthogonal random coordinates, including the moment exponents one and infinity. -/
theorem enorm_sum_apply_le (h : BiorthogonalAt a b r μ)
    (f : ι → E →L[𝕜] F) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤
      eLpNorm (fun ω ↦ ∑ i, conj (b i ω) • f i) r.conjExponent μ *
        eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r μ := by
  -- Test the sum against a norming functional `φ` and pair the functionals `φ ∘ fᵢ`.
  obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' 𝕜 (∑ i, f i (x i))
  calc
    ‖∑ i, f i (x i)‖ₑ = ‖∑ i, (φ ∘L f i) (x i)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      simp only [ContinuousLinearMap.comp_apply, ← map_sum, hφx, RCLike.norm_ofReal, abs_norm]
    _ ≤ eLpNorm (fun ω ↦ ∑ i, conj (b i ω) • (φ ∘L f i)) r.conjExponent μ *
          eLpNorm (fun ω ↦ ∑ i, a i ω • x i) r μ := by
      rw [← h.integral_sum_apply _ x]
      exact TauCeti.enorm_integral_clm_apply_le
    _ ≤ _ := by
      gcongr
      refine eLpNorm_mono_eNorm_ae (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
        (h.memLp_right i).star.aestronglyMeasurable.smul_const _) (.of_forall fun ω ↦ ?_)
      have heq : ∑ i, conj (b i ω) • (φ ∘L f i) = φ ∘L ∑ i, conj (b i ω) • f i := by
        ext v
        simp
      rw [heq, ← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal <|
        (φ.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)

omit [Fact (1 ≤ r)] in
/-- If the coordinates with σ-finite laws `ν i` on a finite product are their own biorthogonal tests
at `r`, then the coordinates with the conjugate laws are their own tests at the conjugate
exponent. -/
theorem map_star {ν : ι → Measure 𝕜} [∀ i, SigmaFinite (ν i)] {s : ℝ≥0∞} [r.HolderConjugate s]
    (h : BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) r (Measure.pi ν)) :
    BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) s
      (Measure.pi fun i ↦ (ν i).map star) := by
  have : s.HolderConjugate r := (inferInstance : r.HolderConjugate s).symm
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have (i : ι) : SigmaFinite ((ν i).map star) :=
    (MeasurableEquiv.ofInvolutive star star_involutive hstar).sigmaFinite_map
  have hφ : MeasurePreserving (fun (z : ι → 𝕜) (i : ι) ↦ star (z i)) (Measure.pi ν)
      (Measure.pi fun i ↦ (ν i).map star) :=
    measurePreserving_pi _ _ fun i ↦ hstar.measurePreserving (ν i)
  have hmem {t : ℝ≥0∞} (i : ι) (hi : MemLp (fun z : ι → 𝕜 ↦ z i) t (Measure.pi ν)) :
      MemLp (fun z : ι → 𝕜 ↦ z i) t (Measure.pi fun i ↦ (ν i).map star) := by
    rw [← hφ.map_eq]
    exact (memLp_map_measure_iff (continuous_apply i).aestronglyMeasurable hφ.aemeasurable).2
      hi.star
  have hint (i j : ι) : ∫ z : ι → 𝕜, z i * conj (z j) ∂(Measure.pi fun i ↦ (ν i).map star) =
      ∫ z : ι → 𝕜, z j * conj (z i) ∂(Measure.pi ν) := by
    have hcont : Continuous fun z : ι → 𝕜 ↦ z i * conj (z j) :=
      (continuous_apply i).mul (RCLike.continuous_conj.comp (continuous_apply j))
    rw [← hφ.map_eq, integral_map hφ.aemeasurable hcont.aestronglyMeasurable]
    simp [mul_comm]
  refine ⟨fun i ↦ hmem i ?_, fun i ↦ hmem i ?_, fun i ↦ (hint i i).trans
    (h.integral_mul_conj_self i), fun i j hij ↦ (hint i j).trans
    (h.integral_mul_conj_of_ne hij.symm)⟩
  · simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)] using h.memLp_right i
  · simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := s) (q := r)] using h.memLp_left i

end TauCeti.BiorthogonalAt

namespace MeasureTheory.Measure

variable {ι 𝕜 E F : Type*} [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ν : Measure 𝕜} {r s : ℝ≥0∞}

variable (ν) in
/-- A random sum with the conjugate pushforward law is a sum of conjugated independent
coefficients with the original σ-finite law, at every moment. -/
theorem lawNorm_map_star [SigmaFinite ν] (x : ι → F) :
    lawNorm (ν.map star) s x =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, conj (z i) • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  have : SigmaFinite (ν.map star) :=
    (MeasurableEquiv.ofInvolutive star star_involutive
      (continuous_star.measurable : Measurable (star : 𝕜 → 𝕜))).sigmaFinite_map
  have hm : Measurable (fun z : ι → 𝕜 ↦ fun i ↦ star (z i)) := by fun_prop
  have hsum : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  rw [lawNorm_def, ← Measure.pi_map_pi
    (fun _ : ι ↦ (continuous_star.measurable : Measurable (star : 𝕜 → 𝕜)).aemeasurable)]
  simpa only [Function.comp_def, RCLike.star_def] using
    eLpNorm_map_measure hsum.aestronglyMeasurable hm.aemeasurable

variable (ν) in
/-- A double random sum with the conjugate pushforward law is a sum of conjugated products of row
and column coefficients with the original σ-finite law, at every moment. -/
theorem doubleNorm_map_star {κ : Type*} [Fintype κ] [SigmaFinite ν] (x : ι × κ → F) :
    doubleNorm (ν.map star) s x =
      eLpNorm (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, conj (z.1 ij.1 * z.2 ij.2) • x ij) s
        ((Measure.pi fun _ ↦ ν).prod (Measure.pi fun _ ↦ ν)) := by
  have hstar : Measurable (star : 𝕜 → 𝕜) := continuous_star.measurable
  have : SigmaFinite (ν.map star) :=
    (MeasurableEquiv.ofInvolutive star star_involutive hstar).sigmaFinite_map
  have hι : Measurable (fun z : ι → 𝕜 ↦ fun i ↦ star (z i)) := by fun_prop
  have hκ : Measurable (fun z : κ → 𝕜 ↦ fun i ↦ star (z i)) := by fun_prop
  have hsum : Continuous
      (fun z : (ι → 𝕜) × (κ → 𝕜) ↦ ∑ ij, (z.1 ij.1 * z.2 ij.2) • x ij) := by fun_prop
  rw [doubleNorm_eq_eLpNorm_sum, ← Measure.pi_map_pi (fun _ : ι ↦ hstar.aemeasurable),
    ← Measure.pi_map_pi (fun _ : κ ↦ hstar.aemeasurable), Measure.map_prod_map _ _ hι hκ,
    eLpNorm_map_measure hsum.aestronglyMeasurable (hι.prodMap hκ).aemeasurable]
  simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, RCLike.star_def, map_mul]

variable [IsProbabilityMeasure ν]

/-- Centered independent coefficients of second absolute moment one bound the diagonal pairing
of a tuple of operators with a tuple of vectors by their random norms at conjugate moments.
Conjugation of the coefficient law is required on the operator side unless the law is
conjugation invariant. -/
theorem _root_.MeasureTheory.MemLp.enorm_sum_apply_le_lawNorm_mul [r.HolderConjugate s]
    (hr : MemLp id r ν) (hs : MemLp id s ν)
    (hmean : ∫ z, z ∂ν = 0) (hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (f : ι → E →L[𝕜] F) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm (ν.map star) s f * lawNorm ν r x := by
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  have hind : iIndepFun (fun i (z : ι → 𝕜) ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (X := fun _ (z : 𝕜) ↦ z) fun _ ↦ aemeasurable_id
  have hb : TauCeti.BiorthogonalAt (fun i (z : ι → 𝕜) ↦ z i)
      (fun i (z : ι → 𝕜) ↦ z i) r (Measure.pi fun _ : ι ↦ ν) :=
    Pairwise.biorthogonalAt_self_of_hasLaw (fun _ _ hij ↦ hind.indepFun hij)
      (fun i ↦ (measurePreserving_eval _ i).hasLaw) hr
      (by rwa [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)]) hmean hsecond
  rw [lawNorm_map_star ν, lawNorm_def]
  simpa only [ENNReal.HolderConjugate.conjExponent_eq (p := r) (q := s)] using
    hb.enorm_sum_apply_le f x

/-- For a unit probability law, such as independent real signs or uniform complex phases, the
diagonal pairing of a tuple of operators with a tuple of vectors is bounded by the product of
their random norms at conjugate exponents, both taken with that law. -/
theorem IsUnitLaw.enorm_sum_apply_le_lawNorm_mul [r.HolderConjugate s] (hν : IsUnitLaw ν)
    (f : ι → E →L[𝕜] F) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ lawNorm ν s f * lawNorm ν r x := by
  simpa only [hν.map_star_eq] using (hν.memLp_id r).enorm_sum_apply_le_lawNorm_mul
    (hν.memLp_id s) hν.integral_id hν.integral_norm_sq f x

/-- If all combinations of the operators `fᵢ` with coefficients of norm one have norm at most
`B`, then `‖∑ i, fᵢ xᵢ‖` is at most `B` times the random norm of the vectors `xᵢ`, for a
centered unimodular probability law and every moment `1 ≤ r`, including infinity. -/
theorem enorm_sum_apply_le_mul_lawNorm (hν : ∀ᵐ z ∂ν, ‖z‖ = 1) (hmean : ∫ z, z ∂ν = 0)
    (hr : 1 ≤ r) {B : ℝ≥0∞} {f : ι → E →L[𝕜] F}
    (hf : ∀ a : ι → 𝕜, (∀ i, ‖a i‖ = 1) → ‖∑ i, a i • f i‖ₑ ≤ B) (x : ι → E) :
    ‖∑ i, f i (x i)‖ₑ ≤ B * lawNorm ν r x := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  have hL (t : ℝ≥0∞) : MemLp id t ν :=
    .of_bound (by fun_prop) 1 (hν.mono fun _ hz ↦ hz.le)
  have hsecond : ∫ z, ‖z‖ ^ 2 ∂ν = 1 := by
    rw [integral_congr_ae (hν.mono fun z hz ↦ show ‖z‖ ^ 2 = 1 by rw [hz, one_pow])]
    simp
  refine ((hL r).enorm_sum_apply_le_lawNorm_mul (hL r.conjExponent) hmean hsecond f x).trans ?_
  gcongr
  rw [lawNorm_map_star]
  have hcont : Continuous fun z : ι → 𝕜 ↦ ∑ i, conj (z i) • f i :=
    continuous_finsetSum _ fun i _ ↦ (show Continuous fun z : ι → 𝕜 ↦ conj (z i) from
      RCLike.continuous_conj.comp (continuous_apply i)).smul continuous_const
  refine (eLpNorm_le_of_ae_eNorm_bound hcont.aestronglyMeasurable (C := B) ?_).trans_eq (by simp)
  filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ hν] with z hz
  exact hf _ fun i ↦ by simp [hz i]

end MeasureTheory.Measure

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The diagonal dual pairing of two finite families is bounded by the product of their
Steinhaus moments at conjugate exponents. -/
theorem norm_sum_apply_le_steinhausMoment_mul {p q : ℝ} (hpq : p.HolderConjugate q) {n : ℕ}
    (f : Fin n → StrongDual ℂ E) (x : Fin n → E) :
    ‖∑ i, f i (x i)‖ ≤ steinhausMoment q f * steinhausMoment p x := by
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal q) := hpq.ennrealOfReal
  have h := Measure.isUnitLaw_phaseLaw.enorm_sum_apply_le_lawNorm_mul
    (r := .ofReal p) (s := .ofReal q) f x
  rw [Measure.lawNorm_phaseLaw, Measure.lawNorm_phaseLaw,
    ← ENNReal.ofReal_mul (steinhausMoment_nonneg _), ← ofReal_norm] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (steinhausMoment_nonneg _)
    (steinhausMoment_nonneg _))).1 h

end TauCeti

namespace MeasureTheory.Measure

/-! ### Standard coefficient laws -/

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure Ω} {ν : Measure 𝕜} {ξ : ι → Ω → 𝕜}

/-- Pairwise independent coordinates with a common unit probability law, such as independent
real signs or uniform complex phases, are their own biorthogonal tests at every exponent,
including both endpoints. -/
theorem IsUnitLaw.biorthogonalAt_self [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ) (p : ℝ≥0∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id p) (hν.memLp_id _) hν.integral_id
    hν.integral_norm_sq

/-- The coordinates of a finite product of a unit probability law are their own biorthogonal
tests at every exponent, including both endpoints. -/
theorem IsUnitLaw.biorthogonalAt_eval [Fintype ι] [IsProbabilityMeasure ν] (hν : IsUnitLaw ν)
    (p : ℝ≥0∞) : TauCeti.BiorthogonalAt (fun (i : ι) (z : ι → 𝕜) ↦ z i) (fun i z ↦ z i) p
      (Measure.pi fun _ ↦ ν) := by
  have hi := ν.isIndependentIdenticallyDistributed_eval_pi (ι := ι)
  exact hν.biorthogonalAt_self (fun _ _ hij ↦ hi.indepFun hij) hi.hasLaw p

/-- Pairwise independent coordinates with a common standard Gaussian law are their own
biorthogonal tests at every exponent strictly between one and infinity. At either endpoint one
of the two exponents is infinite, and a Gaussian coordinate is not essentially bounded. -/
theorem IsStandardGaussianLaw.biorthogonalAt_self (hν : IsStandardGaussianLaw ν)
    (hi : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) μ) (hξ : ∀ i, HasLaw (ξ i) ν μ)
    {p : ℝ≥0∞} (hp₁ : 1 < p) (hp : p ≠ ∞) :
    TauCeti.BiorthogonalAt ξ ξ p μ :=
  hi.biorthogonalAt_self_of_hasLaw hξ (hν.memLp_id hp)
    (hν.memLp_id (ENNReal.conjExponent_ne_top hp₁)) hν.integral_id hν.integral_norm_sq

/-- Products of independent coordinates with a common unit law over distinct finite sets of indices
are biorthogonal to themselves at every exponent. -/
theorem IsUnitLaw.biorthogonalAt_finsetProd {κ : Type*} {z : κ → Ω → 𝕜} {A : ι → Finset κ}
    (hν : IsUnitLaw ν) (hi : iIndepFun z μ) (hz : ∀ q, HasLaw (z q) ν μ)
    (hA : Function.Injective A) (p : ℝ≥0∞) :
    TauCeti.BiorthogonalAt (fun i ω ↦ ∏ q ∈ A i, z q ω) (fun i ω ↦ ∏ q ∈ A i, z q ω) p μ :=
  have := hi.isProbabilityMeasure
  have hmem (r : ℝ≥0∞) (q : κ) : MemLp (z q) r μ :=
    ((hz q).memLp hν.memLp_id_top).mono_exponent le_top
  have hsecond (q : κ) : ∫ ω, ‖z q ω‖ ^ 2 ∂μ = 1 :=
    have := (hz q).isProbabilityMeasure_iff.1 this
    ((hz q).integral_comp (f := fun z : 𝕜 ↦ ‖z‖ ^ 2) (by fun_prop)).trans hν.integral_norm_sq
  hi.biorthogonalAt_finsetProd (hmem p) (hmem _)
    (fun q ↦ (hz q).integral_eq.trans hν.integral_id) hsecond hA

/-- The products of one coordinate from each of finitely many families are biorthogonal to
themselves at every exponent, when all coordinates are independent with a common unit law. -/
theorem IsUnitLaw.biorthogonalAt_prod_apply {κ : Type*} [Fintype κ] {z : κ × ι → Ω → 𝕜}
    (hν : IsUnitLaw ν) (hi : iIndepFun z μ) (hz : ∀ q, HasLaw (z q) ν μ) (p : ℝ≥0∞) :
    TauCeti.BiorthogonalAt (fun (i : κ → ι) ω ↦ ∏ j, z (j, i j) ω)
      (fun i ω ↦ ∏ j, z (j, i j) ω) p μ := by
  simpa only [Function.prod_finsetGraph] using
    hν.biorthogonalAt_finsetProd hi hz Function.finsetGraph_injective p

end MeasureTheory.Measure
