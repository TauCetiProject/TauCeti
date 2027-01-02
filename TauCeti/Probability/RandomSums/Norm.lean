/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import TauCeti.MeasureTheory.Function.Lp.Basic
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Moments of finite sums with a common coefficient law

`MeasureTheory.Measure.lawNorm ν s x` is the extended Lˢ norm of a finite linear combination with
independent coefficients of law `ν`. The product model makes sense for arbitrary laws, including
laws without finite moments. It provides the random norm used in type and cotype tests. If `ν` is a
finite measure, then a finite scalar moment makes the random norm of every finite tuple finite
(`MeasureTheory.MemLp.lawNorm_ne_top`), while an infinite scalar moment makes the random norm of
every nonzero tuple infinite (`MeasureTheory.Measure.lawNorm_eq_top`). For an a.e. strongly
measurable probability law, a tuple supported at one coordinate has the scalar moment times the norm
of its vector (`MeasureTheory.AEStronglyMeasurable.lawNorm_single`). A tuple of multiples of one
vector has the random norm of its scalar coefficients times the norm of that vector
(`MeasureTheory.Measure.lawNorm_smul_const`). Keeping the entries of one fiber of a map and
replacing the others by zero leaves the random sum over that fiber
(`MeasureTheory.Measure.lawNorm_ite_eq_eLpNorm_sum_fiber`). If the scalar moment of some nonzero
order vanishes, then the random norm of every tuple vanishes at every exponent
(`MeasureTheory.Measure.lawNorm_eq_zero_of_eLpNorm_eq_zero`). A measure-preserving change of
coefficients that acts on the vectors in the same way preserves the random norm
(`MeasureTheory.MeasurePreserving.lawNorm_eq_of_smul`). In particular, pushing a real coefficient
law into the scalar field of a real or complex space leaves the random norm unchanged
(`MeasureTheory.Measure.lawNorm_map_ofReal`).

The definition and its basic API adapt an earlier formalization by Emiel Lorist in Tau Ceti pull
request 61691.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §§6.2 and 7.1.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace MeasureTheory.Measure

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
  {ι : Type*} [Fintype ι] {ν : Measure 𝕜} {s t : ℝ≥0∞}

section

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The extended Lˢ norm of a finite sum with independent coefficients of law `ν`. -/
def lawNorm (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) : ℝ≥0∞ :=
  eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν)

/-- The product-measure formula for the random norm. -/
theorem lawNorm_def (ν : Measure 𝕜) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s
      (Measure.pi fun _ : ι ↦ ν) := (rfl)

/-- The random norm of a weighted tuple is the norm of the random sum with the weights as
coefficients of the summands `z i • x i`. -/
theorem lawNorm_smul_eq_eLpNorm_sum_smul (a : ι → 𝕜) (x : ι → E) :
    lawNorm ν s (a • x) = eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, a i • z i • x i) s
      (Measure.pi fun _ : ι ↦ ν) := by
  simp only [lawNorm_def, Pi.smul_apply', smul_comm (a _)]

/-- Keeping the entries of one fiber of a map `σ : ι → κ` and replacing the others by zero
leaves the random sum over that fiber. -/
theorem lawNorm_ite_eq_eLpNorm_sum_fiber {κ : Type*} [DecidableEq κ] (σ : ι → κ) (y : ι → E)
    (j : κ) :
    lawNorm ν s (fun i ↦ if σ i = j then y i else 0) =
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i with σ i = j, z i • y i) s (Measure.pi fun _ ↦ ν) := by
  simp only [lawNorm_def, Finset.sum_filter, smul_ite_zero]

/-- If the scalar moment of some order `t ≠ 0` vanishes, then the coefficient law is concentrated
at zero, so every tuple has random norm zero at every exponent `s`. -/
theorem lawNorm_eq_zero_of_eLpNorm_eq_zero (ht : t ≠ 0) (h : eLpNorm id t ν = 0) (x : ι → E) :
    lawNorm ν s x = 0 := by
  rw [lawNorm_def]
  refine eLpNorm_eq_zero_of_ae_zero ?_
  filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ (eLpNorm_eq_zero_iff ht).1 h] with z hz
  simp_all

/-- The zero tuple has random norm zero at every exponent. -/
@[simp]
theorem lawNorm_zero : lawNorm ν s (0 : ι → E) = 0 := by
  simp [lawNorm_def]

/-- Scaling a tuple scales its random norm by the norm of the scalar. -/
@[simp]
theorem lawNorm_smul (c : 𝕜) (x : ι → E) :
    lawNorm ν s (c • x) = ‖c‖ₑ * lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
  exact eLpNorm_const_smul' c _ s _

/-- Negating a tuple preserves its random norm. -/
@[simp]
theorem lawNorm_neg (x : ι → E) : lawNorm ν s (-x) = lawNorm ν s x := by
  rw [← neg_one_smul 𝕜 x, lawNorm_smul, eNorm_neg, eNorm_one, one_mul]

/-- The random norm satisfies the triangle inequality at moments at least one. -/
theorem lawNorm_add_le (hs : 1 ≤ s) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ lawNorm ν s x + lawNorm ν s y := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le hs

/-- At every exponent the random norm satisfies the triangle inequality up to the factor
`ENNReal.LpAddConst s`, which is `2 ^ (1 / s - 1)` for `0 < s < 1` and one otherwise. -/
theorem lawNorm_add_le' (s : ℝ≥0∞) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ ENNReal.LpAddConst s * (lawNorm ν s x + lawNorm ν s y) := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le' s

/-- An empty sum has random norm zero. -/
@[simp]
theorem lawNorm_of_isEmpty [IsEmpty ι] (x : ι → E) : lawNorm ν s x = 0 := by
  simp [lawNorm_def]

/-- For an a.e. strongly measurable scalar law, every finite random sum is a.e. strongly measurable
for the product law. The scalar law need not be σ-finite. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.sum_smul_pi (hν : AEStronglyMeasurable id ν)
    (x : ι → E) :
    AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) (Measure.pi fun _ : ι ↦ ν) := by
  refine ⟨fun z ↦ ∑ i, hν.mk id (z i) • x i, ?_, ?_⟩
  · exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hν.stronglyMeasurable_mk.comp_measurable (measurable_pi_apply i)).smul_const (x i)
  · filter_upwards [Measure.ae_pi_of_ae fun _ : ι ↦ hν.ae_eq_mk] with z hz
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (· • x i) (hz i)

/-- The random norm at exponent zero vanishes. -/
@[simp]
theorem lawNorm_exponent_zero [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜] (x : ι → E) :
    lawNorm ν 0 x = 0 := by
  rw [lawNorm_def, eLpNorm_exponent_zero (aestronglyMeasurable_id.sum_smul_pi x)]

/-- A tuple supported at a coordinate whose evaluation map preserves the coefficient law has random
norm equal to the scalar moment times the norm of its vector. -/
private theorem lawNorm_eq_of_measurePreserving_eval (hν : AEStronglyMeasurable id ν) {i : ι}
    (hi : MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι ↦ ν) ν) {x : ι → E}
    (hx : ∀ j ≠ i, x j = 0) : lawNorm ν s x = eLpNorm id s ν * ‖x i‖ₑ := by
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_quasiMeasurePreserving hi.quasiMeasurePreserving
  have hsum (z : ι → 𝕜) : ∑ j, z j • x j = z i • x i :=
    Fintype.sum_eq_single i fun j hj ↦ by rw [hx j hj, smul_zero]
  -- Pass to the separation quotient of `E`, a normed space, without changing any norm.
  calc lawNorm ν s x = eLpNorm (fun z : ι → 𝕜 ↦ z i • SeparationQuotient.mk (x i)) s
          (Measure.pi fun _ : ι ↦ ν) := by
        simp only [lawNorm_def, hsum]
        exact eLpNorm_congr_eNorm_ae (hm.smul_const _) (hm.smul_const _)
          (.of_forall fun z ↦ by simp [← ofReal_norm, norm_smul])
    _ = eLpNorm (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) * ‖x i‖ₑ := by
        rw [hm.eLpNorm_smul_const, ← ofReal_norm (SeparationQuotient.mk (x i)),
          SeparationQuotient.norm_mk, ofReal_norm]
    _ = eLpNorm id s ν * ‖x i‖ₑ := by
        congr 1
        exact eLpNorm_comp_measurePreserving hν hi

/-- For an a.e. strongly measurable probability law on the scalars, a tuple supported at one
coordinate has random norm equal to the scalar moment times the norm of its vector. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_single [DecidableEq ι]
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) (i : ι) (x : E) :
    lawNorm ν s (Pi.single i x) = eLpNorm id s ν * ‖x‖ₑ := by
  rw [lawNorm_eq_of_measurePreserving_eval hν (measurePreserving_eval (fun _ : ι ↦ ν) i)
    fun j hj ↦ Pi.single_eq_of_ne (M := fun _ ↦ E) hj x, Pi.single_eq_same]

/-- Over an index type with at most one element, the random norm is the scalar moment
times the norm of the vector at any coordinate, for every a.e. strongly measurable scalar law. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_of_subsingleton [Subsingleton ι]
    (hν : AEStronglyMeasurable id ν) (i : ι) (x : ι → E) :
    lawNorm ν s x = eLpNorm id s ν * ‖x i‖ₑ := by
  let : Unique ι := uniqueOfSubsingleton i
  -- `measurePreserving_funUnique` builds the product over the `Fintype ι` coming from `Unique ι`;
  -- `convert` identifies it with the ambient `Fintype ι` instance.
  have hi : MeasurePreserving (Function.eval i) (Measure.pi fun _ : ι ↦ ν) ν := by
    convert measurePreserving_funUnique ν ι
    funext z
    simp [Subsingleton.elim default i]
  exact lawNorm_eq_of_measurePreserving_eval hν hi fun j hj ↦ (hj (Subsingleton.elim j i)).elim

/-- At every moment at least one, including infinity, the random norm of a tuple is at most the
scalar moment of the coefficient law times the sum of the norms of the vectors. The law is an
a.e. strongly measurable probability law; neither symmetry nor finiteness of the scalar moment is
assumed. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_le_eLpNorm_mul_sum_eNorm
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) (hs : 1 ≤ s) (x : ι → E) :
    lawNorm ν s x ≤ eLpNorm id s ν * ∑ i, ‖x i‖ₑ := by
  classical
  calc
    lawNorm ν s x = lawNorm ν s (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
    _ ≤ ∑ i, lawNorm ν s (Pi.single i (x i)) :=
      Finset.le_sum_of_subadditive _ lawNorm_zero.le (lawNorm_add_le hs) _ _
    _ = _ := by simp_rw [hν.lawNorm_single, Finset.mul_sum]

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Increasing the moment exponent increases the random norm on a probability space. -/
theorem lawNorm_mono_exponent [IsProbabilityMeasure ν] (hst : s ≤ t) (x : ι → E) :
    lawNorm ν s x ≤ lawNorm ν t x :=
  eLpNorm_le_eLpNorm_of_exponent_le hst

/-- For a finite measure `ν`, a finite scalar moment makes every finite synthesis map belong
to Lˢ. -/
theorem _root_.MeasureTheory.MemLp.sum_smul_pi [IsFiniteMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  refine memLp_finsetSum Finset.univ (f := fun i (z : ι → 𝕜) ↦ z i • x i) ?_
  intro i _
  have hi : MemLp (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) :=
    TauCeti.memLp_comp_eval (fun _ : ι ↦ ν) (fun _ _ ↦ inferInstance) hν
  exact hi.smul (memLp_top_const (x i))

/-- For a finite measure `ν`, a finite scalar moment `MemLp id s ν` makes the random norm of every
finite tuple finite, including at `s = ∞` for bounded laws. -/
theorem _root_.MeasureTheory.MemLp.lawNorm_ne_top [IsFiniteMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    lawNorm ν s x ≠ ∞ :=
  (hν.sum_smul_pi x).eLpNorm_ne_top

/-- For a finite measure `ν` with infinite scalar moment of order `s`, the random norm of order `s`
of every nonzero tuple is infinite. The measure is otherwise arbitrary: it need not be symmetric,
and `id` need not be a.e. strongly measurable. -/
theorem lawNorm_eq_top [IsFiniteMeasure ν] (hν : eLpNorm id s ν = ∞) {x : ι → E}
    (hx : x ≠ 0) : lawNorm ν s x = ∞ := by
  classical
  have : NeZero ν := ⟨fun h ↦ by simp [h] at hν⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  by_contra hfin
  have hsum : MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν) :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (lt_top_iff_ne_top.2 hfin)
  -- Almost every section in the coordinate `j` has finite moment, and it is a translate of
  -- `a ↦ a • x j`.
  obtain ⟨z, hz⟩ := (TauCeti.ae_memLp_pi_update (fun _ : ι ↦ ν) j hsum).exists
  have hsec : MemLp (fun a : 𝕜 ↦ a • x j) s ν := by
    convert hz.sub (memLp_const (∑ i ∈ Finset.univ.erase j, z i • x i)) using 1
    funext a
    rw [Pi.sub_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self,
      Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
      add_sub_cancel_right]
  exact ((memLp_smul_const_iff (f := id) hj).1 hsec).eLpNorm_ne_top hν

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- Random sums of multiples of a single vector: the random norm of `(aᵢ • v)ᵢ` is the random
norm of the scalar tuple `a` times the norm of `v`, for every coefficient law and moment. -/
@[simp]
theorem lawNorm_smul_const (a : ι → 𝕜) (v : E) :
    lawNorm ν s (fun i ↦ a i • v) = lawNorm ν s a * ‖v‖ₑ := by
  have hsum : (fun z : ι → 𝕜 ↦ ∑ i, z i • a i • v) = fun z ↦ (∑ i, z i • a i) • v := by
    funext z
    simp [Finset.sum_smul, smul_smul]
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ ∑ i, z i • a i) (Measure.pi fun _ : ι ↦ ν) :=
    (by fun_prop : StronglyMeasurable _).aestronglyMeasurable
  rw [lawNorm_def, lawNorm_def, hsum, hm.eLpNorm_smul_const v s]

/-- A measure-preserving change of coefficients preserves every random norm when the
new coefficients act on the vectors in the same way as the original ones. -/
theorem _root_.MeasureTheory.MeasurePreserving.lawNorm_eq_of_smul
    {𝕜 𝕜' E : Type*} [NormedField 𝕜] [NormedField 𝕜'] [MeasurableSpace 𝕜]
    [MeasurableSpace 𝕜'] [OpensMeasurableSpace 𝕜'] [SecondCountableTopology 𝕜']
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace 𝕜' E]
    {μ : Measure 𝕜} {ν : Measure 𝕜'} [SigmaFinite ν] {e : 𝕜 → 𝕜'}
    (he : MeasurePreserving e μ ν) (h : ∀ a (v : E), e a • v = a • v) (s : ℝ≥0∞) (x : ι → E) :
    lawNorm ν s x = lawNorm μ s x := by
  have hm : Continuous (fun z : ι → 𝕜' ↦ ∑ i, z i • x i) := by fun_prop
  have hp := measurePreserving_pi (fun _ : ι ↦ μ) (fun _ ↦ ν) (f := fun _ ↦ e) fun _ ↦ he
  rw [lawNorm_def, lawNorm_def, ← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hp]
  simp only [Function.comp_def, h]

/-- Pushing a real coefficient law into the scalar field of a real or complex seminormed
space does not change the random norm of a tuple. -/
@[simp]
theorem lawNorm_map_ofReal {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (μ : Measure ℝ) [SigmaFinite μ] (x : ι → E) :
    (μ.map (RCLike.ofReal : ℝ → 𝕜)).lawNorm s x = μ.lawNorm s x := by
  have hm : Measurable (RCLike.ofReal : ℝ → 𝕜) := RCLike.continuous_ofReal.measurable
  have : SigmaFinite (μ.map (RCLike.ofReal : ℝ → 𝕜)) :=
    (RCLike.ofRealLI : ℝ →ₗᵢ[ℝ] 𝕜).isometry.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  exact (hm.measurePreserving μ).lawNorm_eq_of_smul
    (fun a v ↦ (RCLike.real_smul_eq_coe_smul (K := 𝕜) a v).symm) s x

end MeasureTheory.Measure
