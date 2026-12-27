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
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Moments of finite sums with a common coefficient law

`MeasureTheory.Measure.lawNorm ν s x` is the extended Lˢ norm of a finite linear combination with
independent coefficients of law `ν`. The product model makes sense for arbitrary laws, including
laws without finite moments. It provides the random norm used in type and cotype tests. A finite
scalar moment makes every finite-vector test finite (`MeasureTheory.MemLp.lawNorm_ne_top`), a tuple
supported at one coordinate has the scalar moment times the norm of its vector
(`MeasureTheory.AEStronglyMeasurable.lawNorm_single`), and a tuple of multiples of one vector has
the random norm of its scalar coefficients times the norm of that vector
(`MeasureTheory.Measure.lawNorm_smul_const`). Keeping the entries of one fiber of a map and
replacing the others by zero leaves the random sum over that fiber
(`MeasureTheory.Measure.lawNorm_ite_eq_eLpNorm_sum_fiber`). If the scalar moment of some nonzero
order vanishes, then the random norm of every tuple vanishes at every exponent
(`MeasureTheory.Measure.lawNorm_eq_zero_of_eLpNorm_eq_zero`). The random norm for a pushforward law
`μ.map f` is the `Lˢ` norm of the random sum with coefficients `f (ωᵢ)` over the product of `μ`
(`MeasureTheory.Measure.lawNorm_map`); in particular, pushing a real coefficient law into `ℂ` leaves
the random norm in a complex space unchanged (`MeasureTheory.Measure.lawNorm_map_ofReal`).
Replacing the coefficients `g (zᵢ)` by `h (zᵢ)` moves the `Lˢ` norm of a random sum by at most the
`Lˢ(ν)` distance of `g` and `h` times the `ℓ¹` norm of the vectors
(`MeasureTheory.eLpNorm_sum_comp_smul_le_add`).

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

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The zero tuple has random norm zero at every exponent. -/
@[simp]
theorem lawNorm_zero : lawNorm ν s (0 : ι → E) = 0 := by
  simp [lawNorm_def]

/-- Scaling a tuple scales its random norm by the norm of the scalar. -/
@[simp]
theorem lawNorm_smul (c : 𝕜) (x : ι → E) :
    lawNorm ν s (c • x) = ‖c‖ₑ * lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.smul_apply, smul_comm _ c, ← Finset.smul_sum]
  exact eLpNorm_const_smul c _ s _

/-- Negating a tuple preserves its random norm. -/
@[simp]
theorem lawNorm_neg (x : ι → E) : lawNorm ν s (-x) = lawNorm ν s x := by
  simp_rw [lawNorm_def, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  exact eLpNorm_neg _ s _

/-- The random norm satisfies the triangle inequality at moments at least one. -/
theorem lawNorm_add_le (hs : 1 ≤ s) (x y : ι → E) :
    lawNorm ν s (x + y) ≤ lawNorm ν s x + lawNorm ν s y := by
  simp_rw [lawNorm_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  exact eLpNorm_add_le hs

/-- An empty sum has random norm zero. -/
@[simp]
theorem lawNorm_of_isEmpty [IsEmpty ι] (x : ι → E) : lawNorm ν s x = 0 := by
  simp [lawNorm_def]

/-- Increasing the moment exponent increases the random norm on a probability space. -/
theorem lawNorm_mono_exponent [IsProbabilityMeasure ν] (hst : s ≤ t) (x : ι → E) :
    lawNorm ν s x ≤ lawNorm ν t x :=
  eLpNorm_le_eLpNorm_of_exponent_le hst

/-- A finite scalar moment makes every finite synthesis map belong to Lˢ. -/
theorem _root_.MeasureTheory.MemLp.sum_smul_pi [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    MemLp (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) s (Measure.pi fun _ : ι ↦ ν) := by
  refine memLp_finsetSum Finset.univ (f := fun i (z : ι → 𝕜) ↦ z i • x i) ?_
  intro i _
  have hi : MemLp (fun z : ι → 𝕜 ↦ z i) s (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_measurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i)
  exact hi.smul (memLp_top_const (x i))

/-- A finite scalar moment `MemLp id s ν` makes the random norm of every finite tuple finite,
including at `s = ∞` for bounded laws. -/
theorem _root_.MeasureTheory.MemLp.lawNorm_ne_top [IsProbabilityMeasure ν]
    (hν : MemLp id s ν) (x : ι → E) :
    lawNorm ν s x ≠ ∞ :=
  (hν.sum_smul_pi x).eLpNorm_ne_top

/-- For an a.e. strongly measurable scalar law, a tuple supported at one coordinate has random
norm equal to the scalar moment times the norm of its vector. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.lawNorm_single [DecidableEq ι]
    [IsProbabilityMeasure ν] (hν : AEStronglyMeasurable id ν) (i : ι) (x : E) :
    lawNorm ν s (Pi.single i x) = eLpNorm id s ν * ‖x‖ₑ := by
  rw [lawNorm_def]
  have heq : (fun z : ι → 𝕜 ↦ ∑ j, z j • Pi.single i x j) =
      fun z ↦ z i • x := by
    funext z
    simp [Pi.single_apply]
  rw [heq]
  have hm : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ z i) (Measure.pi fun _ : ι ↦ ν) :=
    hν.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : ι ↦ ν) i).quasiMeasurePreserving
  rw [hm.eLpNorm_smul_const x s]
  congr 1
  exact eLpNorm_comp_measurePreserving hν (measurePreserving_eval (fun _ : ι ↦ ν) i)

/-- Replacing the coefficients `g (zᵢ)` of a random sum by `h (zᵢ)` changes its `Lˢ` seminorm over
the product law by at most the `Lˢ(ν)` distance of `g` and `h` times the sum of the norms of the
vectors. -/
theorem _root_.MeasureTheory.eLpNorm_sum_comp_smul_le_add [IsProbabilityMeasure ν] (hs : 1 ≤ s)
    {g h : 𝕜 → 𝕜} (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν) (x : ι → E) :
    eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, g (z i) • x i) s (Measure.pi fun _ ↦ ν) ≤
      eLpNorm (fun z : ι → 𝕜 ↦ ∑ i, h (z i) • x i) s (Measure.pi fun _ ↦ ν) +
        eLpNorm (g - h) s ν * ∑ i, ‖x i‖ₑ := by
  have hmp (i : ι) := measurePreserving_eval (fun _ : ι ↦ ν) i
  have hgh (i : ι) : AEStronglyMeasurable (fun z : ι → 𝕜 ↦ (g - h) (z i)) (Measure.pi fun _ ↦ ν) :=
    (hg.sub hh).comp_quasiMeasurePreserving (hmp i).quasiMeasurePreserving
  have hsplit : (fun z : ι → 𝕜 ↦ ∑ i, g (z i) • x i) =
      (fun z ↦ ∑ i, h (z i) • x i) + ∑ i, fun z : ι → 𝕜 ↦ (g - h) (z i) • x i := by
    funext z
    simp [sub_smul]
  rw [hsplit, Finset.mul_sum]
  refine (eLpNorm_add_le hs).trans (add_le_add le_rfl ((eLpNorm_sum_le hs).trans_eq ?_))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hgh i).eLpNorm_smul_const (x i) s]
  exact congrArg (· * ‖x i‖ₑ) (eLpNorm_comp_measurePreserving (hg.sub hh) (hmp i))

variable [OpensMeasurableSpace 𝕜] [SecondCountableTopology 𝕜]

/-- Over an index type with at most one element, the random norm is the scalar moment
times the norm of the vector at any coordinate, for every coefficient law. -/
theorem lawNorm_of_subsingleton [Subsingleton ι] (i : ι) (x : ι → E) :
    lawNorm ν s x = eLpNorm id s ν * ‖x i‖ₑ := by
  let : Unique ι := uniqueOfSubsingleton i
  have hsum : (fun z : ι → 𝕜 ↦ ∑ j, z j • x j) =
      (fun c : 𝕜 ↦ c • x i) ∘ MeasurableEquiv.funUnique ι 𝕜 := by
    funext z
    simp [Subsingleton.elim default i]
  have hm : AEStronglyMeasurable (fun c : 𝕜 ↦ c • x i) ν :=
    measurable_id.aestronglyMeasurable.smul_const (x i)
  -- `measurePreserving_funUnique` builds the product over the `Fintype ι` coming from `Unique ι`;
  -- `convert` identifies it with the ambient `Fintype ι` instance.
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique ι 𝕜) (Measure.pi fun _ : ι ↦ ν) ν := by
    convert measurePreserving_funUnique ν ι
  rw [lawNorm_def, hsum, eLpNorm_comp_measurePreserving hm hmp]
  exact measurable_id.aestronglyMeasurable.eLpNorm_smul_const (x i) s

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

/-- The random norm for a pushforward law `μ.map f` is the `Lˢ` seminorm, over the product of `μ`,
of the random sum with coefficients `f (ωᵢ)`. -/
theorem lawNorm_map {F : Type*} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → 𝕜} [SigmaFinite (μ.map f)]
    (hf : AEMeasurable f μ) (x : ι → F) :
    (μ.map f).lawNorm s x =
      eLpNorm (fun ω : ι → Ω ↦ ∑ i, f (ω i) • x i) s (Measure.pi fun _ ↦ μ) := by
  have : SigmaFinite μ := ‹SigmaFinite (μ.map f)›.of_map μ hf
  have hsum : Continuous (fun z : ι → 𝕜 ↦ ∑ i, z i • x i) := by fun_prop
  have hmeas : AEMeasurable (fun ω : ι → Ω ↦ fun i ↦ f (ω i)) (Measure.pi fun _ ↦ μ) :=
    .of_eval fun i ↦ hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_eval _ i)
  rw [lawNorm_def, ← Measure.pi_map_pi (fun _ : ι ↦ hf),
    eLpNorm_map_measure hsum.aestronglyMeasurable hmeas]
  rfl

/-- Pushing a real coefficient law into `ℂ` does not change the random norm of a tuple in a
complex seminormed space. -/
@[simp]
theorem lawNorm_map_ofReal {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure ℝ) [SigmaFinite μ] (x : ι → E) :
    (μ.map Complex.ofReal).lawNorm s x = μ.lawNorm s x := by
  have : SigmaFinite (μ.map Complex.ofReal) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding.sigmaFinite_map
  rw [lawNorm_map (by fun_prop), lawNorm_def]
  simp only [Complex.coe_smul]

end MeasureTheory.Measure
