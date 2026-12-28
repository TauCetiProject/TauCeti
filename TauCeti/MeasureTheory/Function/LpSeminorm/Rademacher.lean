/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Iterated
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Data.Fin.Extend
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Randomized Lᵖ seminorms of finite families

`rademacherELpNorm d p μ` is the Lᵖ seminorm of the sum of the functions `d i` after
independent fair real signs have been inserted. It is defined by first taking the Lᵖ
seminorm on the original space and then on the finite sign cube. For a.e. strongly measurable
summands and an s-finite original measure, this is exactly the seminorm on the product measure.

Fixed sign changes preserve this quantity, and so does multiplying each summand, pulled back
to the product with the sign cube, by its own coordinate sign. Uniform upper bounds on the
signed sums, and, for `p ≠ 0`, uniform lower bounds in multiplied form, pass to the randomized
seminorm. These facts compare deterministic and randomized martingale transform tests without
changing their one-sided constants. Extending a family by zero along any finite coordinate
embedding preserves the randomized seminorm. In a real seminormed space (`[NormedSpace ℝ E]`),
restricting to any embedded subfamily decreases it for `1 ≤ p`. Grouping summands preserves
the randomized seminorm when almost everywhere at most one nonzero summand occurs in each
group (`rademacherELpNorm_sum_fiberwise`).

The sign-cube construction extends `TauCeti.rademacherMoment` to function families and
extended seminorms. Fixed-sign invariance follows the reindexing argument of
`TauCeti.expect_sum_units_smul_units_smul`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I:
  Martingales and Littlewood–Paley Theory*, Springer, 2016, §4.2, pp. 282–286.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {ι Ω E : Type*} [Fintype ι] [MeasurableSpace Ω] [SeminormedAddCommGroup E]
  (d : ι → Ω → E) (p : ℝ≥0∞) (μ : Measure Ω)

/-- The iterated extended Lᵖ seminorm of a finite sum randomized by independent fair real signs,
with uniform probability on the sign cube. -/
def rademacherELpNorm : ℝ≥0∞ :=
  eLpNorm (fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) p
    (uniformOn Set.univ)

/-- The randomized seminorm is the iterated seminorm over the original space and the
uniform sign cube. -/
theorem rademacherELpNorm_def :
    rademacherELpNorm d p μ =
      eLpNorm (fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) p
        (uniformOn Set.univ) := (rfl)

/-- The randomized seminorm at exponent zero vanishes. -/
@[simp]
theorem rademacherELpNorm_exponent_zero : rademacherELpNorm d 0 μ = 0 := by
  rw [rademacherELpNorm_def,
    eLpNorm_exponent_zero StronglyMeasurable.of_discrete.aestronglyMeasurable]

/-- The zero family has randomized seminorm zero. -/
@[simp]
theorem rademacherELpNorm_zero : rademacherELpNorm (0 : ι → Ω → E) p μ = 0 := by
  simp [rademacherELpNorm_def]

/-- An empty randomized sum has seminorm zero. -/
@[simp]
theorem rademacherELpNorm_of_isEmpty [IsEmpty ι] : rademacherELpNorm d p μ = 0 := by
  simp [rademacherELpNorm_def]

/-- The randomized seminorm for the zero measure vanishes. -/
@[simp]
theorem rademacherELpNorm_measure_zero : rademacherELpNorm d p 0 = 0 := by
  simp [rademacherELpNorm_def]

/-- If the sum has infinite seminorm, so does its randomization, since the all-positive
sign vector has positive probability. -/
theorem rademacherELpNorm_eq_top_of_eLpNorm_sum_eq_top {d : ι → Ω → E} {p : ℝ≥0∞} {μ : Measure Ω}
    (hp : p ≠ 0) (ht : eLpNorm (fun ω ↦ ∑ i, d i ω) p μ = ∞) :
    rademacherELpNorm d p μ = ∞ := by
  by_contra h
  rw [rademacherELpNorm_def] at h
  have h1 := ae_iff_of_countable.mp (ae_lt_top_of_eLpNorm_ne_top hp h)
    (1 : ι → ℤˣ) (Probability.uniformOn_univ_singleton_ne_zero _)
  simp only [Pi.one_apply, one_smul, ht, lt_self_iff_false] at h1

/-- A uniquely indexed a.e. strongly measurable family has the seminorm of its sole summand. -/
@[simp]
theorem rademacherELpNorm_of_unique [Unique ι]
    (hd : AEStronglyMeasurable (d default) μ) :
    rademacherELpNorm d p μ = eLpNorm (d default) p μ := by
  have h (ε : ι → ℤˣ) :
      eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ = eLpNorm (d default) p μ := by
    simp only [Fintype.sum_unique]
    rcases Int.units_eq_one_or (ε default) with hε | hε
    · simp [hε]
    · simp only [hε, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
      exact eLpNorm_congr_eNorm_ae hd.neg hd (Filter.Eventually.of_forall fun _ ↦ eNorm_neg _)
  by_cases hp : p = 0
  · simp [hp, eLpNorm_exponent_zero hd]
  · rw [rademacherELpNorm_def]
    simp only [h]
    simp [eLpNorm_const, hp]

/-- Randomization satisfies the triangle inequality for `1 ≤ p`. -/
theorem rademacherELpNorm_add_le (d' : ι → Ω → E) (hp : 1 ≤ p) :
    rademacherELpNorm (d + d') p μ ≤
      rademacherELpNorm d p μ + rademacherELpNorm d' p μ := by
  rw [rademacherELpNorm_def, rademacherELpNorm_def, rademacherELpNorm_def]
  refine (eLpNorm_mono_eNorm StronglyMeasurable.of_discrete.aestronglyMeasurable
    fun ε ↦ ?_).trans (eLpNorm_add_le hp)
  simpa only [eNorm_eq_self, Pi.add_def, Pi.add_apply, smul_add, Finset.sum_add_distrib] using
    eLpNorm_add_le (f := fun ω ↦ ∑ i, ε i • d i ω)
      (g := fun ω ↦ ∑ i, ε i • d' i ω) hp

/-- A common scalar factors out of the randomized seminorm by its extended norm. -/
theorem rademacherELpNorm_const_smul {𝕜 F : Type*} [SeminormedAddCommGroup F]
    [NormedDivisionRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F] (f : ι → Ω → F) (c : 𝕜) :
    rademacherELpNorm (fun i ω ↦ c • f i ω) p μ = ‖c‖ₑ * rademacherELpNorm f p μ := by
  have h (ε : ι → ℤˣ) : (fun ω ↦ ∑ i, ε i • (c • f i ω)) =
      c • (fun ω ↦ ∑ i, ε i • f i ω) := by
    ext ω
    simp [Finset.smul_sum, smul_comm (ε _) c]
  rw [rademacherELpNorm_def, rademacherELpNorm_def]
  simp_rw [h, eLpNorm_const_smul']
  exact eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable

/-- Almost-everywhere equality of every summand preserves the randomized seminorm. -/
theorem rademacherELpNorm_congr_ae {d' : ι → Ω → E} (h : ∀ i, d i =ᵐ[μ] d' i) :
    rademacherELpNorm d p μ = rademacherELpNorm d' p μ := by
  rw [rademacherELpNorm_def, rademacherELpNorm_def]
  congr 1
  funext ε
  apply eLpNorm_congr_ae
  simpa only [Finset.sum_fn, Pi.smul_apply] using
    eventuallyEq_sum (s := Finset.univ) fun i _ ↦ (h i).const_smul (ε i)

/-- A semilinear isometry preserves the randomized seminorm of any finite family. -/
@[simp]
theorem _root_.LinearIsometry.rademacherELpNorm_comp {R R₂ F G : Type*} [Semiring R] [Semiring R₂]
    [NormedAddCommGroup F] [Module R F] [SeminormedAddCommGroup G] [Module R₂ G]
    {σ : R →+* R₂} (L : F →ₛₗᵢ[σ] G) (d : ι → Ω → F) (p : ℝ≥0∞) (μ : Measure Ω) :
    rademacherELpNorm (fun i ω ↦ L (d i ω)) p μ = rademacherELpNorm d p μ := by
  simp_rw [rademacherELpNorm_def, Units.smul_def, ← map_zsmul, ← map_sum,
    L.isometry.eLpNorm_comp_of_map_zero L.map_zero]

/-- A finite sum randomized by the coordinate signs is a.e. strongly measurable on the
product with the uniform sign cube when every summand is a.e. strongly measurable.
The original measure is arbitrary. -/
theorem aestronglyMeasurable_sum_units_smul_prod
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    AEStronglyMeasurable (fun z : (ι → ℤˣ) × Ω ↦ ∑ i, z.1 i • d i z.2)
      ((uniformOn Set.univ).prod μ) := by
  exact aestronglyMeasurable_sum_smul_prod (fun i (ε : ι → ℤˣ) ↦ ε i) d
    (fun _ ↦ .of_discrete) hd

/-- For a.e. strongly measurable summands on an s-finite measure space, randomization is
the Lᵖ seminorm on the product of the uniform sign cube and the original measure space. -/
theorem rademacherELpNorm_eq_eLpNorm_prod [SFinite μ]
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    rademacherELpNorm d p μ =
      eLpNorm (fun z : (ι → ℤˣ) × Ω ↦ ∑ i, z.1 i • d i z.2)
        p ((uniformOn Set.univ).prod μ) := by
  rw [rademacherELpNorm_def]
  exact (eLpNorm_prod_eq_eLpNorm_eLpNorm
    (aestronglyMeasurable_sum_units_smul_prod d μ hd)).symm

/-- Randomization can be computed by taking the sign-cube seminorm first, for any
spatial measure and every extended exponent. -/
theorem rademacherELpNorm_eq_eLpNorm_eLpNorm
    (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    rademacherELpNorm d p μ =
      eLpNorm (fun ω ↦ eLpNorm (fun ε : ι → ℤˣ ↦ ∑ i, ε i • d i ω) p
        (uniformOn Set.univ)) p μ := by
  classical
  have hs (ε : ι → ℤˣ) : AEStronglyMeasurable (fun ω ↦ ∑ i, ε i • d i ω) μ :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hd i).const_smul _
  have h := eLpNorm_eLpNorm_sum_indicator (μ := uniformOn (Set.univ : Set (ι → ℤˣ)))
    (fun ε ↦ measurableSet_singleton ε) (fun _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun ε ↦ (hs ε).eNorm) p
  simp only [Set.indicator, Set.mem_singleton_iff, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  simp_rw [eLpNorm_eNorm _ (hs _)] at h
  simpa only [rademacherELpNorm_def,
    eLpNorm_eNorm _ StronglyMeasurable.of_discrete.aestronglyMeasurable] using h.symm

/-- Flipping the coefficients of a signed sum preserves the Lᵖ seminorm of any observable
of that sum on the uniform sign cube. No topology on the summands or measurability of the
observable is needed, since the sign cube is finite and discrete. -/
theorem eLpNorm_sum_units_smul_units_smul {V F : Type*} [AddCommGroup V]
    [TopologicalSpace F] [ContinuousENorm F] (δ : ι → ℤˣ) (g : V → F) (v : ι → V) :
    eLpNorm (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • δ i • v i)) p (uniformOn Set.univ) =
      eLpNorm (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • v i)) p (uniformOn Set.univ) := by
  simpa only [Function.comp_def, Equiv.coe_mulRight, Pi.mul_apply, mul_smul] using
    (eLpNorm_comp_measurePreserving
      (.of_discrete : AEStronglyMeasurable
        (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • v i)) (uniformOn Set.univ))
      ((Equiv.mulRight δ).measurePreserving_uniformOn_univ .of_discrete) (p := p))

/-- Restricting independent signs along a finite coordinate embedding preserves the
Lᵖ seminorm of any observable of their signed sum. -/
theorem eLpNorm_sum_units_smul_comp_embedding {κ V F : Type*} [Finite κ] [AddCommGroup V]
    [TopologicalSpace F] [ContinuousENorm F] (e : ι ↪ κ) (g : V → F) (v : ι → V) :
    eLpNorm (fun ε : κ → ℤˣ ↦ g (∑ i, ε (e i) • v i)) p (uniformOn Set.univ) =
      eLpNorm (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • v i)) p (uniformOn Set.univ) := by
  classical
  let := Fintype.ofFinite κ
  have hproj : MeasurePreserving (fun ε : κ → ℤˣ ↦ ε ∘ e)
      (uniformOn Set.univ) (uniformOn Set.univ) := by
    rw [Probability.uniformOn_univ_pi, Probability.uniformOn_univ_pi]
    exact measurePreserving_pi_comp_embedding
      (fun _ : κ ↦ uniformOn (Set.univ : Set ℤˣ)) e
  simpa only [Function.comp_def] using
    (eLpNorm_comp_measurePreserving
      (.of_discrete : AEStronglyMeasurable
        (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • v i)) (uniformOn Set.univ)) hproj (p := p))

/-- Deterministic real sign changes leave the randomized Lᵖ seminorm unchanged. -/
@[simp]
theorem rademacherELpNorm_units_smul (δ : ι → ℤˣ) :
    rademacherELpNorm (fun i ω ↦ δ i • d i ω) p μ = rademacherELpNorm d p μ := by
  rw [rademacherELpNorm_def, rademacherELpNorm_def]
  simpa only [Finset.sum_fn, Pi.smul_apply] using
    eLpNorm_sum_units_smul_units_smul p δ (fun f : Ω → E ↦ eLpNorm f p μ) d

/-- Changing each summand's sign separately at almost every spatial point preserves the
randomized seminorm. The sign choices need not be independent of the spatial variable. -/
theorem rademacherELpNorm_eq_of_ae_eq_or_eq_neg {d' : ι → Ω → E}
    (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (hd' : ∀ i, AEStronglyMeasurable (d' i) μ)
    (h : ∀ᵐ ω ∂μ, ∀ i, d' i ω = d i ω ∨ d' i ω = -d i ω) :
    rademacherELpNorm d' p μ = rademacherELpNorm d p μ := by
  classical
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd',
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  apply eLpNorm_congr_ae
  filter_upwards [h] with ω hω
  let δ : ι → ℤˣ := fun i ↦ if d' i ω = d i ω then 1 else -1
  have he (i : ι) : d' i ω = δ i • d i ω := by
    rcases hω i with hi | hi <;> simp [δ, hi]
  simp_rw [he]
  exact eLpNorm_sum_units_smul_units_smul p δ id (fun i ↦ d i ω)

/-- Pulling a family back to the product with the uniform sign cube and multiplying each summand
by its own coordinate sign preserves the randomized seminorm: at each point of the product the
signs only flip summands, and the pullback along the second projection preserves the measure. -/
theorem rademacherELpNorm_units_smul_prod [SFinite μ] (hd : ∀ i, AEStronglyMeasurable (d i) μ) :
    rademacherELpNorm (fun i (z : (ι → ℤˣ) × Ω) ↦ z.1 i • d i z.2) p
      ((uniformOn Set.univ).prod μ) = rademacherELpNorm d p μ := by
  have hsnd := measurePreserving_snd (μ := uniformOn (Set.univ : Set (ι → ℤˣ))) (ν := μ)
  have hd' (i : ι) : AEStronglyMeasurable (fun z : (ι → ℤˣ) × Ω ↦ d i z.2)
      ((uniformOn Set.univ).prod μ) :=
    (hd i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving
  rw [rademacherELpNorm_eq_of_ae_eq_or_eq_neg (fun i (z : (ι → ℤˣ) × Ω) ↦ d i z.2) p _
    (d' := fun i (z : (ι → ℤˣ) × Ω) ↦ z.1 i • d i z.2) hd'
    (fun i ↦ ((StronglyMeasurable.of_discrete (f := fun ε : ι → ℤˣ ↦ ε i)).comp_measurable
      measurable_fst).aestronglyMeasurable.smul (hd' i))
    (.of_forall fun z i ↦ by rcases Int.units_eq_one_or (z.1 i) with h | h <;> simp [h])]
  simp only [rademacherELpNorm_def]
  congr 1
  funext ε
  exact eLpNorm_comp_measurePreserving (Finset.aestronglyMeasurable_fun_sum _
    fun i _ ↦ (hd i).const_smul (ε i)) hsnd

/-- Extending a finite family by zero along a coordinate embedding preserves its randomized
seminorm, at every extended exponent. -/
@[simp]
theorem rademacherELpNorm_extend_zero {κ : Type*} [Fintype κ] (e : ι ↪ κ) :
    rademacherELpNorm (Function.extend e d 0) p μ = rademacherELpNorm d p μ := by
  have hsum (ε : κ → ℤˣ) (ω : Ω) :
      ∑ i, ε (e i) • d i ω = ∑ j, ε j • Function.extend e d 0 j ω := by
    simpa only [Finset.sum_apply, Pi.smul_apply] using
      congrFun (e.injective.sum_smul_extend_zero ε d).symm ω
  simpa only [rademacherELpNorm_def, Finset.sum_fn, Pi.smul_apply, hsum] using
    eLpNorm_sum_units_smul_comp_embedding p e (fun f : Ω → E ↦ eLpNorm f p μ) d

/-- Adding a zero as the first member of a finite family leaves its randomized seminorm
unchanged, at every extended exponent. -/
@[simp]
theorem rademacherELpNorm_fin_cons_zero {n : ℕ} (d : Fin n → Ω → E) :
    rademacherELpNorm (Fin.cons 0 d) p μ = rademacherELpNorm d p μ := by
  simpa only [Fin.coe_succEmb, Fin.extend_succ, Pi.zero_apply] using
    rademacherELpNorm_extend_zero d p μ (Fin.succEmb n)

/-- In a real seminormed space, restricting a finite family along a coordinate embedding
decreases its randomized seminorm for `1 ≤ p`, without any integrability or finiteness
assumption on the underlying measure. -/
theorem rademacherELpNorm_comp_embedding_le {κ F : Type*} [Fintype κ]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (f : κ → Ω → F) (e : ι ↪ κ) (hp : 1 ≤ p) :
    rademacherELpNorm (f ∘ e) p μ ≤ rademacherELpNorm f p μ := by
  classical
  let δ : κ → ℤˣ := fun i ↦ if i ∈ Set.range e then 1 else -1
  let z : κ → Ω → F := fun i ω ↦ δ i • f i ω
  have hz : rademacherELpNorm z p μ = rademacherELpNorm f p μ :=
    rademacherELpNorm_units_smul f p μ δ
  have hsum : f + z = fun i ω ↦ (2 : ℝ) • Function.extend e (f ∘ e) 0 i ω := by
    funext i ω
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      simp [z, δ, e.injective.extend_apply, two_smul ℝ]
    · simp only [Pi.add_apply, z, δ, ite_eq_right hi, Function.extend_apply' _ _ _ hi,
        Pi.zero_apply, smul_zero]
      simp
  have hle : (2 : ℝ≥0∞) * rademacherELpNorm (f ∘ e) p μ ≤
      2 * rademacherELpNorm f p μ := by
    calc
      _ = rademacherELpNorm (f + z) p μ := by
        rw [hsum, rademacherELpNorm_const_smul, rademacherELpNorm_extend_zero]
        norm_num [Real.eNorm_eq_ofReal_abs]
      _ ≤ rademacherELpNorm f p μ + rademacherELpNorm z p μ :=
        rademacherELpNorm_add_le f p μ z hp
      _ = _ := by rw [hz, two_mul]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num)).mp hle

/-- In a real seminormed space, suppressing the first member of a finite family decreases
its randomized seminorm for `1 ≤ p`, without any integrability or finiteness assumption
on the underlying measure. -/
theorem rademacherELpNorm_le_fin_cons {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (d : Fin n → Ω → F) (x : Ω → F) (hp : 1 ≤ p) :
    rademacherELpNorm d p μ ≤ rademacherELpNorm (Fin.cons x d) p μ := by
  simpa only [Function.comp_def, Fin.coe_succEmb, Fin.cons_succ] using
    rademacherELpNorm_comp_embedding_le p μ (Fin.cons x d) (Fin.succEmb n) hp

/-- A common upper bound for all signed sums bounds their randomized seminorm. -/
theorem rademacherELpNorm_le {K : ℝ≥0∞}
    (h : ∀ ε : ι → ℤˣ, eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤ K) :
    rademacherELpNorm d p μ ≤ K := by
  rw [rademacherELpNorm_def]
  simpa using eLpNorm_le_of_ae_eNorm_bound (p := p) (μ := uniformOn Set.univ)
    (f := fun ε : ι → ℤˣ ↦ eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) (C := K)
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ε ↦ by simpa using h ε)

/-- The randomized seminorm is at most the sum of the individual seminorms for `1 ≤ p`. -/
theorem rademacherELpNorm_le_sum {F : Type*} [SeminormedAddCommGroup F]
    (d : ι → Ω → F) (p : ℝ≥0∞) (μ : Measure Ω) (hp : 1 ≤ p) :
    rademacherELpNorm d p μ ≤ ∑ i, eLpNorm (d i) p μ := by
  apply rademacherELpNorm_le
  intro ε
  have hsum : eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤
      ∑ i, eLpNorm (fun ω ↦ ε i • d i ω) p μ := by
    simpa only [Finset.sum_fn] using
      eLpNorm_sum_le (μ := μ) (f := fun i ω ↦ ε i • d i ω) (s := Finset.univ) hp
  refine hsum.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  rcases Int.units_eq_one_or (ε i) with h | h <;>
    simp only [h, Units.smul_def, Units.val_one, Units.val_neg, neg_smul, one_smul]
  by_cases hd : AEStronglyMeasurable (d i) μ
  · exact eLpNorm_congr_eNorm_ae hd.neg hd (.of_forall fun _ ↦ eNorm_neg _)
  · have hneg : ¬ AEStronglyMeasurable (fun ω ↦ -d i ω) μ := fun h ↦
      hd (h.neg.congr (.of_forall fun ω ↦ neg_neg (d i ω)))
    rw [eLpNorm_of_not_aestronglyMeasurable hneg, eLpNorm_of_not_aestronglyMeasurable hd]

/-- A common lower bound in multiplied form passes to randomization. The exponent is
nonzero so the seminorm of a constant on the sign probability space is that constant. -/
theorem le_mul_rademacherELpNorm {K C : ℝ≥0∞} (hp : p ≠ 0)
    (h : ∀ ε : ι → ℤˣ, K ≤ C * eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ) :
    K ≤ C * rademacherELpNorm d p μ := by
  calc K = eLpNorm (fun _ : ι → ℤˣ ↦ K) p (uniformOn Set.univ) := by
          simp [eLpNorm_const, hp]
    _ ≤ C * rademacherELpNorm d p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p aestronglyMeasurable_const
          (Filter.Eventually.of_forall fun ε ↦ by simpa using h ε)

/-- On any class of finite families closed under real signs, a uniform sign bound gives
both randomized comparisons with the same constant, provided `p ≠ 0`. -/
theorem rademacherELpNorm_bounds_of_sign_bound {S : Set (ι → Ω → E)} (hp : p ≠ 0)
    (hS : ∀ d ∈ S, ∀ ε : ι → ℤˣ, (fun i ω ↦ ε i • d i ω) ∈ S) {C : ℝ≥0∞}
    (h : ∀ d ∈ S, ∀ ε : ι → ℤˣ,
      eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤
        C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ) (hd : d ∈ S) :
    rademacherELpNorm d p μ ≤ C * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ ∧
      eLpNorm (fun ω ↦ ∑ i, d i ω) p μ ≤ C * rademacherELpNorm d p μ := by
  refine ⟨rademacherELpNorm_le d p μ (h d hd), le_mul_rademacherELpNorm d p μ hp ?_⟩
  intro ε
  simpa only [← mul_smul, Int.units_mul_self, one_smul] using
    h _ (hS d hd ε) ε

/-- An upper randomized estimate on a family and a lower estimate on its signed transform
bound that deterministic transform by the product of the two constants. -/
theorem eLpNorm_sum_units_smul_le_mul_of_rademacherELpNorm_bounds
    (ε : ι → ℤˣ) {A B : ℝ≥0∞}
    (hupper : rademacherELpNorm d p μ ≤ A * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ)
    (hlower : eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤
      B * rademacherELpNorm (fun i ω ↦ ε i • d i ω) p μ) :
    eLpNorm (fun ω ↦ ∑ i, ε i • d i ω) p μ ≤
      (B * A) * eLpNorm (fun ω ↦ ∑ i, d i ω) p μ := by
  rw [rademacherELpNorm_units_smul] at hlower
  exact hlower.trans <| (mul_le_mul_right hupper B).trans_eq (mul_assoc _ _ _).symm

/-- Reusing a sign coordinate preserves the Lᵖ seminorm of any observable of the signed
sum when the coordinate map is injective on the nonzero summands. Zero summands may
share arbitrary coordinates. -/
theorem eLpNorm_sum_units_smul_comp_eq {κ V F : Type*} [Finite κ] [AddCommGroup V]
    [TopologicalSpace F] [ContinuousENorm F] (g : V → F)
    (y : ι → V) (φ : ι → κ) (hφ : Set.InjOn φ (Function.support y)) :
    eLpNorm (fun ε : κ → ℤˣ ↦ g (∑ i, ε (φ i) • y i)) p (uniformOn Set.univ) =
      eLpNorm (fun ε : ι → ℤˣ ↦ g (∑ i, ε i • y i)) p (uniformOn Set.univ) := by
  classical
  let := Fintype.ofFinite κ
  let S := Function.support y
  let e : S ↪ ι := Function.Embedding.subtype _
  let f : S ↪ κ := ⟨S.domRestrict φ, hφ.injective⟩
  have hs (a : ι → ℤˣ) : ∑ i : S, a i • y i = ∑ i, a i • y i := by
    exact Finset.sum_subtype_eq_sum_of_mem Finset.univ (fun _ _ ↦ Finset.mem_univ _)
      (fun i ↦ a i • y i) (fun i _ hi ↦ by simp [Function.notMem_support.mp hi])
  have h₁ := eLpNorm_sum_units_smul_comp_embedding p e g (fun i : S ↦ y i)
  have h₂ := eLpNorm_sum_units_smul_comp_embedding p f g (fun i : S ↦ y i)
  have hsum₁ (ε : ι → ℤˣ) : (∑ i : S, (ε ∘ e) i • y i) = ∑ i, ε i • y i := hs ε
  have hsum₂ (ε : κ → ℤˣ) : (∑ i : S, (ε ∘ f) i • y i) =
      ∑ i, ε (φ i) • y i := hs (ε ∘ φ)
  convert h₂.trans h₁.symm using 1
  · congr 1
    funext ε
    exact congrArg g (hsum₂ ε).symm
  · congr 1
    funext ε
    exact congrArg g (hsum₁ ε).symm

/-- Grouping a finite family by a map preserves its randomized seminorm if, almost
everywhere, at most one nonzero summand occurs in each group. This applies to functions
with disjoint supports within each group. -/
theorem rademacherELpNorm_sum_fiberwise {κ : Type*} [Fintype κ] [DecidableEq κ]
    (φ : ι → κ) (hd : ∀ i, AEStronglyMeasurable (d i) μ)
    (hφ : ∀ᵐ ω ∂μ, Set.InjOn φ (Function.support (fun i ↦ d i ω))) :
    rademacherELpNorm (fun j ω ↦ ∑ i with φ i = j, d i ω) p μ =
      rademacherELpNorm d p μ := by
  rw [rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _
    (fun j ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hd i),
    rademacherELpNorm_eq_eLpNorm_eLpNorm _ _ _ hd]
  apply eLpNorm_congr_ae
  filter_upwards [hφ] with ω hω
  have hs (ε : κ → ℤˣ) :
      ∑ j, ε j • ∑ i with φ i = j, d i ω = ∑ i, ε (φ i) • d i ω := by
    rw [← Finset.sum_fiberwise Finset.univ φ]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hs]
  exact eLpNorm_sum_units_smul_comp_eq p id _ _ hω

end TauCeti
