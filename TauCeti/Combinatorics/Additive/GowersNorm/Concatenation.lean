/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.Directional
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Additive.GowersNorm.Integrability
import TauCeti.MeasureTheory.Constructions.Pi.Append
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Measure.Prod

/-!
# One concatenation step for directional box norms

Let `G` be an abelian group with an invariant probability measure `μ`, and let `f : G → ℂ` be
bounded by `1`. Given finitely many families of directions `K i, H i` with weights `w i` of sum `1`,
suppose that the average of the directional box norms of `f` along `K i, H i` is large. The
concatenation step says that the average, over *pairs* `(i, j)`, of the directional box norms of `f`
along `K i, K j` and the single direction `H j ∗ (H i).neg` is large too, with a polynomial loss
that depends only on the number `s` of directions in `K i`:

`(∑ i, w i * ‖f‖_{K i, H i} ^ 2 ^ (s + 1)) ^ 2 ^ (2 * s + 1) ≤`
`  ∑ i, ∑ j, w i * w j * ‖f‖_{K i, K j, H j ∗ (H i).neg} ^ 2 ^ (2 * s + 1)`.

The direction `H j ∗ (H i).neg` is the law of `m - h` for independent samples `m` of `H j` and `h`
of `H i`. When `H i` and `H j` are the uniform measures on finite subgroups it is the uniform
measure on their sum, so the step trades directions along small subgroups for directions along
larger ones. For a pair with `H j ∗ (H i).neg = μ` the new direction is the whole group; the pairs
for which this fails cost at most their total weight `TauCeti.MeasureTheory.badPairMass μ w H`.

## The argument

Up to a translation of the base point, `‖f‖_{K, H} ^ 2 ^ (s + 1)` is the average of `f x * R x`,
where the factor `R x` collects the vertices of the cube other than the one at `x`
(`dirBoxNorm_snoc_pow_eq`). The Cauchy–Schwarz inequality in `x` removes `f` and leaves the average
over pairs `(i, j)` of `R_i x * conj (R_j x)`. For fixed samples of the directions `H i` and `H j`,
this is a directional box inner product along `K i, K j`: the functions at the vertices
`Fin.append ω 0` with `ω ≠ 0` come from `R_i`, those at `Fin.append 0 ω'` with `ω' ≠ 0` come from
`R_j`, and the function at the vertex `0` is `x ↦ conj (f (x + t)) * f (x + u)`. The
Gowers–Cauchy–Schwarz inequality discards the vertices other than `0`, and Jensen's inequality
together with the inductive formula for directional box norms turns the average over `t` and `u`
into the new direction.

## Main definitions

* `TauCeti.MeasureTheory.badPairMass`: the total weight `w i * w j` of the pairs `(i, j)` with
  `H j ∗ (H i).neg ≠ μ`.

## Main results

* `TauCeti.MeasureTheory.pow_le_sum_mul_dirBoxNorm_append_conv_neg_pow`: **the concatenation step**;
* `TauCeti.MeasureTheory.sum_mul_dirBoxNorm_pow_sub_badPairMass_le`: replacing every direction
  `H j ∗ (H i).neg` by `μ` costs at most `badPairMass μ w H`.

## References

* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, Lemma 6.1.
  They treat finite multisets in a countable abelian group; here the multisets are replaced by
  probability measures, on a group with an invariant probability measure.
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

variable {G : Type*} [AddCommGroup G] {s r : ℕ}

/-! ### Products over the cube without its base vertex -/

private theorem norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le_of_le ha hb).trans_eq (one_mul 1)

/-- The product of `ψ` over the vertices other than `0` of the directional cube with base point `x`
spanned by `q`. -/
private noncomputable def offBaseProd (ψ : G → ℂ) (q : (Fin s → G) × (Fin s → G)) (x : G) : ℂ :=
  ∏ ω ∈ univ.erase (0 : Fin s → Bool), conjPow ω (ψ (x + ∑ i, select ω q.1 q.2 i))

private theorem conj_offBaseProd (ψ : G → ℂ) (q : (Fin s → G) × (Fin s → G)) (x : G) :
    conj (offBaseProd ψ q x) = offBaseProd (fun y ↦ conj (ψ y)) q x := by
  simp only [offBaseProd, map_prod, conjPow_conj]

private theorem norm_offBaseProd_le_one {ψ : G → ℂ} (hψ : ∀ x, ‖ψ x‖ ≤ 1)
    (q : (Fin s → G) × (Fin s → G)) (x : G) : ‖offBaseProd ψ q x‖ ≤ 1 := by
  simp only [offBaseProd, norm_prod, norm_conjPow]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hψ _

/-- The factor `R x` for which `f x * R x` is the product over the directional cube spanned by `q`
with vertex `0` at `x` of the values of `y ↦ f y * conj (f (y + t))`, conjugated at the vertices of
odd weight (`mul_dualFactor`). -/
private noncomputable def dualFactor (f : G → ℂ) (t : G) (q : (Fin s → G) × (Fin s → G)) (x : G) :
    ℂ :=
  conj (f (x + t)) * offBaseProd (fun y ↦ f y * conj (f (y + t))) q (x - ∑ i, q.1 i)

private theorem mul_dualFactor (f : G → ℂ) (t : G) (q : (Fin s → G) × (Fin s → G)) (x : G) :
    f x * dualFactor f t q x = ∏ ω, conjPow ω
      (f (x - ∑ i, q.1 i + ∑ i, select ω q.1 q.2 i) *
        conj (f (x - ∑ i, q.1 i + ∑ i, select ω q.1 q.2 i + t))) := by
  rw [← mul_prod_erase univ _ (mem_univ (0 : Fin s → Bool))]
  simp [dualFactor, offBaseProd, mul_assoc]

private theorem norm_dualFactor_le_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (t : G)
    (q : (Fin s → G) × (Fin s → G)) (x : G) : ‖dualFactor f t q x‖ ≤ 1 :=
  norm_mul_le_one (by simpa using hf (x + t)) <| norm_offBaseProd_le_one
    (fun y ↦ norm_mul_le_one (hf y) (by simpa using hf (y + t))) q _

/-- The family on the cube of dimension `s + r` that is `g` at the vertex `0`, is `ψ` at the other
vertices whose last `r` coordinates vanish, is `ψ'` at those whose first `s` coordinates vanish, and
is `1` elsewhere. -/
private noncomputable def axisFamily (g ψ ψ' : G → ℂ) (η : Fin (s + r) → Bool) : G → ℂ :=
  if (fun j ↦ η (Fin.natAdd s j)) = 0 then
    if (fun i ↦ η (Fin.castAdd r i)) = 0 then g else ψ
  else if (fun i ↦ η (Fin.castAdd r i)) = 0 then ψ' else 1

omit [AddCommGroup G] in
private theorem axisFamily_append (g ψ ψ' : G → ℂ) (ω : Fin s → Bool) (ω' : Fin r → Bool) :
    axisFamily g ψ ψ' (Fin.append ω ω') =
      if ω' = 0 then if ω = 0 then g else ψ else if ω = 0 then ψ' else 1 := by
  simp only [axisFamily, Fin.append_left, Fin.append_right]

/-- The product over a directional cube of dimension `s + r` of the family `axisFamily g ψ ψ'`
splits into the vertex `0` and the two faces of dimension `s` and `r` through it. -/
private theorem prod_conjPow_axisFamily (g ψ ψ' : G → ℂ) (q : (Fin s → G) × (Fin s → G))
    (q' : (Fin r → G) × (Fin r → G)) (x : G) :
    ∏ η, conjPow η (axisFamily g ψ ψ' η
      (x + ∑ i, select η (Fin.append q.1 q'.1) (Fin.append q.2 q'.2) i)) =
      g (x + (∑ i, q.1 i + ∑ i, q'.1 i)) * offBaseProd ψ q (x + ∑ i, q'.1 i) *
        offBaseProd ψ' q' (x + ∑ i, q.1 i) := by
  rw [← (Fin.appendEquiv s r).prod_comp, Fintype.prod_prod_type]
  have happ (ω : Fin s → Bool) (ω' : Fin r → Bool) :
      Fin.appendEquiv s r (ω, ω') = Fin.append ω ω' := by
    ext i
    simp
  simp only [happ, select_append, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
    conjPow_append]
  rw [← mul_prod_erase univ _ (mem_univ (0 : Fin s → Bool)),
    ← mul_prod_erase univ _ (mem_univ (0 : Fin r → Bool)), mul_right_comm]
  congr 1
  · congr 1
    · simp [axisFamily_append]
    · refine prod_congr rfl fun ω hω ↦ ?_
      rw [Fintype.prod_eq_single (0 : Fin r → Bool) fun ω' hω' ↦ ?_]
      · simp [axisFamily_append, ne_of_mem_erase hω, add_assoc, add_comm]
      · simp [axisFamily_append, ne_of_mem_erase hω, hω']
  · refine prod_congr rfl fun ω' hω' ↦ ?_
    simp [axisFamily_append, ne_of_mem_erase hω', add_assoc]

/-- The family whose directional box inner product is the average of the products
`dualFactor f t q x * conj (dualFactor f u q' x)`. -/
private noncomputable def crossFamily (f : G → ℂ) (t u : G) : (Fin (s + r) → Bool) → G → ℂ :=
  axisFamily (fun x ↦ conj (f (x + t)) * f (x + u)) (fun x ↦ f x * conj (f (x + t)))
    (fun x ↦ conj (f x * conj (f (x + u))))

private theorem crossFamily_zero (f : G → ℂ) (t u : G) :
    crossFamily (s := s) (r := r) f t u 0 = fun x ↦ conj (f (x + t)) * f (x + u) := by
  simp [crossFamily, axisFamily, funext_iff]

private theorem norm_crossFamily_le_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (t u : G)
    (η : Fin (s + r) → Bool) (x : G) : ‖crossFamily f t u η x‖ ≤ 1 := by
  have hc (x : G) : ‖conj (f x)‖ ≤ 1 := by simpa using hf x
  unfold crossFamily axisFamily
  split_ifs
  exacts [norm_mul_le_one (hc _) (hf _), norm_mul_le_one (hf _) (hc _),
    by simpa using norm_mul_le_one (hf x) (hc (x + u)), by simp]

variable [MeasurableSpace G]

/-! ### An abstract Cauchy–Schwarz step -/

section Abstract

variable {X Ω ι : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

private theorem integrable_uncurry_mul {ρ : Measure (Ω × X)} [IsFiniteMeasure ρ] {F F' : Ω → X → ℂ}
    (hF : Measurable (Function.uncurry F)) (hF_le : ∀ z x, ‖F z x‖ ≤ 1)
    (hF' : Measurable (Function.uncurry F')) (hF'_le : ∀ z x, ‖F' z x‖ ≤ 1) :
    Integrable (Function.uncurry fun z x ↦ F z x * F' z x) ρ :=
  .of_bound (hF.mul hF').aestronglyMeasurable 1 <| ae_of_all _ fun p ↦
    norm_mul_le_one (hF_le p.1 p.2) (hF'_le p.1 p.2)

variable (μ : Measure X) [IsProbabilityMeasure μ] (P : ι → Measure Ω)
  [∀ i, IsProbabilityMeasure (P i)] (w : ι → ℝ) {R : Ω → X → ℂ}

/-- Moving a weighted sum of averages over `Ω` inside the integral over `X`. -/
private theorem sum_mul_re_integral_eq [Fintype ι] {f : X → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hRm : Measurable (Function.uncurry R)) (hR : ∀ z x, ‖R z x‖ ≤ 1) :
    ∑ i, w i * (∫ z, ∫ x, f x * R z x ∂μ ∂P i).re =
      (∫ x, f x * ∑ i, (w i : ℂ) * ∫ z, R z x ∂P i ∂μ).re := by
  have hint (i : ι) : Integrable (Function.uncurry fun z x ↦ f x * R z x) ((P i).prod μ) :=
    integrable_uncurry_mul (hfm.comp measurable_snd) (fun _ ↦ hf) hRm hR
  have h (i : ι) : ∫ z, ∫ x, f x * R z x ∂μ ∂P i = ∫ x, f x * ∫ z, R z x ∂P i ∂μ := by
    rw [integral_integral_swap (hint i)]
    simp only [integral_const_mul]
  have hint' (i : ι) : Integrable (fun x ↦ f x * ∫ z, R z x ∂P i) μ := by
    simpa only [Function.uncurry_apply_pair, integral_const_mul] using (hint i).integral_prod_right
  simp_rw [mul_sum, mul_left_comm (f _)]
  rw [integral_finsetSum _ fun i _ ↦ (hint' i).const_mul _]
  simp only [Complex.re_sum, integral_const_mul, Complex.re_ofReal_mul, h]

/-- The mean square of a weighted sum of averages `∫ z, R z x ∂P i`, as a sum over pairs. -/
private theorem integral_norm_sq_sum_eq [Fintype ι] (hRm : Measurable (Function.uncurry R))
    (hR : ∀ z x, ‖R z x‖ ≤ 1) :
    ∫ x, ‖∑ i, (w i : ℂ) * ∫ z, R z x ∂P i‖ ^ 2 ∂μ = ∑ i, ∑ j, w i * w j *
      (∫ p : Ω × Ω, ∫ x, R p.1 x * conj (R p.2 x) ∂μ ∂((P i).prod (P j))).re := by
  have hint (i j : ι) : Integrable (Function.uncurry fun (p : Ω × Ω) x ↦
      R p.1 x * conj (R p.2 x)) (((P i).prod (P j)).prod μ) :=
    integrable_uncurry_mul (hRm.comp (f := fun p : (Ω × Ω) × X ↦ (p.1.1, p.2)) (by fun_prop))
      (fun _ ↦ hR _) (Complex.continuous_conj.measurable.comp
        (hRm.comp (f := fun p : (Ω × Ω) × X ↦ (p.1.2, p.2)) (by fun_prop)))
      fun _ _ ↦ by simpa using hR _ _
  have hsq (x : X) : ‖∑ i, (w i : ℂ) * ∫ z, R z x ∂P i‖ ^ 2 = ∑ i, ∑ j, w i * w j *
      (∫ p : Ω × Ω, R p.1 x * conj (R p.2 x) ∂((P i).prod (P j))).re := by
    rw [← Complex.ofReal_re (_ ^ 2), Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      sum_mul_sum]
    simp only [Complex.re_sum, ← Complex.re_ofReal_mul]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ congrArg Complex.re ?_
    rw [integral_prod_mul (fun z ↦ R z x) fun z ↦ conj (R z x), integral_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hre (i j : ι) : Integrable (fun x ↦ w i * w j *
      (∫ p : Ω × Ω, R p.1 x * conj (R p.2 x) ∂((P i).prod (P j))).re) μ :=
    (hint i j).integral_prod_right.re.const_mul _
  simp_rw [hsq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hre i j]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hre i j]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_integral_swap (hint i j)]
  exact congrArg _ (integral_re (hint i j).integral_prod_right)

/-- The Cauchy–Schwarz inequality in `x`, which removes the `1`-bounded function `f` from a weighted
sum of averages of `f x * R z x`. -/
private theorem sq_le_sum_of_le_sum [Fintype ι] {f : X → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hRm : Measurable (Function.uncurry R)) (hR : ∀ z x, ‖R z x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ ∑ i, w i * (∫ z, ∫ x, f x * R z x ∂μ ∂P i).re) :
    δ ^ 2 ≤ ∑ i, ∑ j, w i * w j *
      (∫ p : Ω × Ω, ∫ x, R p.1 x * conj (R p.2 x) ∂μ ∂((P i).prod (P j))).re := by
  rw [sum_mul_re_integral_eq μ P w hfm hf hRm hR] at h
  rw [← integral_norm_sq_sum_eq μ P w hRm hR]
  set S : X → ℂ := fun x ↦ ∑ i, (w i : ℂ) * ∫ z, R z x ∂P i
  have hSm : StronglyMeasurable S := Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    (StronglyMeasurable.integral_prod_right'
      (hRm.comp measurable_swap).stronglyMeasurable).const_mul _
  have hS (x : X) : ‖S x‖ ≤ ∑ i, |w i| := (norm_sum_le _ _).trans <| sum_le_sum fun i _ ↦ by
    have : ‖∫ z, R z x ∂P i‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := P i) (ae_of_all _ fun z ↦ hR z x)
    simpa using mul_le_mul_of_nonneg_left this (abs_nonneg (w i))
  have hSi : Integrable (fun x ↦ ‖S x‖) μ :=
    .of_bound hSm.norm.aestronglyMeasurable (∑ i, |w i|) (ae_of_all _ fun x ↦ by simpa using hS x)
  have hle : δ ≤ ∫ x, ‖S x‖ ∂μ := h.trans <| (Complex.re_le_norm _).trans <|
    norm_integral_le_of_norm_le hSi <| ae_of_all _ fun x ↦ by
      simpa using mul_le_mul_of_nonneg_right (hf x) (norm_nonneg (S x))
  refine (pow_le_pow_left₀ hδ hle 2).trans ?_
  refine (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (by fun_prop) isClosed_univ (by simp) hSi
    (.of_bound (hSm.norm.pow 2).aestronglyMeasurable ((∑ i, |w i|) ^ 2) (ae_of_all _ fun x ↦ ?_))
  simpa using pow_le_pow_left₀ (norm_nonneg _) (hS x) 2

end Abstract

/-! ### Directional box norms and the factor of the base vertex -/

section Directional

variable [MeasurableAdd₂ G] [MeasurableNeg G]

@[fun_prop]
private theorem measurable_dualFactor {A : Type*} [MeasurableSpace A] {f : G → ℂ}
    (hf : Measurable f) {t : A → G} (ht : Measurable t) {q : A → (Fin s → G) × (Fin s → G)}
    (hq : Measurable q) {x : A → G} (hx : Measurable x) :
    Measurable fun a ↦ dualFactor f (t a) (q a) (x a) := by
  have h (ω : Fin s → Bool) : Measurable (conjPow ω) := (continuous_conjPow ω).measurable
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold dualFactor offBaseProd
  fun_prop

omit [MeasurableNeg G] in
private theorem measurable_crossFamily {f : G → ℂ} (hf : Measurable f) (t u : G)
    (η : Fin (s + r) → Bool) : Measurable (crossFamily f t u η) := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  unfold crossFamily axisFamily
  split_ifs
  exacts [by fun_prop, by fun_prop, by fun_prop, measurable_const]

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddRightInvariant]

/-- The power of the directional box norm of `f` along `K` and `H` as an average of
`f x * dualFactor f (h' - h) q x`, over samples `h, h'` of `H` and `q` of the directions `K`. -/
private theorem dirBoxNorm_snoc_pow_eq (K : Fin s → Measure G) (H : Measure G)
    [∀ i, IsProbabilityMeasure (K i)] [IsProbabilityMeasure H] {f : G → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    dirBoxNorm μ (Fin.snoc (α := fun _ ↦ Measure G) K H) f ^ 2 ^ (s + 1) =
      (∫ z : (G × G) × ((Fin s → G) × (Fin s → G)),
        ∫ x, f x * dualFactor f (z.1.2 - z.1.1) z.2 x ∂μ
        ∂((H.prod H).prod ((Measure.pi K).prod (Measure.pi K)))).re := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have hb (h : G × G) (x : G) : ‖f (x + h.1) * conj (f (x + h.2))‖ ≤ 1 :=
    norm_mul_le_one (hf _) (by simpa using hf _)
  have hmem (h : G × G) : MemLp (fun x ↦ f (x + h.1) * conj (f (x + h.2))) (2 ^ s) μ :=
    .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ (hb h))
  have hint : Integrable (Function.uncurry fun (z : (G × G) × ((Fin s → G) × (Fin s → G))) x ↦
      f x * dualFactor f (z.1.2 - z.1.1) z.2 x)
      (((H.prod H).prod ((Measure.pi K).prod (Measure.pi K))).prod μ) :=
    integrable_uncurry_mul (hfm.comp measurable_snd) (fun _ ↦ hf)
      (measurable_dualFactor hfm (by fun_prop) (by fun_prop) measurable_snd)
      fun _ _ ↦ norm_dualFactor_le_one hf _ _ _
  have hint' : Integrable (fun z : (G × G) × ((Fin s → G) × (Fin s → G)) ↦
      ∫ x, f x * dualFactor f (z.1.2 - z.1.1) z.2 x ∂μ)
      ((H.prod H).prod ((Measure.pi K).prod (Measure.pi K))) := hint.integral_prod_left
  rw [dirBoxNorm_pow_eq_integral_dirBoxNorm_pow μ _ (Fin.last s)
      (.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf)),
    integral_prod _ hint', ← RCLike.re_eq_complex_re, ← integral_re hint'.integral_prod_left]
  simp only [Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
  refine integral_congr_ae (ae_of_all _ fun h ↦ ?_)
  simp only [dirBoxNorm_pow_eq_re_dirBoxInner, RCLike.re_eq_complex_re]
  rw [dirBoxInner_eq_integral_prod μ K fun _ ↦ hmem h, integral_prod_symm _
    (integrable_prod_conjPow_add_sum_select (Fintype.card_fin s) fun _ ↦ hmem h)]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun q ↦ ?_))
  simp only [mul_dualFactor]
  refine Eq.trans ?_ (integral_add_right_eq_self _ (∑ i, q.1 i + h.1))
  refine integral_congr_ae (ae_of_all _ fun x ↦ prod_congr rfl fun ω _ ↦ ?_)
  have h₁ : x + (∑ i, q.1 i + h.1) - ∑ i, q.1 i + ∑ i, select ω q.1 q.2 i =
      x + ∑ i, select ω q.1 q.2 i + h.1 := by abel
  rw [h₁, add_assoc _ h.1, add_sub_cancel]

omit [MeasurableNeg G] in
/-- The average over `x` and over samples of the directions `K` and `L` of a product of two dual
factors is a directional box inner product along `K` and `L`. -/
private theorem integral_dualFactor_mul_conj (K : Fin s → Measure G) (L : Fin r → Measure G)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)] {f : G → ℂ}
    (hfm : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1) (t u : G) :
    ∫ q : ((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)),
        ∫ x, dualFactor f t q.1 x * conj (dualFactor f u q.2 x) ∂μ
        ∂(((Measure.pi K).prod (Measure.pi K)).prod ((Measure.pi L).prod (Measure.pi L))) =
      dirBoxInner μ (Fin.append K L) (crossFamily f t u) := by
  have hmem (η : Fin (s + r) → Bool) : MemLp (crossFamily f t u η) (2 ^ (s + r)) μ :=
    .of_bound (measurable_crossFamily hfm t u η).aestronglyMeasurable 1
      (ae_of_all _ (norm_crossFamily_le_one hf t u η))
  have hmp : MeasurePreserving
      (fun q : ((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)) ↦
        (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2))
      (((Measure.pi K).prod (Measure.pi K)).prod ((Measure.pi L).prod (Measure.pi L)))
      ((Measure.pi (Fin.append K L)).prod (Measure.pi (Fin.append K L))) := by
    have h := measurePreserving_finAppend (Fin.append K L)
    simp only [Fin.append_left, Fin.append_right] at h
    exact (h.prod h).comp (measurePreserving_prodProdProdComm _ _ _ _)
  have hint := integrable_prod_conjPow_add_sum_select (μ := μ)
    (P := (Measure.pi (Fin.append K L)).prod (Measure.pi (Fin.append K L)))
    (Fintype.card_fin (s + r)) hmem
  rw [dirBoxInner_eq_integral_prod μ _ hmem, integral_prod_symm _ hint, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable
      (hmp.map_eq ▸ hint.integral_prod_right.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  refine (integral_add_right_eq_self _ (∑ i, q.1.1 i + ∑ i, q.2.1 i)).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [crossFamily, prod_conjPow_axisFamily]
  simp only [dualFactor, map_mul, Complex.conj_conj, conj_offBaseProd]
  rw [show x + (∑ i, q.1.1 i + ∑ i, q.2.1 i) - ∑ i, q.1.1 i = x + ∑ i, q.2.1 i by abel,
    show x + (∑ i, q.1.1 i + ∑ i, q.2.1 i) - ∑ i, q.2.1 i = x + ∑ i, q.1.1 i by abel]
  ring

/-- For independent samples `(h, h')` of `H` and `(m, m')` of `H'`, the differences `m' - h'` and
`m - h` are independent with law `H' ∗ H.neg`. -/
private theorem measurePreserving_sub_prod (H H' : Measure G) [IsProbabilityMeasure H]
    [IsProbabilityMeasure H'] :
    MeasurePreserving (fun p : (G × G) × (G × G) ↦ (p.2.2 - p.1.2, p.2.1 - p.1.1))
      ((H.prod H).prod (H'.prod H')) ((H' ∗ H.neg).prod (H' ∗ H.neg)) := by
  have h : MeasurePreserving (fun p : G × G ↦ p.2 - p.1) (H.prod H') (H' ∗ H.neg) :=
    (measurePreserving_sub_conv_neg H' H).comp Measure.measurePreserving_swap
  exact Measure.measurePreserving_swap.comp
    ((h.prod h).comp (measurePreserving_prodProdProdComm _ _ _ _))

omit [MeasurableNeg G] in
/-- For fixed differences `t` and `u`, the average of a product of two dual factors is at most a
directional box norm along `K` and `L`. -/
private theorem re_integral_dualFactor_mul_conj_le (K : Fin s → Measure G) (L : Fin r → Measure G)
    [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)] {f : G → ℂ}
    (hfm : Measurable f) (hf : ∀ x, ‖f x‖ ≤ 1) (t u : G) :
    (∫ q : ((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)),
        ∫ x, dualFactor f t q.1 x * conj (dualFactor f u q.2 x) ∂μ
        ∂(((Measure.pi K).prod (Measure.pi K)).prod ((Measure.pi L).prod (Measure.pi L)))).re ≤
      dirBoxNorm μ (Fin.append K L) fun x ↦ conj (f (x + t)) * f (x + u) := by
  rw [integral_dualFactor_mul_conj μ K L hfm hf, ← crossFamily_zero (s := s) (r := r)]
  have hle (η : Fin (s + r) → Bool) : ∀ᵐ x ∂μ, ‖crossFamily f t u η x‖ ≤ 1 :=
    ae_of_all _ (norm_crossFamily_le_one hf t u η)
  exact re_dirBoxInner_le_dirBoxNorm_of_ae_norm_le_one μ _ 0 (fun η ↦ .of_bound
    (measurable_crossFamily hfm t u η).aestronglyMeasurable 1 (hle η)) fun η _ ↦ hle η

omit [MeasurableNeg G] in
private theorem norm_dirBoxNorm_mul_conj_le {k : ℕ} (K : Fin k → Measure G)
    [∀ i, IsProbabilityMeasure (K i)] {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (a : G × G) :
    ‖dirBoxNorm μ K fun x ↦ f (x + a.1) * conj (f (x + a.2))‖ ≤ 1 := by
  have h := (Complex.abs_re_le_norm _).trans (norm_dirBoxInner_le_of_ae_norm_le μ K fun _ ↦
    ae_of_all μ fun x ↦ norm_mul_le_one (hf (x + a.1)) (b := conj (f (x + a.2)))
      (by simpa using hf (x + a.2)))
  rw [one_pow] at h
  rw [dirBoxNorm_def, Real.norm_eq_abs]
  exact (Real.abs_rpow_le_abs_rpow _ _).trans (Real.rpow_le_one (abs_nonneg _) h (by positivity))

omit [MeasurableNeg G] in
private theorem integrable_dirBoxNorm_mul_conj {k : ℕ} (K : Fin k → Measure G) (ν : Measure G)
    [∀ i, IsProbabilityMeasure (K i)] [IsProbabilityMeasure ν] {f : G → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun a : G × G ↦ dirBoxNorm μ K fun x ↦ f (x + a.1) * conj (f (x + a.2)))
      (ν.prod ν) := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  refine .of_bound (measurable_dirBoxNorm_of_prod μ K (by
    unfold Function.uncurry; fun_prop)).aestronglyMeasurable 1 <|
    ae_of_all _ (norm_dirBoxNorm_mul_conj_le μ K hf)

/-- The integral over `x` of the product of two dual factors, as a function of the samples `z.1` of
the directions split off and `z.2` of the remaining directions. -/
private noncomputable def crossIntegral (μ : Measure G) (f : G → ℂ)
    (z : ((G × G) × (G × G)) × (((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)))) : ℂ :=
  ∫ x, dualFactor f (z.1.1.2 - z.1.1.1) z.2.1 x *
    conj (dualFactor f (z.1.2.2 - z.1.2.1) z.2.2 x) ∂μ

omit [μ.IsAddRightInvariant] in
private theorem stronglyMeasurable_crossIntegral {f : G → ℂ} (hfm : Measurable f) :
    StronglyMeasurable (crossIntegral (s := s) (r := r) μ f) := by
  have hc : Measurable (starRingEnd ℂ) := Complex.continuous_conj.measurable
  have h : Measurable fun p : (((G × G) × (G × G)) ×
      (((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)))) × G ↦
      dualFactor f (p.1.1.1.2 - p.1.1.1.1) p.1.2.1 p.2 *
        conj (dualFactor f (p.1.1.2.2 - p.1.1.2.1) p.1.2.2 p.2) :=
    (measurable_dualFactor hfm (by fun_prop) (by fun_prop) measurable_snd).mul <|
      hc.comp (measurable_dualFactor hfm (by fun_prop) (by fun_prop) measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'

omit [MeasurableAdd₂ G] [MeasurableNeg G] [μ.IsAddRightInvariant] in
private theorem norm_crossIntegral_le_one {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (z : ((G × G) × (G × G)) × (((Fin s → G) × (Fin s → G)) × ((Fin r → G) × (Fin r → G)))) :
    ‖crossIntegral μ f z‖ ≤ 1 := by
  rw [crossIntegral]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ fun x ↦
    norm_mul_le_one (norm_dualFactor_le_one hf (z.1.1.2 - z.1.1.1) z.2.1 x)
      (by simpa using norm_dualFactor_le_one hf (z.1.2.2 - z.1.2.1) z.2.2 x))

/-- The contribution of one pair of indices after the Cauchy–Schwarz inequality: it is at most an
average, over pairs of points of the direction `H' ∗ H.neg`, of directional box norms along `K` and
`L`. -/
private theorem re_integral_dualFactor_le (K : Fin s → Measure G) (L : Fin r → Measure G)
    (H H' : Measure G) [∀ i, IsProbabilityMeasure (K i)] [∀ i, IsProbabilityMeasure (L i)]
    [IsProbabilityMeasure H] [IsProbabilityMeasure H'] {f : G → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ p : ((G × G) × ((Fin s → G) × (Fin s → G))) × ((G × G) × ((Fin r → G) × (Fin r → G))),
        ∫ x, dualFactor f (p.1.1.2 - p.1.1.1) p.1.2 x *
          conj (dualFactor f (p.2.1.2 - p.2.1.1) p.2.2 x) ∂μ
        ∂(((H.prod H).prod ((Measure.pi K).prod (Measure.pi K))).prod
          ((H'.prod H').prod ((Measure.pi L).prod (Measure.pi L))))).re ≤
      ∫ a : G × G, dirBoxNorm μ (Fin.append K L) (fun x ↦ f (x + a.1) * conj (f (x + a.2)))
        ∂((H' ∗ H.neg).prod (H' ∗ H.neg)) := by
  have hΨi : Integrable (crossIntegral (s := s) (r := r) μ f)
      (((H.prod H).prod (H'.prod H')).prod
        (((Measure.pi K).prod (Measure.pi K)).prod ((Measure.pi L).prod (Measure.pi L)))) :=
    .of_bound (stronglyMeasurable_crossIntegral μ hfm).aestronglyMeasurable 1
      (ae_of_all _ (norm_crossIntegral_le_one μ hf))
  have hc := measurePreserving_prodProdProdComm (H.prod H) ((Measure.pi K).prod (Measure.pi K))
    (H'.prod H') ((Measure.pi L).prod (Measure.pi L))
  have hd := measurePreserving_sub_prod H H'
  have hNi := integrable_dirBoxNorm_mul_conj μ (Fin.append K L) (H' ∗ H.neg) hfm hf
  have hre := hΨi.integral_prod_left.re
  calc _ = (∫ z, crossIntegral μ f z ∂(((H.prod H).prod (H'.prod H')).prod
        (((Measure.pi K).prod (Measure.pi K)).prod ((Measure.pi L).prod (Measure.pi L))))).re := by
        rw [← hc.map_eq, integral_map hc.measurable.aemeasurable
          (stronglyMeasurable_crossIntegral μ hfm).aestronglyMeasurable]
        simp only [crossIntegral, Equiv.prodProdProdComm_apply]
    _ = ∫ a, (∫ q, crossIntegral μ f (a, q) ∂(((Measure.pi K).prod (Measure.pi K)).prod
        ((Measure.pi L).prod (Measure.pi L)))).re ∂((H.prod H).prod (H'.prod H')) := by
        rw [integral_prod _ hΨi]
        exact (integral_re hΨi.integral_prod_left).symm
    _ ≤ ∫ a : (G × G) × (G × G), dirBoxNorm μ (Fin.append K L)
        (fun x ↦ f (x + (a.2.2 - a.1.2)) * conj (f (x + (a.2.1 - a.1.1))))
        ∂((H.prod H).prod (H'.prod H')) := by
        refine integral_mono hre (hd.integrable_comp_of_integrable hNi) fun a ↦ ?_
        refine (re_integral_dualFactor_mul_conj_le μ K L hfm hf (a.1.2 - a.1.1)
          (a.2.2 - a.2.1)).trans_eq ?_
        rw [← dirBoxNorm_comp_add_right μ _ _ (a.2.1 - a.1.2)]
        refine congrArg _ (funext fun x ↦ ?_)
        rw [mul_comm, add_assoc, add_assoc, sub_add_sub_cancel', sub_add_sub_cancel]
    _ = _ := by
        rw [← hd.map_eq, integral_map hd.measurable.aemeasurable
          (hd.map_eq ▸ hNi.aestronglyMeasurable)]

end Directional

/-! ### The weight of the non-generic pairs -/

open Classical in
/-- The total weight `w i * w j` of the pairs `(i, j)` for which the direction `H j ∗ (H i).neg` is
not `μ`. For the uniform measures on finite subgroups `Q i` of a finite group and the uniform
measure `μ`, these are the pairs with `Q i + Q j` a proper subgroup. -/
noncomputable def badPairMass (μ : Measure G) {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (H : ι → Measure G) : ℝ :=
  ∑ i, ∑ j, if H j ∗ (H i).neg = μ then 0 else w i * w j

section BadPairMass

variable (μ : Measure G) {ι : Type*} [Fintype ι] {w : ι → ℝ} (H : ι → Measure G)

open Classical in
theorem badPairMass_def (w : ι → ℝ) :
    badPairMass μ w H = ∑ i, ∑ j, if H j ∗ (H i).neg = μ then 0 else w i * w j :=
  (rfl)

/-- For nonnegative weights, the weight of the non-generic pairs is nonnegative. -/
theorem badPairMass_nonneg (hw : ∀ i, 0 ≤ w i) : 0 ≤ badPairMass μ w H := by
  rw [badPairMass_def]
  refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
  split_ifs
  exacts [le_rfl, mul_nonneg (hw i) (hw j)]

/-- The weight of the non-generic pairs is at most that of all pairs; for probability weights it is
at most `1`. -/
theorem badPairMass_le_sq_sum (hw : ∀ i, 0 ≤ w i) : badPairMass μ w H ≤ (∑ i, w i) ^ 2 := by
  rw [badPairMass_def, sq, sum_mul_sum]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
  split_ifs
  exacts [mul_nonneg (hw i) (hw j), le_rfl]

end BadPairMass

/-! ### The concatenation step -/

variable [MeasurableAdd₂ G] [MeasurableNeg G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsAddRightInvariant]

private theorem convexOn_pow_two_pow (n : ℕ) : ConvexOn ℝ Set.univ fun x : ℝ ↦ x ^ 2 ^ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, pow_one]
    exact convexOn_id convex_univ
  · exact (even_two.pow_of_ne_zero hn).convexOn_pow

omit [MeasurableNeg G] in
/-- Jensen's inequality followed by the inductive formula: the average over pairs of points of the
direction `ν` is controlled by the directional box norm along `K` and `ν`. -/
private theorem integral_dirBoxNorm_pow_le (K : Fin s → Measure G) (ν : Measure G)
    [∀ i, IsProbabilityMeasure (K i)] [IsProbabilityMeasure ν] {f : G → ℂ} (hfm : Measurable f)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (∫ a : G × G, dirBoxNorm μ K (fun x ↦ f (x + a.1) * conj (f (x + a.2))) ∂(ν.prod ν)) ^ 2 ^ s ≤
      dirBoxNorm μ (Fin.snoc (α := fun _ ↦ Measure G) K ν) f ^ 2 ^ (s + 1) := by
  have hi := integrable_dirBoxNorm_mul_conj μ K ν hfm hf
  rw [dirBoxNorm_pow_eq_integral_dirBoxNorm_pow μ _ (Fin.last s)
    (.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf))]
  simp only [Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
  refine (convexOn_pow_two_pow s).map_integral_le (by fun_prop) isClosed_univ (by simp) hi ?_
  refine .of_bound (hi.aestronglyMeasurable.pow _) 1 (ae_of_all _ fun a ↦ ?_)
  rw [Function.comp_apply, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_dirBoxNorm_mul_conj_le μ K hf a)

/-- **The concatenation step for directional box norms.** Let `w` be probability weights, let `H i`
and `K i 0, …, K i (s - 1)` be directions, and let `f` be almost everywhere bounded by `1`. If the
average over `i` of the powers of the directional box norms of `f` along `K i` and `H i` is at least
`δ ≥ 0`, then the average over pairs `(i, j)` of the powers of the directional box norms of `f`
along `K i`, `K j` and `H j ∗ (H i).neg` is at least `δ ^ 2 ^ (2 * s + 1)`. -/
theorem pow_le_sum_mul_dirBoxNorm_append_conv_neg_pow {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (H : ι → Measure G) (K : ι → Fin s → Measure G) [∀ i, IsProbabilityMeasure (H i)]
    [∀ i j, IsProbabilityMeasure (K i j)] {f : G → ℂ} (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ ∑ i, w i *
      dirBoxNorm μ (Fin.snoc (α := fun _ ↦ Measure G) (K i) (H i)) f ^ 2 ^ (s + 1)) :
    δ ^ 2 ^ (2 * s + 1) ≤ ∑ i, ∑ j, w i * w j *
      dirBoxNorm μ (Fin.snoc (α := fun _ ↦ Measure G) (Fin.append (K i) (K j))
        (H j ∗ (H i).neg)) f ^ 2 ^ (2 * s + 1) := by
  -- Pass to an everywhere measurable and `1`-bounded representative of `f`.
  obtain ⟨g, hgm, hg, hfg⟩ := hfm.exists_stronglyMeasurable_range_subset
    (s := Metric.closedBall (0 : ℂ) 1) Metric.isClosed_closedBall.measurableSet
    (Metric.nonempty_closedBall.2 zero_le_one) (by simpa using hf)
  replace hg (x : G) : ‖g x‖ ≤ 1 := by simpa using hg x
  simp only [dirBoxNorm_congr_ae μ _ hfg] at h ⊢
  simp only [dirBoxNorm_snoc_pow_eq μ _ _ hgm.measurable hg] at h
  -- The Cauchy–Schwarz inequality in the base point.
  have hsq := sq_le_sum_of_le_sum μ
    (fun i ↦ ((H i).prod (H i)).prod ((Measure.pi (K i)).prod (Measure.pi (K i)))) w hgm.measurable
    hg (R := fun z ↦ dualFactor g (z.1.2 - z.1.1) z.2)
    (measurable_dualFactor hgm.measurable (by fun_prop) (by fun_prop) measurable_snd)
    (fun _ ↦ norm_dualFactor_le_one hg _ _) hδ h
  have hww (i j : ι) : 0 ≤ w i * w j := mul_nonneg (hw i) (hw j)
  rw [two_mul]
  calc δ ^ 2 ^ (s + s + 1) = (δ ^ 2) ^ 2 ^ (s + s) := by rw [← pow_mul, pow_succ']
    _ ≤ (∑ p : ι × ι, w p.1 * w p.2 * ∫ a : G × G, dirBoxNorm μ (Fin.append (K p.1) (K p.2))
          (fun x ↦ g (x + a.1) * conj (g (x + a.2)))
          ∂((H p.2 ∗ (H p.1).neg).prod (H p.2 ∗ (H p.1).neg))) ^ 2 ^ (s + s) := by
        refine pow_le_pow_left₀ (sq_nonneg δ) (hsq.trans ?_) _
        rw [Fintype.sum_prod_type]
        exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (re_integral_dualFactor_le μ (K i) (K j) (H i) (H j) hgm.measurable hg) (hww i j)
    _ ≤ ∑ p : ι × ι, w p.1 * w p.2 * (∫ a : G × G, dirBoxNorm μ (Fin.append (K p.1) (K p.2))
          (fun x ↦ g (x + a.1) * conj (g (x + a.2)))
          ∂((H p.2 ∗ (H p.1).neg).prod (H p.2 ∗ (H p.1).neg))) ^ 2 ^ (s + s) := by
        simpa only [smul_eq_mul] using (convexOn_pow_two_pow (s + s)).map_sum_le (t := univ)
          (fun p _ ↦ hww p.1 p.2)
          (by rw [Fintype.sum_prod_type, ← sum_mul_sum, hw1, one_mul]) fun _ _ ↦ Set.mem_univ _
    _ ≤ _ := by
        rw [Fintype.sum_prod_type]
        exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (integral_dirBoxNorm_pow_le μ _ _ hgm.measurable hg) (hww i j)

/-! ### Generic pairs -/

omit [MeasurableNeg G] in
/-- **Generic pairs.** For nonnegative weights `w` and `f` almost everywhere bounded by `1`,
replacing the direction `H j ∗ (H i).neg` by `μ` in the average over pairs of powers of directional
box norms decreases it by at most `badPairMass μ w H`. Here the `H i` and the `L i j k` are
probability measures; the directions `L i j` need not be related to the `H i`. -/
theorem sum_mul_dirBoxNorm_pow_sub_badPairMass_le {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (H : ι → Measure G) (L : ι → ι → Fin s → Measure G)
    [∀ i, IsProbabilityMeasure (H i)] [∀ i j k, IsProbabilityMeasure (L i j k)] {f : G → ℂ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) :
    ∑ i, ∑ j, w i * w j * dirBoxNorm μ
        (Fin.snoc (α := fun _ ↦ Measure G) (L i j) (H j ∗ (H i).neg)) f ^ 2 ^ (s + 1) -
        badPairMass μ w H ≤
      ∑ i, ∑ j, w i * w j *
        dirBoxNorm μ (Fin.snoc (α := fun _ ↦ Measure G) (L i j) μ) f ^ 2 ^ (s + 1) := by
  rw [badPairMass_def, ← sum_sub_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have hww := mul_nonneg (hw i) (hw j)
  split_ifs with hij
  · rw [hij, sub_zero]
  · have h₁ := mul_le_of_le_one_right hww <| pow_le_one₀ (n := 2 ^ (s + 1))
      (dirBoxNorm_nonneg μ _ s.succ_ne_zero f)
      (dirBoxNorm_le_of_ae_norm_le μ (Fin.snoc (α := fun _ ↦ Measure G) (L i j)
        (H j ∗ (H i).neg)) hf)
    have h₂ := mul_nonneg hww (pow_nonneg (dirBoxNorm_nonneg μ
      (Fin.snoc (α := fun _ ↦ Measure G) (L i j) μ) s.succ_ne_zero f) (2 ^ (s + 1)))
    linarith

end TauCeti.MeasureTheory
