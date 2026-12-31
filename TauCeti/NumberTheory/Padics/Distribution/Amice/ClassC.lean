/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Derivative
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Polynomial
public import TauCeti.NumberTheory.Padics.Distribution.LocallyAnalytic.Topology
public import TauCeti.NumberTheory.Padics.MahlerBasis.ClassC.Derivative

/-!
# Locally analytic functions are of class `C^r`

Let `E` be a complete ultrametric normed `ℤ_p`-module and `r ≥ 0`. A function analytic on the
discs `a + pʰℤ_p` of level `h` is of class `C^r` (`TauCeti.ClassC p E r`), and the inclusion of the
analytic stage `LA_h(E)` into `C^r(ℤ_p, E)` is continuous with norm `O(p ^ (r h))`, uniformly in
`h`:

`‖f‖_{C^r} ≤ B p ^ (r h) ‖c‖`   for every `c ∈ LA_h(E)` evaluating to `f`,

which is Colmez's estimate `v_{C^r}(f) ≥ v_{LA_h}(f) - r h - C(r)` written multiplicatively.

By Amice's theorem the Mahler coefficients of the evaluation of `c ∈ LA_h(E)` are
`aₙ = ⌊n / pʰ⌋! • dₙ` with `d` a null sequence of norm `‖c‖`
(`TauCeti.AnalyticStage.mahlerEquiv_eval`). The digit weight `p ^ (r ℓ(n))` of the `C^r` norm loses
against the factorial `‖⌊n / pʰ⌋!‖`, up to the factor `p ^ (r h)`
(`TauCeti.exists_rpow_length_digits_mul_norm_factorial_le`), which gives the estimate. Since every
locally analytic function comes from some stage, the locally analytic functions are of class `C^r`
for every `r`.

The estimate also shows that locally polynomial functions of degree at most `⌊r⌋` are dense in
`C^r(ℤ_p, E)`: the Taylor remainder of order `⌊r⌋ + 1` of a function analytic at level `h` is
`O(p ^ (-l (⌊r⌋ + 1)))` on the discs of level `l`, and `r < ⌊r⌋ + 1`.

For coefficients in a `ℚ_p`-vector space, the inclusion commutes with differentiation: the
derivative of a locally analytic function, computed disc by disc, is its derivative as a function
of class `C^(r + 1)` (`TauCeti.LocallyAnalytic.toClassC_derivative`), since both are derivatives
of the same function on `ℤ_p`, which has no isolated points.

## Main definitions

* `TauCeti.AnalyticStage.toClassC S r`: evaluation `LA_h(E) →L[S] C^r(ℤ_p, E)`.
* `TauCeti.LocallyAnalytic.toClassC S r`: evaluation of locally analytic functions as an `S`-linear
  map into `C^r(ℤ_p, E)`, restricting to `TauCeti.AnalyticStage.toClassC S r` on each stage.

## Main results

* `TauCeti.AnalyticStage.exists_norm_toClassC_le`: there is a constant `B` with
  `‖c‖_{C^r} ≤ B p ^ (r h) ‖c‖_{LA_h}` for every level `h` and every `c ∈ LA_h(E)`.
* `TauCeti.LocallyAnalytic.toClassC_mahlerTerm`: the locally analytic Mahler term
  `x ↦ (x choose n) • e` is sent to the Mahler term of class `C^r`.
* `TauCeti.LocallyAnalytic.denseRange_toClassC`: the locally analytic functions are dense in
  `C^r(ℤ_p, E)`.
* `TauCeti.LocallyAnalytic.dense_map_toClassC_locallyPolynomial`: already the locally polynomial
  functions of degree at most `N` are dense in `C^r(ℤ_p, E)`, for `⌊r⌋ ≤ N`.
* `TauCeti.LocallyAnalytic.toClassC_derivative`: the inclusion commutes with differentiation.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), §I.5.1 and §II.1,
  Lemma II.1.1.
-/

public noncomputable section

open Filter Topology Nat PadicInt
open scoped NNReal ZeroAtInfty

variable {p : ℕ} [hp : Fact p.Prime]

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [Module ℤ_[p] E] [IsBoundedSMul ℤ_[p] E]
  [IsUltrametricDist E] [CompleteSpace E]
  (S : Type*) [SeminormedRing S] [Module S E] [IsBoundedSMul S E] [SMulCommClass ℤ_[p] S E]

namespace AnalyticStage

variable {h : ℕ}

/-- The weighted Mahler coefficients of the evaluation of `c ∈ LA_h(E)` are bounded by its Amice
coordinates, given a bound `B p ^ (r h)` for the digit weights against the factorial weights. -/
private theorem weight_mul_norm_mahlerEquiv_eval_le {r : ℝ≥0} {B : ℝ}
    (hB : ∀ n h : ℕ, (p : ℝ) ^ ((r : ℝ) * (p.digits n).length) * ‖((n / p ^ h)! : ℚ_[p])‖ ≤
      B * (p : ℝ) ^ ((r : ℝ) * h))
    (c : AnalyticStage p h E) (n : ℕ) :
    ClassC.weight p r n * ‖mahlerEquiv E (eval S c) n‖ ≤
      B * (p : ℝ) ^ ((r : ℝ) * h) * ‖(amiceEquiv p h S).symm c n‖ := by
  rw [mahlerEquiv_eval, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  calc ClassC.weight p r n * ‖((n / p ^ h)! : ℤ_[p]) • (amiceEquiv p h S).symm c n‖
      ≤ ClassC.weight p r n * (‖((n / p ^ h)! : ℚ_[p])‖ * ‖(amiceEquiv p h S).symm c n‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans_eq ?_)
          (ClassC.weight_pos r n).le
        simp [PadicInt.norm_def]
    _ = ClassC.weight p r n * ‖((n / p ^ h)! : ℚ_[p])‖ * ‖(amiceEquiv p h S).symm c n‖ :=
        (mul_assoc _ _ _).symm
    _ ≤ B * (p : ℝ) ^ ((r : ℝ) * h) * ‖(amiceEquiv p h S).symm c n‖ :=
        mul_le_mul_of_nonneg_right ((ClassC.weight_def r n).symm ▸ hB n h) (norm_nonneg _)

/-- The weighted Mahler coefficients of the evaluation of `c ∈ LA_h(E)` are bounded by
`B p ^ (r h) ‖c‖`, for a constant `B` independent of `h`. -/
private theorem exists_weight_mul_norm_mahlerEquiv_eval_le (r : ℝ≥0) :
    ∃ B, ∀ (h : ℕ) (c : AnalyticStage p h E) (n : ℕ),
      ClassC.weight p r n * ‖mahlerEquiv E (eval S c) n‖ ≤
        B * (p : ℝ) ^ ((r : ℝ) * h) * ‖c‖ := by
  obtain ⟨B, hB⟩ := exists_rpow_length_digits_mul_norm_factorial_le p r.val_nonneg
  have hB0 : 0 ≤ B := zero_le_one.trans (by simpa using hB 0 0)
  refine ⟨B, fun h c n ↦ (weight_mul_norm_mahlerEquiv_eval_le S hB c n).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (((amiceEquiv p h S).symm c).norm_coe_le_norm n).trans_eq
    ((amiceEquiv p h S).symm.norm_map c)

/-- The function defined by `c ∈ LA_h(E)` is of class `C^r`: its weighted Mahler coefficients
`p ^ (r ℓ(n)) ‖aₙ‖` tend to zero. -/
theorem tendsto_weight_mul_norm_mahlerEquiv_eval (r : ℝ≥0) (c : AnalyticStage p h E) :
    Tendsto (fun n ↦ ClassC.weight p r n * ‖mahlerEquiv E (eval S c) n‖) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_rpow_length_digits_mul_norm_factorial_le p r.val_nonneg
  have hd : Tendsto (fun n ↦ ‖(amiceEquiv p h S).symm c n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using
      (tendsto_zero_iff_norm_tendsto_zero.1 ((amiceEquiv p h S).symm c).tendsto_cofinite)
  refine squeeze_zero (fun n ↦ mul_nonneg (ClassC.weight_pos r n).le (norm_nonneg _))
    (weight_mul_norm_mahlerEquiv_eval_le S hB c) ?_
  simpa using hd.const_mul (B * (p : ℝ) ^ ((r : ℝ) * h))

variable (r : ℝ≥0)

/-- **Functions analytic on the discs of level `h` are of class `C^r`.** Evaluation of the analytic
stage `LA_h(E)` as a continuous linear map into `C^r(ℤ_p, E)`. -/
def toClassC : AnalyticStage p h E →L[S] ClassC p E r :=
  LinearMap.mkContinuousOfExistsBound
    { toFun c := ⟨eval S c, tendsto_weight_mul_norm_mahlerEquiv_eval S r c⟩
      map_add' c d := ClassC.toContinuousMap_injective (map_add (eval S) c d)
      map_smul' a c := ClassC.toContinuousMap_injective (map_smul (eval S) a c) } <| by
    obtain ⟨B, hB⟩ := exists_weight_mul_norm_mahlerEquiv_eval_le (p := p) (E := E) S r
    exact ⟨B * (p : ℝ) ^ ((r : ℝ) * h), fun c ↦ ClassC.norm_le_iff.2 (hB h c)⟩

@[simp]
theorem toContinuousMap_toClassC (c : AnalyticStage p h E) :
    (toClassC S r c).toContinuousMap = eval S c :=
  (rfl)

variable (p E) in
/-- **The analytic stages embed into `C^r` uniformly.** There is a constant `B`, independent of the
level `h`, with `‖c‖_{C^r} ≤ B p ^ (r h) ‖c‖` for every level `h` and every `c ∈ LA_h(E)`. -/
theorem exists_norm_toClassC_le :
    ∃ B, ∀ (h : ℕ) (c : AnalyticStage p h E),
      ‖toClassC S r c‖ ≤ B * (p : ℝ) ^ ((r : ℝ) * h) * ‖c‖ := by
  obtain ⟨B, hB⟩ := exists_weight_mul_norm_mahlerEquiv_eval_le (p := p) (E := E) S r
  exact ⟨B, fun h c ↦ ClassC.norm_le_iff.2 (hB h c)⟩

end AnalyticStage

namespace LocallyAnalytic

/-- Every locally analytic function is of class `C^r`, for every `r ≥ 0`. -/
theorem tendsto_weight_mul_norm_mahlerEquiv_eval (r : ℝ≥0) (f : LocallyAnalytic p S E) :
    Tendsto (fun n ↦ ClassC.weight p r n * ‖mahlerEquiv E (eval S f) n‖) atTop (𝓝 0) := by
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  rw [eval_ofStage]
  exact AnalyticStage.tendsto_weight_mul_norm_mahlerEquiv_eval S r c

variable (r : ℝ≥0)

/-- **Locally analytic functions are of class `C^r`.** Evaluation of locally analytic functions
as an `S`-linear map into `C^r(ℤ_p, E)`. -/
def toClassC : LocallyAnalytic p S E →ₗ[S] ClassC p E r where
  toFun f := ⟨eval S f, tendsto_weight_mul_norm_mahlerEquiv_eval S r f⟩
  map_add' f g := ClassC.toContinuousMap_injective (map_add (eval S) f g)
  map_smul' a f := ClassC.toContinuousMap_injective (map_smul (eval S) a f)

@[simp]
theorem toContinuousMap_toClassC (f : LocallyAnalytic p S E) :
    (toClassC S r f).toContinuousMap = eval S f :=
  (rfl)

/-- On each analytic stage, the inclusion of the locally analytic functions into `C^r` is the
stage inclusion `TauCeti.AnalyticStage.toClassC`. -/
@[simp]
theorem toClassC_ofStage {h : ℕ} (c : AnalyticStage p h E) :
    toClassC S r (ofStage S h c) = AnalyticStage.toClassC S r c :=
  ClassC.toContinuousMap_injective (eval_ofStage S h c)

/-- The inclusion of locally analytic functions into `C^r` is continuous for every `r ≥ 0`. -/
@[fun_prop]
theorem continuous_toClassC :
    Continuous (toClassC (p := p) (E := E) S r) :=
  (continuous_iff S _).2 fun h ↦ by
    simpa only [toClassC_ofStage] using (AnalyticStage.toClassC S r).continuous

section

variable {r} {ι : Type*} {l : Filter ι} {f : ι → LocallyAnalytic p S E}

/-- A family whose `C^r` norms tend to infinity has no locally analytic limit. -/
theorem not_tendsto_of_tendsto_norm_toClassC_atTop [l.NeBot]
    (hf : Tendsto (fun i ↦ ‖toClassC S r (f i)‖) l atTop) (g : LocallyAnalytic p S E) :
    ¬ Tendsto f l (𝓝 g) := fun hg ↦
  not_tendsto_nhds_of_tendsto_atTop hf ‖toClassC S r g‖
    (((continuous_toClassC S r).tendsto g).comp hg).norm

/-- A family whose `C^r` norms tend to infinity eventually leaves the image of every
bounded subset of each fixed analytic stage. -/
theorem eventually_notMem_image_ofStage
    (hf : Tendsto (fun i ↦ ‖toClassC S r (f i)‖) l atTop)
    {h : ℕ} {s : Set (AnalyticStage p h E)} (hs : Bornology.IsBounded s) :
    ∀ᶠ i in l, f i ∉ ofStage S h '' s := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hs
  obtain ⟨C, hC⟩ := AnalyticStage.exists_norm_toClassC_le p E S r
  let A := C * (p : ℝ) ^ ((r : ℝ) * h)
  filter_upwards [hf.eventually (eventually_gt_atTop (|A| * B))] with i hi
  rintro ⟨c, hc, heq⟩
  rw [← heq, toClassC_ofStage] at hi
  exact hi.not_ge ((hC h c).trans (mul_le_mul (le_abs_self A) (hB c hc)
    (norm_nonneg _) (abs_nonneg _)))

end

/-- The inclusion of the locally analytic functions into `C^r` sends the locally analytic Mahler
term `x ↦ (x choose n) • e` to the Mahler term of class `C^r`. -/
@[simp]
theorem toClassC_mahlerTerm (e : E) (n : ℕ) :
    toClassC S r (mahlerTerm p S e n) = ClassC.mahlerTerm r e n :=
  ClassC.toContinuousMap_injective <| by
    rw [toContinuousMap_toClassC, ClassC.toContinuousMap_mahlerTerm, eval_mahlerTerm]

variable (p E) in
/-- The locally analytic functions are dense in `C^r(ℤ_p, E)`: the partial sums of the Mahler
series of a function of class `C^r` are locally analytic. -/
theorem denseRange_toClassC : DenseRange (toClassC (p := p) (E := E) S r) := fun f ↦
  mem_closure_of_tendsto f.hasSum_mahlerTerm <| Eventually.of_forall fun t ↦
    ⟨∑ n ∈ t, mahlerTerm p S (mahlerEquiv E f.toContinuousMap n) n, by simp⟩

variable (p E) {r} in
/-- **Locally polynomial functions are dense in `C^r`.** The locally polynomial functions of degree
at most `N` are dense in `C^r(ℤ_p, E)` as soon as `⌊r⌋ ≤ N`, that is, `r < N + 1`. -/
theorem dense_map_toClassC_locallyPolynomial {N : ℕ∞} (hN : (⌊r⌋₊ : ℕ∞) ≤ N) :
    Dense ((locallyPolynomial p E S N).map (toClassC S r) : Set (ClassC p E r)) := by
  -- It is enough to approximate the locally analytic functions. By the comparison of the stage
  -- `LA_l` with `C^r`, the Taylor polynomials of degree `⌊r⌋` on the discs of level `l` converge.
  refine dense_closure.mp ((denseRange_toClassC p E S r).mono ?_)
  rintro _ ⟨f, rfl⟩
  obtain ⟨h, c, rfl⟩ := exists_ofStage S f
  obtain ⟨B, hB⟩ := AnalyticStage.exists_norm_toClassC_le p E S r
  have hr : (r : ℝ) < ⌊r⌋₊ + 1 := by exact_mod_cast Nat.lt_floor_add_one r
  let T (m : ℕ) : AnalyticStage p (m + h) E :=
    AnalyticStage.transitionLE S (Nat.le_add_left h m) c
  refine mem_closure_of_tendsto (b := atTop)
    (f := fun m ↦ toClassC S r (ofStage S (m + h)
      (AnalyticStage.polynomialTruncation S ⌊r⌋₊ (T m)))) ?_ (Eventually.of_forall fun m ↦
        ⟨_, ofStage_mem_locallyPolynomial hN (AnalyticStage.polynomialTruncation_mem S _), rfl⟩)
  have hlim :=
    (AnalyticStage.tendsto_rpow_mul_norm_transitionLE_sub_polynomialTruncation S hr c).const_mul B
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hlim
  rw [← ofStage_transitionLE S (Nat.le_add_left h m) c, toClassC_ofStage, toClassC_ofStage,
    norm_sub_rev, ← map_sub, ← mul_assoc]
  exact hB (m + h) _

section Derivative

open Asymptotics

variable [NormedSpace ℚ_[p] E] (𝕜 : Type*) [NormedField 𝕜]
  [NeZero (p : 𝕜)] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℤ_[p] 𝕜 E]

/-- **The inclusion of the locally analytic functions into `C^r` commutes with differentiation**:
the derivative of a locally analytic function `f`, computed disc by disc, is the derivative of `f`
as a function of class `C^(r + 1)`. -/
theorem toClassC_derivative (f : LocallyAnalytic p 𝕜 E) :
    toClassC 𝕜 r (derivative 𝕜 f) = ClassC.derivative 𝕜 (toClassC 𝕜 (r + 1) f) := by
  ext x
  symm
  refine ClassC.derivative_apply_eq_of_isLittleO 𝕜 _ ?_
  simp only [← ClassC.coe_toContinuousMap, toContinuousMap_toClassC]
  -- The remainder of `f` is quadratic on the discs of some level `h`, hence `o(y - x)`.
  obtain ⟨h, C, hC⟩ := exists_norm_eval_sub_sub_smul_eval_derivative_le 𝕜 f
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (IsBigO.of_bound C ?_).trans_isLittleO (isLittleO_pow_sub_sub x one_lt_two)
  filter_upwards [Metric.closedBall_mem_nhds x (by positivity : (0 : ℝ) < p ^ (-(h : ℤ)))]
    with y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  simpa using hC x y hy

end Derivative

end LocallyAnalytic

end TauCeti
