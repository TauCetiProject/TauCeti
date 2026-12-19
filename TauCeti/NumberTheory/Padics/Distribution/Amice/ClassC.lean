/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import TauCeti.NumberTheory.Padics.MahlerBasis.ClassC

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

## Main definitions

* `TauCeti.AnalyticStage.toClassC S r`: evaluation `LA_h(E) →L[S] C^r(ℤ_p, E)`.
* `TauCeti.LocallyAnalytic.toClassC S r`: evaluation of locally analytic functions as an `S`-linear
  map into `C^r(ℤ_p, E)`, restricting to `TauCeti.AnalyticStage.toClassC S r` on each stage.

## Main results

* `TauCeti.AnalyticStage.exists_norm_toClassC_le`: there is a constant `B` with
  `‖c‖_{C^r} ≤ B p ^ (r h) ‖c‖_{LA_h}` for every level `h` and every `c ∈ LA_h(E)`.
* `TauCeti.LocallyAnalytic.toClassC_mahlerTerm`: the locally analytic Mahler term
  `x ↦ (x choose n) • e` is sent to the Mahler term of class `C^r`.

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

/-- The inclusion of the locally analytic functions into `C^r` sends the locally analytic Mahler
term `x ↦ (x choose n) • e` to the Mahler term of class `C^r`. -/
@[simp]
theorem toClassC_mahlerTerm (e : E) (n : ℕ) :
    toClassC S r (mahlerTerm p S e n) = ClassC.mahlerTerm r e n :=
  ClassC.toContinuousMap_injective <| by
    rw [toContinuousMap_toClassC, ClassC.toContinuousMap_mahlerTerm, eval_mahlerTerm]

end LocallyAnalytic

end TauCeti
