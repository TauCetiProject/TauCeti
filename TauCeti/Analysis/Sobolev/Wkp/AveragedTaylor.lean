/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.RankOne
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.Sobolev.PolynomialApproximation.AveragedTaylor
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.Polynomial
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedGradient.Integral
import TauCeti.Analysis.Calculus.Taylor.Pairing.Basic
import TauCeti.Analysis.Calculus.Taylor.Pairing.Polynomial
import TauCeti.Analysis.Sobolev.WeakDeriv.TaylorPairing
import TauCeti.Analysis.Sobolev.Wkp.IntegrationByParts
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Integral.ClosedBall

/-!
# Averaged Taylor polynomials, weak-derivative commutation, and diameter bounds on `W^{k,p}`

On `W^{k,p}(Ω)` (`1 ≤ p ≤ ∞`, without smooth-function density):
* `TauCeti.Wkp.iteratedFDeriv_sum_setIntegral_iteratedFDeriv`: Brenner–Scott Proposition 4.1.17
  weak-derivative commutation for averaged Taylor pairings along arbitrary direction tuples.
* `TauCeti.Wkp.fderiv_setIntegral_fullContractL_sub_zero_eq` and
  `TauCeti.Wkp.fderiv_setIntegral_fullContractL_sub_succ_eq`: coordinate-free spatial derivative
  commutation for compactly supported weights continuous on `tsupport`.
* `TauCeti.Wkp.setIntegral_fullContractL_sub_iteratedGradient_mul_mem_polynomialsDegLE`,
  `TauCeti.Wkp.norm_setIntegral_value_mul_le_of_support_subset_closedBall`, and
  `TauCeti.Wkp.norm_setIntegral_fullContractL_sub_iteratedGradient_mul_le`: membership in
  `TauCeti.polynomialsDegLE` and explicit `Lᵖ → L^∞` diameter and chunkiness bounds.

For the averaged Taylor polynomial `Q^m = TauCeti.averagedTaylorPolynomialLp` on
`EuclideanSpace ℝ ι`, with a cutoff `φ` compactly supported in `Ω`:
* `TauCeti.HasWeakLineDerivOn.fderiv_averagedTaylorPolynomialLp`: if `f'` is a weak derivative of
  `f` in the direction `h`, then `∂_h (Q^{m+1} f) = Q^m f'`.
* `TauCeti.Wkp.averagedTaylorPolynomialLp_value_apply`: for `u ∈ W^{m,p}(Ω)`, the derivative form
  `Q^m u (x) = ∫ u φ + ∑_{j < m} ((j + 1)!)⁻¹ ∫ (D^{j+1} u)(y)⟨x - y⟩^{j+1} φ(y) dy`, and
  `TauCeti.Wkp.norm_averagedTaylorPolynomialLp_value_apply_le`, the resulting bound of `Q^m u` on
  `closure Ω` by the seminorms `|u|_{j,p}`, `j ≤ m`, weighted by powers of `diam Ω`.
* `TauCeti.Wkp.averagedTaylorPolynomialL`: on a bounded `Ω`, `u ↦ Q^m u` as a continuous linear
  map on `W^{k,p}(Ω)` with range in the polynomial classes of degree at most `m`. It fixes them
  when `∫ φ = 1` (`TauCeti.Wkp.averagedTaylorPolynomialL_eq_self_of_mem_polynomialClasses`),
  leaves the seminorms of order above `m` of `u - Q^m u` equal to those of `u`
  (`TauCeti.Wkp.seminorm_sub_averagedTaylorPolynomialL`), commutes with lowering the
  exponent (`TauCeti.Wkp.ofExponentLEL_averagedTaylorPolynomialL`, and
  `TauCeti.Wkp.averagedTaylorPolynomialLp_value_ofExponentLEL` for the polynomial itself), and
  commutes with weak directional derivatives, `∂_v (Q^{m+1} u) = Q^m (∂_v u)`
  (`TauCeti.Wkp.lineDerivL_averagedTaylorPolynomialL`,
  `TauCeti.Wkp.iteratedLineDerivL_averagedTaylorPolynomialL`).

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Proposition 4.1.17 and Lemma 4.3.1.
-/

public section

noncomputable section

namespace TauCeti.Wkp

open _root_.MeasureTheory IteratedGradient Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
private theorem fderiv_setIntegral_taylorKernelTerm_mul {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u u' : E → ℝ} {h : E} (hu : HasWeakLineDerivOn mu Omega u u' h)
    (d : ℕ) {φ : E → ℝ} (hφ : ContDiff ℝ (d + 1) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Omega) (x : E) :
    fderiv ℝ (fun x' => ∫ y in Omega, taylorKernelTerm (⇑b) φ (d + 1) x' y * u y ∂mu) x h =
      ∫ y in Omega, taylorKernelTerm (⇑b) φ d x y * u' y ∂mu := by
  rw [funext (setIntegral_taylorKernelTerm_mul_eq (⇑b) hφ hφc hφs hu.locallyIntegrableOn),
    setIntegral_taylorKernelTerm_mul_eq (⇑b) (hφ.of_le (by exact_mod_cast Nat.le_succ d))
      hφc hφs hu.locallyIntegrableOn_deriv,
    hu.fderiv_const_mul_sum_setIntegral_iteratedFDeriv_prod_inner_sub_mul b _ d hφ hφc hφs x,
    Nat.factorial_succ]
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  push_cast; field_simp [hd1]; ring

private theorem iteratedFDerivAlong_ofFn_sum_eq_of_ge
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ} (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Omega) :
    ∀ (j d : ℕ) (u : Wkp mu Omega p (j + 1)), ContDiff ℝ (d + j + 1) φ →
      ∀ (v : Fin (j + 1) → E) (x : E),
      iteratedFDerivAlong ℝ (List.ofFn v)
        (fun x' => ∫ y in Omega,
          taylorKernelTerm (⇑b) φ (d + j + 1) x' y * value (j + 1) u y ∂mu) x =
        ∫ y in Omega, taylorKernelTerm (⇑b) φ d x y *
          evalTupleL j (v ∘ Fin.rev) (iteratedGradient j u y) ∂mu
  | 0, d, u, hφ, v, x => by
      have hw : HasWeakLineDerivOn mu Omega (value 1 u)
          (fun y => evalTupleL 0 (v ∘ Fin.rev) (iteratedGradient 0 u y)) (v 0) :=
        ((hasWeakFDerivOn_value u).hasWeakLineDerivOn (v 0)).congr_ae_deriv
          (.of_forall fun _ => by simp [real_inner_comm])
      simp only [Nat.zero_add, List.ofFn_succ, List.ofFn_zero, iteratedFDerivAlong_cons_apply,
        iteratedFDerivAlong_nil]
      simp only [Nat.add_zero] at hφ ⊢
      exact fderiv_setIntegral_taylorKernelTerm_mul b hw d hφ hφc hφs x
  | j + 1, d, u, hφ, v, x => by
      have hidx : d + (j + 1) + 1 = (d + 1) + j + 1 := by omega
      have hih : iteratedFDerivAlong ℝ (List.ofFn (Fin.tail v))
          (fun x' => ∫ y in Omega, taylorKernelTerm (⇑b) φ (d + (j + 1) + 1) x' y *
            value (j + 1 + 1) u y ∂mu) =
          fun x' => ∫ y in Omega, taylorKernelTerm (⇑b) φ (d + 1) x' y *
            evalTupleL j ((Fin.tail v) ∘ Fin.rev)
              (iteratedGradient j (lowerOrder (j + 1) u) y) ∂mu := funext fun x' => by
        have hval : value (j + 1 + 1) u = value (j + 1) (lowerOrder (j + 1) u) :=
          value_succ (j + 1) u
        simp_rw [hidx, hval]
        exact iteratedFDerivAlong_ofFn_sum_eq_of_ge b hφc hφs j (d + 1)
          (lowerOrder (j + 1) u) (hφ.of_le (by norm_cast; omega)) (Fin.tail v) x'
      have hw : HasWeakLineDerivOn mu Omega
          (fun y => evalTupleL j ((Fin.tail v) ∘ Fin.rev)
            (iteratedGradient j (lowerOrder (j + 1) u) y))
          (fun y => evalTupleL (j + 1) (v ∘ Fin.rev) (iteratedGradient (j + 1) u y)) (v 0) :=
        (((hasWeakFDerivOn_iteratedGradient j u).clm_comp
          (evalTupleL j ((Fin.tail v) ∘ Fin.rev))).hasWeakLineDerivOn (v 0)).congr_ae_deriv
            (.of_forall fun _ => by
              simp only [evalTupleL_succ, ContinuousLinearMap.comp_apply,
                Fin.init_comp_rev, Function.comp_apply, Fin.rev_last, Fin.tail_def]
              rw [ContinuousLinearMap.apply_apply])
      simp only [Fin.tail_def] at hih
      rw [List.ofFn_succ, iteratedFDerivAlong_cons_apply, hih]
      exact fderiv_setIntegral_taylorKernelTerm_mul b hw d (hφ.of_le (by norm_cast; omega))
        hφc hφs x

/-- **Mixed weak derivative commutation for averaged Taylor pairings.**
For `u ∈ W^{j+1,p}(Ω)` (`1 ≤ p ≤ ∞`),
`v : Fin (j + 1) → E`, and `φ : E → ℝ` of class `C^m` compactly supported in `Ω`, evaluating the
order-`(j + 1)` derivative of the degree-`m` averaged Taylor pairing of `u` at `v` yields the
degree-`(m - j - 1)` averaged Taylor pairing of the corresponding weak derivative component
`evalTupleL j (v ∘ Fin.rev) (Wkp.iteratedGradient j u ·)`. The reversal accounts for the order
of the nested continuous linear maps. If `m ≤ j`, both sides vanish. -/
theorem iteratedFDeriv_sum_setIntegral_iteratedFDeriv
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (j m : ℕ) (u : Wkp mu Omega p (j + 1))
    {φ : E → ℝ} (hφ : ContDiff ℝ m φ) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Omega)
    (x : E) (v : Fin (j + 1) → E) :
    iteratedFDeriv ℝ (j + 1) (fun x' => ∑ r ∈ Finset.range (m + 1),
      ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * ∑ I : Fin r → ι, ∫ y in Omega,
        iteratedFDeriv ℝ r (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z) y (b ∘ I) *
          value (j + 1) u y ∂mu) x v =
      ∑ d ∈ Finset.range (m - j), ((-1 : ℝ) ^ d / (d.factorial : ℝ)) * ∑ J : Fin d → ι,
        ∫ y in Omega, iteratedFDeriv ℝ d (fun z => (∏ l : Fin d, ⟪b (J l), x - z⟫_ℝ) * φ z)
          y (b ∘ J) * evalTupleL j (v ∘ Fin.rev) (iteratedGradient j u y) ∂mu := by
  let term (r : ℕ) (x' : E) : ℝ :=
    ∫ y in Omega, taylorKernelTerm (⇑b) φ r x' y * value (j + 1) u y ∂mu
  have hloc : LocallyIntegrableOn (value (j + 1) u) Omega mu := Lp.locallyIntegrableOn _ Fact.out
  have hI : ∀ {k : ℕ∞ω} {r : ℕ}, r ≤ m → ∀ I : Fin r → ι, ContDiff ℝ k (fun x' =>
      ∫ y in Omega, iteratedFDeriv ℝ r (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z)
        y (b ∘ I) * value (j + 1) u y ∂mu) := fun hr I =>
    contDiff_setIntegral_iteratedFDeriv_prod_inner_sub_mul (b ∘ I)
      (hφ.of_le (by norm_cast)) hφc hφs hloc
  have hS_smooth : ∀ {k : ℕ∞ω} {r : ℕ}, r ≤ m → ContDiff ℝ k (fun x' => ∑ I : Fin r → ι,
      ∫ y in Omega, iteratedFDeriv ℝ r (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z)
        y (b ∘ I) * value (j + 1) u y ∂mu) := fun hr => ContDiff.sum fun I _ => hI hr I
  have hterm_eq : ∀ {r : ℕ}, r ≤ m →
      term r = fun x' => ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * ∑ I : Fin r → ι,
        ∫ y in Omega, iteratedFDeriv ℝ r (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z)
          y (b ∘ I) * value (j + 1) u y ∂mu := fun hrm => funext fun x' =>
    setIntegral_taylorKernelTerm_mul_eq (⇑b) (hφ.of_le (by exact_mod_cast hrm)) hφc hφs hloc x'
  have hterm_smooth : ∀ {k : ℕ∞ω}, ∀ r ∈ Finset.range (m + 1), ContDiff ℝ k (term r) :=
    fun r hr => by
      have hrm : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      rw [hterm_eq hrm]
      exact contDiff_const.mul (hS_smooth hrm)
  have hvanish : ∀ r ≤ m, r ≤ j →
      iteratedFDerivAlong ℝ (List.ofFn v) (term r) x = 0 := fun r hrm hrj => by
    rw [hterm_eq hrm,
      congrFun (iteratedFDerivAlong_const_mul (n := ∞) (hS_smooth hrm) _ _ (by simp)) x,
      iteratedFDerivAlong_fun_sum (n := ∞) Finset.univ (fun I _ => hI hrm I) _ (by simp),
      Finset.sum_eq_zero fun I _ => by
        simpa only [Function.comp_apply] using
          iteratedFDerivAlong_setIntegral_iteratedFDeriv_prod_inner_sub_mul_eq_zero (b ∘ I)
            (hφ.of_le (by norm_cast)) hφc hφs hloc _ (by simp; omega) x, mul_zero]
  have hgoal : (fun x' => ∑ r ∈ Finset.range (m + 1), term r x') =
      fun x' => ∑ r ∈ Finset.range (m + 1), ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * ∑ I : Fin r → ι,
        ∫ y in Omega, iteratedFDeriv ℝ r (fun z => (∏ l : Fin r, ⟪b (I l), x' - z⟫_ℝ) * φ z)
          y (b ∘ I) * value (j + 1) u y ∂mu := funext fun x' =>
    Finset.sum_congr rfl fun r hr =>
      congrFun (hterm_eq (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))) x'
  rw [← hgoal, ← iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
      (ContDiff.sum hterm_smooth) v x,
    iteratedFDerivAlong_fun_sum (n := ∞) _ hterm_smooth _ (by simp)]
  rcases lt_or_ge j m with hjm | hmj
  · have hm_split : m + 1 = (j + 1) + (m - j) := by omega
    rw [hm_split, Finset.sum_range_add, Finset.sum_eq_zero fun r hr =>
      hvanish r ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)).trans hjm.le)
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)), zero_add]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d + j + 1 ≤ m := by have := Finset.mem_range.1 hd; omega
    have heq_idx : j + 1 + d = d + j + 1 := by omega
    have hloc_g : LocallyIntegrableOn
        (fun y => evalTupleL j (v ∘ Fin.rev) (iteratedGradient j u y)) Omega mu :=
      (evalTupleL j (v ∘ Fin.rev)).locallyIntegrableOn_comp (Lp.locallyIntegrableOn _ Fact.out)
    dsimp only [term]; rw [heq_idx, iteratedFDerivAlong_ofFn_sum_eq_of_ge b hφc hφs j d u
      (hφ.of_le (by norm_cast)) v x]
    exact setIntegral_taylorKernelTerm_mul_eq (⇑b)
      (hφ.of_le (by exact_mod_cast (by omega : d ≤ m))) hφc hφs hloc_g x
  · rw [Nat.sub_eq_zero_of_le hmj, Finset.range_zero, Finset.sum_empty]
    exact Finset.sum_eq_zero fun r hr => hvanish r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr))
      ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)).trans hmj)

/-- **Coordinate-free spatial derivative of a first-order contracted weak-gradient integral.** -/
theorem fderiv_setIntegral_fullContractL_sub_zero_eq
    (u : Wkp mu Omega p 1) {φ : E → ℝ} (hφ : ContinuousOn φ (tsupport φ))
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Omega) (x h : E) :
    fderiv ℝ (fun x' => ∫ y in Omega, fullContractL 0 (x' - y) (iteratedGradient 0 u y) * φ y ∂mu)
      x h = ∫ y in Omega, φ y * value 0 (lineDerivL h 0 u) y ∂mu := by
  let b := stdOrthonormalBasis ℝ E
  let G := iteratedGradient 0 u
  have hw₁ : HasWeakLineDerivOn mu Omega (value 1 u) (fun y => ⟪h, G y⟫_ℝ) h :=
    ((hasWeakFDerivOn_value u).hasWeakLineDerivOn h).congr_ae_deriv
      (.of_forall fun _ => by simp [G, real_inner_comm])
  have hae := hw₁.ae_eq (hasWeakLineDerivOn_lineDerivL h 0 u)
  rw [fderiv_setIntegral_fullContractL_sub_mul_eq b 0 (Lp.locallyIntegrableOn G Fact.out) hφ hφc
    hφs x h]
  refine integral_congr_ae (hae.mono fun y hy => ?_)
  dsimp only at hy ⊢
  rw [← hy, ← (Equiv.funUnique (Fin 1) (Fin (Module.finrank ℝ E))).symm.sum_comp]
  congr 1
  calc ∑ i, ∑ p : Fin 1, ⟪b i, h⟫_ℝ * (∏ _ ∈ Finset.univ.erase p, ⟪b i, x - y⟫_ℝ) *
          evalTupleL 0 (b ∘ (Equiv.funUnique (Fin 1) _).symm i) (G y)
      = ∑ i, ⟪⟪b i, h⟫_ℝ • b i, G y⟫_ℝ :=
        Finset.sum_congr rfl fun _ _ => by simp [inner_smul_left]
    _ = ⟪h, G y⟫_ℝ := by rw [← sum_inner, b.sum_repr' h]

private theorem fderiv_setIntegral_fullContractL_sub_succ_eq_of_contDiff (k : ℕ)
    (u : Wkp mu Omega p (k + 2)) {ψ : E → ℝ} (hψ : ContDiff ℝ (k + 2) ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Omega) (x h : E) :
    fderiv ℝ (fun x' => ∫ y in Omega,
      fullContractL (k + 1) (x' - y) (iteratedGradient (k + 1) u y) * ψ y ∂mu) x h =
      (k + 2 : ℝ) * ∫ y in Omega,
        fullContractL k (x - y) (iteratedGradient k (lineDerivL h (k + 1) u) y) * ψ y ∂mu := by
  let b := stdOrthonormalBasis ℝ E
  rw [funext (setIntegral_fullContractL_sub_mul_eq_sum_iteratedFDeriv b (k + 1) u hψ hψc hψs),
    (hasWeakLineDerivOn_lineDerivL h (k + 1) u
      ).fderiv_const_mul_sum_setIntegral_iteratedFDeriv_prod_inner_sub_mul b ((-1 : ℝ) ^ (k + 2))
      (k + 1) hψ hψc hψs x,
    setIntegral_fullContractL_sub_mul_eq_sum_iteratedFDeriv b k (lineDerivL h (k + 1) u)
      (hψ.of_le (by exact_mod_cast Nat.le_succ (k + 1))) hψc hψs x, pow_succ (-1 : ℝ) (k + 1)]
  push_cast; ring

/-- **Coordinate-free spatial derivative of a higher-order contracted weak-gradient integral.** -/
theorem fderiv_setIntegral_fullContractL_sub_succ_eq (k : ℕ)
    (u : Wkp mu Omega p (k + 2)) {φ : E → ℝ} (hφ : ContinuousOn φ (tsupport φ))
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Omega) (x h : E) :
    fderiv ℝ (fun x' => ∫ y in Omega,
      fullContractL (k + 1) (x' - y) (iteratedGradient (k + 1) u y) * φ y ∂mu) x h =
      (k + 2 : ℝ) * ∫ y in Omega,
        fullContractL k (x - y) (iteratedGradient k (lineDerivL h (k + 1) u) y) * φ y ∂mu := by
  let b := stdOrthonormalBasis ℝ E
  let G₁ := iteratedGradient (k + 1) u
  let G₂ := iteratedGradient k (lineDerivL h (k + 1) u)
  have hG₁ : LocallyIntegrableOn G₁ Omega mu := Lp.locallyIntegrableOn G₁ Fact.out
  have hG₂ : LocallyIntegrableOn G₂ Omega mu := Lp.locallyIntegrableOn G₂ Fact.out
  let W₁ : E → ℝ := fun y => ∑ I : Fin (k + 2) → Fin (Module.finrank ℝ E),
    ∑ p : Fin (k + 2), ⟪b (I p), h⟫_ℝ * (∏ l ∈ Finset.univ.erase p, ⟪b (I l), x - y⟫_ℝ) *
      evalTupleL (k + 1) (b ∘ I) (G₁ y)
  let W₂ : E → ℝ := fun y => (k + 2 : ℝ) * fullContractL k (x - y) (G₂ y)
  have hW₁ : LocallyIntegrableOn W₁ Omega mu :=
    locallyIntegrableOn_finsetSum _ fun I _ => locallyIntegrableOn_finsetSum _ fun p _ => by
      have hc : Continuous fun y => ⟪b (I p), h⟫_ℝ *
          ∏ l ∈ Finset.univ.erase p, ⟪b (I l), x - y⟫_ℝ :=
        continuous_const.mul (continuous_finsetProd _ fun l _ =>
          (innerSL ℝ (b (I l))).continuous.comp (continuous_const.sub continuous_id))
      simpa only [Function.comp_apply, smul_eq_mul, mul_assoc] using
        ((evalTupleL (k + 1) (b ∘ I)).locallyIntegrableOn_comp hG₁).continuousOn_smul_of_isOpen
          Omega.isOpen hc.continuousOn
  have hW₂ : LocallyIntegrableOn W₂ Omega mu := by
    simpa only [W₂, smul_eq_mul, Function.comp_apply, Pi.sub_apply, id_eq] using
      (hG₂.continuousOn_clm_apply Omega.isOpen.isLocallyClosed
        (((contDiff_fullContractL (n := 0) k).continuous.comp
          (continuous_const.sub continuous_id)).continuousOn)).continuousOn_smul_of_isOpen
        Omega.isOpen (continuousOn_const (c := (k + 2 : ℝ)))
  have hrhs : ∀ g : E → ℝ, (k + 2 : ℝ) *
      (∫ y in Omega, fullContractL k (x - y) (G₂ y) * g y ∂mu) = ∫ y in Omega, g y * W₂ y ∂mu :=
    fun g => by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun Omega.isOpen.measurableSet fun _ _ => by dsimp only [W₂]; ring
  have hae : ∀ᵐ y ∂mu, y ∈ (Omega : Set E) → (W₁ - W₂) y = 0 :=
    Omega.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hW₁.sub hW₂) fun g hg hgc hgs => by
      have hwhole : ∀ w : E → ℝ, ∫ y, g y • w y ∂mu = ∫ y in Omega, g y * w y ∂mu := fun w => by
        simp_rw [smul_eq_mul]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hy => by
          rw [image_eq_zero_of_notMem_tsupport (hy <| hgs ·), zero_mul]).symm
      simp_rw [Pi.sub_apply, smul_sub]
      rw [integral_sub
          (hW₁.integrable_smul_left_of_hasCompactSupport hg.continuous.continuousOn hgc hgs)
          (hW₂.integrable_smul_left_of_hasCompactSupport hg.continuous.continuousOn hgc hgs),
        hwhole W₁, hwhole W₂, sub_eq_zero, ← hrhs g,
        ← fderiv_setIntegral_fullContractL_sub_mul_eq b (k + 1) hG₁
          hg.continuous.continuousOn hgc hgs x h]
      exact fderiv_setIntegral_fullContractL_sub_succ_eq_of_contDiff k u
        (hg.of_le (by simp)) hgc hgs x h
  rw [fderiv_setIntegral_fullContractL_sub_mul_eq b (k + 1) hG₁ hφ hφc hφs x h, hrhs φ]
  refine integral_congr_ae ((ae_restrict_iff' Omega.isOpen.measurableSet).2 ?_)
  exact hae.mono fun y hy hΩ => by simpa only [W₁] using congrArg (φ y * ·) (sub_eq_zero.1 (hy hΩ))

/-- On `W^{k+1,p}(Ω)` (`1 ≤ p ≤ ∞`), `x ↦ ∫_Ω fullContractL k (x - y) (iteratedGradient k u y) φ y`
belongs to `polynomialsDegLE ι m` whenever `k + 1 ≤ m` and `φ` is continuous on its compact
`tsupport φ ⊆ Ω`. -/
theorem setIntegral_fullContractL_sub_iteratedGradient_mul_mem_polynomialsDegLE
    {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ ι)} {k m : ℕ} (hkm : k + 1 ≤ m)
    (u : Wkp μ Ω p (k + 1)) {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContinuousOn φ (tsupport φ)) (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (fun x => ∫ y in Ω, fullContractL k (x - y) (iteratedGradient k u y) * φ y ∂μ) ∈
      polynomialsDegLE ι m :=
  setIntegral_fullContractL_sub_mul_mem_polynomialsDegLE hkm (Lp.locallyIntegrableOn _ Fact.out)
    hφ hφc hφs

/-- **Order-zero cutoff integral bound on `W^{k,p}(Ω)`.** -/
theorem norm_setIntegral_value_mul_le_of_support_subset_closedBall
    (hΩ_bdd : Bornology.IsBounded (Omega : Set E)) (k : ℕ) (u : Wkp mu Omega p k)
    {φ : E → ℝ} {x₀ : E} {ρ M γ : ℝ} (hρ : 0 < ρ) (hdiam : Metric.diam (Omega : Set E) ≤ γ * ρ)
    (hsupp : Function.support φ ⊆ Metric.closedBall x₀ ρ)
    (hφ : ∀ y ∈ (Omega : Set E), ‖φ y‖ ≤ M * ρ ^ (-(Module.finrank ℝ E : ℝ))) :
    ‖∫ y in Omega, value k u y * φ y ∂mu‖ ≤
      M * mu.real (Metric.ball (0 : E) 1) ^ (1 - 1 / p.toReal) *
        γ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) *
        Metric.diam (Omega : Set E) ^ (-(Module.finrank ℝ E : ℝ) / p.toReal) * ‖value k u‖ := by
  refine Lp.norm_setIntegral_le_of_support_subset_closedBall hΩ_bdd (value k u) hρ hdiam
    ((Function.support_mul_subset_right _ _).trans hsupp) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with y hy
  rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hφ y hy) (norm_nonneg _)

/-- **Uniform `Lᵖ(Ω) → L^∞(closure Ω)` diameter and chunkiness bound for contracted weak
derivatives.** -/
theorem norm_setIntegral_fullContractL_sub_iteratedGradient_mul_le
    (hΩ_bdd : Bornology.IsBounded (Omega : Set E)) (k : ℕ) (u : Wkp mu Omega p (k + 1))
    {x : E} (hx : x ∈ closure (Omega : Set E)) {φ : E → ℝ} {x₀ : E} {ρ M γ : ℝ} (hρ : 0 < ρ)
    (hdiam : Metric.diam (Omega : Set E) ≤ γ * ρ)
    (hsupp : Function.support φ ⊆ Metric.closedBall x₀ ρ)
    (hφ : ∀ y ∈ (Omega : Set E), ‖φ y‖ ≤ M * ρ ^ (-(Module.finrank ℝ E : ℝ))) :
    ‖∫ y in Omega, fullContractL k (x - y) (iteratedGradient k u y) * φ y ∂mu‖ ≤
      M * mu.real (Metric.ball (0 : E) 1) ^ (1 - 1 / p.toReal) *
        γ ^ ((Module.finrank ℝ E : ℝ) / p.toReal) *
        Metric.diam (Omega : Set E) ^ ((k + 1 : ℝ) - (Module.finrank ℝ E : ℝ) / p.toReal) *
        ‖iteratedGradient k u‖ :=
  norm_setIntegral_fullContractL_sub_mul_le hΩ_bdd k (iteratedGradient k u) hx hρ hdiam hsupp hφ

/-! ### The averaged Taylor polynomial of a Sobolev function -/

section AveragedTaylorPolynomial

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

omit [μ.IsAddHaarMeasure] in
/-- **Derivatives of averaged Taylor polynomials** (Brenner–Scott, Proposition 4.1.17). If `f'`
is a weak derivative of `f` on `Ω` in the direction `h`, and the `C^{m+1}` cutoff `φ` is compactly
supported in `Ω`, then differentiating the averaged Taylor polynomial of degree `m + 1` of `f` in
the direction `h` gives the averaged Taylor polynomial of degree `m` of `f'`. Only the one
derivative that is taken is required of `f`, and the exponents of `f` and `f'` may differ. -/
theorem _root_.TauCeti.HasWeakLineDerivOn.fderiv_averagedTaylorPolynomialLp
    [IsFiniteMeasureOnCompacts μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) (hsupp : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    {f : Lp ℝ p (μ.restrict Ω)} {f' : Lp ℝ q (μ.restrict Ω)} {h : EuclideanSpace ℝ ι}
    (hf : HasWeakLineDerivOn μ Ω f f' h) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (averagedTaylorPolynomialLp (μ.restrict Ω) p (m + 1) φ hφ hsupp f :
        EuclideanSpace ℝ ι → ℝ) x h =
      (averagedTaylorPolynomialLp (μ.restrict Ω) q m φ (hφ.of_le (by exact_mod_cast m.le_succ))
        hsupp f' : EuclideanSpace ℝ ι → ℝ) x := by
  let g (r : ℕ) (x' : EuclideanSpace ℝ ι) : ℝ :=
    ∫ y in Ω, taylorKernelTerm (EuclideanSpace.basisFun ι ℝ) φ r x' y * f y ∂μ
  -- The order-zero summand `∫ φ f` does not depend on the target point.
  have hQ : (averagedTaylorPolynomialLp (μ.restrict Ω) p (m + 1) φ hφ hsupp f :
      EuclideanSpace ℝ ι → ℝ) = fun x' => ∑ d ∈ Finset.range (m + 1), g (d + 1) x' + g 0 0 :=
    funext fun x' => by
      rw [averagedTaylorPolynomialLp_restrict_apply_eq_sum p hφ hsupp hφs, Finset.sum_range_succ']
      simp only [g, taylorKernelTerm_zero]
  have hφd : ∀ d ∈ Finset.range (m + 1), ContDiff ℝ (d + 1 : ℕ) φ := fun d hd =>
    hφ.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))
  rw [hQ, fderiv_add_const, fderiv_fun_sum fun d hd =>
      (contDiff_setIntegral_taylorKernelTerm_mul _ (hφd d hd) hsupp hφs
        hf.locallyIntegrableOn).differentiable one_ne_zero x,
    sum_apply, averagedTaylorPolynomialLp_restrict_apply_eq_sum q _ hsupp hφs]
  exact Finset.sum_congr rfl fun d hd =>
    fderiv_setIntegral_taylorKernelTerm_mul (EuclideanSpace.basisFun ι ℝ) hf d
      (by exact_mod_cast hφd d hd) hsupp hφs x

/-- **The averaged Taylor polynomial of a Sobolev function in derivative form** (Brenner–Scott,
§4.1). For `u ∈ W^{m,p}(Ω)` and a `C^m` cutoff `φ` compactly supported in `Ω`, integrating by
parts moves the derivatives in the averaged Taylor kernel onto `u`: the averaged Taylor polynomial
of degree `m` of `u` at `x` is
`∫ u φ + ∑_{j < m} ((j + 1)!)⁻¹ ∫ (D^{j+1} u)(y)⟨x - y⟩^{j+1} φ(y) dy`.
This is the average against `φ` of the Taylor polynomials of `u` of degree `m` centred at the
points of the support of `φ`, with weak derivatives in place of classical ones. -/
theorem averagedTaylorPolynomialLp_value_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (u : Wkp μ Ω p m) (x : EuclideanSpace ℝ ι) :
    (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (value m u) :
        EuclideanSpace ℝ ι → ℝ) x =
      ∫ y in Ω, value m u y * φ y ∂μ + ∑ j : Fin m, (((j : ℕ) + 1).factorial : ℝ)⁻¹ *
        ∫ y in Ω, fullContractL j (x - y)
          (iteratedGradient j (toOrderL (show (j : ℕ) + 1 ≤ m from j.isLt) u) y) * φ y ∂μ := by
  set b := EuclideanSpace.basisFun ι ℝ
  rw [averagedTaylorPolynomialLp_restrict_eq_sum_setIntegral_iteratedFDeriv,
    Finset.sum_range_succ', add_comm, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · simp [mul_comm]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [setIntegral_fullContractL_sub_mul_eq_sum_iteratedFDeriv b j _
      (hφ.of_le (by exact_mod_cast j.isLt)) hsupp hφs x, value_toOrderL]
    ring

/-- Lowering the integrability exponent of a Sobolev function does not change the averaged Taylor
polynomial of its value. -/
theorem averagedTaylorPolynomialLp_value_ofExponentLEL {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [IsFiniteMeasure (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))] (hpq : p ≤ q) (k m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (u : Wkp μ Ω q k) :
    averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (value k (ofExponentLEL hpq k u)) =
      averagedTaylorPolynomialLp (μ.restrict Ω) q m φ hφ hsupp (value k u) := by
  ext x
  simp only [averagedTaylorPolynomialLp_apply]
  exact integral_congr_ae ((value_ofExponentLEL_ae hpq k u).mono fun y hy ↦ by simp only [hy])

section Bounded

variable (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
include hΩ

/-- **Uniform bound for the averaged Taylor polynomial of a Sobolev function** (compare
Brenner–Scott, Lemma 4.3.1). Let `Ω` be bounded with `diam Ω ≤ γ ρ`, and let the
`C^m` cutoff `φ` be supported in `Ω` and in a closed ball of radius `ρ`, with
`|φ| ≤ M ρ^{-n}` on `Ω`. Then at every point of `closure Ω` the averaged Taylor polynomial of
degree `m` of `u ∈ W^{m,p}(Ω)` is bounded by
`M |B₁|^{1 - 1/p} γ^{n/p} ∑_{j ≤ m} (j!)⁻¹ (diam Ω)^{j - n/p} |u|_{j,p}`. -/
theorem norm_averagedTaylorPolynomialLp_value_apply_le {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    {x₀ : EuclideanSpace ℝ ι} {ρ M γ : ℝ} (hρ : 0 < ρ)
    (hdiam : Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ≤ γ * ρ)
    (hφρ : Function.support φ ⊆ Metric.closedBall x₀ ρ)
    (hφM : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ‖φ y‖ ≤ M * ρ ^ (-(Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ)))
    (u : Wkp μ Ω p m) {x : EuclideanSpace ℝ ι} (hx : x ∈ closure (Ω : Set (EuclideanSpace ℝ ι))) :
    ‖(averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (value m u) :
        EuclideanSpace ℝ ι → ℝ) x‖ ≤
      M * μ.real (Metric.ball (0 : EuclideanSpace ℝ ι) 1) ^ (1 - 1 / p.toReal) *
        γ ^ ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / p.toReal) *
        ∑ j : Fin (m + 1), ((j : ℕ).factorial : ℝ)⁻¹ * Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ^
          ((j : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) / p.toReal) *
          seminorm m j (Nat.lt_succ_iff.mp j.isLt) u := by
  rw [averagedTaylorPolynomialLp_value_apply hφ hsupp hφs u x, Fin.sum_univ_succ, mul_add,
    Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  · have h0 := norm_setIntegral_value_mul_le_of_support_subset_closedBall hΩ m u hρ hdiam hφρ hφM
    rw [neg_div] at h0
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, CharP.cast_eq_zero,
      zero_sub, seminorm_zero_apply]
    exact h0.trans_eq (by ring)
  · have hj := norm_setIntegral_fullContractL_sub_iteratedGradient_mul_le hΩ j
      (toOrderL (show (j : ℕ) + 1 ≤ m from j.isLt) u) hx hρ hdiam hφρ hφM
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, seminorm_succ_apply]
    exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans_eq (by ring)

/-- **The averaged Taylor polynomial of a Sobolev function**, as a Sobolev class. On a bounded open
set `Ω`, for a compactly supported `C^m` cutoff `φ`, this continuous linear map sends
`u ∈ W^{k,p}(Ω)` to the Sobolev class (`TauCeti.Wkp.polynomialL`) of the averaged Taylor polynomial
of degree at most `m` of the value of `u` (`TauCeti.averagedTaylorPolynomialLp`). Its range lies
in the polynomial classes of degree at most `m`
(`TauCeti.Wkp.averagedTaylorPolynomialL_mem_polynomialClasses`), and when `φ` is supported in `Ω`
with integral one it fixes them
(`TauCeti.Wkp.averagedTaylorPolynomialL_eq_self_of_mem_polynomialClasses`). -/
def averagedTaylorPolynomialL (k m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) : Wkp μ Ω p k →L[ℝ] Wkp μ Ω p k :=
  (polynomialL hΩ k m).comp ((averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp).comp
    (valueL k))

/-- `TauCeti.Wkp.averagedTaylorPolynomialL` is the Sobolev class of the averaged Taylor polynomial
of the value. -/
theorem averagedTaylorPolynomialL_apply (k m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (u : Wkp μ Ω p k) :
    averagedTaylorPolynomialL hΩ k m φ hφ hsupp u =
      polynomialL hΩ k m
        (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (value k u)) := by
  rw [averagedTaylorPolynomialL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    valueL_apply]

/-- The value of `TauCeti.Wkp.averagedTaylorPolynomialL` is the averaged Taylor polynomial of the
value, almost everywhere on `Ω`. -/
theorem value_averagedTaylorPolynomialL_ae (k m : ℕ) (φ : EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (u : Wkp μ Ω p k) :
    (value k (averagedTaylorPolynomialL hΩ k m φ hφ hsupp u) : EuclideanSpace ℝ ι → ℝ)
      =ᵐ[μ.restrict Ω] averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (value k u) := by
  rw [averagedTaylorPolynomialL_apply]
  exact value_polynomialL_ae hΩ k m _

/-- The averaged Taylor polynomial of degree at most `m` is a polynomial class of degree at most
`m`. -/
theorem averagedTaylorPolynomialL_mem_polynomialClasses {k m : ℕ} (φ : EuclideanSpace ℝ ι → ℝ)
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (u : Wkp μ Ω p k) :
    averagedTaylorPolynomialL hΩ k m φ hφ hsupp u ∈ polynomialClasses k m := by
  rw [averagedTaylorPolynomialL_apply]
  exact polynomialL_mem_polynomialClasses hΩ _

/-- **Polynomial reproduction.** If `φ` is supported in `Ω` with integral one, the averaged Taylor
polynomial of degree at most `m` of the Sobolev class of a polynomial of degree at most `m` is that
class. -/
@[simp]
theorem averagedTaylorPolynomialL_polynomialL {k m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (hint : ∫ y, φ y ∂μ = 1) (q : polynomialsDegLE ι m) :
    averagedTaylorPolynomialL hΩ k m φ hφ hsupp (polynomialL (mu := μ) (p := p) hΩ k m q) =
      polynomialL hΩ k m q := by
  have hval := value_polynomialL_ae (mu := μ) (p := p) hΩ k m q
  have hqLp : MemLp (q : EuclideanSpace ℝ ι → ℝ) p (μ.restrict Ω) := (Lp.memLp _).ae_eq hval
  have hvalue : value k (polynomialL (mu := μ) (p := p) hΩ k m q) = hqLp.toLp q :=
    Lp.ext (hval.trans hqLp.coeFn_toLp.symm)
  rw [averagedTaylorPolynomialL_apply, hvalue,
    averagedTaylorPolynomialLp_toLp_eq_self p hφ hsupp hφs hint q.property hqLp]

/-- **The averaged Taylor polynomial fixes polynomial classes.** If `φ` is supported in `Ω` with
integral one, `TauCeti.Wkp.averagedTaylorPolynomialL` is the identity on the polynomial classes of
degree at most `m`. -/
theorem averagedTaylorPolynomialL_eq_self_of_mem_polynomialClasses {k m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω)
    (hint : ∫ y, φ y ∂μ = 1) {u : Wkp μ Ω p k} (hu : u ∈ polynomialClasses k m) :
    averagedTaylorPolynomialL hΩ k m φ hφ hsupp u = u := by
  rw [← range_polynomialL hΩ] at hu
  obtain ⟨q, rfl⟩ := hu
  exact averagedTaylorPolynomialL_polynomialL hΩ hφ hsupp hφs hint q

/-- If `φ` is supported in `Ω` with integral one, `TauCeti.Wkp.averagedTaylorPolynomialL` is
idempotent: it is a projection onto the polynomial classes of degree at most `m`. -/
@[simp]
theorem averagedTaylorPolynomialL_averagedTaylorPolynomialL {k m : ℕ}
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω) (hint : ∫ y, φ y ∂μ = 1) (u : Wkp μ Ω p k) :
    averagedTaylorPolynomialL hΩ k m φ hφ hsupp (averagedTaylorPolynomialL hΩ k m φ hφ hsupp u) =
      averagedTaylorPolynomialL hΩ k m φ hφ hsupp u :=
  averagedTaylorPolynomialL_eq_self_of_mem_polynomialClasses hΩ hφ hsupp hφs hint
    (averagedTaylorPolynomialL_mem_polynomialClasses hΩ φ hφ hsupp u)

/-- Subtracting the averaged Taylor polynomial of degree at most `m` does not change any Sobolev
seminorm of order exceeding `m`; in particular `|u - Q^m u|_{m+1,p} = |u|_{m+1,p}`. -/
theorem seminorm_sub_averagedTaylorPolynomialL {j k m : ℕ} (hmj : m < j) (hj : j ≤ k)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (u : Wkp μ Ω p k) :
    seminorm k j hj (u - averagedTaylorPolynomialL hΩ k m φ hφ hsupp u) = seminorm k j hj u :=
  seminorm_sub_of_mem_polynomialClasses hmj hj u
    (averagedTaylorPolynomialL_mem_polynomialClasses hΩ φ hφ hsupp u)

/-- Order truncation commutes with taking the averaged Taylor polynomial. -/
@[simp]
theorem toOrderL_averagedTaylorPolynomialL {j k : ℕ} (h : j ≤ k) (m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (u : Wkp μ Ω p k) :
    toOrderL h (averagedTaylorPolynomialL hΩ k m φ hφ hsupp u) =
      averagedTaylorPolynomialL hΩ j m φ hφ hsupp (toOrderL h u) := by
  rw [averagedTaylorPolynomialL_apply, averagedTaylorPolynomialL_apply, toOrderL_polynomialL,
    value_toOrderL]

/-- Lowering the integrability exponent commutes with taking the averaged Taylor polynomial. -/
theorem ofExponentLEL_averagedTaylorPolynomialL {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [IsFiniteMeasure (μ.restrict (Ω : Set (EuclideanSpace ℝ ι)))] (hpq : p ≤ q) (k m : ℕ)
    (φ : EuclideanSpace ℝ ι → ℝ) (hφ : ContDiff ℝ m φ) (hsupp : HasCompactSupport φ)
    (u : Wkp μ Ω q k) :
    ofExponentLEL hpq k (averagedTaylorPolynomialL hΩ k m φ hφ hsupp u) =
      averagedTaylorPolynomialL hΩ k m φ hφ hsupp (ofExponentLEL hpq k u) := by
  refine ext k (Lp.ext ?_)
  filter_upwards [value_ofExponentLEL_ae hpq k (averagedTaylorPolynomialL hΩ k m φ hφ hsupp u),
    value_averagedTaylorPolynomialL_ae hΩ k m φ hφ hsupp u,
    value_averagedTaylorPolynomialL_ae hΩ k m φ hφ hsupp (ofExponentLEL hpq k u)]
    with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, averagedTaylorPolynomialLp_value_ofExponentLEL]

/-- **Directional derivatives of the averaged Taylor polynomial** (Brenner–Scott,
Proposition 4.1.17). If the `C^{m+1}` cutoff `φ` is supported in `Ω`, the weak derivative in the
direction `v` of the averaged Taylor polynomial of degree at most `m + 1` of `u ∈ W^{k+1,p}(Ω)` is
the averaged Taylor polynomial of degree at most `m` of the weak derivative of `u`. -/
theorem lineDerivL_averagedTaylorPolynomialL {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) (hsupp : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω)
    (v : EuclideanSpace ℝ ι) (k : ℕ) (u : Wkp μ Ω p (k + 1)) :
    lineDerivL v k (averagedTaylorPolynomialL hΩ (k + 1) (m + 1) φ hφ hsupp u) =
      averagedTaylorPolynomialL hΩ k m φ (hφ.of_le (by exact_mod_cast m.le_succ)) hsupp
        (lineDerivL v k u) := by
  set Q := averagedTaylorPolynomialLp (μ.restrict Ω) p (m + 1) φ hφ hsupp (value (k + 1) u)
  have hQ : (fun x => fderiv ℝ (Q : EuclideanSpace ℝ ι → ℝ) x v) =
      averagedTaylorPolynomialLp (μ.restrict Ω) p m φ (hφ.of_le (by exact_mod_cast m.le_succ))
        hsupp (value k (lineDerivL v k u)) :=
    funext ((hasWeakLineDerivOn_lineDerivL v k u).fderiv_averagedTaylorPolynomialLp hφ hsupp hφs)
  rw [averagedTaylorPolynomialL_apply, averagedTaylorPolynomialL_apply]
  refine ext k (Lp.ext ?_)
  refine (value_lineDerivL_ae_eq_of_contDiffOn k _ v
    (contDiff_of_mem_polynomialsDegLE Q.property).contDiffOn
    (value_polynomialL_ae hΩ (k + 1) (m + 1) Q)).trans ?_
  rw [hQ]
  exact (value_polynomialL_ae hΩ k m _).symm

/-- **Iterated directional derivatives of the averaged Taylor polynomial.** If the `C^{m+j}`
cutoff `φ` is supported in `Ω`, differentiating the averaged Taylor polynomial of degree at most
`m + j` of `u ∈ W^{k+j,p}(Ω)` along `v 0, …, v (j - 1)` gives the averaged Taylor polynomial of
degree at most `m` of the corresponding iterated weak derivative of `u`. -/
theorem iteratedLineDerivL_averagedTaylorPolynomialL {φ : EuclideanSpace ℝ ι → ℝ}
    (hsupp : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (k : ℕ) :
    ∀ (j : ℕ) (v : Fin j → EuclideanSpace ℝ ι) {m : ℕ} (hφ : ContDiff ℝ (m + j : ℕ) φ)
      (u : Wkp μ Ω p (k + j)),
      iteratedLineDerivL k j v (averagedTaylorPolynomialL hΩ (k + j) (m + j) φ hφ hsupp u) =
        averagedTaylorPolynomialL hΩ k m φ (hφ.of_le (by exact_mod_cast m.le_add_right j)) hsupp
          (iteratedLineDerivL k j v u)
  | 0, _, _, _, _ => by
    rw [iteratedLineDerivL_zero]
    -- Both sides apply `ContinuousLinearMap.id` (from `iteratedLineDerivL_zero`), `k + 0` and
    -- `m + 0` reduce definitionally to `k` and `m`, and the two `ContDiff` arguments agree by
    -- proof irrelevance. (`ContinuousLinearMap.id_apply` does not rewrite this goal, whose
    -- arguments are indexed by `k + 0` rather than `k`.)
    rfl
  | j + 1, v, m, hφ, u => by
    -- `k + (j + 1)` and `k + j + 1` agree definitionally, so the single-direction step applies.
    have hstep : lineDerivL (v 0) (k + j)
        (averagedTaylorPolynomialL hΩ (k + (j + 1)) (m + (j + 1)) φ hφ hsupp u) =
          averagedTaylorPolynomialL hΩ (k + j) (m + j) φ
            (hφ.of_le (by exact_mod_cast (m + j).le_succ)) hsupp (lineDerivL (v 0) (k + j) u) :=
      lineDerivL_averagedTaylorPolynomialL hΩ hφ hsupp hφs (v 0) (k + j) u
    rw [iteratedLineDerivL_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hstep, iteratedLineDerivL_averagedTaylorPolynomialL hsupp hφs k j (Fin.tail v)]

end Bounded

end AveragedTaylorPolynomial

end TauCeti.Wkp
