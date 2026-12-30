/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.HilbertFunction
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Multiplicity
public import TauCeti.NumberTheory.Transcendental.Waldschmidt.Interpolation.Rank
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.CharZero.Infinite

/-!
# Shifted polynomial representatives of Waldschmidt Laurent families

The interpolation entries describe differential conditions on Laurent polynomials
`∑ Gₜ(z) Yᵗ`. Multiplication by a power of `Y` clears negative exponents.
The invariant direction `D = ∂/∂z₀ + Y ∂/∂Y` then acts on the coefficient
of `Yᵏ` as `∂/∂z₀ + k`. This identifies the interpolation conditions with
ordinary directional jet ideals in the ambient polynomial ring.

For `T = [-T₁, T₁]` take `q = T₁`: the torus degree is then at most `2T₁`,
and each coefficient retains its additive total-degree bound, so the shifted
polynomial has bidegree at most `(T₀, 2T₁)`
(`waldschmidtShiftedPolynomial_mem_multiWeightFiltration`).
`rank_waldschmidtInterpolationMatrix_eq_iff_curveJet` connects the resulting
jet conditions and vanishing on `W × 𝔾ₘ` to maximal matrix rank.

## References

* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*,
  Springer (2000), §9.2.3, Proposition 9.16.
-/

public section

open MvPolynomial Finset

namespace TauCeti

variable {n : ℕ}

section Semiring

variable {R : Type*} [CommSemiring R]

/-- A finite Laurent family with every exponent shifted by `q`, represented in the
ambient polynomial ring, as a linear map on coefficient families. The exponents are
`(t + q).toNat`; the shift is faithful when `0 ≤ t + q` for every `t ∈ T`. -/
noncomputable def waldschmidtShiftedPolynomial (T : Finset ℤ) (q : ℤ) :
    (T → MvPolynomial (Fin (n + 1)) R) →ₗ[R] MvPolynomial (Option (Fin (n + 1))) R where
  toFun G := ∑ t : T, rename some (G t) * X none ^ (t.val + q).toNat
  map_add' G H := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' a G := by simp [Finset.smul_sum]

/-- The defining finite sum for the shifted Laurent family. -/
theorem waldschmidtShiftedPolynomial_def (T : Finset ℤ) (q : ℤ)
    (G : T → MvPolynomial (Fin (n + 1)) R) :
    waldschmidtShiftedPolynomial T q G =
      ∑ t : T, rename some (G t) * X none ^ (t.val + q).toNat := (rfl)

/-- Viewing the torus coordinate as a univariate indeterminate recovers the shifted
Laurent family, with the original additive polynomials as coefficients. -/
theorem optionEquivLeft_waldschmidtShiftedPolynomial (T : Finset ℤ) (q : ℤ)
    (G : T → MvPolynomial (Fin (n + 1)) R) :
    optionEquivLeft R _ (waldschmidtShiftedPolynomial T q G) =
      ∑ t : T, Polynomial.monomial (t.val + q).toNat (G t) := by
  simp only [waldschmidtShiftedPolynomial_def, map_sum, ← optionEquivLeft_symm_monomial,
    AlgEquiv.apply_symm_apply]

/-- The additive coefficient attached to an exponent is unchanged by a faithful shift. -/
@[simp]
theorem coeff_optionEquivLeft_waldschmidtShiftedPolynomial (T : Finset ℤ) (q : ℤ)
    (hq : ∀ t ∈ T, 0 ≤ t + q) (G : T → MvPolynomial (Fin (n + 1)) R) (t : T) :
    (optionEquivLeft R _ (waldschmidtShiftedPolynomial T q G)).coeff (t.val + q).toNat = G t := by
  classical
  rw [optionEquivLeft_waldschmidtShiftedPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single t]
  · simp
  · intro u _ hut
    have hne : (u.val + q).toNat ≠ (t.val + q).toNat := by
      intro h
      apply hut
      apply Subtype.ext
      have := congrArg (fun k : ℕ ↦ (k : ℤ)) h
      simpa [Int.toNat_of_nonneg (hq u u.property),
        Int.toNat_of_nonneg (hq t t.property)] using this
    simp [Polynomial.coeff_monomial, hne]
  · simp

/-- A bound on all shifted exponents bounds the degree in the torus coordinate. -/
theorem degreeOf_waldschmidtShiftedPolynomial_none_le (T : Finset ℤ) (q : ℤ)
    (G : T → MvPolynomial (Fin (n + 1)) R) {B : ℕ}
    (hB : ∀ t ∈ T, (t + q).toNat ≤ B) :
    (waldschmidtShiftedPolynomial T q G).degreeOf none ≤ B := by
  rw [← natDegree_optionEquivLeft, optionEquivLeft_waldschmidtShiftedPolynomial]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ ↦
    (Polynomial.natDegree_monomial_le _).trans (hB t t.property)

/-- Clearing torus exponents preserves the total-degree bound of every additive coefficient. -/
theorem totalDegree_coeff_optionEquivLeft_waldschmidtShiftedPolynomial_le
    (T : Finset ℤ) (q : ℤ) (G : T → MvPolynomial (Fin (n + 1)) R) {T₀ : ℕ}
    (hG : ∀ t, (G t).totalDegree ≤ T₀) (k : ℕ) :
    ((optionEquivLeft R _ (waldschmidtShiftedPolynomial T q G)).coeff k).totalDegree ≤ T₀ := by
  classical
  rw [optionEquivLeft_waldschmidtShiftedPolynomial, Polynomial.finsetSum_coeff]
  apply totalDegree_finsetSum_le
  intro t _
  by_cases h : (t.val + q).toNat = k <;> simp [Polynomial.coeff_monomial, h, hG]

/-- **The bidegree of a shifted Laurent family.** If the additive polynomials `G t` have total
degree at most `T₀` and the shifted exponents `(t + q).toNat`, `t ∈ T`, are at most `B`, then
`∑_t G_t(z) Y^(t + q)` has bidegree at most `(T₀, B)`. -/
theorem waldschmidtShiftedPolynomial_mem_multiWeightFiltration (T : Finset ℤ) (q : ℤ)
    {G : T → MvPolynomial (Fin (n + 1)) R} {T₀ B : ℕ}
    (hG : ∀ t, G t ∈ restrictTotalDegree (Fin (n + 1)) R T₀)
    (hB : ∀ t ∈ T, (t + q).toNat ≤ B) :
    waldschmidtShiftedPolynomial T q G ∈
      MvPolynomial.multiWeightFiltration R (waldschmidtWeight (Fin (n + 1))) ![T₀, B] := by
  classical
  rw [waldschmidtShiftedPolynomial_def]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  have h₁ : rename some (G t) ∈
      MvPolynomial.multiWeightFiltration R (waldschmidtWeight (Fin (n + 1))) ![T₀, 0] := by
    rw [MvPolynomial.mem_multiWeightFiltration_iff, support_rename_of_injective
      (Option.some_injective _)]
    intro u hu k
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    have hmap : Finsupp.mapDomain some v = v.embDomain .some :=
      (Finsupp.embDomain_eq_mapDomain .some v).symm
    rw [hmap]
    fin_cases k
    · simp only [Fin.zero_eta, weight_waldschmidtWeight_zero, Finsupp.some_embDomain_some,
        Matrix.cons_val_zero]
      exact (MvPolynomial.le_totalDegree hv).trans ((mem_restrictTotalDegree _ T₀ (G t)).1 (hG t))
    · simp [Finsupp.embDomain_of_notMem_range]
  have h₂ : (X none : MvPolynomial (Option (Fin (n + 1))) R) ^ (t.val + q).toNat ∈
      MvPolynomial.multiWeightFiltration R (waldschmidtWeight (Fin (n + 1)))
        ![0, (t.val + q).toNat] := by
    rw [X_pow_eq_monomial, MvPolynomial.monomial_mem_multiWeightFiltration_iff]
    left
    intro k
    fin_cases k <;> simp
  refine MvPolynomial.multiWeightFiltration_mono (fun k ↦ ?_) (SetLike.GradedMul.mul_mem h₁ h₂)
  fin_cases k
  · simp
  · simpa using hB t t.property

end Semiring

section Domain

variable {K : Type*} [CommRing K] [IsDomain K]

/-- On each additive fibre, the shifted polynomial vanishes on the entire torus
if and only if every original coefficient vanishes at that additive point. -/
theorem eval_waldschmidtShiftedPolynomial_eq_zero_iff [Infinite K]
    (T : Finset ℤ) (q : ℤ) (hq : ∀ t ∈ T, 0 ≤ t + q)
    (G : T → MvPolynomial (Fin (n + 1)) K) (w : Fin (n + 1) → K) :
    (∀ y : K, y ≠ 0 → eval (fun i ↦ i.elim y w) (waldschmidtShiftedPolynomial T q G) = 0) ↔
      ∀ t, eval w (G t) = 0 := by
  classical
  let p := (optionEquivLeft K _ (waldschmidtShiftedPolynomial T q G)).map (eval w)
  have heval (y : K) : p.eval y =
      eval (fun i ↦ i.elim y w) (waldschmidtShiftedPolynomial T q G) :=
    (optionEquivLeft_elim_eval K _ w y _).symm
  constructor
  · intro h t
    have hp : p = 0 := by
      by_contra hp
      obtain ⟨y, hy, hy0⟩ :=
        ((Polynomial.eventually_eval_ne_zero_cofinite hp).and
          (Filter.eventually_cofinite_ne 0)).exists
      exact hy (heval y |>.trans (h y hy0))
    have hc := congrArg (fun Q : Polynomial K ↦ Q.coeff (t.val + q).toNat) hp
    simpa [p, coeff_optionEquivLeft_waldschmidtShiftedPolynomial T q hq G] using hc
  · intro h y _
    rw [← heval]
    have hp : p = 0 := by
      simp [p, optionEquivLeft_waldschmidtShiftedPolynomial, Polynomial.map_sum, h]
    simp [hp]

end Domain

section Field

variable {K : Type*} [Field K]

/-- Applying an operator to the shifted family multiplies its entries by `α^(qs)`
and translates the operator by `q`. Thus clearing negative torus exponents preserves
all directional vanishing conditions of a fixed order. -/
theorem eval_aeval_waldschmidtDerivation_waldschmidtShiftedPolynomial
    (α b : Fin (n + 1) → K) (hα : ∀ j, α j ≠ 0) (T : Finset ℤ) (q : ℤ)
    (hq : ∀ t ∈ T, 0 ≤ t + q) (G : T → MvPolynomial (Fin (n + 1)) K)
    (s : Fin (n + 1) → ℤ) (P : Polynomial K) :
    eval (fun i ↦ i.elim (∏ j, α j ^ s j) (waldschmidtPoint b s))
        (Polynomial.aeval (waldschmidtDerivation (n := n) (K := K)).toLinearMap P
          (waldschmidtShiftedPolynomial T q G)) =
      (∑ t : T, waldschmidtOperatorEntry α b t s (G t) (Polynomial.taylor (q : K) P)) *
        ∏ j, α j ^ (q * s j) := by
  classical
  rw [waldschmidtShiftedPolynomial_def, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : ((t.val + q).toNat : K) = (t.val : K) + (q : K) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (hq t t.property), Int.cast_add]
  have hpow : (∏ j, α j ^ s j) ^ (t.val + q).toNat =
      (∏ j, α j ^ (t.val * s j)) * ∏ j, α j ^ (q * s j) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (hq t t.property),
      mul_comm (s j), add_mul, zpow_add₀ (hα j)]
  rw [aeval_waldschmidtDerivation_rename_mul_pow]
  simp [eval_rename, hpow, waldschmidtOperatorEntry_apply, Polynomial.taylor_taylor, ht,
    mul_assoc, Function.comp_def]

/-- Clearing negative exponents preserves the complete system of interpolation
conditions of order below `N`, expressed as membership in the directional jet ideal. -/
theorem waldschmidtDerivation_curveJet_waldschmidtShiftedPolynomial_eq_zero_iff [CharZero K]
    (α b : Fin (n + 1) → K) (hα : ∀ j, α j ≠ 0) (T : Finset ℤ) (q : ℤ)
    (hq : ∀ t ∈ T, 0 ≤ t + q) (G : T → MvPolynomial (Fin (n + 1)) K)
    (s : Fin (n + 1) → ℤ) (N : ℕ) :
    waldschmidtDerivation.curveJet
        (aeval (fun i ↦ i.elim (∏ j, α j ^ s j) (waldschmidtPoint b s))) N
        (waldschmidtShiftedPolynomial T q G) = 0 ↔
      ∀ σ < N, ∑ t : T, waldschmidtEntry α b (G t) t σ s = 0 := by
  classical
  let L : Polynomial K →ₗ[K] K := ∑ t : T, waldschmidtOperatorEntry α b t s (G t)
  let M : Polynomial K →ₗ[K] K :=
    { toFun P := eval (fun i ↦ i.elim (∏ j, α j ^ s j) (waldschmidtPoint b s))
        (Polynomial.aeval (waldschmidtDerivation (n := n) (K := K)).toLinearMap P
          (waldschmidtShiftedPolynomial T q G))
      map_add' P Q := by simp
      map_smul' a P := by simp }
  have hrel (P : Polynomial K) : M P = L (Polynomial.taylor (q : K) P) *
      ∏ j, α j ^ (q * s j) := by
    simpa [M, L] using
      eval_aeval_waldschmidtDerivation_waldschmidtShiftedPolynomial α b hα T q hq G s P
  rw [Derivation.curveJet_eq_zero_iff]
  have hM : (∀ i < N, (aeval (fun j ↦ j.elim (∏ j, α j ^ s j) (waldschmidtPoint b s)))
      (waldschmidtDerivation^[i] (waldschmidtShiftedPolynomial T q G)) = 0) ↔
      ∀ P ∈ Polynomial.degreeLT K N, M P = 0 := by
    simpa [M, pow_apply_eq_iterate] using M.forall_mem_degreeLT_map_eq_zero_iff.symm
  have hL : (∀ σ < N, ∑ t : T, waldschmidtEntry α b (G t) t σ s = 0) ↔
      ∀ P ∈ Polynomial.degreeLT K N, L P = 0 := by
    simpa [L] using L.forall_mem_degreeLT_map_eq_zero_iff.symm
  rw [hM, hL]
  have hA : (∏ j, α j ^ (q * s j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ zpow_ne_zero _ (hα j)
  constructor
  · intro h P hP
    have hz := h (Polynomial.taylor (-q : K) P) (Polynomial.taylor_mem_degreeLT.2 hP)
    simpa [hrel, Polynomial.taylor_taylor, hA] using hz
  · intro h P hP
    rw [hrel, h _ (Polynomial.taylor_mem_degreeLT.2 hP), zero_mul]

/-- Maximal rank is equivalent to a zero estimate for genuine polynomials of
additive degree at most `T₀`, with directional jets at the grid points. The exponent
shift `q` clears the Laurent powers; the conclusion is vanishing on `W × 𝔾ₘ`.
This is an equivalence with the zero estimate, not a proof of that estimate. -/
theorem rank_waldschmidtInterpolationMatrix_eq_iff_curveJet [CharZero K]
    (α b : Fin (n + 1) → K) (hα : ∀ j, α j ≠ 0) (T : Finset ℤ) (q : ℤ)
    (hq : ∀ t ∈ T, 0 ≤ t + q) (T₀ N : ℕ) (S : Finset (Fin (n + 1) → ℤ))
    {W : Submodule K (Fin (n + 1) → K)} (hW : Pi.single 0 1 ∈ W)
    (hS : ∀ s ∈ S, waldschmidtPoint b s ∈ W) :
    (waldschmidtInterpolationMatrix α b
        (fun r : {τ : Fin (n + 1) →₀ ℕ // τ.degree ≤ T₀} × T ↦ monomial r.1.val 1)
        (fun r ↦ r.2.val) (fun c : Fin N × S ↦ Polynomial.X ^ c.1.val)
        (fun c ↦ c.2.val)).rank =
      (T₀ + Module.finrank K W).choose (Module.finrank K W) * #T ↔
      ∀ G : T → MvPolynomial (Fin (n + 1)) K,
        (∀ t, G t ∈ restrictTotalDegree _ K T₀) →
        (∀ s : S, waldschmidtDerivation.curveJet
          (aeval (fun i ↦ i.elim (∏ j, α j ^ s.val j) (waldschmidtPoint b s))) N
          (waldschmidtShiftedPolynomial T q G) = 0) →
        ∀ w ∈ W, ∀ y : K, y ≠ 0 →
          eval (fun i ↦ i.elim y w) (waldschmidtShiftedPolynomial T q G) = 0 := by
  classical
  have hr := rank_waldschmidtInterpolationMatrix_eq_iff_of_mem α b
    (fun c : Fin N × S ↦ Polynomial.X ^ c.1.val) T₀ T hW
    (fun c ↦ hS c.2 c.2.property)
  simp only [waldschmidtOperatorEntry_X_pow] at hr
  constructor
  · intro h G hG hjet w hw y hy
    have hz := hr.mp h G hG fun c ↦
      (waldschmidtDerivation_curveJet_waldschmidtShiftedPolynomial_eq_zero_iff
        α b hα T q hq G c.2 N).mp
        (hjet c.2) c.1 c.1.isLt
    exact (eval_waldschmidtShiftedPolynomial_eq_zero_iff T q hq G w).mpr (fun t ↦ hz t w hw) y hy
  · intro h
    apply hr.mpr
    intro G hG hentry t w hw
    have hjet (s : S) : waldschmidtDerivation.curveJet
        (aeval (fun i ↦ i.elim (∏ j, α j ^ s.val j) (waldschmidtPoint b s))) N
        (waldschmidtShiftedPolynomial T q G) = 0 := by
      apply (waldschmidtDerivation_curveJet_waldschmidtShiftedPolynomial_eq_zero_iff
        α b hα T q hq G s N).mpr
      intro σ hσ
      exact hentry (⟨σ, hσ⟩, s)
    exact (eval_waldschmidtShiftedPolynomial_eq_zero_iff T q hq G w).mp (h G hG hjet w hw) t

end Field

end TauCeti
