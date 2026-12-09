/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables

import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivative bounds for the transformed principal coefficient

Let `Φ` and `Ψ` be mutually inverse changes of variables with Jacobian determinants of absolute
value one, such as the shear that flattens the region above the graph of a function. Under the
change of variables `Φ`, a divergence-form operator with principal coefficient `a` becomes one
with the transformed coefficient `a' = TauCeti.PDE.pullbackPrincipal Φ a`, whose entries are

`a'ᵢⱼ(x) = ∑ₖₗ (DΨ(Φ x) eₖ)ᵢ aₖₗ(Φ x) (DΨ(Φ x) eₗ)ⱼ`.

If `Φ` is `C^{m+1}`, `Ψ` is `C^{m+2}` and the entries of `a` are `C^{m+1}`, the entries of `a'` are
`C^{m+1}` (`TauCeti.PDE.contDiffOn_pullbackPrincipal_apply`). This file proves the quantitative
form: if the derivatives of the entries of `a` of order at most `m + 1` are bounded by `M`, those
of the entries of `a'` are bounded by `C M`, where `C` depends only on `m`, the dimension and the
bounds on the derivatives of `Φ` and `Ψ`, and not on `a`
(`TauCeti.PDE.exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le`).

These bounds are what an `H^{m+2}` estimate up to a curved boundary needs in order to be uniform in
the coefficients. A `C^{m+2}` boundary portion is flattened by such a `Φ`, and the transformed
equation is again uniformly elliptic with constants determined by those of `a` and the chart
(`TauCeti.PDE.exists_uniformlyEllipticOn_pullbackPrincipal`). With the bounds below, an estimate
near the flat boundary whose constant depends on the coefficient only through its ellipticity
constants and bounds on its derivatives of order at most `m + 1` applies to the transformed
equation with a constant that depends on `a` only through `λ`, `Λ` and `M`.

## The argument

Every factor in the formula for `a'ᵢⱼ` is a composite with `Φ`. The derivatives of
`y ↦ (DΨ(y) eₖ)ᵢ` of order `j` are bounded by those of `Ψ` of order `j + 1`, and the derivatives of
a composite with `Φ` are bounded by Faà di Bruno's formula
(`TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt`). The Leibniz rule
(`TauCeti.norm_iteratedFDeriv_smul_le_of_uniform_bounds`) bounds the products, and the triangle
inequality the sums.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §6.3.2, proof of Theorem 5 (flattening a
  `C^{m+2}` boundary preserves `C^{m+1}` coefficients).
-/

public section

noncomputable section

open Set TopologicalSpace

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] {U U' : Opens (EuclideanSpace ℝ ι)}
  {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {L L' : ℝ}

/-- The derivatives of order at most `N` of a composite `g ∘ Φ` with a change of variables `Φ` of
order `N` are bounded by `N! max(1, L)ᴺ B` at `x`, when those of `g` at `Φ x` are bounded by `B`
and those of `Φ` by `L`. -/
private theorem norm_iteratedFDeriv_comp_le_of_isChangeOfVariables {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}
    (hΦ : Wkp.IsChangeOfVariables N U' U Φ L 1) {g : EuclideanSpace ℝ ι → F}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ (U' : Set (EuclideanSpace ℝ ι)))
    (hg : ContDiffAt ℝ N g (Φ x)) {B : ℝ}
    (hB : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g (Φ x)‖ ≤ B) {j : ℕ} (hj : j ≤ N) :
    ‖iteratedFDeriv ℝ j (fun y => g (Φ y)) x‖ ≤ N.factorial * max 1 L ^ N * B := by
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le N))
  calc ‖iteratedFDeriv ℝ j (g ∘ Φ) x‖ ≤ j.factorial * B * max 1 L ^ j :=
        norm_iteratedFDeriv_comp_le_of_contDiffAt (hg.of_le (by exact_mod_cast hj))
          ((hΦ.contDiffOn.contDiffAt (U'.isOpen.mem_nhds hx)).of_le (by exact_mod_cast hj))
          (fun i hi => hB i (hi.trans hj)) fun i hi₁ hi => (hΦ.norm_iteratedFDeriv_le i hi₁
            (hi.trans hj) x hx).trans ((le_max_right 1 L).trans
              (le_self_pow₀ (le_max_left 1 L) (by omega)))
    _ ≤ N.factorial * max 1 L ^ N * B := by
      rw [mul_right_comm]
      gcongr
      exact le_max_left 1 L

variable [DecidableEq ι]

/-- The coordinate `(DΨ(Φ ·) eₖ)ₚ` of the derivative of the inverse change of variables along `Φ` is
`Cᴺ` on the domain of `Φ`, and its derivatives of order at most `N` are bounded there by
`N! max(1, L)ᴺ L'`. -/
private theorem contDiffOn_and_norm_iteratedFDeriv_fderiv_comp_apply_le {N : ℕ}
    (hΦ : Wkp.IsChangeOfVariables N U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (N + 1) U U' Ψ L' 1) (p k : ι) :
    ContDiffOn ℝ N (fun y => (fderiv ℝ Ψ (Φ y) (EuclideanSpace.single k 1)).ofLp p) U' ∧
      ∀ x ∈ (U' : Set (EuclideanSpace ℝ ι)), ∀ r ≤ N,
        ‖iteratedFDeriv ℝ r (fun y => (fderiv ℝ Ψ (Φ y) (EuclideanSpace.single k 1)).ofLp p) x‖ ≤
          N.factorial * max 1 L ^ N * L' := by
  -- The coordinate is a continuous linear functional `ℓ` of `DΨ`, of norm at most one.
  let ℓ : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ] ℝ :=
    (EuclideanSpace.proj p).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι) (EuclideanSpace.single k 1))
  have hℓ : ‖ℓ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    calc ‖ℓ A‖ ≤ ‖A (EuclideanSpace.single k 1)‖ := PiLp.norm_apply_le _ p
      _ ≤ ‖A‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ := A.le_opNorm _
      _ = 1 * ‖A‖ := by simp
  have hDΨ : ContDiffOn ℝ N (fderiv ℝ Ψ) U :=
    hΨ.contDiffOn.fderiv_of_isOpen U.isOpen (by norm_cast)
  have hg : ContDiffOn ℝ N (fun y => ℓ (fderiv ℝ Ψ y)) U := ℓ.contDiff.comp_contDiffOn hDΨ
  refine ⟨hg.comp hΦ.contDiffOn hΦ.mapsTo, fun x hx r hr => ?_⟩
  -- The derivatives of `ℓ ∘ DΨ` of order `r' ≤ N` are bounded by those of `Ψ` of order `r' + 1`.
  refine norm_iteratedFDeriv_comp_le_of_isChangeOfVariables hΦ hx
    (hg.contDiffAt (U.isOpen.mem_nhds (hΦ.mapsTo hx))) (fun r' hr' => ?_) hr
  refine (ℓ.norm_iteratedFDeriv_comp_left (hDΨ.contDiffAt (U.isOpen.mem_nhds (hΦ.mapsTo hx)))
    (by exact_mod_cast hr')).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact (mul_le_of_le_one_left (norm_nonneg _) hℓ).trans
    (hΨ.norm_iteratedFDeriv_le _ (by omega) (by omega) _ (hΦ.mapsTo hx))

/-- **Uniform derivative bounds for the transformed principal coefficient.** Let `Φ` and `Ψ` be
mutually inverse changes of variables of orders `m + 1` and `m + 2`, with Jacobian determinants at
least one in absolute value, and let `t` be open. There is a constant `C`, depending only on `m`,
the dimension and the bounds `L`, `L'` on the derivatives of `Φ` and `Ψ`, with the following
property. If the entries of `a` are `C^{m+1}` on `t` and their derivatives of order at most `m + 1`
are bounded by `M` there, then at every point `x` of the domain of `Φ` with `Φ x ∈ t`, the
derivatives of order at most `m + 1` of the entries of the pulled-back principal coefficient
`TauCeti.PDE.pullbackPrincipal Φ a` are bounded by `C M`. -/
theorem exists_forall_norm_iteratedFDeriv_pullbackPrincipal_apply_le (m : ℕ)
    (hΦ : Wkp.IsChangeOfVariables (m + 1) U' U Φ L 1)
    (hΨ : Wkp.IsChangeOfVariables (m + 2) U U' Ψ L' 1) (hΨΦ : LeftInvOn Ψ Φ U')
    (hΦΨ : RightInvOn Ψ Φ U) {t : Set (EuclideanSpace ℝ ι)} (ht : IsOpen t) :
    ∃ C : ℝ, ∀ {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {M : ℝ},
      (∀ k l, ContDiffOn ℝ (m + 1) (fun y => a y k l) t) →
      (∀ k l, ∀ n ≤ m + 1, ∀ y ∈ t, ‖iteratedFDeriv ℝ n (fun z => a z k l) y‖ ≤ M) →
      ∀ i j, ∀ n ≤ m + 1, ∀ x ∈ (U' : Set (EuclideanSpace ℝ ι)), Φ x ∈ t →
        ‖iteratedFDeriv ℝ n (fun z => pullbackPrincipal Φ a z i j) x‖ ≤ C * M := by
  set N := m + 1
  set P : ℝ := N.factorial * max 1 L ^ N with hP
  refine ⟨Fintype.card ι * (Fintype.card ι * (2 ^ N * (2 ^ N * (P * L') * P) * (P * L'))),
    fun {a M} ha haM i j n hn x hx hxt => ?_⟩
  -- On the open set `V` of points of `U'` mapped into `t`, the factors `(DΨ(Φ ·) eₖ)ₚ` and
  -- `aₖₗ ∘ Φ` are `Cᴺ`, and their derivatives at `x` of order at most `N` are bounded by `P L'`
  -- and `P M`.
  set V := (U' : Set (EuclideanSpace ℝ ι)) ∩ Φ ⁻¹' t
  have hV : IsOpen V := hΦ.contDiffOn.continuousOn.isOpen_inter_preimage U'.isOpen ht
  have hxV : x ∈ V := ⟨hx, hxt⟩
  have hT (p k : ι) := contDiffOn_and_norm_iteratedFDeriv_fderiv_comp_apply_le hΦ hΨ p k
  have hA (k l : ι) : ContDiffOn ℝ N (fun y => a (Φ y) k l) V :=
    (ha k l).comp (hΦ.contDiffOn.mono inter_subset_left) fun _ hy => hy.2
  have hAb (k l : ι) : ∀ r ≤ N, ‖iteratedFDeriv ℝ r (fun y => a (Φ y) k l) x‖ ≤ P * M :=
    fun r hr => norm_iteratedFDeriv_comp_le_of_isChangeOfVariables hΦ hx
      ((ha k l).contDiffAt (ht.mem_nhds hxt)) (fun r' hr' => haM k l r' hr' _ hxt) hr
  -- Near `x`, `a'ᵢⱼ = ∑ₖₗ (DΨ(Φ ·) eₖ)ᵢ aₖₗ(Φ ·) (DΨ(Φ ·) eₗ)ⱼ`.
  have heq : (fun z => pullbackPrincipal Φ a z i j) =ᶠ[nhds x] fun z => ∑ k, ∑ l,
      (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single k 1)).ofLp i * a (Φ z) k l *
        (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single l 1)).ofLp j := by
    filter_upwards [U'.isOpen.mem_nhds hx] with y hy
    rw [pullbackPrincipal_apply_apply_of_comp_eq_id a
      (hΦ.fderiv_comp_fderiv_eq_id hΨ hΨΦ hΦΨ hy) i j,
      hΦ.abs_det_fderiv_eq_one hΨ hΨΦ hΦΨ hy, one_mul]
  -- Each summand is `Cᴺ` near `x` and bounded by the Leibniz rule; there are `card ι ^ 2` of them.
  have hc (k l : ι) := (((hT i k).1.mono inter_subset_left).mul (hA k l)).mul
    ((hT j l).1.mono inter_subset_left)
  have hterm (k l : ι) := norm_iteratedFDeriv_smul_le_of_uniform_bounds hV hxV
      (((hT i k).1.mono inter_subset_left).mul (hA k l)) ((hT j l).1.mono inter_subset_left)
      (norm_iteratedFDeriv_smul_le_of_uniform_bounds hV hxV ((hT i k).1.mono inter_subset_left)
        (hA k l) ((hT i k).2 x hx) (hAb k l)) ((hT j l).2 x hx) n hn
  simp only [smul_eq_mul] at hterm
  have hsum (k : ι) : ContDiffAt ℝ n (fun z => ∑ l,
      (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single k 1)).ofLp i * a (Φ z) k l *
        (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single l 1)).ofLp j) x :=
    ((ContDiffOn.sum fun l _ => hc k l).contDiffAt (hV.mem_nhds hxV)).of_le
      (by exact_mod_cast hn)
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_sum_apply fun k _ => hsum k]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _k : ι, Fintype.card ι * (2 ^ N * (2 ^ N * (P * L') * (P * M)) * (P * L')) := by
        gcongr with k
        rw [iteratedFDeriv_fun_sum_apply fun l _ =>
          ((hc k l).contDiffAt (hV.mem_nhds hxV)).of_le (by exact_mod_cast hn)]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hterm k l).trans_eq ?_)
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hP]
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end PDE

end TauCeti
