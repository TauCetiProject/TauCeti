/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.NumberTheory.Height.NumberField
import TauCeti.RingTheory.MvPolynomial.Abv.Eval
import TauCeti.RingTheory.MvPolynomial.Abv.LinearSubst

/-!
# The key inequality of the penultimate-minimum theorem

Let `K` be a number field, `S₀` a finite set of finite places, `L v` a system of linear forms on
`ι → K` linearly independent at every infinite place and every place of `S₀`, and `c` a system of
exponents. Let `R` be a multihomogeneous polynomial in `card κ` blocks of `card ι` variables whose
multidegree is at most `d`, and suppose that at every infinite place and every place `v` of `S₀`
the coefficients of `R` in the coordinates `L v` are concentrated in the band
`|∑ h, J (h, i) / d h - μ| ≤ Δ` for every `i`. Let `x h` be points of the approximation domains of
levels `Q h`, up to a constant `β` at the infinite places, with `D ≤ d h log (Q h) ≤ D + e h`.
If `R(x) ≠ 0`, then the product formula forces

```text
0 ≤ log H(R) + Γ ∑ h, d h + D (μ · weight(c) + Δ · absolute weight(c)) + absolute weight(c) ∑ h, e h
```

with `Γ` depending only on the forms, `S₀` and `β`
(`TauCeti.NumberField.exists_forall_zero_le_logHeight_add`). This is the key inequality of
Bombieri–Gubler's proof of the penultimate-minimum theorem (Theorem 7.5.13, Steps IV–VI): the
value of a derivative of the auxiliary polynomial at a point of a chain of approximation domains
is bounded above at every place and below by the product formula. With `μ = card κ / card ι`,
`Δ` small against the absolute weight, and `log H(R)`, `∑ h, d h` and `∑ h, e h` small against
`D`, the right side is negative when the weight is negative, which is the contradiction the
theorem derives.

At a place `v`, writing `A` for the matrix of the forms `L v`, the value `R(x)` is the value of
`blockSubst A⁻¹ R` at the coordinates `L v i (x h)`. A monomial `J` in the band contributes at most
`∏ h, ∏ i, (β Q_h ^ c v i) ^ J (h, i)`, and since `J (h, i) log Q_h` is
`(J (h, i) / d h) · (d h log Q_h)`, the band turns its logarithm into
`D (μ ∑ i, c v i + Δ ∑ i, |c v i|)` up to `∑ i, |c v i| · ∑ h, e h`.

## Main results

* `TauCeti.NumberField.exists_forall_zero_le_logHeight_add`: the key inequality.
* `TauCeti.NumberField.sum_intCast_mul_mem_approxModule`,
  `TauCeti.NumberField.apply_sum_intCast_mul_le`: an integer combination of points of an
  approximation domain with coefficients at most `Z` in absolute value satisfies the hypotheses
  on the points for every `β ≥ max 1 (card τ · Z)`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Theorem 7.5.13, Steps IV–VI.
* J.-H. Evertse, *An improvement of the quantitative Subspace theorem*, Compos. Math. **101**
  (1996), §7.
-/

public section

open Finset Height Matrix Module MvPolynomial NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι]

variable [Fintype κ]

/-- The band bound on one coordinate: if the weights `a h ∈ [0, 1]` sum to within `Δ` of `μ` and
`D ≤ r h ≤ D + e h`, then `c ∑ h, a h r h ≤ D (μ c + Δ |c|) + |c| ∑ h, e h`. -/
private theorem mul_sum_mul_le {a r e : κ → ℝ} {μ Δ D : ℝ} (hD : 0 ≤ D) (ha₀ : ∀ h, 0 ≤ a h)
    (ha₁ : ∀ h, a h ≤ 1) (hband : |∑ h, a h - μ| ≤ Δ) (hr : ∀ h, D ≤ r h ∧ r h ≤ D + e h)
    (c : ℝ) : c * ∑ h, a h * r h ≤ D * (μ * c + Δ * |c|) + |c| * ∑ h, e h := by
  have h₁ : c * ∑ h, a h ≤ μ * c + Δ * |c| := by
    have := (le_abs_self (c * (∑ h, a h - μ))).trans_eq (abs_mul c _)
    nlinarith [mul_le_mul_of_nonneg_left hband (abs_nonneg c)]
  have hX₀ : 0 ≤ ∑ h, a h * (r h - D) :=
    sum_nonneg fun h _ ↦ mul_nonneg (ha₀ h) (sub_nonneg.2 (hr h).1)
  have hXe : ∑ h, a h * (r h - D) ≤ ∑ h, e h := sum_le_sum fun h _ ↦ by
    nlinarith [mul_nonneg (sub_nonneg.2 (ha₁ h)) (sub_nonneg.2 (hr h).1), (hr h).2]
  have h₂ : c * ∑ h, a h * (r h - D) ≤ |c| * ∑ h, e h :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) hX₀).trans
      (mul_le_mul_of_nonneg_left hXe (abs_nonneg c))
  have heq : c * ∑ h, a h * r h = D * (c * ∑ h, a h) + c * ∑ h, a h * (r h - D) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [heq]
  nlinarith [mul_le_mul_of_nonneg_left h₁ hD]

/-- The band bound on a monomial: a monomial `J` of degree at most `d h` in block `h` whose
weighted degrees `∑ h, J (h, i) / d h` lie within `Δ` of `μ` is at most
`β ^ ∑ h, d h · exp (D (μ ∑ i, c i + Δ ∑ i, |c i|) + ∑ i, |c i| · ∑ h, e h)` at the point
`β Q_h ^ c i`. -/
private theorem prod_pow_le {d : κ → ℕ} (hd : ∀ h, 0 < d h) {J : κ × ι →₀ ℕ}
    (hJ : ∀ h, ∑ i, J (h, i) ≤ d h) {μ Δ D β : ℝ} (hβ : 1 ≤ β) (hD : 0 ≤ D) {Q e : κ → ℝ}
    (hQ : ∀ h, 0 < Q h) (hr : ∀ h, D ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ D + e h)
    (hband : ∀ i, |∑ h, (J (h, i) : ℝ) / d h - μ| ≤ Δ) (c : ι → ℝ) :
    ∏ p : κ × ι, (β * Q p.1 ^ c p.2) ^ J p ≤
      β ^ (∑ h, d h) *
        Real.exp (D * (μ * ∑ i, c i + Δ * ∑ i, |c i|) + (∑ i, |c i|) * ∑ h, e h) := by
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  refine mul_le_mul (pow_le_pow_right₀ hβ ?_) ?_
    (prod_nonneg fun p _ ↦ pow_nonneg (Real.rpow_nonneg (hQ p.1).le _) _) (by positivity)
  · rw [Fintype.sum_prod_type]
    exact sum_le_sum fun h _ ↦ hJ h
  have hexp (p : κ × ι) : (Q p.1 ^ c p.2) ^ J p =
      Real.exp (c p.2 * ((J p : ℝ) / d p.1 * (d p.1 * Real.log (Q p.1)))) := by
    rw [Real.rpow_def_of_pos (hQ p.1), ← Real.exp_natCast_mul]
    congr 1
    field_simp [(hd p.1).ne']
  simp_rw [hexp, ← Real.exp_sum]
  refine Real.exp_le_exp.2 ?_
  rw [Fintype.sum_prod_type_right]
  simp_rw [← mul_sum]
  have ha₁ (h : κ) (i : ι) : (J (h, i) : ℝ) / d h ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hd h)]
    exact_mod_cast (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans (hJ h)
  calc ∑ i, c i * ∑ h, (J (h, i) : ℝ) / d h * (d h * Real.log (Q h))
      ≤ ∑ i, (D * (μ * c i + Δ * |c i|) + |c i| * ∑ h, e h) :=
        sum_le_sum fun i _ ↦ mul_sum_mul_le hD (fun h ↦ by positivity) (fun h ↦ ha₁ h i)
          (hband i) hr (c i)
    _ = D * (μ * ∑ i, c i + Δ * ∑ i, |c i|) + (∑ i, |c i|) * ∑ h, e h := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul]

/-- **The key inequality at one place.** If the coefficients of `blockSubst A⁻¹ R` are
concentrated in the band, the entries of `A⁻¹` are at most `B` and the coordinates `A *ᵥ x h` are
at most `β Q_h ^ c i`, then `v (R(x))` is at most
`((card ι + 1) (card ι ^ 2 B + 1) β) ^ ∑ h, d h` times the band factor and the largest
coefficient of `R`. -/
private theorem apply_eval_le [DecidableEq ι] [DecidableEq κ] (v : AbsoluteValue K ℝ)
    {A : Matrix ι ι K} (hA : IsUnit A.det)
    {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ i j, v (A⁻¹ i j) ≤ B) {R : MvPolynomial (κ × ι) K}
    {d d' : κ → ℕ} (hd : ∀ h, 0 < d h) (hR : IsMultiHomogeneous d' R) (hd' : ∀ h, d' h ≤ d h)
    {μ Δ : ℝ} (hband : ∀ J ∈ (blockSubst A⁻¹ R).support, ∀ i, |∑ h, (J (h, i) : ℝ) / d h - μ| ≤ Δ)
    {D β : ℝ} (hβ : 1 ≤ β) (hD : 0 ≤ D) {Q e : κ → ℝ} (hQ : ∀ h, 0 < Q h)
    (hr : ∀ h, D ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ D + e h) {c : ι → ℝ}
    {x : κ → ι → K} (hx : ∀ h i, v ((A *ᵥ x h) i) ≤ β * Q h ^ c i) :
    v (eval (fun p ↦ x p.1 p.2) R) ≤
      ((Fintype.card ι + 1) * (Fintype.card ι ^ 2 * B + 1) * β) ^ (∑ h, d h) *
        Real.exp (D * (μ * ∑ i, c i + Δ * ∑ i, |c i|) + (∑ i, |c i|) * ∑ h, e h) *
        ⨆ s : R.support, v (R.coeff s) := by
  set R' := blockSubst A⁻¹ R
  set E := Real.exp (D * (μ * ∑ i, c i + Δ * ∑ i, |c i|) + (∑ i, |c i|) * ∑ h, e h)
  set N := ⨆ s : R.support, v (R.coeff s)
  have hN : 0 ≤ N := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hR' : IsMultiHomogeneous d' R' := hR.blockSubst _
  have hdd : ∑ h, d' h ≤ ∑ h, d h := sum_le_sum fun h _ ↦ hd' h
  have hcoeff (J : κ × ι →₀ ℕ) :
      v (R'.coeff J) ≤ (Fintype.card ι ^ 2 * B + 1) ^ (∑ h, d h) * N :=
    (abv_coeff_blockSubst_le_of_isMultiHomogeneous hR hB (abv_coeff_le_iSup_support v R) J).trans
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right
        zero_le_one) _).trans (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hdd)) hN)
  have hcard : (#R'.support : ℝ) ≤ (Fintype.card ι + 1) ^ ∑ h, d h := by
    refine (Nat.cast_le.2 (card_support_le_pow_of_isMultiHomogeneous hR')).trans ?_
    push_cast
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hdd)
  -- `R(x)` is the value of `R'` at the coordinates `A *ᵥ x h`.
  have heval : eval (fun p ↦ x p.1 p.2) R = eval (fun p ↦ (A *ᵥ x p.1) p.2) R' := by
    rw [← blockSubst_blockSubst_inv hA R, eval_blockSubst]
    simp only [mulVec, dotProduct, R']
  rw [heval]
  refine (v.apply_eval_le_card_support_mul (M := (Fintype.card ι ^ 2 * B + 1) ^ (∑ h, d h) * N *
    (β ^ (∑ h, d h) * E)) fun J hJ ↦ ?_).trans ?_
  · refine mul_le_mul (hcoeff J) ?_ (prod_nonneg fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      (by positivity)
    refine (prod_le_prod₀ (fun _ _ ↦ pow_nonneg (v.nonneg _) _) fun p _ ↦
      pow_le_pow_left₀ (v.nonneg _) (hx p.1 p.2) _).trans ?_
    exact prod_pow_le hd (fun h ↦ (isMultiHomogeneous_iff.1 hR' J (mem_support_iff.1 hJ) h).le.trans
      (hd' h)) hβ hD hQ hr (hband J hJ) c
  · calc (#R'.support : ℝ) * ((Fintype.card ι ^ 2 * B + 1) ^ (∑ h, d h) * N * (β ^ (∑ h, d h) * E))
        ≤ (Fintype.card ι + 1) ^ (∑ h, d h) *
            ((Fintype.card ι ^ 2 * B + 1) ^ (∑ h, d h) * N * (β ^ (∑ h, d h) * E)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by rw [mul_pow, mul_pow]; ring

/-- The key inequality at a place where the forms are independent, in exponential form: `v (R(x))`
is at most `exp (∑ h, d h · log γ_v + D (μ ∑ i, c i + Δ ∑ i, |c i|) + ∑ i, |c i| · ∑ h, e h)` times
the largest coefficient of `R`, with `γ_v` depending only on the forms at `v` and on `β`. -/
private theorem apply_eval_le_exp_mul [DecidableEq ι] [DecidableEq κ] (v : AbsoluteValue K ℝ)
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) {R : MvPolynomial (κ × ι) K}
    {d d' : κ → ℕ} (hd : ∀ h, 0 < d h) (hR : IsMultiHomogeneous d' R) (hd' : ∀ h, d' h ≤ d h)
    {μ Δ : ℝ} (hband : ∀ J ∈ (blockSubst (LinearMap.toMatrix' (LinearMap.pi l))⁻¹ R).support,
      ∀ i, |∑ h, (J (h, i) : ℝ) / d h - μ| ≤ Δ)
    {D β : ℝ} (hβ : 1 ≤ β) (hD : 0 ≤ D) {Q e : κ → ℝ} (hQ : ∀ h, 0 < Q h)
    (hr : ∀ h, D ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ D + e h) {c : ι → ℝ}
    {x : κ → ι → K} (hx : ∀ h i, v (l i (x h)) ≤ β * Q h ^ c i) :
    v (eval (fun p ↦ x p.1 p.2) R) ≤ Real.exp ((∑ h, (d h : ℝ)) * Real.log
        ((Fintype.card ι + 1) * (Fintype.card ι ^ 2 *
          ∑ i, ∑ j, v ((LinearMap.toMatrix' (LinearMap.pi l))⁻¹ i j) + 1) * β) +
      (D * (μ * ∑ i, c i + Δ * ∑ i, |c i|) + (∑ i, |c i|) * ∑ h, e h)) *
      ⨆ s : R.support, v (R.coeff s) := by
  set A := LinearMap.toMatrix' (LinearMap.pi l)
  have hγ : 0 < (Fintype.card ι + 1) * (Fintype.card ι ^ 2 * ∑ i, ∑ j, v (A⁻¹ i j) + 1) * β := by
    have : 0 ≤ ∑ i, ∑ j, v (A⁻¹ i j) := by positivity
    have : 0 < β := zero_lt_one.trans_le hβ
    positivity
  have hA : IsUnit A.det := by
    rw [LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.2 hl.det_pi_ne_zero
  refine (apply_eval_le v hA (by positivity)
    (fun i j ↦ (single_le_sum (f := fun j ↦ v (A⁻¹ i j)) (fun _ _ ↦ v.nonneg _)
      (mem_univ j)).trans (single_le_sum (f := fun i ↦ ∑ j, v (A⁻¹ i j))
        (fun _ _ ↦ by positivity) (mem_univ i))) hd hR hd' hband hβ hD hQ hr (c := c)
    fun h i ↦ ?_).trans_eq ?_
  · simpa [A, LinearMap.toMatrix'_mulVec] using hx h i
  · rw [← Real.rpow_natCast, Real.rpow_def_of_pos hγ, Nat.cast_sum, mul_comm (Real.log _)]
    simp only [Real.exp_add]

variable [NumberField K]

omit [Fintype ι] [Fintype κ] in
/-- At a finite place outside `S₀`, where the points are integral, `v (R(x))` is at most the
largest coefficient of `R`. -/
private theorem apply_eval_le_iSup [Finite ι] [Finite κ] {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}
    {R : MvPolynomial (κ × ι) K} {Q : κ → ℝ} {x : κ → ι → K}
    (hx : ∀ h, x h ∈ approxModule S₀ L c (Q h)) {v : FinitePlace K} (hv : v ∉ S₀) :
    v (eval (fun p ↦ x p.1 p.2) R) ≤ ⨆ s : R.support, v (R.coeff s) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hv' : IsNonarchimedean v.val := fun a b ↦ v.add_le a b
  refine hv'.apply_eval_le_of_forall_mem_support (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    fun s _ ↦ (mul_le_mul (abv_coeff_le_iSup_support v.val R s) (prod_le_one₀
      (fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _) fun p _ ↦ pow_le_one₀ (apply_nonneg _ _)
        ((mem_approxModule.1 (hx p.1)).2 v hv p.2)) (prod_nonneg fun _ _ ↦
          pow_nonneg (apply_nonneg _ _) _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)).trans_eq
      (mul_one _)

omit [Fintype ι] [Fintype κ] in
/-- An integer combination `∑ a, z a • y a` of points of an approximation domain lies in the
finite part of the domain. -/
theorem sum_intCast_mul_mem_approxModule {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    {τ : Type*} [Fintype τ] {y : τ → ι → K} (hy : ∀ a, y a ∈ approxDomain S₀ L c Q)
    (z : τ → ℤ) : (fun j ↦ ∑ a, (z a : K) * y a j) ∈ approxModule S₀ L c Q := by
  have heq : (fun j ↦ ∑ a, (z a : K) * y a j) = ∑ a, z a • y a := by
    ext j
    simp [Finset.sum_apply, zsmul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ ↦ zsmul_mem (approxDomain_subset_approxModule (hy a)) _

omit [Fintype ι] [Fintype κ] in
/-- At an infinite place, an integer combination `∑ a, z a • y a` of points of an approximation
domain with `|z a| ≤ Z` satisfies the conditions of the domain up to the factor `card τ · Z`. -/
theorem apply_sum_intCast_mul_le {S₀ : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    {τ : Type*} [Fintype τ] {y : τ → ι → K} (hy : ∀ a, y a ∈ approxDomain S₀ L c Q)
    {z : τ → ℤ} {Z : ℝ} (hz : ∀ a, ((z a).natAbs : ℝ) ≤ Z) (v : InfinitePlace K) (i : ι) :
    v (L v.val i (fun j ↦ ∑ a, (z a : K) * y a j)) ≤ Fintype.card τ * Z * Q ^ c v.val i := by
  have heq : L v.val i (fun j ↦ ∑ a, (z a : K) * y a j) = ∑ a, (z a : K) * L v.val i (y a) := by
    have : (fun j ↦ ∑ a, (z a : K) * y a j) = ∑ a, (z a : K) • y a := by
      ext j
      simp [Finset.sum_apply]
    simp [this, map_sum]
  rw [heq, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ]
  refine (v.val.sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_)
  rw [map_mul, ← v.val.apply_natAbs_eq]
  exact mul_le_mul ((v.val.apply_nat_le_self _).trans (hz a))
    ((mem_approxDomain.1 (hy a)).1 v i) (apply_nonneg _ _) ((Nat.cast_nonneg _).trans (hz a))

/-- **The key inequality of the penultimate-minimum theorem** (Bombieri–Gubler, Theorem 7.5.13,
Steps IV–VI). Let the forms `L v` be independent at every infinite place and every place of `S₀`,
and let `1 ≤ β`. There is a constant `Γ` such that for every multihomogeneous `R` of multidegree
`d' ≤ d` with `0 < d h`, whose coefficients in the coordinates `L v` at every infinite place and
every place of `S₀` have weighted degrees `∑ h, J (h, i) / d h` within `Δ` of `μ`, and for all
points `x h` of the finite parts of the approximation domains of levels `Q h > 0` that satisfy the
infinite-place conditions up to the factor `β`, with `D ≤ d h log (Q h) ≤ D + e h` and `0 ≤ D`:
if `R(x) ≠ 0`, then
`0 ≤ log H(R) + Γ ∑ h, d h + D (μ · weight + Δ · absolute weight) + absolute weight · ∑ h, e h`.
The constant depends only on the forms, `S₀` and `β`. -/
theorem exists_forall_zero_le_logHeight_add [DecidableEq ι] [DecidableEq κ]
    {S₀ : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLFin : ∀ v ∈ S₀, LinearIndependent K (L v.val)) {β : ℝ} (hβ : 1 ≤ β) :
    ∃ Γ : ℝ, ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (d d' : κ → ℕ) (R : MvPolynomial (κ × ι) K)
      (μ Δ D : ℝ) (Q e : κ → ℝ) (x : κ → ι → K), (∀ h, 0 < d h) → IsMultiHomogeneous d' R →
      (∀ h, d' h ≤ d h) →
      (∀ v : InfinitePlace K, ∀ J ∈ (blockSubst (LinearMap.toMatrix' (LinearMap.pi
        (L v.val)))⁻¹ R).support, ∀ i, |∑ h, (J (h, i) : ℝ) / d h - μ| ≤ Δ) →
      (∀ v ∈ S₀, ∀ J ∈ (blockSubst (LinearMap.toMatrix' (LinearMap.pi
        (L v.val)))⁻¹ R).support, ∀ i, |∑ h, (J (h, i) : ℝ) / d h - μ| ≤ Δ) →
      0 ≤ D → (∀ h, 0 < Q h) →
      (∀ h, D ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ D + e h) →
      (∀ (v : InfinitePlace K) h i, v (L v.val i (x h)) ≤ β * Q h ^ c v.val i) →
      (∀ h, x h ∈ approxModule S₀ L c (Q h)) → eval (fun p ↦ x p.1 p.2) R ≠ 0 →
      0 ≤ R.logHeight + (∑ h, (d h : ℝ)) * Γ +
        D * (μ * approxWeight S₀ c + Δ * approxAbsWeight S₀ c) +
        approxAbsWeight S₀ c * ∑ h, e h := by
  set γ : AbsoluteValue K ℝ → ℝ := fun v ↦ Real.log ((Fintype.card ι + 1) * (Fintype.card ι ^ 2 *
    ∑ i, ∑ j, v ((LinearMap.toMatrix' (LinearMap.pi (L v)))⁻¹ i j) + 1) * β)
  refine ⟨∑ v : InfinitePlace K, v.mult * γ v.val + ∑ v ∈ S₀, γ v.val,
    fun c d d' R μ Δ D Q e x hd hR hd' hbandInf hbandFin hD hQ hr hxInf hxFin hne ↦ ?_⟩
  set X : AbsoluteValue K ℝ → ℝ := fun v ↦ (∑ h, (d h : ℝ)) * γ v +
    (D * (μ * ∑ i, c v i + Δ * ∑ i, |c v i|) + (∑ i, |c v i|) * ∑ h, e h)
  have hmain := one_le_mulHeight_mul_prod_of_apply_le (x := fun s : R.support ↦ R.coeff s) hne
    S₀ (fun v ↦ Real.exp (X v))
    (fun v ↦ apply_eval_le_exp_mul v.val (hLInf v) hd hR hd' (hbandInf v) hβ hD hQ hr (hxInf v))
    (fun v hv ↦ apply_eval_le_exp_mul v.val (hLFin v hv) hd hR hd' (hbandFin v hv) hβ hD hQ hr
      fun h i ↦ ((mem_approxModule.1 (hxFin h)).1 v hv i).trans_eq (by rw [abs_of_pos (hQ h)])
        |>.trans (le_mul_of_one_le_left (Real.rpow_nonneg (hQ h).le _) hβ))
    fun v hv ↦ apply_eval_le_iSup hxFin hv
  rw [← mulHeight_eq_support] at hmain
  simp only [← Real.exp_natCast_mul, ← Real.exp_sum, ← Real.exp_add] at hmain
  have hlog := Real.log_le_log one_pos hmain
  rw [Real.log_one, Real.log_mul (zero_lt_one.trans_le (one_le_mulHeight R)).ne' (by positivity),
    Real.log_exp, ← MvPolynomial.logHeight_eq_log_mulHeight] at hlog
  have e₁ (v : InfinitePlace K) : (v.mult : ℝ) * X v.val =
      (∑ h, (d h : ℝ)) * (v.mult * γ v.val) + D * μ * (v.mult * ∑ i, c v.val i) +
        D * Δ * (v.mult * ∑ i, |c v.val i|) + (∑ h, e h) * (v.mult * ∑ i, |c v.val i|) := by
    simp only [X]
    ring
  have e₂ (v : FinitePlace K) : X v.val = (∑ h, (d h : ℝ)) * γ v.val + D * μ * ∑ i, c v.val i +
      D * Δ * ∑ i, |c v.val i| + (∑ h, e h) * ∑ i, |c v.val i| := by
    simp only [X]
    ring
  rw [sum_congr rfl fun v _ ↦ e₁ v, sum_congr rfl fun v _ ↦ e₂ v] at hlog
  simp only [sum_add_distrib, ← mul_sum] at hlog
  rw [approxWeight_def, approxAbsWeight_def]
  linarith

end TauCeti.NumberField
