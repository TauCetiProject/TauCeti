/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Hadamard.Hyperplane
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Topology.Algebra.Module.Baire

/-!
# Smooth regularization of Arthur families

This is the analytic part of Arthur's Lemma 17.1 for a finite system of chambers.
The parameter space `E` is real, typically the imaginary dual of a Levi height space.
Choose one real equation `ℓ i` for each unoriented coroot wall. Chamber `p` has simple
walls `S p`. If evaluation on the corresponding coroot is `b p i * ℓ i x`, take
`a p = (∏ i ∈ S p, b p i) / vol p`, where `vol p` is the coroot lattice covolume.
Thus the complex coefficient includes orientations, the imaginary units and the Haar
normalization.

The geometric input is that crossing a wall reverses the sign of the denominator with
that wall's factor removed, upon restriction to the wall. Given this law and agreement
of the smooth members there, the sum of the members divided by their denominators
extends smoothly, including at intersections of arbitrarily many walls. Its value at
zero can be computed along any regular direction. The target may also be a space of
operators, as in the regularization of normalized intertwining operators.

## References

* James Arthur, *An Introduction to the Trace Formula*, Clay Mathematics Proceedings 4
  (2005), §17, Lemma 17.1, pp. 93–94.
-/

public section

noncomputable section

open Finset Filter
open scoped ContDiff Topology

namespace TauCeti.ArthurFamily

variable {E F ι P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Product denominator for a chamber, with the signed normalization in `a`. -/
def theta (ℓ : ι → E →L[ℝ] ℝ) (s : Finset ι) (a : ℂ) (x : E) : ℂ :=
  a * ∏ i ∈ s, (ℓ i x : ℂ)

/-- The factors of the denominator in the chosen wall coordinates. -/
theorem theta_def (ℓ : ι → E →L[ℝ] ℝ) (s : Finset ι) (a : ℂ) (x : E) :
    theta ℓ s a x = a * ∏ i ∈ s, (ℓ i x : ℂ) := (rfl)

@[simp]
theorem theta_empty (ℓ : ι → E →L[ℝ] ℝ) (a : ℂ) (x : E) : theta ℓ ∅ a x = a := by
  simp [theta]

/-- Scaling the parameter gives one factor of the scalar for each simple wall. -/
theorem theta_smul (ℓ : ι → E →L[ℝ] ℝ) (s : Finset ι) (a : ℂ) (t : ℝ) (x : E) :
    theta ℓ s a (t • x) = (t : ℂ) ^ s.card * theta ℓ s a x := by
  simp [theta, prod_mul_distrib, mul_left_comm]

variable [DecidableEq ι]

/-- Wall data sufficient for regularization. The permutation `σ i` acts on chambers incident
to wall `i`. Only the reduced denominators and the members on that wall enter the matching
conditions. In particular, no condition on a sum of quotients is required. -/
structure IsCompatible (ℓ : ι → E →L[ℝ] ℝ) (S : P → Finset ι) (a : P → ℂ)
    (σ : ∀ i, Equiv.Perm {p // i ∈ S p}) (c : P → E → F) : Prop where
  /-- Each wall is proper. -/
  ne_zero : ∀ i, ℓ i ≠ 0
  /-- Distinct indices give distinct hyperplanes. -/
  separates : ∀ i j, i ≠ j → ∃ x, ℓ i x = 0 ∧ ℓ j x ≠ 0
  /-- The normalized residual factors have opposite signs on the common wall. -/
  opposite : ∀ i p x, ℓ i x = 0 →
    theta ℓ ((S (σ i p)).erase i) (a (σ i p)) x = -theta ℓ ((S p).erase i) (a p) x
  /-- Each chamber member is smooth on the entire parameter space. -/
  smooth : ∀ p, ContDiff ℝ ∞ (c p)
  /-- Adjacent members have equal restrictions. -/
  wall : ∀ i p x, ℓ i x = 0 → c (σ i p) x = c p x

namespace IsCompatible

variable {ℓ : ι → E →L[ℝ] ℝ} {S : P → Finset ι} {a : P → ℂ}
  {σ : ∀ i, Equiv.Perm {p // i ∈ S p}} {c : P → E → F} (h : IsCompatible ℓ S a σ c)

section Clearing

variable [Fintype ι]

-- On a single wall, the complementary product is the common residual product
-- divided by the chamber's reduced denominator.
private theorem prod_compl_mul_inv_eq {x : E} {i : ι} {s : Finset ι} (hi : i ∈ s)
    (hx : ∀ j ∈ s.erase i, ℓ j x ≠ 0) (b : ℂ) :
    (∏ j ∈ sᶜ, (ℓ j x : ℂ)) * b⁻¹ =
      (∏ j ∈ univ.erase i, (ℓ j x : ℂ)) * (theta ℓ (s.erase i) b x)⁻¹ := by
  have hs : s.erase i ⊆ univ.erase i := erase_subset_erase _ (subset_univ _)
  have he : univ.erase i \ s.erase i = sᶜ := by
    ext j
    by_cases hji : j = i <;> simp [hji, hi]
  have hn : (∏ j ∈ s.erase i, (ℓ j x : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j hj ↦ Complex.ofReal_ne_zero.mpr (hx j hj)
  rw [← prod_sdiff hs, he, theta, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right₀ hn]

variable [Fintype P]

-- After clearing all denominators, the nonincident chambers contribute zero.
-- Reindexing the incident ones negates their sum.
private theorem sum_prod_compl_eq_zero (i : ι) (x : E) (hxi : ℓ i x = 0)
    (hx : ∀ j, i ≠ j → ℓ j x ≠ 0) (e : Equiv.Perm {p // i ∈ S p})
    (hopp : ∀ p, theta ℓ ((S (e p)).erase i) (a (e p)) x = -theta ℓ ((S p).erase i) (a p) x)
    (hw : ∀ p, c (e p) x = c p x) :
    ∑ p, ((∏ j ∈ (S p)ᶜ, (ℓ j x : ℂ)) * (a p)⁻¹) • c p x = 0 := by
  classical
  let u := fun p ↦ ((∏ j ∈ (S p)ᶜ, (ℓ j x : ℂ)) * (a p)⁻¹) • c p x
  have hmiss : ∀ p, i ∉ S p → u p = 0 := by
    intro p hp
    have he : (∏ j ∈ (S p)ᶜ, (ℓ j x : ℂ)) = 0 :=
      prod_eq_zero (mem_compl.mpr hp) (by simp [hxi])
    simp [u, he]
  have hprod (p : {p // i ∈ S p}) := prod_compl_mul_inv_eq p.property
    (fun j hj ↦ hx j (ne_of_mem_erase hj).symm) (a p)
  have hneg (p : {p // i ∈ S p}) : u (e p) = -u p := by
    unfold u
    rw [hprod (e p), hprod p, hopp p, hw p]
    simp
  have : HasUniqueDiv F := .of_isTorsionFree ℂ F
  rw [← Fintype.sum_subtype_add_sum_subtype (fun p ↦ i ∈ S p) u,
    sum_eq_zero (fun p : {p // i ∉ S p} ↦ fun _ ↦ hmiss p p.property), add_zero,
    ← neg_eq_self, ← sum_neg_distrib]
  simp_rw [← hneg]
  exact Equiv.sum_comp e (fun p ↦ u p)

end Clearing

variable [Fintype P]

section Finite

variable [Finite ι]

include h in
private theorem exists_contDiff_eq_sum :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧
      (∀ x, (∀ i, ℓ i x ≠ 0) → g x = ∑ p, (theta ℓ (S p) (a p) x)⁻¹ • c p x) ∧
      ∀ q : E → F, Continuous q →
        (∀ x, (∀ i, ℓ i x ≠ 0) → q x = ∑ p, (theta ℓ (S p) (a p) x)⁻¹ • c p x) → q = g := by
  let := Fintype.ofFinite ι
  let N := fun x ↦ ∑ p, ((∏ i ∈ (S p)ᶜ, (ℓ i x : ℂ)) * (a p)⁻¹) • c p x
  have hN : ContDiff ℝ ∞ N := by
    refine ContDiff.sum fun p _ ↦ ?_
    exact ((contDiff_prod fun i _ ↦
      Complex.ofRealCLM.contDiff.comp (ℓ i).contDiff).mul contDiff_const).smul (h.smooth p)
  obtain ⟨g, hg, he⟩ := hN.exists_contDiff_eq_prod_smul_of_eq_zero_on_ker
    (ℓ := ℓ) (s := univ) (fun i _ j _ ↦ h.separates i j)
    (fun i _ x hxi hx ↦ sum_prod_compl_eq_zero i x hxi (fun j ↦ hx j (mem_univ j)) (σ i)
      (fun p ↦ h.opposite i p x hxi) (fun p ↦ h.wall i p x hxi))
  suffices hreg : ∀ x, (∀ i, ℓ i x ≠ 0) → g x = ∑ p, (theta ℓ (S p) (a p) x)⁻¹ • c p x by
    refine ⟨g, hg, hreg, fun q hq hq' ↦ ?_⟩
    exact Continuous.ext_on (ContinuousLinearMap.dense_setOf_forall_apply_ne_zero
      (f := ℓ) h.ne_zero) hq hg.continuous fun x hx ↦ (hq' x hx).trans (hreg x hx).symm
  intro x hx
  have hn : (∏ i, ℓ i x) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hx i
  apply MulAction.injective₀ hn
  dsimp only
  rw [← he, ← Complex.coe_smul, Complex.ofReal_prod, Finset.smul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  have hs : (∏ i ∈ S p, (ℓ i x : ℂ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Complex.ofReal_ne_zero.mpr (hx i)
  rw [smul_smul, ← prod_mul_prod_compl (S p), theta, mul_inv_rev, ← mul_assoc,
    mul_comm (∏ i ∈ S p, (ℓ i x : ℂ)), mul_inv_cancel_right₀ hs]

/-- The regularized sum, defined everywhere, including intersections of walls. -/
def regularizedSum (h : IsCompatible ℓ S a σ c) : E → F :=
  h.exists_contDiff_eq_sum.choose

/-- The regularized sum is smooth on the real parameter space. -/
theorem contDiff_regularizedSum (h : IsCompatible ℓ S a σ c) :
    ContDiff ℝ ∞ h.regularizedSum :=
  h.exists_contDiff_eq_sum.choose_spec.1

/-- At a regular point the extension is the sum with the original denominators. -/
theorem regularizedSum_eq (h : IsCompatible ℓ S a σ c) (x : E) (hx : ∀ i, ℓ i x ≠ 0) :
    h.regularizedSum x = ∑ p, (theta ℓ (S p) (a p) x)⁻¹ • c p x :=
  h.exists_contDiff_eq_sum.choose_spec.2.1 x hx

/-- Even among continuous functions the extension is unique. -/
theorem eq_regularizedSum (h : IsCompatible ℓ S a σ c) {g : E → F} (hg : Continuous g)
    (he : ∀ x, (∀ i, ℓ i x ≠ 0) → g x = ∑ p, (theta ℓ (S p) (a p) x)⁻¹ • c p x) :
    g = h.regularizedSum :=
  h.exists_contDiff_eq_sum.choose_spec.2.2 g hg he

/-- Approach any point, in particular zero, through regular parameters. -/
theorem tendsto_sum (h : IsCompatible ℓ S a σ c) (x : E) :
    Tendsto (fun y ↦ ∑ p, (theta ℓ (S p) (a p) y)⁻¹ • c p y)
      (𝓝[{y | ∀ i, ℓ i y ≠ 0}] x) (𝓝 (h.regularizedSum x)) :=
  h.contDiff_regularizedSum.continuous.continuousWithinAt.tendsto.congr'
    (eventually_mem_nhdsWithin.mono fun y hy ↦ h.regularizedSum_eq y hy)

end Finite

/-- With no walls there is no limiting operation. In particular, one chamber of normalization
one gives its original member. -/
@[simp]
theorem regularizedSum_of_isEmpty [IsEmpty ι] (h : IsCompatible ℓ S a σ c) (x : E) :
    h.regularizedSum x = ∑ p, (a p)⁻¹ • c p x := by
  rw [h.regularizedSum_eq x (fun i ↦ isEmptyElim i)]
  simp [Finset.eq_empty_of_isEmpty]

/-- Compute the zero value along any regular direction `y` when all chambers have rank `n`.
Only the homogeneous Taylor terms of order `n` contribute. -/
theorem regularizedSum_zero_eq_sum_iteratedDeriv [Finite ι] (h : IsCompatible ℓ S a σ c)
    {n : ℕ} (hn : ∀ p, (S p).card = n) {y : E} (hy : ∀ i, ℓ i y ≠ 0) :
    h.regularizedSum 0 = (n.factorial : ℝ)⁻¹ •
      ∑ p, (theta ℓ (S p) (a p) y)⁻¹ • iteratedDeriv n (fun t : ℝ ↦ c p (t • y)) 0 := by
  let g := fun t : ℝ ↦ h.regularizedSum (t • y)
  let u := fun p (t : ℝ) ↦ (theta ℓ (S p) (a p) y)⁻¹ • c p (t • y)
  have hg : ContDiff ℝ n g :=
    contDiff_infty.mp (h.contDiff_regularizedSum.comp (contDiff_id.smul_const y)) n
  have hu (p : P) : ContDiff ℝ n (u p) :=
    contDiff_const.smul (contDiff_infty.mp ((h.smooth p).comp (contDiff_id.smul_const y)) n)
  have he : (fun t : ℝ ↦ (t - 0) ^ n • g t) = fun t ↦ ∑ p, u p t := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (by fun_prop)
      (continuous_finsetSum _ fun p _ ↦ (hu p).continuous) ?_
    intro t ht
    have ht' : t ≠ 0 := ht
    have hty : ∀ i, ℓ i (t • y) ≠ 0 := fun i ↦ by simp [ht', hy i]
    dsimp only [g]
    rw [sub_zero, h.regularizedSum_eq _ hty, ← Complex.coe_smul, Complex.ofReal_pow,
      Finset.smul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [theta_smul, hn, mul_inv, smul_smul, ← mul_assoc, mul_inv_cancel₀
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht')), one_mul]
  have hder := TauCeti.iteratedDeriv_pow_sub_smul_self (a := 0) hg.contDiffAt
  rw [he, iteratedDeriv_fun_sum (fun p _ ↦ (hu p).contDiffAt)] at hder
  rw [eq_inv_smul_iff₀ (by positivity), Nat.cast_smul_eq_nsmul]
  simpa [g, u, iteratedDeriv_fun_const_smul_field] using hder.symm

end IsCompatible

section RankOne

open Complex

/-- Two members on a line, with coefficients `b` and `-b`, give a compatible family exactly
when they are smooth and agree at zero. -/
theorem isCompatible_rankOne_iff {c : Bool → ℝ → F} (b : ℂ) :
    IsCompatible (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) (fun _ : Bool ↦ univ)
      (fun p ↦ if p then b else -b)
      (fun _ ↦ Equiv.swap ⟨true, mem_univ _⟩ ⟨false, mem_univ _⟩) c ↔
    (∀ p, ContDiff ℝ ∞ (c p)) ∧ c true 0 = c false 0 := by
  constructor
  · intro h
    refine ⟨h.smooth, ?_⟩
    simpa using h.wall () ⟨false, mem_univ _⟩ 0 rfl
  rintro ⟨hc, h0⟩
  refine ⟨fun _ h ↦ ?_, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, hc, ?_⟩
  · simpa using DFunLike.congr_fun h 1
  · rintro ⟨⟩ ⟨p, hp⟩ x _
    cases p <;> simp [theta]
  · rintro ⟨⟩ ⟨p, hp⟩ x hx
    have : x = 0 := hx
    cases p <;> simp [this, h0]

/-- The rank-one limit on the punctured complex line with denominators `z / v` and
`-z / v`. Differentiability at zero suffices for this limit. -/
theorem tendsto_rankOne {c : Bool → ℂ → F} {d : Bool → F}
    (hd : ∀ p, HasDerivAt (c p) (d p) 0) (h0 : c true 0 = c false 0) (v : ℂ) :
    Tendsto (fun z ↦ (z / v)⁻¹ • c true z + (-z / v)⁻¹ • c false z)
      (𝓝[≠] 0) (𝓝 (v • (d true - d false))) := by
  refine (((hd true).sub (hd false)).tendsto_slope_zero.const_smul v).congr fun z ↦ ?_
  simp [h0, smul_smul, div_eq_mul_inv, sub_eq_add_neg]

/-- For the imaginary parameter `z = I * t` and covolume `v`, the smooth regularization
at zero agrees with the full complex limit. In particular, the pair `z, 0` gives `v`. -/
theorem regularizedSum_rankOne_zero {c : Bool → ℂ → F} {d : Bool → F}
    (hc : ∀ p, ContDiff ℝ ∞ fun t : ℝ ↦ c p (I * t))
    (hd : ∀ p, HasDerivAt (c p) (d p) 0) (h0 : c true 0 = c false 0) (v : ℂ) :
    ((isCompatible_rankOne_iff (c := fun p (t : ℝ) ↦ c p (I * t)) (I / v)).mpr
      ⟨hc, by simpa using h0⟩).regularizedSum 0 = v • (d true - d false) := by
  have hI : Tendsto (fun t : ℝ ↦ I * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ I * t) := by fun_prop
      simpa using hcont.continuousWithinAt.tendsto (x := 0) (s := {0}ᶜ)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have h := (isCompatible_rankOne_iff (c := fun p (t : ℝ) ↦ c p (I * t)) (I / v)).mpr
    ⟨hc, by simpa using h0⟩
  refine tendsto_nhds_unique ?_ ((tendsto_rankOne hd h0 v).comp hI)
  have he : {t : ℝ | ¬t = 0} = {0}ᶜ := by ext; simp
  simpa [Function.comp_def, theta, Fintype.sum_bool, div_mul_eq_mul_div, neg_div, he] using
    h.tendsto_sum 0

end RankOne

end TauCeti.ArthurFamily
