/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Mul
import TauCeti.Analysis.InnerProductSpace.Margin
import TauCeti.Analysis.Normed.Module.Convex

/-!
# Talagrand's convex distance

Let `A` be a set of points of a finite product `∀ i, α i` and `x` a point of the product.
A vector of weights `a i ≥ 0` defines the weighted Hamming distance
`⨅ y ∈ A, ∑ i, a i * 1{x i ≠ y i}` from `x` to `A`. The *convex distance* from `x` to `A` is the
supremum of these distances over all weights with `∑ i, a i ^ 2 ≤ 1`. The weights may depend on `x`,
which is what makes concentration inequalities for the convex distance stronger than those for a
fixed weighted Hamming distance.

The convex distance takes values in `ℝ≥0∞`. It is `∞` exactly when `A` is empty, and `0` exactly
when `x ∈ A`. No structure on the factors `α i` is needed.

The main result identifies the convex distance with a Euclidean distance: for nonempty `A` it is
the distance from the origin to the convex hull of the disagreement patterns `(1{x i ≠ y i})ᵢ`,
`y ∈ A`, in `EuclideanSpace ℝ ι`. The patterns form a finite set, so this is an instance of the
duality between the distance from the origin to a convex hull and the largest margin of a direction
in the unit ball; the best direction points to the nearest point of the hull, so it has nonnegative
coordinates because the patterns do.

The supremum over the weights and the infimum over `A` cannot be exchanged. The infimum over
`y ∈ A` of the suprema is the square root of the Hamming distance from `x` to `A`. This is an
upper bound for the convex distance (`TauCeti.convexDistance_le_sqrt_hammingDist`), with equality if
`A` is a single point, but in general not otherwise: for `x = (1, 1)` and `A = {(0, 1), (1, 0)}` the
convex distance is `1 / √2` and the upper bound is `1`.

## Main definitions

* `TauCeti.convexDistance A x`: Talagrand's convex distance from `x` to `A`.

## Main results

* `TauCeti.convexDistance_eq_top_iff`, `TauCeti.convexDistance_eq_zero_iff`: the convex distance is
  infinite exactly for `A = ∅`, and zero exactly for `x ∈ A`.
* `TauCeti.convexDistance_anti`: the convex distance decreases when the set grows.
* `TauCeti.convexDistance_eq_infDist_convexHull`: the convex distance as the Euclidean distance from
  the origin to the convex hull of the disagreement patterns.
* `TauCeti.convexDistance_finCons_sq_le`: the squared convex distance is bounded by a weighted
  combination of those to a section and to the projection of `A` along the first coordinate.
* `TauCeti.convexDistance_preimage_piCongrLeft`: invariance under relabelling the coordinates.
* `TauCeti.convexDistance_singleton`: the convex distance to a point is the square root of the
  Hamming distance.

## References

* M. Ledoux, *The Concentration of Measure Phenomenon*, Mathematical Surveys and Monographs 89,
  American Mathematical Society, 2001, §4.2.
* S. Boucheron, G. Lugosi and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013, §7.4.
* M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. IHÉS 81 (1995), 73–205.
-/

public section

open Metric Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace

namespace TauCeti

variable {ι : Type*} [Fintype ι] {α : ι → Type*}

open scoped Classical in
/-- **Talagrand's convex distance** from `x` to `A`: the supremum, over the weights `a i ≥ 0` with
`∑ i, a i ^ 2 ≤ 1`, of the weighted Hamming distance from `x` to `A`. It is `∞` for `A = ∅`. -/
noncomputable def convexDistance (A : Set (∀ i, α i)) (x : ∀ i, α i) : ℝ≥0∞ :=
  ⨆ (a : ι → ℝ≥0) (_ : ∑ i, a i ^ 2 ≤ 1), ⨅ y ∈ A, ∑ i, if x i = y i then 0 else (a i : ℝ≥0∞)

/-- The defining formula of the convex distance, for any decidable equality on the factors. -/
theorem convexDistance_def [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (x : ∀ i, α i) :
    convexDistance A x = ⨆ (a : ι → ℝ≥0) (_ : ∑ i, a i ^ 2 ≤ 1),
      ⨅ y ∈ A, ∑ i, if x i = y i then 0 else (a i : ℝ≥0∞) := by
  unfold convexDistance
  congr!

/-- The weighted Hamming distance from `x` to `A` is at most the convex distance if the weights `a`
satisfy `∑ i, a i ^ 2 ≤ 1`. -/
theorem iInf_sum_le_convexDistance [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (x : ∀ i, α i)
    {a : ι → ℝ≥0} (ha : ∑ i, a i ^ 2 ≤ 1) :
    ⨅ y ∈ A, ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) ≤ convexDistance A x := by
  rw [convexDistance_def]
  exact le_iSup₂_of_le a ha le_rfl

/-- The convex distance decreases when the set grows. -/
theorem convexDistance_anti {A B : Set (∀ i, α i)} (h : A ⊆ B) (x : ∀ i, α i) :
    convexDistance B x ≤ convexDistance A x := by
  classical
  simp only [convexDistance_def]
  exact iSup₂_mono fun _ _ ↦ biInf_mono h

/-- The weighted Hamming distance from `x` to a nonempty set `A` is at most the Euclidean norm of
the weights times the convex distance. For `A = ∅` and zero weights the left-hand side is `∞` and
the right-hand side is `0`. -/
theorem iInf_sum_le_sqrt_mul_convexDistance [∀ i, DecidableEq (α i)] {A : Set (∀ i, α i)}
    (hA : A.Nonempty) (x : ∀ i, α i) (a : ι → ℝ≥0) :
    ⨅ y ∈ A, ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) ≤
      NNReal.sqrt (∑ i, a i ^ 2) * convexDistance A x := by
  set s := NNReal.sqrt (∑ i, a i ^ 2) with hs
  obtain h | h := eq_or_ne s 0
  · -- The weights vanish.
    obtain ⟨y, hy⟩ := hA
    have ha (i : ι) : a i = 0 := by
      rw [h, eq_comm, NNReal.sqrt_eq_zero, Finset.sum_eq_zero_iff] at hs
      simpa using hs i (Finset.mem_univ i)
    refine (iInf₂_le y hy).trans ?_
    simp [ha]
  · -- Normalize the weights.
    have hsum : ∑ i, (s⁻¹ * a i) ^ 2 ≤ 1 := by
      simp_rw [mul_pow, ← Finset.mul_sum]
      rw [← NNReal.sq_sqrt (∑ i, a i ^ 2), ← hs, ← mul_pow, inv_mul_cancel₀ h, one_pow]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (iInf_sum_le_convexDistance A x hsum) _)
    rw [ENNReal.mul_iInf_of_ne (by simpa using h) ENNReal.coe_ne_top]
    refine iInf_congr fun y ↦ ?_
    rw [ENNReal.mul_iInf_of_ne (by simpa using h) ENNReal.coe_ne_top]
    refine iInf_congr fun _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · simp
    · rw [← ENNReal.coe_mul, mul_inv_cancel_left₀ h]

/-- The convex distance does not depend on the labelling of the coordinates: it is preserved by
`Equiv.piCongrLeft`. -/
theorem convexDistance_preimage_piCongrLeft {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    (A : Set (∀ i, α i)) (x : ∀ k, α (e k)) :
    convexDistance (Equiv.piCongrLeft α e ⁻¹' A) x =
      convexDistance A (Equiv.piCongrLeft α e x) := by
  classical
  simp only [convexDistance_def]
  refine Equiv.iSup_congr (e.arrowCongr (Equiv.refl ℝ≥0)) fun a ↦ ?_
  have hsum : ∑ i, (e.arrowCongr (Equiv.refl ℝ≥0) a) i ^ 2 = ∑ k, a k ^ 2 :=
    (Equiv.sum_comp e _).symm.trans (by simp)
  simp only [hsum]
  refine iSup_congr fun _ ↦ Equiv.iInf_congr (Equiv.piCongrLeft α e).symm fun y ↦ ?_
  simp only [mem_preimage, Equiv.apply_symm_apply]
  refine iInf_congr fun _ ↦ .trans ?_ (Equiv.sum_comp e _)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Equiv.piCongrLeft_symm_apply]

/-- The convex distance to the empty set is infinite. -/
@[simp]
theorem convexDistance_empty (x : ∀ i, α i) : convexDistance ∅ x = ∞ := by
  classical
  have h := iInf_sum_le_convexDistance ∅ x (a := 0) (by simp)
  simpa using h

/-- The inner product of a weight vector with a disagreement pattern is a weighted Hamming
distance. -/
private theorem sum_ite_eq_ofReal_inner [∀ i, DecidableEq (α i)] (a : ι → ℝ≥0) (x y : ∀ i, α i) :
    ∑ i, (if x i = y i then 0 else (a i : ℝ≥0∞)) =
      ENNReal.ofReal
        ⟪toLp 2 fun i ↦ (a i : ℝ), toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1⟫ := by
  rw [PiLp.inner_apply,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by by_cases h : x i = y i <;> simp [h]]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : x i = y i <;> simp [h]

/-- **The convex-hull form of the convex distance.** For nonempty `A`, the convex distance from `x`
to `A` is the Euclidean distance from the origin to the convex hull of the disagreement patterns
`(1{x i ≠ y i})ᵢ`, `y ∈ A`. For `A = ∅` the convex distance is `∞`, and the right-hand side is the
junk value `0`. -/
theorem convexDistance_eq_infDist_convexHull [∀ i, DecidableEq (α i)] {A : Set (∀ i, α i)}
    (hA : A.Nonempty) (x : ∀ i, α i) :
    convexDistance A x = ENNReal.ofReal (infDist (0 : EuclideanSpace ℝ ι)
      (convexHull ℝ ((fun y ↦ toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1) '' A))) := by
  set S : Set (EuclideanSpace ℝ ι) :=
    (fun y ↦ toLp 2 fun i ↦ if x i = y i then (0 : ℝ) else 1) '' A
  -- There are finitely many patterns, since all coordinates are `0` or `1`.
  have hfin : S.Finite := by
    refine ((Set.Finite.pi' fun _ : ι ↦ toFinite ({0, 1} : Set ℝ)).image (toLp 2)).subset ?_
    rintro _ ⟨y, -, rfl⟩
    exact ⟨_, fun i ↦ by by_cases h : x i = y i <;> simp [h], rfl⟩
  have := hfin.fintype
  have : Nonempty S := (hA.image _).to_subtype
  have hrange : range ((↑) : S → EuclideanSpace ℝ ι) = S := Subtype.range_coe
  apply le_antisymm
  · -- Nonnegative weights form a direction in the unit ball, whose margin is at most the distance.
    rw [convexDistance_def]
    refine iSup₂_le fun a ha ↦ ?_
    obtain ⟨⟨_, y, hy, rfl⟩, hmargin⟩ :=
      exists_margin_eq_inner ((↑) : S → EuclideanSpace ℝ ι) (toLp 2 fun i ↦ (a i : ℝ))
    refine (iInf₂_le y hy).trans ?_
    rw [sum_ite_eq_ofReal_inner, ← hmargin]
    -- The constraint on the weights says that they form a vector in the Euclidean unit ball.
    have hball : toLp 2 (fun i ↦ (a i : ℝ)) ∈ closedBall (0 : EuclideanSpace ℝ ι) 1 := by
      rw [EuclideanSpace.closedBall_zero_eq 1 zero_le_one]
      simpa [← NNReal.coe_le_coe] using ha
    have hle := margin_le_infDist ((↑) : S → EuclideanSpace ℝ ι) (mem_closedBall_zero_iff.1 hball)
    rw [hrange] at hle
    exact ENNReal.ofReal_le_ofReal hle
  · -- The nearest point `c` of the hull has nonnegative coordinates; normalize it.
    obtain ⟨c, hc, hnorm⟩ := exists_mem_convexHull_norm_eq_infDist ((↑) : S → EuclideanSpace ℝ ι)
    rw [hrange] at hc hnorm
    have hnonneg (i : ι) : 0 ≤ c i := by
      refine convexHull_min (t := {v : EuclideanSpace ℝ ι | 0 ≤ v i}) ?_ ?_ hc
      · rintro _ ⟨y, -, rfl⟩
        by_cases h : x i = y i <;> simp [h]
      · exact convex_halfSpace_ge (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).isLinear 0
    set w : EuclideanSpace ℝ ι := ‖c‖⁻¹ • c with hw_def
    have hw : toLp 2 (fun i ↦ ((w i).toNNReal : ℝ)) = w := by
      ext i
      simpa [hw_def] using
        Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.2 (norm_nonneg c)) (hnonneg i))
    have hsum : ∑ i, (w i).toNNReal ^ 2 ≤ 1 := by
      have hball : w ∈ closedBall (0 : EuclideanSpace ℝ ι) 1 := inv_norm_smul_mem_unitClosedBall c
      rw [← hw, EuclideanSpace.closedBall_zero_eq 1 zero_le_one] at hball
      simpa [← NNReal.coe_le_coe] using hball
    refine le_trans (le_iInf₂ fun y hy ↦ ?_) (iInf_sum_le_convexDistance A x hsum)
    rw [sum_ite_eq_ofReal_inner, hw, ← hnorm,
      ← margin_inv_norm_smul_eq ((↑) : S → EuclideanSpace ℝ ι) (by rwa [hrange])
        (by rwa [hrange])]
    exact ENNReal.ofReal_le_ofReal
      (margin_le_inner (Subtype.val : S → EuclideanSpace ℝ ι) w ⟨_, mem_image_of_mem _ hy⟩)

/-- The numerical step in `convexDistance_finCons_sq_le`: Cauchy–Schwarz for `(a₀, s)` and `(η, D)`
with `D = θ * d₁ + η * d₂`, followed by convexity of the square. -/
private theorem sq_add_mul_le {θ η : ℝ≥0} (h : θ + η = 1) (a₀ s d₁ d₂ : ℝ≥0) :
    (θ * (s * d₁) + η * (a₀ + s * d₂)) ^ 2 ≤
      (a₀ ^ 2 + s ^ 2) * (η ^ 2 + θ * d₁ ^ 2 + η * d₂ ^ 2) := by
  have hconv : (θ * d₁ + η * d₂) ^ 2 ≤ θ * d₁ ^ 2 + η * d₂ ^ 2 := by
    rw [← NNReal.coe_le_coe]
    simpa using (convexOn_pow 2).2 (mem_Ici.2 d₁.coe_nonneg) (mem_Ici.2 d₂.coe_nonneg)
      θ.coe_nonneg η.coe_nonneg (by rw [← NNReal.coe_add, h, NNReal.coe_one])
  calc
    _ = (a₀ * η + s * (θ * d₁ + η * d₂)) ^ 2 := by ring
    _ ≤ (a₀ ^ 2 + s ^ 2) * (η ^ 2 + (θ * d₁ + η * d₂) ^ 2) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      nlinarith [sq_nonneg ((a₀ : ℝ) * (θ * d₁ + η * d₂) - s * η)]
    _ ≤ _ := by
      rw [add_assoc (η ^ 2)]
      gcongr

/-- The convex distance to `A` is infinite if and only if `A` is empty. -/
@[simp]
theorem convexDistance_eq_top_iff {A : Set (∀ i, α i)} {x : ∀ i, α i} :
    convexDistance A x = ∞ ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ convexDistance_empty x⟩
  classical
  contrapose! h
  rw [convexDistance_eq_infDist_convexHull h]
  exact ENNReal.ofReal_ne_top

/-- A weighted squared convex distance is finite unless the set is empty and the weight is not
zero. -/
private theorem coe_mul_convexDistance_sq {c : ℝ≥0} {A : Set (∀ i, α i)} (h : ¬(c ≠ 0 ∧ A = ∅))
    (x : ∀ i, α i) :
    (c : ℝ≥0∞) * convexDistance A x ^ 2 = ↑(c * (convexDistance A x).toNNReal ^ 2) := by
  obtain rfl | hc := eq_or_ne c 0
  · simp
  · rw [ENNReal.coe_mul, ENNReal.coe_pow,
      ENNReal.coe_toNNReal fun hA ↦ h ⟨hc, convexDistance_eq_top_iff.1 hA⟩]

/-- Points of the section of `A` at `w` agree with `(w, x)` in the first coordinate, so the weighted
Hamming distance from `(w, x)` to `A` is at most the one from `x` to the section. -/
private theorem iInf_sum_cons_le_section {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (w : α 0) (x : ∀ i : Fin n, α i.succ)
    (a : Fin (n + 1) → ℝ≥0) :
    ⨅ y ∈ A, ∑ i, (if (Fin.cons w x : ∀ i, α i) i = y i then 0 else (a i : ℝ≥0∞)) ≤
      ⨅ y ∈ {y : ∀ i : Fin n, α i.succ | Fin.cons w y ∈ A},
        ∑ i : Fin n, (if x i = y i then 0 else (a i.succ : ℝ≥0∞)) := by
  refine le_iInf₂ fun y hy ↦ (iInf₂_le (Fin.cons w y) hy).trans_eq ?_
  rw [Fin.sum_univ_succ]
  simp

/-- Points of `A` may disagree with `(w, x)` in the first coordinate, so points of the projection of
`A` bound the weighted Hamming distance from `(w, x)` to `A` up to the first weight. -/
private theorem iInf_sum_cons_le_projection {n : ℕ} {α : Fin (n + 1) → Type*}
    [∀ i, DecidableEq (α i)] (A : Set (∀ i, α i)) (w : α 0) (x : ∀ i : Fin n, α i.succ)
    (a : Fin (n + 1) → ℝ≥0) :
    ⨅ y ∈ A, ∑ i, (if (Fin.cons w x : ∀ i, α i) i = y i then 0 else (a i : ℝ≥0∞)) ≤
      a 0 + ⨅ y ∈ Fin.tail '' A,
        ∑ i : Fin n, (if x i = y i then 0 else (a i.succ : ℝ≥0∞)) := by
  refine tsub_le_iff_left.1 (le_iInf₂ ?_)
  rintro _ ⟨y, hy, rfl⟩
  refine tsub_le_iff_left.2 ((iInf₂_le y hy).trans ?_)
  rw [Fin.sum_univ_succ]
  exact add_le_add (by split_ifs <;> simp) (Finset.sum_congr rfl fun i _ ↦ by
    rw [Fin.cons_succ]; congr!).le

/-- **The convex distance under splitting off a coordinate.** For weights `θ + η = 1`, the squared
convex distance from `(w, x)` to `A` is at most the combination, with weights `θ` and `η`, of the
squared convex distances from `x` to the section of `A` at `w` and to the projection of `A`, plus
the error `η ^ 2` for changing the first coordinate. This is the induction step for concentration
inequalities on product spaces. -/
theorem convexDistance_finCons_sq_le {n : ℕ} {α : Fin (n + 1) → Type*} (A : Set (∀ i, α i))
    (w : α 0) (x : ∀ i : Fin n, α i.succ) {θ η : ℝ≥0} (h : θ + η = 1) :
    convexDistance A (Fin.cons w x) ^ 2 ≤ η ^ 2 +
      θ * convexDistance {y : ∀ i : Fin n, α i.succ | Fin.cons w y ∈ A} x ^ 2 +
      η * convexDistance (Fin.tail '' A) x ^ 2 := by
  classical
  set C := {y : ∀ i : Fin n, α i.succ | Fin.cons w y ∈ A}
  set B := Fin.tail '' A
  -- A distance to an empty set makes the bound infinite, unless its weight vanishes.
  by_cases hθ : θ ≠ 0 ∧ C = ∅
  · simp [hθ]
  by_cases hη : η ≠ 0 ∧ B = ∅
  · simp [hη]
  rw [coe_mul_convexDistance_sq hθ x, coe_mul_convexDistance_sq hη x]
  set d₁ := (convexDistance C x).toNNReal
  set d₂ := (convexDistance B x).toNNReal
  set R := η ^ 2 + θ * d₁ ^ 2 + η * d₂ ^ 2 with hR
  suffices hsqrt : convexDistance A (Fin.cons w x) ≤ NNReal.sqrt R by
    calc
      _ ≤ (NNReal.sqrt R : ℝ≥0∞) ^ 2 := by gcongr
      _ = _ := by
        rw [← ENNReal.coe_pow, NNReal.sq_sqrt, hR]
        simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow]
  rw [convexDistance_def]
  refine iSup₂_le fun a ha ↦ ?_
  set I := ⨅ y ∈ A, ∑ i, if (Fin.cons w x : ∀ i, α i) i = y i then 0 else (a i : ℝ≥0∞)
  set s := NNReal.sqrt (∑ i : Fin n, a i.succ ^ 2) with hs
  have hbound {c : ℝ≥0} {D : Set (∀ i : Fin n, α i.succ)} (hc : ¬(c ≠ 0 ∧ D = ∅)) (hc₀ : c ≠ 0) :
      ⨅ y ∈ D, ∑ i : Fin n, (if x i = y i then 0 else (a i.succ : ℝ≥0∞)) ≤
        ↑(s * (convexDistance D x).toNNReal) := by
    have hD : D.Nonempty := ne_empty_iff_nonempty.1 fun hD ↦ hc ⟨hc₀, hD⟩
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (convexDistance_eq_top_iff.not.2 hD.ne_empty)]
    exact iInf_sum_le_sqrt_mul_convexDistance hD x fun i ↦ a i.succ
  have h₁ : (θ : ℝ≥0∞) * I ≤ ↑(θ * (s * d₁)) := by
    obtain hθ₀ | hθ₀ := eq_or_ne θ 0
    · simp [hθ₀]
    rw [ENNReal.coe_mul]
    gcongr
    exact (iInf_sum_cons_le_section A w x a).trans (hbound hθ hθ₀)
  have h₂ : (η : ℝ≥0∞) * I ≤ ↑(η * (a 0 + s * d₂)) := by
    obtain hη₀ | hη₀ := eq_or_ne η 0
    · simp [hη₀]
    rw [ENNReal.coe_mul, ENNReal.coe_add]
    gcongr
    exact (iInf_sum_cons_le_projection A w x a).trans (by gcongr; exact hbound hη hη₀)
  calc
    I = θ * I + η * I := by rw [← add_mul, ← ENNReal.coe_add, h, ENNReal.coe_one, one_mul]
    _ ≤ ↑(θ * (s * d₁) + η * (a 0 + s * d₂)) := by
      rw [ENNReal.coe_add]
      exact add_le_add h₁ h₂
    _ ≤ NNReal.sqrt R := by
      rw [ENNReal.coe_le_coe, NNReal.le_sqrt_iff_sq_le]
      refine (sq_add_mul_le h _ _ _ _).trans (mul_le_of_le_one_left zero_le ?_)
      rwa [hs, NNReal.sq_sqrt, ← Fin.sum_univ_succ (fun i ↦ a i ^ 2)]

/-- The convex distance to a single point is the square root of the Hamming distance. -/
@[simp]
theorem convexDistance_singleton [∀ i, DecidableEq (α i)] (x y : ∀ i, α i) :
    convexDistance {y} x = ENNReal.ofReal √(hammingDist x y) := by
  rw [convexDistance_eq_infDist_convexHull (singleton_nonempty y)]
  simp [EuclideanSpace.norm_eq, hammingDist, Finset.sum_ite]

/-- The convex distance to `A` is at most the square root of the Hamming distance to any point
of `A`. -/
theorem convexDistance_le_sqrt_hammingDist [∀ i, DecidableEq (α i)] {A : Set (∀ i, α i)}
    (x : ∀ i, α i) {y : ∀ i, α i} (hy : y ∈ A) :
    convexDistance A x ≤ ENNReal.ofReal √(hammingDist x y) :=
  (convexDistance_anti (singleton_subset_iff.2 hy) x).trans_eq (convexDistance_singleton x y)

/-- The convex distance from `x` to `A` vanishes if and only if `x ∈ A`. -/
@[simp]
theorem convexDistance_eq_zero_iff {A : Set (∀ i, α i)} {x : ∀ i, α i} :
    convexDistance A x = 0 ↔ x ∈ A := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hx
    -- Equal positive weights `c` give every point of `A` weighted distance at least `c`.
    obtain ⟨c, hc, hsum⟩ : ∃ c : ℝ≥0, 0 < c ∧ ∑ _i : ι, c ^ 2 ≤ 1 := by
      refine ⟨(Fintype.card ι + 1 : ℝ≥0)⁻¹, by positivity, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      norm_cast
      nlinarith
    have hle : (c : ℝ≥0∞) ≤ convexDistance A x := by
      refine le_trans (le_iInf₂ fun y hy ↦ ?_) (iInf_sum_le_convexDistance A x hsum)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_of_mem_of_not_mem hy hx).symm
      calc (c : ℝ≥0∞) = if x i = y i then 0 else (c : ℝ≥0∞) := by simp [hi]
        _ ≤ _ := Finset.single_le_sum (f := fun i ↦ if x i = y i then 0 else (c : ℝ≥0∞))
          (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    exact hc.ne' (by simpa [h] using hle)
  · simpa using convexDistance_le_sqrt_hammingDist x h

end TauCeti
