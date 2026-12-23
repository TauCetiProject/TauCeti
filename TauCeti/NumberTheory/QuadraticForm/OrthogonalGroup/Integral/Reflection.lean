/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.OrthogonalGroup.Integral.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.OrthogonalBasis
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.BinaryForm
import Mathlib.Analysis.Normed.Group.Ultra

/-!
# Reflections in integral orthogonal subgroups

Let `b` be a basis of a quadratic space `(V, Q)` over `ℚ_[p]`, and let `Λ` be the `ℤ_[p]`-span of
`b`. The reflection in a vector `v` with `Q v ≠ 0` is `x ↦ x - (polar Q v x / Q v) • v`. If `v`
lies in `Λ` and `‖polar Q v (b i)‖ ≤ ‖Q v‖` for every basis vector, then the coefficient
`polar Q v x / Q v` is a `p`-adic integer for every `x ∈ Λ`, so the reflection preserves `Λ` and
lies in the integral orthogonal subgroup of `b`
(`TauCeti.QuadraticMap.reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le`).

Such a vector exists for every nonzero form, at every prime, `p = 2` included. Among the
finitely many vectors `b i` and `b i + b j`, take one, `v`, whose norm has the largest absolute
value `‖Q v‖`.
The identity `polar Q x y = Q (x + y) - Q x - Q y` and the ultrametric inequality bound every
`polar Q (b i) (b j)`, hence every `polar Q v (b k)`, by `‖Q v‖`; and `Q v ≠ 0`, since otherwise
the polar form, and with it `Q`, would vanish. In the language of lattices, `Q v` generates the
norm ideal of `Λ`, which contains twice its scale ideal. Since a reflection has determinant `-1`,
the integral orthogonal subgroup of a nonzero form always contains an improper isometry. This
needs no hypothesis that some integral vector has unit norm, which fails for instance for `⟨4⟩`
over `ℤ_[2]`, where the reflection in the basis vector is `-1`.

When `b` is orthogonal and `p` is odd, the polar form against `b i` reads off the `i`-th
coordinate. So an integral vector `v` with `Q v ≠ 0` and `‖polar Q v (b i)‖ ≤ ‖Q v‖` for every `i`
has a unit coordinate, belonging to a basis vector `b k` with `‖Q (b k)‖ = ‖Q v‖`.

## Main results

* `LinearMap.IsOrthoᵢ.norm_polar_le_of_mem_span`: for an orthogonal family `b`, the linear form
  `polar Q · (b i)` is bounded by `‖Q (b i)‖` on the `ℤ_[p]`-span of `b`.
* `TauCeti.QuadraticMap.norm_apply_le_of_norm_polar_le`: at an odd prime, a bound for `polar Q x`
  on the family `b` bounds `Q x`, for `x` in the `ℤ_[p]`-span of `b`.
* `TauCeti.QuadraticMap.norm_apply_sub_eq_or_norm_apply_add_eq`: at an odd prime, if `Q e = Q f`
  and `Q (f - e)` and `Q (f + e)` are bounded by `Q e` in norm, one of them attains the bound.
* `LinearMap.IsOrthoᵢ.norm_polar_basis_right`: the norm of `polar Q v (b i)` in the coordinates of
  an orthogonal basis, at an odd prime.
* `LinearMap.IsOrthoᵢ.exists_norm_apply_eq_norm_basis`: a unit coordinate of a vector whose
  polar form on an orthogonal basis is bounded by `‖Q v‖`.
* `TauCeti.QuadraticMap.reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le`:
  the reflection in an integral vector `v` with `‖polar Q v (b i)‖ ≤ ‖Q v‖` for all `i` is an
  integral isometry.
* `LinearMap.IsOrthoᵢ.exists_mem_span_apply_eq_mul`: at an odd prime, if two vectors of an
  orthogonal family have values of the same nonzero norm, the span represents every unit multiple
  of one of these values by a vector satisfying the polar bound.
* `TauCeti.QuadraticMap.reflectionOrthogonal_mem_integralOrthogonalSubgroup`: if the polar form
  is integral on `b`, reflections in integral vectors of unit norm are integral isometries.
* `LinearMap.IsOrthoᵢ.reflectionOrthogonal_basis_mem_integralOrthogonalSubgroup`: the
  reflections in the vectors of an orthogonal basis are integral isometries.
* `TauCeti.QuadraticMap.exists_reflectionOrthogonal_mem_integralOrthogonalSubgroup`: for a nonzero
  form the integral orthogonal subgroup contains the reflection in some integral vector.
* `TauCeti.QuadraticMap.exists_mem_integralOrthogonalSubgroup_orthogonalDet_eq_neg_one`: for a
  nonzero form the integral orthogonal subgroup contains an isometry of determinant `-1`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §82E for the scale and norm ideals
  and §102A for the stabilizers of a lattice.
-/

public section

namespace TauCeti
namespace QuadraticMap

open _root_.QuadraticMap Module TauCeti.QuadraticMap

variable {p : ℕ} [Fact p.Prime] {V ι : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  {Q : QuadraticForm ℚ_[p] V}

section Family

variable {b : ι → V}

/-- On the `ℤ_[p]`-span of an orthogonal family `b`, the linear form `polar Q · (b i)` is bounded by
`‖Q (b i)‖`. -/
theorem _root_.LinearMap.IsOrthoᵢ.norm_polar_le_of_mem_span (hb : (associated Q).IsOrthoᵢ b) {x : V}
    (hx : x ∈ Submodule.span (PadicInt.subring p) (Set.range b)) (i : ι) :
    ‖polar Q x (b i)‖ ≤ ‖Q (b i)‖ := by
  rw [polar_comm]
  refine PadicInt.norm_apply_le_of_mem_span_subring (f := polarBilin Q (b i)) (norm_nonneg _) ?_ hx
  rintro _ ⟨k, rfl⟩
  rw [polarBilin_apply_apply]
  by_cases hik : i = k
  · rw [← hik, polar_self, two_nsmul]
    exact (Padic.nonarchimedean _ _).trans (max_self _).le
  · rw [(associated_isOrtho.mp (hb hik)).polar_eq_zero, norm_zero]
    exact norm_nonneg _

/-- At an odd prime, `Q x` is bounded by any bound for `polar Q x` on the family `b`, for `x` in the
`ℤ_[p]`-span of that family. -/
theorem norm_apply_le_of_norm_polar_le (hp : p ≠ 2) {x : V}
    (hx : x ∈ Submodule.span (PadicInt.subring p) (Set.range b)) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, ‖polar Q x (b i)‖ ≤ r) : ‖Q x‖ ≤ r := by
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp)
  have hle : ‖polar Q x x‖ ≤ r :=
    PadicInt.norm_apply_le_of_mem_span_subring (f := polarBilin Q x) hr
      (by simpa using h) hx
  rwa [polar_self, two_nsmul, ← two_mul, norm_mul, h2, one_mul] at hle

/-- Let `p` be odd and `b` an orthogonal family. If two vectors `b i` and `b j` have values of the
same nonzero norm, then for every unit `u` some vector `v` of the `ℤ_[p]`-span of `b` has
`Q v = Q (b i) u` and `‖polar Q v (b k)‖ ≤ ‖Q v‖` for every `k`, so that the reflection in `v`
is integral. -/
theorem _root_.LinearMap.IsOrthoᵢ.exists_mem_span_apply_eq_mul
    (hb : (associated Q).IsOrthoᵢ b) (hp : p ≠ 2) {i j : ι} (hij : i ≠ j)
    (h0 : Q (b i) ≠ 0) (hnorm : ‖Q (b i)‖ = ‖Q (b j)‖) (u : ℤ_[p]ˣ) :
    ∃ v ∈ Submodule.span (PadicInt.subring p) (Set.range b), Q v = Q (b i) * u ∧
      ∀ k, ‖polar Q v (b k)‖ ≤ ‖Q v‖ := by
  have hd1 : ‖Q (b j) / Q (b i)‖ = 1 := by
    rw [norm_div, hnorm, div_self (hnorm ▸ norm_ne_zero_iff.mpr h0)]
  -- Represent `u` by the binary form `x² + d y²` with `d = Q (b j) / Q (b i)`.
  obtain ⟨x, y, hxy⟩ := exists_mul_sq_add_mul_sq_eq_of_isUnit (PadicInt.isUnit_two hp)
    isUnit_one (PadicInt.mkUnits hd1).isUnit u.isUnit
  have hv : (x : ℚ_[p]) • b i + (y : ℚ_[p]) • b j ∈
      Submodule.span (PadicInt.subring p) (Set.range b) :=
    add_mem (Submodule.smul_mem _ (x : PadicInt.subring p) (Submodule.subset_span ⟨i, rfl⟩))
      (Submodule.smul_mem _ (y : PadicInt.subring p) (Submodule.subset_span ⟨j, rfl⟩))
  have hQv : Q ((x : ℚ_[p]) • b i + (y : ℚ_[p]) • b j) = Q (b i) * u := by
    have hcoe := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hxy
    simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_one,
      PadicInt.mkUnits_eq] at hcoe
    simp only [QuadraticMap.map_add ⇑Q, QuadraticMap.map_smul, polar_smul_left,
      polar_smul_right, (associated_isOrtho.mp (hb hij)).polar_eq_zero, smul_eq_mul]
    rw [← hcoe]
    field_simp
    ring
  refine ⟨_, hv, hQv, fun k ↦ ?_⟩
  rw [hQv, norm_mul, ← PadicInt.norm_def, PadicInt.isUnit_iff.mp u.isUnit, mul_one]
  by_cases hk : k = i ∨ k = j
  · refine (hb.norm_polar_le_of_mem_span hv k).trans ?_
    rcases hk with rfl | rfl
    exacts [le_rfl, hnorm.ge]
  · rw [not_or] at hk
    simp [polar_add_left, polar_smul_left,
      (associated_isOrtho.mp (hb (Ne.symm hk.1))).polar_eq_zero,
      (associated_isOrtho.mp (hb (Ne.symm hk.2))).polar_eq_zero]

end Family

/-- At an odd prime, if `Q e = Q f` and neither `Q (f - e)` nor `Q (f + e)` exceeds `Q e` in norm,
one of them has the norm of `Q e`, because they add up to `4 Q e`. -/
theorem norm_apply_sub_eq_or_norm_apply_add_eq (hp : p ≠ 2) {e f : V} (hef : Q f = Q e)
    (hsub : ‖Q (f - e)‖ ≤ ‖Q e‖) (hadd : ‖Q (f + e)‖ ≤ ‖Q e‖) :
    ‖Q (f - e)‖ = ‖Q e‖ ∨ ‖Q (f + e)‖ = ‖Q e‖ := by
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp)
  have hsum : Q (f - e) + Q (f + e) = 2 * 2 * Q e := by
    rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right,
      QuadraticMap.map_add ⇑Q, hef]
    ring
  have hle := Padic.nonarchimedean (Q (f - e)) (Q (f + e))
  rw [hsum, norm_mul, norm_mul, h2, one_mul, one_mul] at hle
  exact (le_max_iff.mp hle).imp hsub.antisymm hadd.antisymm

variable {b : Basis ι ℚ_[p] V}

/-- For an odd prime `p`, polarization against a vector `b i` of an orthogonal basis reads off the
norm of the `i`-th coordinate, scaled by `‖Q (b i)‖`. -/
theorem _root_.LinearMap.IsOrthoᵢ.norm_polar_basis_right (hb : (associated Q).IsOrthoᵢ b)
    (hp : p ≠ 2) (v : V) (i : ι) :
    ‖polar Q v (b i)‖ = ‖b.repr v i‖ * ‖Q (b i)‖ := by
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp (PadicInt.isUnit_two hp)
  rw [polar_comm, polar_basis_left Q b (fun i j hij ↦ associated_isOrtho.mp (hb hij)), norm_mul,
    norm_mul, h2, one_mul, mul_comm]

/-- Let `p` be odd, `b` an orthogonal basis and `v` a vector of its `ℤ_[p]`-span with `Q v ≠ 0` and
`‖polar Q v (b i)‖ ≤ ‖Q v‖` for every `i`. Then some coordinate `k` of `v` is a unit with
`‖Q v‖ = ‖Q (b k)‖`, and the terms of the diagonal expansion of `Q v` which belong to basis vectors
of a different norm are strictly smaller than `‖Q (b k)‖`. -/
theorem _root_.LinearMap.IsOrthoᵢ.exists_norm_apply_eq_norm_basis
    (hb : (associated Q).IsOrthoᵢ b) (hp : p ≠ 2) {v : V} (hQv : Q v ≠ 0)
    (hv : v ∈ Submodule.span (PadicInt.subring p) (Set.range b))
    (hpolar : ∀ i, ‖polar Q v (b i)‖ ≤ ‖Q v‖) :
    ∃ k, ‖b.repr v k‖ = 1 ∧ ‖Q v‖ = ‖Q (b k)‖ ∧
      ∀ i, ‖Q (b i)‖ ≠ ‖Q (b k)‖ → ‖b.repr v i ^ 2 * Q (b i)‖ < ‖Q (b k)‖ := by
  have hsum : Q v = ∑ i ∈ (b.repr v).support, b.repr v i ^ 2 * Q (b i) :=
    apply_eq_sum_support_repr_sq_mul Q b (fun i j hij ↦ associated_isOrtho.mp (hb hij)) v
  have hint (i : ι) : ‖b.repr v i‖ ≤ 1 := by
    obtain ⟨c, hc⟩ := (b.mem_span_iff_repr_mem (PadicInt.subring p) v).mp hv i
    exact hc ▸ (PadicInt.mem_subring_iff p).mp c.property
  have hle (i : ι) : ‖b.repr v i‖ * ‖Q (b i)‖ ≤ ‖Q v‖ := hb.norm_polar_basis_right hp v i ▸ hpolar i
  -- A term of the expansion as large as `Q v` has a unit coordinate.
  have hunit {i : ι} (hi : ‖Q v‖ ≤ ‖b.repr v i ^ 2 * Q (b i)‖) :
      ‖b.repr v i‖ = 1 ∧ ‖Q v‖ = ‖Q (b i)‖ := by
    rw [norm_mul, norm_pow, _root_.sq, mul_assoc] at hi
    have hpos : 0 < ‖Q v‖ := norm_pos_iff.mpr hQv
    have h1 : ‖b.repr v i‖ = 1 := (hint i).antisymm <| by
      by_contra! h
      nlinarith [hle i, norm_nonneg (b.repr v i)]
    have := hle i
    rw [h1, one_mul] at this hi
    exact ⟨h1, le_antisymm (by simpa using hi) this⟩
  have hne : (b.repr v).support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp fun h ↦ hQv (by rw [hsum, h, Finset.sum_empty])
  obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    hne fun i ↦ b.repr v i ^ 2 * Q (b i)
  rw [← hsum] at hk
  obtain ⟨hk1, hkQ⟩ := hunit hk
  refine ⟨k, hk1, hkQ, fun i hi ↦ ?_⟩
  by_contra! h
  exact hi ((hunit (hkQ ▸ h)).2.symm.trans hkQ)

/-- For a nonzero form, some vector `v` of the `ℤ_[p]`-span of `b` has `Q v ≠ 0` and
`‖polar Q v (b i)‖ ≤ ‖Q v‖` for every `i`: among the vectors `b i` and `b i + b j`, take one whose
norm has the largest absolute value. -/
private theorem exists_mem_span_ne_zero_norm_polar_le [Finite ι] (hQ : Q ≠ 0) :
    ∃ v ∈ Submodule.span (PadicInt.subring p) (Set.range b), Q v ≠ 0 ∧
      ∀ i, ‖polar Q v (b i)‖ ≤ ‖Q v‖ := by
  obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := by
    by_contra! h
    exact hQ (QuadraticMap.ext h)
  have : Nontrivial V := ⟨⟨x, 0, fun h ↦ hx (by rw [h, QuadraticMap.map_zero])⟩⟩
  have : Nonempty ι := b.index_nonempty
  have := Fintype.ofFinite ι
  let w : ι ⊕ ι × ι → V := Sum.elim b fun ij ↦ b ij.1 + b ij.2
  obtain ⟨s, -, hs⟩ :=
    Finset.exists_max_image Finset.univ (fun s ↦ ‖Q (w s)‖) Finset.univ_nonempty
  -- The polar form on two basis vectors is bounded by the three norms it is made of.
  have hpol (i j : ι) : ‖polar Q (b i) (b j)‖ ≤ ‖Q (w s)‖ := by
    have hi := hs (Sum.inl i) (Finset.mem_univ _)
    have hj := hs (Sum.inl j) (Finset.mem_univ _)
    have hij := hs (Sum.inr (i, j)) (Finset.mem_univ _)
    simp only [w, Sum.elim_inl, Sum.elim_inr] at hi hj hij
    have hsub (a c : ℚ_[p]) : ‖a - c‖ ≤ max ‖a‖ ‖c‖ := by
      simpa [sub_eq_add_neg] using Padic.nonarchimedean a (-c)
    rw [polar]
    exact (hsub _ _).trans (max_le ((hsub _ _).trans (max_le hij hi)) hj)
  have hbound (k : ι) : ‖polar Q (w s) (b k)‖ ≤ ‖Q (w s)‖ := by
    rcases s with i | ⟨i, j⟩
    · exact hpol i k
    · simp only [w, Sum.elim_inr]
      rw [polar_add_left]
      exact (Padic.nonarchimedean _ _).trans (max_le (hpol i k) (hpol j k))
  refine ⟨w s, ?_, fun h0 ↦ hx ?_, hbound⟩
  · rcases s with i | ⟨i, j⟩
    · exact Submodule.subset_span ⟨i, rfl⟩
    · exact add_mem (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  · -- Otherwise the polar form vanishes on the basis, hence everywhere, and so does `Q`.
    have hzero : polarBilin Q = 0 := LinearMap.ext_basis b b fun i j ↦ by
      simpa [h0] using hpol i j
    have h2 : polar Q x x = 0 := by
      simpa using LinearMap.congr_fun₂ hzero x x
    rw [polar_self, two_nsmul, ← two_mul] at h2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

variable [Fintype ι] [DecidableEq ι]

/-- **Integral reflections.** The reflection in a vector `v` of the `ℤ_[p]`-span of `b` lies in
the integral orthogonal subgroup of `b` as soon as `‖polar Q v (b i)‖ ≤ ‖Q v‖` for every `i`. -/
theorem reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le {v : V}
    [Invertible (Q v)] (hv : v ∈ Submodule.span (PadicInt.subring p) (Set.range b))
    (hpolar : ∀ i, ‖polar Q v (b i)‖ ≤ ‖Q v‖) :
    reflectionOrthogonal Q v ∈ integralOrthogonalSubgroup Q b := by
  have hmem (x : V) (hx : x ∈ Submodule.span (PadicInt.subring p) (Set.range b)) :
      reflection Q v x ∈ Submodule.span (PadicInt.subring p) (Set.range b) := by
    have hle : ‖polar Q v x‖ ≤ ‖Q v‖ := by
      simpa using PadicInt.norm_apply_le_of_mem_span_subring (f := polarBilin Q v)
        (norm_nonneg _) (by simpa using hpolar) hx
    have hc : ⅟(Q v) * polar Q v x ∈ PadicInt.subring p := by
      rw [PadicInt.mem_subring_iff p, norm_mul, invOf_eq_inv, norm_inv]
      exact inv_mul_le_one_of_le₀ hle (norm_nonneg _)
    rw [reflection_apply]
    exact sub_mem hx (Submodule.smul_mem _ (⟨_, hc⟩ : PadicInt.subring p) hv)
  rw [mem_integralOrthogonalSubgroup_iff_mem_span, reflectionOrthogonal_inv,
    coe_reflectionOrthogonal]
  exact ⟨hmem, hmem⟩

/-- If the polar form is integral on the basis `b`, the reflection in an integral vector of unit
norm is an integral isometry. -/
theorem reflectionOrthogonal_mem_integralOrthogonalSubgroup
    (hpolar : ∀ i j, polar Q (b i) (b j) ∈ PadicInt.subring p) {v : V} [Invertible (Q v)]
    (hv : v ∈ Submodule.span (PadicInt.subring p) (Set.range b)) (hQv : ‖Q v‖ = 1) :
    reflectionOrthogonal Q v ∈ integralOrthogonalSubgroup Q b :=
  reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le hv fun i ↦ by
    rw [hQv, polar_comm]
    refine PadicInt.norm_apply_le_of_mem_span_subring (f := polarBilin Q (b i)) zero_le_one ?_ hv
    rintro _ ⟨j, rfl⟩
    exact (PadicInt.mem_subring_iff p).mp (hpolar i j)

/-- The reflection in a vector of an orthogonal basis is an integral isometry. -/
theorem _root_.LinearMap.IsOrthoᵢ.reflectionOrthogonal_basis_mem_integralOrthogonalSubgroup
    (hb : (associated Q).IsOrthoᵢ b) (i : ι) [Invertible (Q (b i))] :
    reflectionOrthogonal Q (b i) ∈ integralOrthogonalSubgroup Q b :=
  reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le
    (Submodule.subset_span ⟨i, rfl⟩) fun k ↦ by
      rw [polar_comm]
      exact hb.norm_polar_le_of_mem_span (Submodule.subset_span ⟨k, rfl⟩) i

/-- **A reflection in an integral vector.** For a nonzero quadratic form over `ℚ_[p]`, at every
prime `p`, the integral orthogonal subgroup of a basis `b` contains the reflection in some vector
of the `ℤ_[p]`-span of `b`. -/
theorem exists_reflectionOrthogonal_mem_integralOrthogonalSubgroup (hQ : Q ≠ 0) :
    ∃ (v : V) (_ : Invertible (Q v)), v ∈ Submodule.span (PadicInt.subring p) (Set.range b) ∧
      reflectionOrthogonal Q v ∈ integralOrthogonalSubgroup Q b := by
  obtain ⟨v, hv, hQv, hpolar⟩ := exists_mem_span_ne_zero_norm_polar_le (b := b) hQ
  let _ : Invertible (Q v) := invertibleOfNonzero hQv
  exact ⟨v, inferInstance, hv,
    reflectionOrthogonal_mem_integralOrthogonalSubgroup_of_norm_polar_le hv hpolar⟩

/-- **An improper integral isometry.** For a nonzero quadratic form over `ℚ_[p]`, at every prime
`p`, the integral orthogonal subgroup of a basis contains an isometry of determinant `-1`. -/
theorem exists_mem_integralOrthogonalSubgroup_orthogonalDet_eq_neg_one (hQ : Q ≠ 0) :
    ∃ g ∈ integralOrthogonalSubgroup Q b, orthogonalDet Q g = -1 := by
  obtain ⟨v, _, -, hmem⟩ := exists_reflectionOrthogonal_mem_integralOrthogonalSubgroup (b := b) hQ
  have := Module.Finite.of_basis b
  exact ⟨_, hmem, orthogonalDet_reflectionOrthogonal Q v⟩

end QuadraticMap
end TauCeti
