/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Place
public import TauCeti.FieldTheory.Hilbertian.FullGroup
public import TauCeti.FieldTheory.Hilbertian.NumberField
import TauCeti.Analysis.Normed.Field.WithAbs
import TauCeti.FieldTheory.RatFunc.RescaleEval

/-!
# Hilbert specialization with local conditions

Let `K` be a number field. The Hilbert set of a finite family of irreducible polynomials in
`K(T)[Y]` meets every product of balls around prescribed targets at finitely many places of `K`:
for a finite set `S` of places, targets `z_w ∈ K` and `ε > 0`, some `t` in the Hilbert set satisfies
`w (t - z_w) < ε` for every `w ∈ S`. Equivalently, the Hilbert set is dense in `∏_{w ∈ S} K`
for the product of the topologies of the places, and in the product `∏_{w ∈ S} K_w` of the
completions. So it has a point in every product of nonempty open subsets of the `K_w`. A finite set
of parameters and the zeros of a nonzero polynomial guard can be avoided as well. Through
`TauCeti.RationalSpecialization.exists_hilbertSet_diff_subset_full_group`, this gives
specializations of a separable polynomial with the full Galois group and prescribed local
behaviour.

## Proof

By weak approximation (`AbsoluteValue.Place.exists_forall_apply_sub_lt`) there is `t₀ ∈ K` within
`ε / 2` of every target. Choose a positive integer `m` that is small at every finite place of `S`
(`AbsoluteValue.Place.exists_pos_forall_dvd_apply_natCast_lt`), and substitute
`T = t₀ + m / (1 + m U)`, a linear fractional transformation. The polynomials
`p(t₀ + m / (1 + m U), Y)` are irreducible, and their Hilbert set is the set of `u` for which
`t₀ + m / (1 + m u)` lies in the original Hilbert set
(`TauCeti.RationalSpecialization.mem_hilbertSet_image_map_iff`). It contains arbitrarily large
natural numbers `u` (`TauCeti.infinite_setOf_natCast_mem_hilbertSet`). For such `u`, the
difference `m / (1 + m u)` has absolute value `|m / (1 + m u)| < 1 / u` at the infinite places and
the absolute value of `m` at the finite places, where `1 + m u` is a unit.

## Main results

* `TauCeti.exists_mem_hilbertSet_forall_apply_sub_lt`: the Hilbert set meets every product of
  balls at finitely many places.
* `TauCeti.dense_image_hilbertSet`, `TauCeti.dense_image_hilbertSet_completion`: the Hilbert set
  is dense in the product over finitely many places of the copies of `K`, and of the completions.
* `TauCeti.exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem`,
  `TauCeti.exists_notMem_eval_ne_zero_mem_hilbertSet_forall_apply_sub_lt`: outside a finite set and
  away from the zeros of a nonzero polynomial, the Hilbert set meets every product of nonempty open
  subsets of the completions at finitely many places, and every product of balls.
* `TauCeti.exists_full_group_forall_algebraMap_mem`,
  `TauCeti.exists_full_group_forall_apply_sub_lt`: a separable polynomial in `K(T)[Y]` has
  specializations with the full Galois group at parameters in prescribed nonempty open subsets of
  the completions at finitely many places, and arbitrarily close to prescribed targets.

## References

* J.-P. Serre, *Topics in Galois Theory*, §3.5.
* M. Fried, M. Jarden, *Field Arithmetic*, 3rd ed., §13.3 and Chapter 13 notes.
-/

public section

open Polynomial

namespace TauCeti

open AbsoluteValue.Completion RationalSpecialization

variable {K : Type*} [Field K] [NumberField K]

/-- **Hilbert sets along `t₀ + m / (1 + m n)`.** Over a number field `K`, for every `t₀ ∈ K` and
every positive integer `m`, the Hilbert set of a finite family of irreducible polynomials in
`K(T)[Y]` contains `t₀ + m / (1 + m n)` for infinitely many natural numbers `n`. -/
theorem infinite_setOf_add_div_one_add_mul_mem_hilbertSet {s : Finset (RatFunc K)[X]}
    (hs : ∀ p ∈ s, Irreducible p) (t₀ : K) {m : ℕ} (hm : m ≠ 0) :
    {n : ℕ | t₀ + m / (1 + m * n) ∈ hilbertSet (s : Set (RatFunc K)[X])}.Infinite := by
  classical
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hdet : t₀ * m * 1 - (t₀ + m) * m ≠ 0 := by
    rw [show t₀ * m * 1 - (t₀ + m) * m = -(m * m : K) by ring]
    exact neg_ne_zero.mpr (mul_ne_zero hmK hmK)
  set σ : RatFunc K →ₐ[K] RatFunc K := (TauCeti.RatFunc.mobiusAutOf hdet).toAlgHom
  have hden (n : ℕ) : (m : K) * n + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m * n)
  have hX (n : ℕ) : σ RatFunc.X ∈ regularSubring (n : K) := by
    simpa [σ] using TauCeti.RatFunc.mobiusOf_mem_regularSubring (hden n)
  have hτ (n : ℕ) : RatFunc.eval (RingHom.id K) n (σ RatFunc.X) = t₀ + m / (1 + m * n) := by
    rw [AlgEquiv.toAlgHom_apply, TauCeti.RatFunc.mobiusAutOf_X,
      TauCeti.RatFunc.eval_mobiusOf (hden n), add_comm (1 : K)]
    have := hden n
    field_simp
    ring
  have hs' : ∀ p ∈ s.image fun p ↦ p.map (σ : RatFunc K →+* RatFunc K), Irreducible p := by
    simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro p hp
    simpa [σ] using (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (TauCeti.RatFunc.mobiusAutOf hdet).toRingEquiv)).mpr (hs p hp)
  refine (infinite_setOf_natCast_mem_hilbertSet K hs').mono fun n hn ↦ ?_
  rwa [Set.mem_ofPred_eq, Finset.coe_image, mem_hilbertSet_image_map_iff (hX n), hτ] at hn

/-- **Hilbert specialization with local conditions.** Let `K` be a number field and `s` a finite
family of irreducible polynomials in `K(T)[Y]`. For every finite set `S` of places of `K`, targets
`z w ∈ K` and `ε > 0`, the Hilbert set of `s` contains a parameter `t` with `w (t - z w) < ε` for
every `w ∈ S`. -/
theorem exists_mem_hilbertSet_forall_apply_sub_lt {s : Finset (RatFunc K)[X]}
    (hs : ∀ p ∈ s, Irreducible p) (S : Finset (AbsoluteValue.Place K))
    (z : AbsoluteValue.Place K → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ hilbertSet (s : Set (RatFunc K)[X]), ∀ w ∈ S, w (t - z w) < ε := by
  obtain ⟨t₀, ht₀⟩ := AbsoluteValue.Place.exists_forall_apply_sub_lt S z (half_pos hε)
  -- A positive integer `m` with `w m < min (ε / 2) 1` at every finite place `w ∈ S`.
  have hd (w : AbsoluteValue.Place K) : ∃ d : ℕ, 0 < d ∧
      (IsNonarchimedean w.val → ∀ n : ℕ, d ∣ n → w.val n < min (ε / 2) 1) := by
    by_cases hw : IsNonarchimedean w.val
    · obtain ⟨d, hd, h⟩ :=
        w.exists_pos_forall_dvd_apply_natCast_lt hw (lt_min (half_pos hε) one_pos)
      exact ⟨d, hd, fun _ ↦ h⟩
    · exact ⟨1, one_pos, fun h ↦ (hw h).elim⟩
  choose d hd0 hd using hd
  set m := ∏ w ∈ S, d w
  obtain ⟨n, hn, hnε⟩ := (infinite_setOf_add_div_one_add_mul_mem_hilbertSet hs t₀
    (Finset.prod_pos fun w _ ↦ hd0 w).ne').exists_gt ⌈2 / ε⌉₊
  refine ⟨_, hn, fun w hw ↦ ?_⟩
  -- The difference `m / (1 + m n)` is small at every place of `S`.
  have hsmall : w (m / (1 + m * n)) < ε / 2 := by
    rw [AbsoluteValue.Place.coe_apply]
    by_cases hna : IsNonarchimedean w.val
    · -- At a finite place, `1 + m n` is a unit and `m` is small.
      have hmw : w.val m < min (ε / 2) 1 := hd w hna m (Finset.dvd_prod_of_mem d hw)
      have hmn : w.val (m * n) < w.val 1 := by
        rw [map_one, map_mul]
        exact (mul_le_of_le_one_right (w.val.nonneg _) (hna.apply_natCast_le_one (by simp)
          (map_one _))).trans_lt (hmw.trans_le (min_le_right _ _))
      rw [map_div₀, hna.add_eq_left_of_lt (map_neg_eq_map w.val) hmn, map_one, div_one]
      exact hmw.trans_le (min_le_left _ _)
    · -- At an infinite place, `|m / (1 + m n)| < 1 / n ≤ ε / 2`.
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hnε
      have h2 := (Nat.le_ceil (2 / ε)).trans (Nat.cast_le.mpr hnε.le)
      rw [div_le_iff₀ hε] at h2
      rw [← AbsoluteValue.Place.coe_apply, show (m / (1 + m * n) : K) =
          ((m / (1 + m * n) : ℚ) : K) by simp,
        AbsoluteValue.Place.apply_ratCast_of_not_isNonarchimedean hna]
      push_cast
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
      nlinarith
  calc w (t₀ + m / (1 + m * n) - z w) ≤ w (m / (1 + m * n)) + w (t₀ - z w) := by
        rw [show t₀ + m / (1 + m * n) - z w = m / (1 + m * n) + (t₀ - z w) by ring]
        simpa only [AbsoluteValue.Place.coe_apply] using w.val.add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hsmall (ht₀ w hw)
    _ = ε := add_halves ε

/-- **Density of Hilbert sets at finitely many places.** Over a number field `K`, the Hilbert set
of a finite family of irreducible polynomials in `K(T)[Y]` is dense in the product of copies of
`K` with the topologies of finitely many places. -/
theorem dense_image_hilbertSet {s : Finset (RatFunc K)[X]} (hs : ∀ p ∈ s, Irreducible p)
    (S : Finset (AbsoluteValue.Place K)) :
    Dense (algebraMap K ((w : S) → WithAbs (w : AbsoluteValue.Place K).val) ''
      hilbertSet (s : Set (RatFunc K)[X])) := by
  classical
  refine Metric.dense_iff.mpr fun x r hr ↦ ?_
  obtain ⟨t, ht, htS⟩ := exists_mem_hilbertSet_forall_apply_sub_lt hs S
    (fun w ↦ if h : w ∈ S then WithAbs.ofAbs (x ⟨w, h⟩) else 0) hr
  refine ⟨_, ?_, t, ht, rfl⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro w
  simpa [dist_eq_norm, WithAbs.norm_eq_apply_ofAbs, WithAbs.algebraMap_right_apply,
    AbsoluteValue.Place.coe_apply] using htS w w.property

/-- **Density of Hilbert sets in products of completions.** Over a number field `K`, the Hilbert
set of a finite family of irreducible polynomials in `K(T)[Y]` is dense in `∏_{w ∈ S} K_w` for
every finite set `S` of places, where `K_w` is the completion of `K` at `w`. -/
theorem dense_image_hilbertSet_completion {s : Finset (RatFunc K)[X]}
    (hs : ∀ p ∈ s, Irreducible p) (S : Finset (AbsoluteValue.Place K)) :
    Dense (algebraMap K ((w : S) → (w : AbsoluteValue.Place K).val.Completion) ''
      hilbertSet (s : Set (RatFunc K)[X])) := by
  have h : ⇑(algebraMap K ((w : S) → (w : AbsoluteValue.Place K).val.Completion)) =
      (Pi.map fun w : S ↦ ((↑) : WithAbs (w : AbsoluteValue.Place K).val → _)) ∘
        algebraMap K ((w : S) → WithAbs (w : AbsoluteValue.Place K).val) := by
    ext x w
    rw [Function.comp_apply, Pi.map_apply, Pi.algebraMap_apply, Pi.algebraMap_apply,
      AbsoluteValue.Completion.algebraMap_def]
  rw [h, Set.image_comp]
  exact (DenseRange.piMap fun w : S ↦ denseRange_coe (w : AbsoluteValue.Place K).val).dense_image
    (.piMap fun w : S ↦ continuous_coe (w : AbsoluteValue.Place K).val)
    (dense_image_hilbertSet hs S)

/-- **Hilbert specialization with open local conditions.** Let `K` be a number field, `S` a finite
set of places of `K`, and `W w` a nonempty open subset of the completion `K_w` for each `w ∈ S`.
Every finite family of irreducible polynomials in `K(T)[Y]` has a parameter `t` in its Hilbert set,
outside a prescribed finite set `A`, at which a prescribed nonzero polynomial `g ∈ K[T]` does not
vanish, and whose image in `K_w` lies in `W w` for every `w ∈ S`. -/
theorem exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem
    {s : Finset (RatFunc K)[X]} (hs : ∀ p ∈ s, Irreducible p) {g : K[X]} (hg : g ≠ 0) {A : Set K}
    (hA : A.Finite) (S : Finset (AbsoluteValue.Place K))
    {W : (w : AbsoluteValue.Place K) → Set w.val.Completion} (hW : ∀ w ∈ S, IsOpen (W w))
    (hWne : ∀ w ∈ S, (W w).Nonempty) :
    ∃ t ∉ A, g.eval t ≠ 0 ∧ t ∈ hilbertSet (s : Set (RatFunc K)[X]) ∧
      ∀ w ∈ S, algebraMap K w.val.Completion t ∈ W w := by
  classical
  obtain ⟨q, hq, -, hqA⟩ := exists_hilbertSet_singleton_eq_setOf_notMem_and_eval_ne_zero hg hA
  obtain ⟨_, ⟨t, ht, rfl⟩, htW⟩ := (dense_image_hilbertSet_completion (s := insert q s)
    (by simpa [hq] using hs) S).exists_mem_open
      (isOpen_set_pi Set.finite_univ fun w _ ↦ hW w w.property)
      (Set.univ_pi_nonempty_iff.mpr fun w ↦ hWne w w.property)
  rw [Finset.coe_insert, hilbertSet_insert, hqA] at ht
  exact ⟨t, ht.1.1, ht.1.2, ht.2, fun w hw ↦ htW ⟨w, hw⟩ (Set.mem_univ _)⟩

/-- **Hilbert specialization with local conditions, finite avoidance and guards.** Over a number
field `K`, every finite family of irreducible polynomials in `K(T)[Y]` has a parameter `t` in its
Hilbert set, outside a prescribed finite set `A`, at which a prescribed nonzero polynomial
`g ∈ K[T]` does not vanish, and with `w (t - z w) < ε` for every place `w` in a finite set `S`. -/
theorem exists_notMem_eval_ne_zero_mem_hilbertSet_forall_apply_sub_lt
    {s : Finset (RatFunc K)[X]} (hs : ∀ p ∈ s, Irreducible p) {g : K[X]} (hg : g ≠ 0) {A : Set K}
    (hA : A.Finite) (S : Finset (AbsoluteValue.Place K)) (z : AbsoluteValue.Place K → K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ t ∉ A, g.eval t ≠ 0 ∧ t ∈ hilbertSet (s : Set (RatFunc K)[X]) ∧
      ∀ w ∈ S, w (t - z w) < ε := by
  obtain ⟨t, htA, hgt, ht, htS⟩ :=
    exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem hs hg hA S
      (W := fun w ↦ Metric.ball (algebraMap K w.val.Completion (z w)) ε)
      (fun _ _ ↦ Metric.isOpen_ball) (fun _ _ ↦ Metric.nonempty_ball.mpr hε)
  exact ⟨t, htA, hgt, ht, fun w hw ↦ by
    simpa [dist_eq_norm, ← map_sub, AbsoluteValue.Place.coe_apply] using htS w hw⟩

/-- **Full-group specializations with open local conditions.** Over a number field `K`, a separable
polynomial `f ∈ K(T)[Y]` has a specialization `f(t, Y)` with regular coefficients, the same degree,
separable, and with Galois group isomorphic to that of `f`, at a parameter `t` whose image in the
completion `K_w` lies in a prescribed nonempty open subset `W w` for every place `w` in a finite
set `S`. -/
theorem exists_full_group_forall_algebraMap_mem {f : (RatFunc K)[X]} (hf : f.Separable)
    (S : Finset (AbsoluteValue.Place K)) {W : (w : AbsoluteValue.Place K) → Set w.val.Completion}
    (hW : ∀ w ∈ S, IsOpen (W w)) (hWne : ∀ w ∈ S, (W w).Nonempty) :
    ∃ t : K, (∀ n, (f.coeff n).denom.eval t ≠ 0) ∧ (specialize t f).natDegree = f.natDegree ∧
      (specialize t f).Separable ∧ Nonempty ((specialize t f).Gal ≃* f.Gal) ∧
      ∀ w ∈ S, algebraMap K w.val.Completion t ∈ W w := by
  obtain ⟨g, A, hg, -, hA, hsub⟩ := exists_hilbertSet_diff_subset_full_group hf
  obtain ⟨t, htA, -, ht, htS⟩ := exists_notMem_eval_ne_zero_mem_hilbertSet_forall_algebraMap_mem
    (s := {g}) (by simpa using hg) one_ne_zero hA S hW hWne
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hsub ⟨by simpa using ht, htA⟩
  exact ⟨t, h₁, h₂, h₃, h₄, htS⟩

/-- **Full-group specializations with local conditions.** Over a number field `K`, a separable
polynomial `f ∈ K(T)[Y]` has a specialization `f(t, Y)` with regular coefficients, the same degree,
separable, and with Galois group isomorphic to that of `f`, at a parameter `t` with
`w (t - z w) < ε` for every place `w` in a finite set `S`. -/
theorem exists_full_group_forall_apply_sub_lt {f : (RatFunc K)[X]} (hf : f.Separable)
    (S : Finset (AbsoluteValue.Place K)) (z : AbsoluteValue.Place K → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : K, (∀ n, (f.coeff n).denom.eval t ≠ 0) ∧ (specialize t f).natDegree = f.natDegree ∧
      (specialize t f).Separable ∧ Nonempty ((specialize t f).Gal ≃* f.Gal) ∧
      ∀ w ∈ S, w (t - z w) < ε := by
  obtain ⟨t, h₁, h₂, h₃, h₄, htS⟩ := exists_full_group_forall_algebraMap_mem hf S
    (W := fun w ↦ Metric.ball (algebraMap K w.val.Completion (z w)) ε)
    (fun _ _ ↦ Metric.isOpen_ball) (fun _ _ ↦ Metric.nonempty_ball.mpr hε)
  exact ⟨t, h₁, h₂, h₃, h₄, fun w hw ↦ by
    simpa [dist_eq_norm, ← map_sub, AbsoluteValue.Place.coe_apply] using htS w hw⟩

end TauCeti
