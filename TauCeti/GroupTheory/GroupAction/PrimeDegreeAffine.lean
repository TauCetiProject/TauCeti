/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.Group.Action.TransferInstance
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Algebra.Polynomial.PowerSumShift

/-!
# Burnside's theorem on permutation groups of prime degree

Let `p` be a prime. A group of permutations of a set of `p` points that contains a `p`-cycle and
is not doubly transitive acts, under a suitable bijection of the set with `𝔽_p`, by affine maps
`x ↦ a x + b` with `a ≠ 0` (Burnside, 1901). We follow the short polynomial proof of P. Müller.

First let a group `G` act on `ℤ/n` so that some `c ∈ G` acts as the translation `x ↦ x + 1`, and
let `G₀` be the stabilizer of `0`. Every difference `g b - g a` is the image of `b - a` under some
element of `G₀`, so a `G₀`-invariant set `T` of differences is respected by all of `G`: if
`x - y ∈ T` then `g x - g y ∈ T`. If `G₀` is transitive on the nonzero elements, the action is
doubly transitive.

**Müller's proposition.** Let `T ⊆ 𝔽_p \ {0}` be nonempty with `2 |T| < p`, and let `π` be an
injective map of `𝔽_p` such that `i - j ∈ T` implies `π i - π j ∈ T`. Then `π` is affine. The
interpolating polynomial `f` of `π` has degree `d < p`; if `d ≥ 2`, with `w = ⌊(p - 1) / d⌋` the
polynomial `∑_{u ∈ T} f(X + u) ^ w - ∑_{u ∈ T} (f + u) ^ w` has degree less than `p` and vanishes
on `𝔽_p`, while its coefficient in degree `d w - r`, for the least `r ≥ 1` with
`∑_{u ∈ T} u ^ r ≠ 0`, is nonzero.

**Burnside's theorem.** If the action on `𝔽_p` is not doubly transitive, the `G₀`-orbit `U` of `1`
and its complement in `𝔽_p \ {0}` are nonempty `G₀`-invariant sets, one of which has fewer than
`p / 2` elements, and Müller's proposition applies to it.

The proofs are adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
files `POLY/Composition/BurnsidePrime.lean`, `POLY/Composition/SchurCyclic.lean` and
`POLY/Composition/BurnsideSchur.lean`.

## Main results

* `TauCeti.ZModAction.exists_mem_stabilizer_smul_sub_eq`: every difference `g • b - g • a` is the
  image of `b - a` under the stabilizer of `0`.
* `TauCeti.ZModAction.smul_sub_smul_mem`: a `G₀`-invariant set of differences is respected by
  `G`.
* `TauCeti.ZModAction.isMultiplyPretransitive_two_of_forall`: if `G₀` moves some point to every
  nonzero point, then `G` is doubly transitive.
* `TauCeti.ZModAction.exists_eq_mul_add_of_sub_mem`: Müller's proposition.
* `TauCeti.ZModAction.exists_eq_mul_add_of_not_isMultiplyPretransitive`: Burnside's theorem for
  an action on `𝔽_p` containing the translation by `1`.
* `TauCeti.exists_affine_of_not_isMultiplyPretransitive`: Burnside's theorem for a group of
  permutations of a set of prime cardinality `p` containing a `p`-cycle.

## References

* P. Müller, *Permutation groups of prime degree, a quick proof of Burnside's theorem*,
  Arch. Math. 85 (2005), 15–17.
* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Appendix C, Theorems 1 and 2 and the proof of Corollary 5, p. 496.
-/

public section

open Polynomial Finset MulAction

namespace TauCeti

namespace ZModAction

section Translation

variable {n : ℕ} {G : Type*} [Group G] [MulAction G (ZMod n)] {c : G}

/-- If `c` acts on `ℤ/n` as the translation by `1`, then for `g ∈ G` and `a, b ∈ ℤ/n` some
element `h` of the stabilizer of `0` satisfies `h • (b - a) = g • b - g • a`. -/
theorem exists_mem_stabilizer_smul_sub_eq (hc : ∀ x : ZMod n, c • x = x + 1) (g : G)
    (a b : ZMod n) :
    ∃ h ∈ stabilizer G (0 : ZMod n), h • (b - a) = g • b - g • a := by
  have hz (k : ℤ) (x : ZMod n) : c ^ k • x = x + k := by
    simpa only [id_eq, zsmul_one] using zpow_smul_eq_add_zsmul (c := id) hc k x
  refine ⟨c ^ (-((g • a).cast : ℤ)) * g * c ^ (a.cast : ℤ), ?_, ?_⟩ <;>
    simp only [mem_stabilizer_iff, mul_smul, hz, Int.cast_neg,
      ZMod.intCast_zmod_cast, zero_add, sub_add_cancel, ← sub_eq_add_neg, sub_self]

/-- If `c` acts on `ℤ/n` as the translation by `1`, a set `T` of differences that is invariant
under the stabilizer of `0` is respected by all of `G`: if `x - y ∈ T`, then
`g • x - g • y ∈ T`. -/
theorem smul_sub_smul_mem (hc : ∀ x : ZMod n, c • x = x + 1) {T : Set (ZMod n)}
    (hT : ∀ h ∈ stabilizer G (0 : ZMod n), ∀ x ∈ T, h • x ∈ T) (g : G) {x y : ZMod n}
    (hxy : x - y ∈ T) : g • x - g • y ∈ T := by
  obtain ⟨h, hh, hgh⟩ := exists_mem_stabilizer_smul_sub_eq hc g y x
  exact hgh ▸ hT h hh _ hxy

/-- If `c` acts on `ℤ/n` as the translation by `1` and the stabilizer of `0` moves some `m` to
every nonzero element, then the action is doubly transitive. -/
theorem isMultiplyPretransitive_two_of_forall (hc : ∀ x : ZMod n, c • x = x + 1) {m : ZMod n}
    (hm : ∀ x, x ≠ 0 → ∃ h ∈ stabilizer G (0 : ZMod n), h • m = x) :
    IsMultiplyPretransitive G (ZMod n) 2 := by
  have hz (k : ℤ) (x : ZMod n) : c ^ k • x = x + k := by
    simpa only [id_eq, zsmul_one] using zpow_smul_eq_add_zsmul (c := id) hc k x
  rw [is_two_pretransitive_iff]
  intro a b a' b' hab hab'
  obtain ⟨h₁, hh₁, e₁⟩ := hm (b - a) (sub_ne_zero.2 hab.symm)
  obtain ⟨h₂, hh₂, e₂⟩ := hm (b' - a') (sub_ne_zero.2 hab'.symm)
  have e₁' : h₁⁻¹ • (b - a) = m := by rw [inv_smul_eq_iff, e₁]
  refine ⟨c ^ (a'.cast : ℤ) * h₂ * h₁⁻¹ * c ^ (-(a.cast : ℤ)), ?_, ?_⟩
  · simp only [mul_smul, hz, Int.cast_neg, ZMod.intCast_zmod_cast,
      ← sub_eq_add_neg, sub_self, mem_stabilizer_iff.1 (inv_mem hh₁), mem_stabilizer_iff.1 hh₂,
      zero_add]
  · simp only [mul_smul, hz, Int.cast_neg, ZMod.intCast_zmod_cast,
      ← sub_eq_add_neg, e₁', e₂, sub_add_cancel]

end Translation

section Muller

variable {p : ℕ} [hp : Fact p.Prime]

/-- If `π` is injective and `i - j ∈ T` implies `π i - π j ∈ T`, then for each `i` the map
`u ↦ π (i + u) - π i` permutes `T`, so `∑_{u ∈ T} π (i + u) ^ w = ∑_{u ∈ T} (π i + u) ^ w`. -/
private theorem sum_pow_add_eq {T : Finset (ZMod p)} {π : ZMod p → ZMod p}
    (hπ : Function.Injective π) (hπT : ∀ i j, i - j ∈ T → π i - π j ∈ T) (i : ZMod p) (w : ℕ) :
    ∑ u ∈ T, π (i + u) ^ w = ∑ u ∈ T, (π i + u) ^ w := by
  have hinj : ∀ a b : ZMod p, π (i + a) - π i = π (i + b) - π i → a = b := fun a b h ↦ by
    simpa using hπ (sub_left_injective h)
  have himg : T.image (fun u ↦ π (i + u) - π i) = T := by
    refine eq_of_subset_of_card_le (fun v hv ↦ ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      exact hπT _ _ (by simpa using hu)
    · rw [card_image_of_injective _ fun a b h ↦ hinj a b h]
  conv_rhs => rw [← himg]
  rw [sum_image fun a _ b _ h ↦ hinj a b h]
  simp

/-- If `deg f · w < p` and `∑_{u ∈ T} f(x + u) ^ w = ∑_{u ∈ T} (f(x) + u) ^ w` for every `x ∈ 𝔽_p`,
then `∑_{u ∈ T} f(X + u) ^ w = ∑_{u ∈ T} (f + u) ^ w` as polynomials, written here after
subtracting `|T| f ^ w` from both sides. -/
private theorem sum_taylor_pow_sub_eq {T : Finset (ZMod p)} {f : (ZMod p)[X]} {w : ℕ}
    (hwp : f.natDegree * w < p)
    (hf : ∀ x, ∑ u ∈ T, f.eval (x + u) ^ w = ∑ u ∈ T, (f.eval x + u) ^ w) :
    ∑ u ∈ T, taylor u (f ^ w) - C (#T : ZMod p) * f ^ w =
      ∑ u ∈ T, (f + C u) ^ w - C (#T : ZMod p) * f ^ w := by
  rw [sub_left_inj]
  refine eq_of_sub_eq_zero (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := id) Function.injective_id (fun x ↦ ?_) ?_)
  · simp only [id, eval_sub, eval_finsetSum, taylor_eval, eval_pow, eval_add, eval_C, hf, sub_self]
  · rw [ZMod.card]
    refine lt_of_le_of_lt (natDegree_sub_le_of_le (m := f.natDegree * w)
      (n := f.natDegree * w) ?_ ?_) (by rwa [max_self])
    · exact natDegree_sum_le_of_forall_le _ _ fun u _ ↦ by
        rw [natDegree_taylor, natDegree_pow, mul_comm]
    · refine natDegree_sum_le_of_forall_le _ _ fun u _ ↦ natDegree_pow_le.trans ?_
      rw [natDegree_add_C, mul_comm]

/-- If `2 ≤ deg f`, `N = deg f · w < p` and `∑_{u ∈ T} f(X + u) ^ w = ∑_{u ∈ T} (f + u) ^ w`, then
the power sums `∑_{u ∈ T} u ^ k` vanish for `1 ≤ k ≤ N`: otherwise, for the least `r` with a
nonvanishing power sum, the coefficients of `X ^ (N - r)` of the two sides differ. -/
private theorem sum_pow_eq_zero_of_sum_taylor_pow_sub_eq {T : Finset (ZMod p)} {f : (ZMod p)[X]}
    {w : ℕ} (hd : 2 ≤ f.natDegree) (hwp : f.natDegree * w < p)
    (hQ : ∑ u ∈ T, taylor u (f ^ w) - C (#T : ZMod p) * f ^ w =
      ∑ u ∈ T, (f + C u) ^ w - C (#T : ZMod p) * f ^ w)
    {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ f.natDegree * w) : ∑ u ∈ T, u ^ k = 0 := by
  classical
  set d := f.natDegree with hd_def
  set N := d * w
  by_contra hk
  have hex : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ∑ u ∈ T, u ^ k ≠ 0 := ⟨k, hk1, hkN, hk⟩
  have hf0 : f ≠ 0 := by rintro rfl; simp [d] at hd
  have hFdeg : (f ^ w).natDegree = N := by rw [natDegree_pow, mul_comm]
  have hFlc : (f ^ w).coeff N ≠ 0 := by
    rw [← hFdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.2 (pow_ne_zero _ hf0)
  -- Compare the coefficients in degree `N - r` for the least `r` with `S(r) ≠ 0`.
  set r := Nat.find hex
  have hr := Nat.find_spec hex
  have hmin : ∀ k, 1 ≤ k → k < r → ∑ u ∈ T, u ^ k = 0 := fun k hk hkr ↦ by
    by_contra h
    exact Nat.find_min hex hkr ⟨hk, by omega, h⟩
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hL := coeff_sum_taylor_sub (f ^ w) T (j := N - r) (s := s) (by rw [hFdeg]; omega)
    (by rw [← hs]; exact hmin)
  have hR := coeff_sum_add_C_pow_sub_eq_zero f T (w := w) (j := N - r) hmin
    fun k hk hkw ↦ by
      rw [← hd_def]
      have hAB : d * (w - k) + d * k = N := by rw [← mul_add, Nat.sub_add_cancel hkw]
      have hB : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd
      omega
  rw [hQ, hR, ← hs, Nat.sub_add_cancel hr.2.1] at hL
  -- `C(N, r)` is nonzero modulo `p`, since `p` does not divide `N!`.
  have hchoose : ((N.choose r : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have : p ∣ N.factorial := h.trans ⟨r.factorial * (N - r).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hr.2.1]⟩
    exact absurd ((Nat.Prime.dvd_factorial hp.out).1 this) (by omega)
  exact mul_ne_zero (mul_ne_zero hchoose hFlc) hr.2.2 hL.symm

/-- **Müller's proposition.** Let `T` be a nonempty set of nonzero elements of `𝔽_p` with
`2 |T| < p`, and `π` an injective map of `𝔽_p` such that `i - j ∈ T` implies `π i - π j ∈ T`.
Then `π` is affine: `π x = a x + b` for some `a`, `b`. -/
theorem exists_eq_mul_add_of_sub_mem {T : Finset (ZMod p)} (hT : T.Nonempty)
    (h0 : (0 : ZMod p) ∉ T) (hTp : 2 * #T < p) {π : ZMod p → ZMod p}
    (hπ : Function.Injective π) (hπT : ∀ i j, i - j ∈ T → π i - π j ∈ T) :
    ∃ a b : ZMod p, ∀ x, π x = a * x + b := by
  classical
  -- The interpolating polynomial `f` of `π` has degree less than `p`.
  set f : (ZMod p)[X] := Lagrange.interpolate univ id π
  have hf : ∀ x, f.eval x = π x := fun x ↦
    Lagrange.eval_interpolate_at_node π (Set.injOn_id _) (mem_univ x)
  have hf0 : f ≠ 0 := by
    intro h
    have h0' := hf 0
    have h1' := hf 1
    rw [h, eval_zero] at h0' h1'
    exact zero_ne_one (hπ (h0'.symm.trans h1'))
  have hfd : f.natDegree < p := by
    have := Lagrange.degree_interpolate_lt π (s := univ) (v := id) (Set.injOn_id _)
    rw [card_univ, ZMod.card] at this
    exact (natDegree_lt_iff_degree_lt hf0).2 this
  by_cases hd : f.natDegree ≤ 1
  · refine ⟨f.coeff 1, f.coeff 0, fun x ↦ ?_⟩
    rw [← hf x, eq_X_add_C_of_natDegree_le_one hd]
    simp
  push Not at hd
  exfalso
  have hp2 := hp.out.two_le
  -- With `d = deg f`, `w = ⌊(p - 1) / d⌋` and `N = d w`, we have `|T| ≤ N < p`.
  set w := (p - 1) / f.natDegree
  have hw1 : 1 ≤ w := Nat.div_pos (by omega) (by omega)
  have hNp : f.natDegree * w ≤ p - 1 := Nat.mul_div_le (p - 1) f.natDegree
  have hlt : p - 1 < f.natDegree * (w + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hdN : f.natDegree ≤ f.natDegree * w := Nat.le_mul_of_pos_right _ hw1
  rw [mul_add, mul_one] at hlt
  have hQ := sum_taylor_pow_sub_eq (T := T) (f := f) (w := w) (by omega) fun x ↦ by
    simp only [hf]
    exact sum_pow_add_eq hπ hπT x w
  have hcard : (#T : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ absurd (Nat.le_of_dvd (card_pos.2 hT) hd) (by omega)
  obtain ⟨k, hk1, hkT, hk⟩ := exists_sum_pow_ne_zero h0 hcard
  exact hk (sum_pow_eq_zero_of_sum_taylor_pow_sub_eq (by omega) (by omega) hQ hk1 (by omega))

end Muller

section Burnside

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [MulAction G (ZMod p)] {c : G}

/-- **Burnside's theorem** for an action on `𝔽_p` in which `c` acts as the translation
`x ↦ x + 1`: if the action is not doubly transitive, then every element acts as an affine map
`x ↦ a x + b`. -/
theorem exists_eq_mul_add_of_not_isMultiplyPretransitive (hc : ∀ x : ZMod p, c • x = x + 1)
    (h2 : ¬ IsMultiplyPretransitive G (ZMod p) 2) (g : G) :
    ∃ a b : ZMod p, ∀ x, g • x = a * x + b := by
  classical
  -- `U` is the orbit of `1` under the stabilizer `G₀` of `0`, `U'` the rest of `𝔽_p \ {0}`.
  let U : Finset (ZMod p) :=
    univ.filter fun x ↦ ∃ h ∈ stabilizer G (0 : ZMod p), h • (1 : ZMod p) = x
  have hU : ∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ U, h • x ∈ U := by
    intro h hh x hx
    obtain ⟨h', hh', rfl⟩ := (mem_filter.1 hx).2
    exact mem_filter.2 ⟨mem_univ _, h * h', mul_mem hh hh', mul_smul _ _ _⟩
  have h0U : (0 : ZMod p) ∉ U := by
    intro h0
    obtain ⟨h, hh, e⟩ := (mem_filter.1 h0).2
    rw [← mem_stabilizer_iff.1 hh, smul_left_cancel_iff] at e
    exact one_ne_zero e
  have h1U : (1 : ZMod p) ∈ U := mem_filter.2 ⟨mem_univ _, 1, one_mem _, one_smul _ _⟩
  obtain ⟨y, hy0, hyU⟩ : ∃ y : ZMod p, y ≠ 0 ∧ y ∉ U := by
    by_contra! h
    exact h2 (isMultiplyPretransitive_two_of_forall hc (m := 1) fun x hx ↦
      (mem_filter.1 (h x hx)).2)
  let U' : Finset (ZMod p) := univ.filter fun x ↦ x ≠ 0 ∧ x ∉ U
  have hU' : ∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ U', h • x ∈ U' := by
    intro h hh x hx
    obtain ⟨hx0, hxU⟩ := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, fun h0 ↦ hx0 ?_, fun hU' ↦ hxU ?_⟩
    · rwa [← mem_stabilizer_iff.1 hh, smul_left_cancel_iff] at h0
    · simpa using hU h⁻¹ (inv_mem hh) _ hU'
  have hcard : #U + #U' = p - 1 := by
    have h := card_filter_add_card_filter_not (s := univ.filter fun x : ZMod p ↦ x ≠ 0) (· ∈ U)
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at h
    refine Eq.trans ?_ h
    congr 2
    · ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      exact ⟨fun hx ↦ ⟨fun h ↦ h0U (h ▸ hx), hx⟩, fun hx ↦ hx.2⟩
    · ext x
      simp [U']
  -- Müller's proposition applies to whichever of `U`, `U'` has fewer than `p / 2` elements.
  have key : ∀ T : Finset (ZMod p), (∀ h ∈ stabilizer G (0 : ZMod p), ∀ x ∈ T, h • x ∈ T) →
      T.Nonempty → (0 : ZMod p) ∉ T → 2 * #T < p →
      ∃ a b : ZMod p, ∀ x, g • x = a * x + b := fun T hT hTne hT0 hTp ↦
    exists_eq_mul_add_of_sub_mem hTne hT0 hTp (MulAction.injective g) fun i j hij ↦
      smul_sub_smul_mem hc (T := (T : Set (ZMod p))) hT g hij
  by_cases hUp : 2 * #U < p
  · exact key U hU ⟨1, h1U⟩ h0U hUp
  · have hp2 := hp.out.two_le
    exact key U' hU' ⟨y, mem_filter.2 ⟨mem_univ _, hy0, hyU⟩⟩ (by simp [U']) (by omega)

end Burnside

end ZModAction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Burnside's theorem on permutation groups of prime degree.** A group `G` of permutations of
a set of prime cardinality `p` that contains a `p`-cycle and is not doubly transitive acts, under
some bijection of the set with `𝔽_p`, by affine maps `x ↦ a x + b` with `a ≠ 0`. -/
theorem exists_affine_of_not_isMultiplyPretransitive {p : ℕ} (hp : p.Prime)
    (hcard : Fintype.card α = p) (G : Subgroup (Equiv.Perm α)) {σ : Equiv.Perm α} (hσ : σ ∈ G)
    (hcyc : σ.IsCycle) (hsupp : σ.supportFinset.card = p)
    (hG : ¬ IsMultiplyPretransitive G α 2) :
    ∃ e : α ≃ ZMod p, ∀ g ∈ G, ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, e (g x) = a * e x + b := by
  have : Fact p.Prime := ⟨hp⟩
  -- Number the points along the cycle: `E k = σ ^ k x₀`.
  have hmove : ∀ y, σ y ≠ y := fun y ↦ Equiv.Perm.mem_supportFinset_iff.1 <| by
    rw [Finset.eq_univ_of_card _ (hsupp.trans hcard.symm)]
    exact mem_univ y
  obtain ⟨x₀⟩ : Nonempty α := Fintype.card_pos_iff.1 (hcard ▸ hp.pos)
  let E : ZMod p → α := fun k ↦ (σ ^ k.val) x₀
  have hE : ∀ k : ℕ, E k = (σ ^ k) x₀ := fun k ↦ by
    simp only [E, ZMod.val_natCast]
    rw [← hsupp, ← hcyc.orderOf, pow_mod_orderOf]
  have hbij : Function.Bijective E := (Fintype.bijective_iff_surjective_and_card E).2
    ⟨fun y ↦ let ⟨k, hk⟩ := hcyc.exists_pow_eq (hmove x₀) (hmove y); ⟨k, (hE k).trans hk⟩,
      by rw [ZMod.card, hcard]⟩
  let e : ZMod p ≃ α := Equiv.ofBijective E hbij
  -- Transport the action of `G` to `𝔽_p`, where `σ` acts as the translation by `1`.
  let _ : MulAction G (ZMod p) := e.mulAction G
  have he : ∀ (g : G) (k : ZMod p), e (g • k) = g • e k := fun g k ↦ by
    rw [Equiv.smul_def, Equiv.apply_symm_apply]
  have hc : ∀ k : ZMod p, (⟨σ, hσ⟩ : G) • k = k + 1 := fun k ↦ by
    apply e.injective
    rw [he]
    have hk1 : k + 1 = ((k.val + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
    simp only [e, Equiv.ofBijective_apply, hk1, hE, E, pow_succ', Equiv.Perm.mul_apply,
      Subgroup.mk_smul, Equiv.Perm.smul_def]
  have h2 : ¬ IsMultiplyPretransitive G (ZMod p) 2 := fun h ↦ hG <|
    (IsPretransitive.of_embedding_congr (f := (⟨e, he⟩ : ZMod p →ₑ[@id G] α))
      Function.surjective_id e.bijective).1 h
  refine ⟨e.symm, fun g hg ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := ZModAction.exists_eq_mul_add_of_not_isMultiplyPretransitive hc h2 ⟨g, hg⟩
  have hge : ∀ x, e.symm (g x) = (⟨g, hg⟩ : G) • e.symm x := fun x ↦ by
    rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply, Subgroup.mk_smul, Equiv.Perm.smul_def]
  refine ⟨a, b, fun ha ↦ ?_, fun x ↦ by rw [hge, hab]⟩
  have h01 : (⟨g, hg⟩ : G) • (0 : ZMod p) = (⟨g, hg⟩ : G) • 1 := by
    rw [hab, hab, ha, zero_mul, zero_mul]
  exact zero_ne_one ((smul_left_cancel_iff _).1 h01)

end TauCeti
