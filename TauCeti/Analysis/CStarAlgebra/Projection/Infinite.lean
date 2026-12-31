/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Star.Projection
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Algebra.Star.PartialIsometry
import TauCeti.Algebra.Order.Star.Basic

/-!
# Infinite and properly infinite projections

A projection `p` of a star-ordered ring is **infinite** (`TauCeti.IsInfiniteProjection`) if it
is Murray–von Neumann equivalent to a proper subprojection of itself: some `v` has `v⋆v = p`,
`vv⋆ ≤ p` and `vv⋆ ≠ p`. It is **properly infinite** (`TauCeti.IsProperlyInfiniteProjection`) if
it contains two orthogonal subprojections each equivalent to `p`: some `v, w` have
`v⋆v = w⋆w = p`, `vv⋆ ≤ p`, `ww⋆ ≤ p` and `vv⋆ · ww⋆ = 0` (Rørdam, §4.1).

Nonzeroness is kept explicit: `p = 0` is properly infinite but not infinite. In a ring with a
proper star (for instance a C⋆-algebra) an infinite projection is nonzero
(`TauCeti.IsInfiniteProjection.ne_zero`), while `p = 0` is properly infinite
(`TauCeti.isProperlyInfiniteProjection_zero`). A nonzero properly infinite projection is infinite
(`TauCeti.IsProperlyInfiniteProjection.isInfiniteProjection`): if `vv⋆ = p`, then `ww⋆ ≤ p` and
`p · ww⋆ = 0` force `ww⋆ = 0`, hence `w = 0` and `p = w⋆w = 0`. A projection above an infinite
projection is infinite (`TauCeti.IsInfiniteProjection.of_le`), and a commutative ring has no
infinite projection (`TauCeti.not_isInfiniteProjection_of_isMulCommutative`).

Both notions are invariant under Murray–von Neumann equivalence: if `u⋆u = p` and `uu⋆ = q`,
the witnesses `v` of `p` give witnesses `u v u⋆` of `q`
(`TauCeti.IsInfiniteProjection.of_star_mul_self_eq`,
`TauCeti.IsProperlyInfiniteProjection.of_star_mul_self_eq`). Witnesses lie in the corner `q R q`
of every idempotent `q ≥ p`, such as a projection
(`TauCeti.IsInfiniteProjection.exists_mul_mul_eq_self`,
`TauCeti.IsProperlyInfiniteProjection.exists_mul_mul_eq_self`), so both notions are the same
in such a corner. A properly infinite projection splits into a sequence of mutually orthogonal
subprojections each equivalent to `p` (`TauCeti.IsProperlyInfiniteProjection.exists_seq`): with
witnesses `v`, `w`, take the ranges of `wⁱ v`. Likewise an infinite projection contains a sequence
of mutually orthogonal subprojections all equivalent to one nonzero projection `q ≤ p`
(`TauCeti.IsInfiniteProjection.exists_seq`): with a witness `v`, take `q = p - vv⋆` and the ranges
of `vⁱ q`.

The matrix algebra `M_n(𝕜)` over `𝕜 = ℝ` or `ℂ` has no infinite projection
(`Matrix.not_isInfiniteProjection`): `p - vv⋆` is positive semidefinite with trace
`tr(v⋆v) - tr(vv⋆) = 0`, so `vv⋆ = p`.

## References

* Rørdam, Part I of Rørdam–Størmer, *Classification of Nuclear C*-Algebras. Entropy in Operator
  Algebras*, Encyclopaedia of Mathematical Sciences 126, Springer, 2002, §4.1.
-/

public section

namespace TauCeti

variable {R : Type*} [NonUnitalRing R] [StarRing R] [PartialOrder R]

/-- A projection `p` is **infinite** if it is Murray–von Neumann equivalent to a proper
subprojection: some `v` has `v⋆v = p`, `vv⋆ ≤ p` and `vv⋆ ≠ p`. -/
def IsInfiniteProjection (p : R) : Prop :=
  IsStarProjection p ∧ ∃ v : R, star v * v = p ∧ v * star v ≤ p ∧ v * star v ≠ p

/-- A projection `p` is **properly infinite** if it contains two orthogonal subprojections each
Murray–von Neumann equivalent to `p`. The zero projection is properly infinite. -/
def IsProperlyInfiniteProjection (p : R) : Prop :=
  IsStarProjection p ∧ ∃ v w : R, star v * v = p ∧ star w * w = p ∧
    v * star v ≤ p ∧ w * star w ≤ p ∧ v * star v * (w * star w) = 0

/-- Unfold the definition of an infinite projection. -/
theorem isInfiniteProjection_iff {p : R} : IsInfiniteProjection p ↔
    IsStarProjection p ∧ ∃ v : R, star v * v = p ∧ v * star v ≤ p ∧ v * star v ≠ p :=
  Iff.rfl

/-- Unfold the definition of a properly infinite projection. -/
theorem isProperlyInfiniteProjection_iff {p : R} : IsProperlyInfiniteProjection p ↔
    IsStarProjection p ∧ ∃ v w : R, star v * v = p ∧ star w * w = p ∧
      v * star v ≤ p ∧ w * star w ≤ p ∧ v * star v * (w * star w) = 0 :=
  Iff.rfl

/-- An infinite projection is a star projection. -/
theorem IsInfiniteProjection.isStarProjection {p : R} (hp : IsInfiniteProjection p) :
    IsStarProjection p :=
  hp.1

/-- A properly infinite projection is a star projection. -/
theorem IsProperlyInfiniteProjection.isStarProjection {p : R}
    (hp : IsProperlyInfiniteProjection p) : IsStarProjection p :=
  hp.1

/-- The zero projection is properly infinite, with `v = w = 0`. -/
@[simp]
theorem isProperlyInfiniteProjection_zero : IsProperlyInfiniteProjection (0 : R) :=
  ⟨.zero R, 0, 0, by simp⟩

/-- An infinite projection is nonzero. -/
theorem IsInfiniteProjection.ne_zero [IsProperStar R] {p : R} (hp : IsInfiniteProjection p) :
    p ≠ 0 := by
  rintro rfl
  obtain ⟨-, v, hv, -, hne⟩ := hp
  rw [star_mul_self_eq_zero] at hv
  simp [hv] at hne

/-- The zero projection is not infinite, although it is properly infinite. -/
@[simp]
theorem not_isInfiniteProjection_zero [IsProperStar R] : ¬ IsInfiniteProjection (0 : R) :=
  fun h ↦ h.ne_zero rfl

/-- A commutative ring has no infinite projection. -/
@[simp]
theorem not_isInfiniteProjection_of_isMulCommutative [IsMulCommutative R] (p : R) :
    ¬ IsInfiniteProjection p := by
  -- `v⋆v = vv⋆` for every `v`.
  rintro ⟨-, v, hv, -, hne⟩
  exact hne (by rw [mul_comm' v, hv])

variable [StarOrderedRing R] [IsProperStar R]

/-- **Infiniteness passes up to larger projections**: if `q ≤ p` are projections and `q` is
infinite, then so is `p`. -/
theorem IsInfiniteProjection.of_le {p q : R} (hq : IsInfiniteProjection q)
    (hp : IsStarProjection p) (hqp : q ≤ p) : IsInfiniteProjection p := by
  -- If `v⋆v = q` and `vv⋆ < q`, then `w = v + (p - q)` has `w⋆w = p` and
  -- `ww⋆ = vv⋆ + (p - q) < p`.
  obtain ⟨hqq, v, hv, hvq, hne⟩ := hq
  have hpq : p * q = q := (hqq.le_iff_mul_eq_right hp).mp hqp
  have hqp' : q * p = q := (hqq.le_iff_mul_eq_left hp).mp hqp
  have hvq' : v * q = v :=
    StarOrderedRing.mul_eq_self_of_star_mul_self_le hv.le hqq.isIdempotentElem.eq
  have hqv : q * v = v :=
    StarOrderedRing.mul_eq_self_of_mul_star_self_le hvq hqq.isIdempotentElem.eq
  -- `v` lives in the corner of `q`, so it is killed by `p - q` on both sides.
  have hvp : v * p = v := by rw [← hvq', mul_assoc, hqp']
  have hpv : p * v = v := by rw [← hqv, ← mul_assoc, hpq]
  have h₁ : v * (p - q) = 0 := by rw [mul_sub, hvp, hvq', sub_self]
  have h₂ : (p - q) * v = 0 := by rw [sub_mul, hpv, hqv, sub_self]
  have hsa : star (p - q) = p - q := (hp.isSelfAdjoint.sub hqq.isSelfAdjoint).star_eq
  have hpq₂ : (p - q) * (p - q) = p - q :=
    ((hqq.le_iff_isIdempotentElem_sub hp).mp hqp).eq
  have h₃ : star v * (p - q) = 0 := by rw [← hsa, ← star_mul, h₂, star_zero]
  have h₄ : (p - q) * star v = 0 := by rw [← hsa, ← star_mul, h₁, star_zero]
  have hww : star (v + (p - q)) * (v + (p - q)) = p := by
    rw [star_add, hsa, add_mul, mul_add, mul_add, hv, h₃, h₂, hpq₂]
    abel
  have hww' : (v + (p - q)) * star (v + (p - q)) = v * star v + (p - q) := by
    rw [star_add, hsa, add_mul, mul_add, mul_add, h₁, h₄, hpq₂, add_zero, zero_add]
  refine ⟨hp, v + (p - q), hww, ?_, fun h ↦ hne ?_⟩
  · rw [hww']
    calc v * star v + (p - q) ≤ q + (p - q) := add_le_add_left hvq _
      _ = p := add_sub_cancel q p
  · rw [hww'] at h
    calc v * star v = v * star v + (p - q) - (p - q) := (add_sub_cancel_right _ _).symm
      _ = q := by rw [h, sub_sub_cancel]

/-- A nonzero properly infinite projection is infinite. -/
theorem IsProperlyInfiniteProjection.isInfiniteProjection {p : R}
    (h : IsProperlyInfiniteProjection p) (hp : p ≠ 0) : IsInfiniteProjection p := by
  obtain ⟨hpp, v, w, hv, hw, hvp, hwp, hvw⟩ := h
  refine ⟨hpp, v, hv, hvp, fun hvv ↦ hp ?_⟩
  have hwproj := (IsStarPartialIsometry.of_star_mul_self_eq hpp hw).isStarProjection_mul_star_self
  have hw0 : w * star w = 0 := by
    rw [← (hwproj.le_iff_mul_eq_right hpp).mp hwp, ← hvv, hvw]
  rw [mul_star_self_eq_zero] at hw0
  rw [← hw, hw0, star_zero, zero_mul]

/-! ### Permanence under equivalence and splitting -/

/-- Conjugating a witness: if `u⋆u = p`, `uu⋆ = q`, `v⋆v = p` and `vv⋆ ≤ p`, then `w = u v u⋆`
has `w⋆w = q`, `ww⋆ = u (vv⋆) u⋆` and `ww⋆ ≤ q`. -/
private theorem conj_witness {p q u v : R} (hp : IsStarProjection p) (hu : star u * u = p)
    (hu' : u * star u = q) (hv : star v * v = p) (hvp : v * star v ≤ p) :
    star (u * v * star u) * (u * v * star u) = q ∧
      u * v * star u * star (u * v * star u) = u * (v * star v) * star u ∧
      u * v * star u * star (u * v * star u) ≤ q := by
  have hpv := StarOrderedRing.mul_eq_self_of_mul_star_self_le hvp hp.isIdempotentElem.eq
  have hvp' := StarOrderedRing.mul_eq_self_of_star_mul_self_le hv.le hp.isIdempotentElem.eq
  have hup : u * p = u :=
    StarOrderedRing.mul_eq_self_of_star_mul_self_le hu.le hp.isIdempotentElem.eq
  have hqe : u * p * star u = q := by rw [hup, hu']
  have h₂ : u * v * star u * star (u * v * star u) = u * (v * star v) * star u := by
    calc _ = u * (v * (star u * u) * star v) * star u := by
          simp only [star_mul, star_star, mul_assoc]
      _ = _ := by rw [hu, hvp']
  refine ⟨?_, h₂, ?_⟩
  · calc _ = u * (star v * (star u * u) * v) * star u := by
          simp only [star_mul, star_star, mul_assoc]
      _ = q := by rw [hu, mul_assoc (star v), hpv, hv, hqe]
  · rw [h₂, ← hqe]
    exact star_right_conjugate_le_conjugate hvp u

/-- **Infiniteness is invariant under Murray–von Neumann equivalence**: if `u⋆u = p` and
`uu⋆ = q` with `p` infinite, then `q` is infinite, witnessed by `u v u⋆`. -/
theorem IsInfiniteProjection.of_star_mul_self_eq {p q u : R} (hp : IsInfiniteProjection p)
    (hu : star u * u = p) (hu' : u * star u = q) : IsInfiniteProjection q := by
  obtain ⟨hpp, v, hv, hvp, hne⟩ := hp
  obtain ⟨h₁, h₂, h₃⟩ := conj_witness hpp hu hu' hv hvp
  have hq : IsStarProjection q :=
    hu' ▸ (IsStarPartialIsometry.of_star_mul_self_eq hpp hu).isStarProjection_mul_star_self
  refine ⟨hq, _, h₁, h₃, fun h ↦ hne ?_⟩
  -- Compress `u (vv⋆) u⋆ = q` back by `x ↦ u⋆ x u`, giving `p (vv⋆) p = p p p`.
  have hvv := (IsStarPartialIsometry.of_star_mul_self_eq hpp hv).isStarProjection_mul_star_self
  have e₁ : star u * (u * (v * star v) * star u) * u = v * star v := by
    calc _ = (star u * u) * (v * star v) * (star u * u) := by simp only [mul_assoc]
      _ = _ := by
        rw [hu, (hvv.le_iff_mul_eq_right hpp).mp hvp, (hvv.le_iff_mul_eq_left hpp).mp hvp]
  have e₂ : star u * q * u = p := by
    calc _ = (star u * u) * (star u * u) := by rw [← hu']; simp only [mul_assoc]
      _ = p := by rw [hu, hpp.isIdempotentElem.eq]
  rw [← e₁, ← h₂, h, e₂]

/-- **Proper infiniteness is invariant under Murray–von Neumann equivalence**: if `u⋆u = p` and
`uu⋆ = q` with `p` properly infinite, then `q` is properly infinite, witnessed by `u v u⋆` and
`u w u⋆`. -/
theorem IsProperlyInfiniteProjection.of_star_mul_self_eq {p q u : R}
    (hp : IsProperlyInfiniteProjection p) (hu : star u * u = p) (hu' : u * star u = q) :
    IsProperlyInfiniteProjection q := by
  obtain ⟨hpp, v, w, hv, hw, hvp, hwp, hvw⟩ := hp
  obtain ⟨hv₁, hv₂, hv₃⟩ := conj_witness hpp hu hu' hv hvp
  obtain ⟨hw₁, hw₂, hw₃⟩ := conj_witness hpp hu hu' hw hwp
  have hq : IsStarProjection q :=
    hu' ▸ (IsStarPartialIsometry.of_star_mul_self_eq hpp hu).isStarProjection_mul_star_self
  refine ⟨hq, _, _, hv₁, hw₁, hv₃, hw₃, ?_⟩
  -- `(u (vv⋆) u⋆) (u (ww⋆) u⋆) = u (vv⋆) p (ww⋆) u⋆ = u (vv⋆) (ww⋆) u⋆ = 0`.
  have hvv := (IsStarPartialIsometry.of_star_mul_self_eq hpp hv).isStarProjection_mul_star_self
  have hvvp : v * star v * p = v * star v := (hvv.le_iff_mul_eq_left hpp).mp hvp
  rw [hv₂, hw₂]
  calc _ = u * (v * star v * (star u * u) * (w * star w)) * star u := by
        simp only [mul_assoc]
    _ = 0 := by rw [hu, hvvp, hvw, mul_zero, zero_mul]

/-- **Infiniteness in corners**: an infinite projection `p` is infinite in the corner `q R q` of
every idempotent `q ≥ p`, such as a projection, that is, it has a witness `v` with `q v q = v`. -/
theorem IsInfiniteProjection.exists_mul_mul_eq_self {p q : R} (hp : IsInfiniteProjection p)
    (hq : IsIdempotentElem q) (hpq : p ≤ q) :
    ∃ v : R, q * v * q = v ∧ star v * v = p ∧ v * star v ≤ p ∧ v * star v ≠ p := by
  obtain ⟨-, v, hv, hvp, hne⟩ := hp
  exact ⟨v, hq.mul_mul_eq_self_of_le (hv.le.trans hpq) (hvp.trans hpq), hv, hvp, hne⟩

/-- **Proper infiniteness in corners**: a properly infinite projection `p` is properly infinite in
the corner `q R q` of every idempotent `q ≥ p`, such as a projection, that is, it has witnesses
`v`, `w` with `q v q = v` and `q w q = w`. -/
theorem IsProperlyInfiniteProjection.exists_mul_mul_eq_self {p q : R}
    (hp : IsProperlyInfiniteProjection p) (hq : IsIdempotentElem q) (hpq : p ≤ q) :
    ∃ v w : R, q * v * q = v ∧ q * w * q = w ∧ star v * v = p ∧ star w * w = p ∧
      v * star v ≤ p ∧ w * star w ≤ p ∧ v * star v * (w * star w) = 0 := by
  obtain ⟨-, v, w, hv, hw, hvp, hwp, hvw⟩ := hp
  exact ⟨v, w, hq.mul_mul_eq_self_of_le (hv.le.trans hpq) (hvp.trans hpq),
    hq.mul_mul_eq_self_of_le (hw.le.trans hpq) (hwp.trans hpq), hv, hw, hvp, hwp, hvw⟩

/-- **Shifting along a partial isometry.** Let `w⋆w = p` and `ww⋆ ≤ p`, and let `x` satisfy
`p x = x` and `xx⋆ ≤ p` with `x⋆w = 0`. Then the elements `fᵢ = wⁱ x` all have initial projection
`x⋆x`, and their final projections lie under `p` and are mutually orthogonal. -/
private theorem exists_seq_of_star_mul_eq_zero {p w x : R} (hpp : IsStarProjection p)
    (hw : star w * w = p) (hwp : w * star w ≤ p) (hpx : p * x = x) (hxp : x * star x ≤ p)
    (hxw : star x * w = 0) :
    ∃ f : ℕ → R, (∀ i, star (f i) * f i = star x * x) ∧ (∀ i, f i * star (f i) ≤ p) ∧
      Pairwise fun i j ↦ f i * star (f i) * (f j * star (f j)) = 0 := by
  have hpw := StarOrderedRing.mul_eq_self_of_mul_star_self_le hwp hpp.isIdempotentElem.eq
  have hwp' := StarOrderedRing.mul_eq_self_of_star_mul_self_le hw.le hpp.isIdempotentElem.eq
  set f : ℕ → R := fun i ↦ (w * ·)^[i] x
  have hzero : f 0 = x := Function.iterate_zero_apply _ _
  have hsucc (i : ℕ) : f (i + 1) = w * f i := Function.iterate_succ_apply' _ _ _
  have hpf (i : ℕ) : p * f i = f i := by
    cases i with
    | zero => rw [hzero, hpx]
    | succ i => rw [hsucc, ← mul_assoc, hpw]
  have hstar (i : ℕ) : star (f i) * f i = star x * x := by
    induction i with
    | zero => rw [hzero]
    | succ i ih =>
      calc star (f (i + 1)) * f (i + 1) = star (f i) * (star w * w) * f i := by
            simp only [hsucc, star_mul, mul_assoc]
        _ = star x * x := by rw [hw, mul_assoc, hpf, ih]
  have hle (i : ℕ) : f i * star (f i) ≤ p := by
    induction i with
    | zero => rw [hzero]; exact hxp
    | succ i ih =>
      calc f (i + 1) * star (f (i + 1)) = w * (f i * star (f i)) * star w := by
            simp only [hsucc, star_mul, mul_assoc]
        _ ≤ w * p * star w := star_right_conjugate_le_conjugate ih w
        _ = w * star w := by rw [hwp']
        _ ≤ p := hwp
  -- `fᵢ⋆ fᵢ₊ₖ₊₁ = 0`, by induction on `i`.
  have horth (i k : ℕ) : star (f i) * f (i + k + 1) = 0 := by
    induction i with
    | zero =>
      rw [zero_add, hsucc, hzero, ← mul_assoc, hxw, zero_mul]
    | succ i ih =>
      calc star (f (i + 1)) * f (i + 1 + k + 1)
          = star (f i) * (star w * w) * f (i + k + 1) := by
            rw [show i + 1 + k + 1 = i + k + 1 + 1 by omega]
            simp only [hsucc, star_mul, mul_assoc]
        _ = 0 := by rw [hw, mul_assoc, hpf, ih]
  have key (i j : ℕ) (h : i < j) : f i * star (f i) * (f j * star (f j)) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    calc _ = f i * (star (f i) * f (i + k + 1)) * star (f (i + k + 1)) := by
          simp only [mul_assoc]
      _ = 0 := by rw [horth, mul_zero, zero_mul]
  refine ⟨f, hstar, hle, fun i j hij ↦ ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · simpa [star_mul, mul_assoc] using congrArg star (key j i h)

/-- **Splitting a properly infinite projection**: a properly infinite projection `p` contains a
sequence of mutually orthogonal subprojections each equivalent to `p`. With witnesses `v`, `w`,
the `i`-th one is `fᵢ fᵢ⋆` for `fᵢ = wⁱ v`. -/
theorem IsProperlyInfiniteProjection.exists_seq {p : R} (hp : IsProperlyInfiniteProjection p) :
    ∃ f : ℕ → R, (∀ i, star (f i) * f i = p) ∧ (∀ i, f i * star (f i) ≤ p) ∧
      Pairwise fun i j ↦ f i * star (f i) * (f j * star (f j)) = 0 := by
  obtain ⟨hpp, v, w, hv, hw, hvp, hwp, hvw⟩ := hp
  have hvw' : star v * w = 0 :=
    ((IsStarPartialIsometry.of_star_mul_self_eq hpp hv).star_mul_eq_zero_iff
      (IsStarPartialIsometry.of_star_mul_self_eq hpp hw)).mpr hvw
  exact (exists_seq_of_star_mul_eq_zero hpp hw hwp
    (StarOrderedRing.mul_eq_self_of_mul_star_self_le hvp hpp.isIdempotentElem.eq) hvp hvw').imp
    fun _ hf ↦ ⟨fun i ↦ (hf.1 i).trans hv, hf.2⟩

/-- **An infinite projection contains an infinite orthogonal sequence of equivalent projections**:
if `p` is infinite, some nonzero star projection `q ≤ p` is the common initial projection of a
sequence `fᵢ` whose final projections lie under `p` and are mutually orthogonal. With a witness
`v` of infiniteness, `q = p - vv⋆` and `fᵢ = vⁱ q`. -/
theorem IsInfiniteProjection.exists_seq {p : R} (hp : IsInfiniteProjection p) :
    ∃ q : R, IsStarProjection q ∧ q ≠ 0 ∧ q ≤ p ∧ ∃ f : ℕ → R, (∀ i, star (f i) * f i = q) ∧
      (∀ i, f i * star (f i) ≤ p) ∧
      Pairwise fun i j ↦ f i * star (f i) * (f j * star (f j)) = 0 := by
  obtain ⟨hpp, v, hv, hvp, hne⟩ := hp
  have hvi := IsStarPartialIsometry.of_star_mul_self_eq hpp hv
  have hpv := StarOrderedRing.mul_eq_self_of_mul_star_self_le hvp hpp.isIdempotentElem.eq
  have hq : IsStarProjection (p - v * star v) :=
    (hvi.isStarProjection_mul_star_self.le_iff_isStarProjection_sub hpp).1 hvp
  have hqq : star (p - v * star v) * (p - v * star v) = p - v * star v := by
    rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  have hqp : p - v * star v ≤ p := sub_le_self p (mul_star_self_nonneg v)
  -- `q = p - vv⋆` is fixed by `p` and orthogonal to the range of `v`.
  have hpq : p * (p - v * star v) = p - v * star v := by
    rw [mul_sub, hpp.isIdempotentElem.eq, ← mul_assoc, hpv]
  have hqv : star (p - v * star v) * v = 0 := by
    rw [hq.isSelfAdjoint.star_eq, sub_mul, hpv, hvi.mul_star_mul_self, sub_self]
  refine ⟨p - v * star v, hq, sub_ne_zero.2 (Ne.symm hne), hqp, ?_⟩
  rw [← hqq]
  refine exists_seq_of_star_mul_eq_zero hpp hv hvp hpq ?_ hqv
  rwa [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]

/-! ### Matrix algebras -/

open scoped MatrixOrder ComplexOrder

/-- The matrix algebra `M_n(𝕜)` has no infinite projection. -/
theorem _root_.Matrix.not_isInfiniteProjection {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    (p : _root_.Matrix n n 𝕜) : ¬ IsInfiniteProjection p := by
  -- `p - vv⋆` is positive semidefinite of trace `tr(v⋆v) - tr(vv⋆) = 0`, so `vv⋆ = p`.
  rintro ⟨-, v, hv, hle, hne⟩
  refine hne (sub_eq_zero.mp ?_).symm
  refine ((_root_.Matrix.le_iff.mp hle).trace_eq_zero_iff).mp ?_
  rw [_root_.Matrix.trace_sub, ← hv, _root_.Matrix.trace_mul_comm, sub_self]

end TauCeti
