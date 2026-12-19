/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# A contracting homotopy from acyclicity away from the minimum

Let `A` be an algebra over a commutative ring `R` with an augmentation `ε : A → R`, let `P` be a
finite set graded by `ind`, and let `a : P → P → A` be a matrix with entries only from a generator
to one of index one less. With coefficients in `A` itself, trivially graded and with zero
differential, the twisted differential of `a` is `(D v) y = Σ_x v x * a x y` on `P → A`. Say that
it is *acyclic away from* a generator `q` of minimal index if every cycle `v` whose coefficient at
`q` has augmentation zero is a boundary.

When `A` is projective as an `R`-module, as a group algebra is, and `a` squares to zero and has
entries of augmentation zero into `q`, acyclicity away from `q` gives a contraction of `P → A` onto
the generator `q`: an `R`-linear map `h` raising the index by one with
`D h + h D = id - ε(· q) e_q` (`TauCeti.exists_twistedDifferential_homotopy_of_acyclic`). It is
built index by index, lifting the obstruction through the differential by projectivity
(`Module.projective_lifting_property`). It is only `R`-linear, not `A`-linear.

## Main results

* `TauCeti.exists_twistedDifferential_homotopy_of_acyclic`: a complex over an `R`-projective
  algebra that is acyclic away from a generator of minimal index contracts onto it.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 7.
-/

public section

noncomputable section

namespace TauCeti

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {P : Type*} [Fintype P]

/-- With coefficients in `A` itself, trivially graded and with zero differential, the twisted
differential of a matrix is right multiplication by it. -/
private theorem twistedDifferential_trivialGrading_zero_apply (a : P → P → A) (v : P → A) (y : P) :
    twistedDifferential a (trivialGrading R A) 0 v y = ∑ x, v x * a x y := by
  simp

/-- The projection of `P → A` onto the families supported in index `k`. -/
private def indexProj (ind : P → ℤ) (k : ℤ) : (P → A) →ₗ[R] (P → A) :=
  LinearMap.pi fun x ↦ if ind x = k then LinearMap.proj x else 0

omit [Fintype P] in
private theorem indexProj_apply (ind : P → ℤ) (k : ℤ) (v : P → A) (x : P) :
    indexProj (R := R) ind k v x = if ind x = k then v x else 0 := by
  simp only [indexProj, LinearMap.pi_apply]
  split_ifs <;> simp

omit [Fintype P] in
private theorem indexProj_indexProj_self (ind : P → ℤ) (k : ℤ) (v : P → A) :
    indexProj (R := R) ind k (indexProj (R := R) ind k v) = indexProj (R := R) ind k v := by
  funext x
  simp only [indexProj_apply]
  split_ifs <;> rfl

omit [Fintype P] in
private theorem indexProj_indexProj_of_ne (ind : P → ℤ) {j k : ℤ} (hjk : j ≠ k) (v : P → A) :
    indexProj (R := R) ind k (indexProj (R := R) ind j v) = 0 := by
  funext x
  simp only [indexProj_apply, Pi.zero_apply]
  split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem sum_indexProj (ind : P → ℤ) (v : P → A) :
    ∑ k ∈ Finset.univ.image ind, indexProj (R := R) ind k v = v := by
  funext x
  simp only [Finset.sum_apply, indexProj_apply]
  rw [Finset.sum_ite_eq]
  simp

variable {ind : P → ℤ} {a : P → P → A}

/-- The twisted differential of a matrix with entries only from a generator to one of index one
less maps families of index `k` to families of index `k - 1`. -/
private theorem twistedDifferential_indexProj (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (k : ℤ)
    (v : P → A) :
    twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind k v) =
      indexProj (R := R) ind (k - 1) (twistedDifferential a (trivialGrading R A) 0 v) := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, indexProj_apply, ite_mul, zero_mul]
  split_ifs with hy
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · rw [hgr x y (by omega), mul_zero]
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    split_ifs with hx
    · rw [hgr x y (by omega), mul_zero]
    · rfl

private theorem twistedDifferential_twistedDifferential (hsq : ∀ x z, ∑ y, a x y * a y z = 0)
    (v : P → A) :
    twistedDifferential a (trivialGrading R A) 0 (twistedDifferential a (trivialGrading R A) 0 v) =
      0 := by
  funext z
  simp only [twistedDifferential_trivialGrading_zero_apply, Finset.sum_mul, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hsq, mul_zero, Finset.sum_const_zero]

omit [Fintype P] in
private theorem indexProj_eq_zero_of_lt {q : P} (hq : ∀ x, ind q ≤ ind x) {k : ℤ} (hk : k < ind q)
    (v : P → A) : indexProj (R := R) ind k v = 0 := by
  funext x
  simp only [indexProj_apply, Pi.zero_apply]
  split_ifs with hx
  · have := hq x
    omega
  · rfl

variable [DecidableEq P]

private theorem twistedDifferential_single_one (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) :
    twistedDifferential a (trivialGrading R A) 0 (Pi.single q 1) = 0 := by
  funext y
  simp only [twistedDifferential_trivialGrading_zero_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply]
  exact hgr q y fun h ↦ by have := hq y; omega

/-- `h` raises the index by one, and satisfies `D h + h D = id - ε(· q) e_q` on the families of
every index below `n`. -/
private def IsPartialHomotopy (ε : A →ₐ[R] R) (ind : P → ℤ) (a : P → P → A) (q : P)
    (h : (P → A) →ₗ[R] (P → A)) (n : ℤ) : Prop :=
  (∀ k v, indexProj (R := R) ind (k + 1) (h (indexProj (R := R) ind k v)) =
    h (indexProj (R := R) ind k v)) ∧
  ∀ k, k < n → ∀ v, twistedDifferential a (trivialGrading R A) 0 (h (indexProj (R := R) ind k v)) +
      h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind k v)) =
    indexProj (R := R) ind k v - (ε (indexProj (R := R) ind k v q) • Pi.single q 1 : P → A)

/-- A map raising the index by one has no component at a generator of minimal index. -/
private theorem IsPartialHomotopy.apply_indexProj_apply_eq_zero {ε : A →ₐ[R] R} {q : P}
    {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n)
    (hq : ∀ x, ind q ≤ ind x) (j : ℤ) (v : P → A) : h (indexProj (R := R) ind j v) q = 0 := by
  rw [← hh.1 j v, indexProj_apply]
  split_ifs with hj
  · rw [indexProj_eq_zero_of_lt hq (by omega), map_zero, Pi.zero_apply]
  · rfl

/-- The obstruction to extending a partial homotopy to index `n` is a boundary: on families of
index `n`, `id - h D - ε(· q) e_q` takes values that are cycles of augmentation zero at `q`. -/
private theorem IsPartialHomotopy.exists_twistedDifferential_eq {ε : A →ₐ[R] R}
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (hsq : ∀ x z, ∑ y, a x y * a y z = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) (hm : ∀ x, ε (a x q) = 0)
    (hres : ∀ v : P → A, twistedDifferential a (trivialGrading R A) 0 v = 0 → ε (v q) = 0 →
      ∃ w, twistedDifferential a (trivialGrading R A) 0 w = v)
    {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n) (v : P → A) :
    ∃ w, twistedDifferential a (trivialGrading R A) 0 w =
      indexProj (R := R) ind n v -
        h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind n v)) -
        (ε (indexProj (R := R) ind n v q) • Pi.single q 1 : P → A) := by
  set D := twistedDifferential a (trivialGrading R A) (0 : A →ₗ[R] A)
  have hεD : ∀ w, ε (D w q) = 0 := fun w ↦ by
    simp [D, hm]
  -- `D (h (D (p n v))) = D (p n v)`, by the homotopy equation in index `n - 1`.
  have hhD := hh.2 (n - 1) (by omega) (D v)
  rw [twistedDifferential_indexProj hgr (n - 1), twistedDifferential_twistedDifferential hsq,
    ← twistedDifferential_indexProj hgr, hεD] at hhD
  simp only [map_zero, add_zero, zero_smul, sub_zero] at hhD
  refine hres _ ?_ ?_
  · rw [map_sub, map_sub, hhD, map_smul, twistedDifferential_single_one hgr hq]
    simp [D]
  · rw [Pi.sub_apply, Pi.sub_apply, twistedDifferential_indexProj hgr,
      hh.apply_indexProj_apply_eq_zero hq]
    simp

/-- Replacing `h` on index `n` by a lift `l` of the obstruction, cut down to index `n + 1`, extends
the partial homotopy to index `n`. -/
private theorem IsPartialHomotopy.succ {ε : A →ₐ[R] R} (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0)
    {q : P} {h : (P → A) →ₗ[R] (P → A)} {n : ℤ} (hh : IsPartialHomotopy ε ind a q h n)
    (l : (P → A) →ₗ[R] (P → A))
    (hl : ∀ v, twistedDifferential a (trivialGrading R A) 0 (l v) =
      indexProj (R := R) ind n v -
        h (twistedDifferential a (trivialGrading R A) 0 (indexProj (R := R) ind n v)) -
        (ε (indexProj (R := R) ind n v q) • Pi.single q 1 : P → A)) :
    IsPartialHomotopy ε ind a q (h ∘ₗ (LinearMap.id - indexProj (R := R) ind n) +
      indexProj (R := R) ind (n + 1) ∘ₗ l ∘ₗ indexProj (R := R) ind n) (n + 1) := by
  set p : ℤ → (P → A) →ₗ[R] (P → A) := indexProj (R := R) ind
  have hDp := twistedDifferential_indexProj (R := R) hgr
  set h' := h ∘ₗ (LinearMap.id - p n) + p (n + 1) ∘ₗ l ∘ₗ p n
  have hne : ∀ j v, j ≠ n → h' (p j v) = h (p j v) := fun j v hj ↦ by
    simp [h', p, indexProj_indexProj_of_ne _ hj]
  have hn : ∀ v, h' (p n v) = p (n + 1) (l (p n v)) := fun v ↦ by
    simp [h', p, indexProj_indexProj_self]
  -- The lift takes values of index `n`, since the obstruction does.
  have hpl : ∀ v, p n (twistedDifferential a (trivialGrading R A) 0 (l (p n v))) =
      twistedDifferential a (trivialGrading R A) 0 (l (p n v)) := fun v ↦ by
    have hraise := hh.1 (n - 1) (twistedDifferential a (trivialGrading R A) 0 v)
    rw [sub_add_cancel] at hraise
    rw [hl, indexProj_indexProj_self, map_sub, map_sub, indexProj_indexProj_self, hDp, hraise]
    congr 1
    funext x
    simp only [p, indexProj_apply, Pi.smul_apply, Pi.single_apply]
    by_cases hx : x = q
    · subst hx
      split_ifs <;> simp
    · simp [hx]
  refine ⟨fun j v ↦ ?_, fun j hj v ↦ ?_⟩
  · by_cases hj : j = n
    · subst hj
      rw [hn, indexProj_indexProj_self]
    · rw [hne j v hj, hh.1]
  · rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hj) with hj' | rfl
    · rw [hne j v hj'.ne, hDp, hne (j - 1) _ (by omega), ← hDp]
      exact hh.2 j hj' v
    · rw [hn, hDp, add_sub_cancel_right, hpl, hl, indexProj_indexProj_self, hDp,
        hne (j - 1) _ (by omega)]
      abel

/-- **A contracting homotopy from acyclicity away from the minimum.** Let `A` be an `R`-algebra,
projective as an `R`-module, with an augmentation `ε`, and `a` a matrix on a finite set `P` graded
by `ind`, with entries only from a generator to one of index one less and squaring to zero. Let `q`
be a generator of minimal index, at which every entry `a x q` has augmentation zero, and suppose
that the twisted differential `D` of `a` on `P → A` is acyclic away from `q`: every cycle whose
coefficient at `q` has augmentation zero is a boundary. Then `P → A` contracts onto `q`: there is
an `R`-linear map `h`, raising the index by one, with `D h + h D = id - ε(· q) e_q`. -/
theorem exists_twistedDifferential_homotopy_of_acyclic [Module.Projective R A] (ε : A →ₐ[R] R)
    (hgr : ∀ x y, ind y + 1 ≠ ind x → a x y = 0) (hsq : ∀ x z, ∑ y, a x y * a y z = 0) {q : P}
    (hq : ∀ x, ind q ≤ ind x) (hm : ∀ x, ε (a x q) = 0)
    (hres : ∀ v : P → A, twistedDifferential a (trivialGrading R A) 0 v = 0 → ε (v q) = 0 →
      ∃ w, twistedDifferential a (trivialGrading R A) 0 w = v) :
    ∃ h : (P → A) →ₗ[R] (P → A),
      (∀ v, twistedDifferential a (trivialGrading R A) 0 (h v) +
          h (twistedDifferential a (trivialGrading R A) 0 v) =
        v - (ε (v q) • Pi.single q 1 : P → A)) ∧
      ∀ k (v : P → A), (∀ x, ind x ≠ k → v x = 0) → ∀ x, ind x ≠ k + 1 → h v x = 0 := by
  set D := twistedDifferential a (trivialGrading R A) (0 : A →ₗ[R] A)
  set p : ℤ → (P → A) →ₗ[R] (P → A) := indexProj (R := R) ind
  set π : (P → A) →ₗ[R] (P → A) :=
    LinearMap.toSpanSingleton R (P → A) (Pi.single q 1) ∘ₗ ε.toLinearMap ∘ₗ LinearMap.proj q
  -- Extend the homotopy index by index, starting from `0` below the minimal index.
  have step : ∀ m : ℕ, ∃ h, IsPartialHomotopy ε ind a q h (ind q + m) := by
    intro m
    induction m with
    | zero =>
      refine ⟨0, fun k v ↦ by simp, fun k hk v ↦ ?_⟩
      rw [indexProj_eq_zero_of_lt hq (by omega)]
      simp
    | succ m ih =>
      obtain ⟨h, hh⟩ := ih
      have hrange := hh.exists_twistedDifferential_eq hgr hsq hq hm hres
      obtain ⟨l, hl⟩ := Module.projective_lifting_property D.rangeRestrict
        (((LinearMap.id - h ∘ₗ D - π) ∘ₗ p (ind q + m)).codRestrict (LinearMap.range D)
          fun v ↦ by obtain ⟨w, hw⟩ := hrange v; exact ⟨w, by simpa [π, p] using hw⟩)
        (LinearMap.surjective_rangeRestrict D)
      refine ⟨h ∘ₗ (LinearMap.id - p (ind q + m)) + p (ind q + m + 1) ∘ₗ l ∘ₗ p (ind q + m), ?_⟩
      rw [Nat.cast_succ, ← add_assoc]
      exact hh.succ hgr l fun v ↦ congrArg Subtype.val (LinearMap.congr_fun hl v)
  have : Nonempty P := ⟨q⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max ind
  have hbound : ∀ x, ind x < ind q + ((ind x₀ - ind q).toNat + 1 : ℕ) := fun x ↦ by
    have := hx₀ x
    omega
  obtain ⟨h, hh⟩ := step _
  refine ⟨h, fun v ↦ ?_, fun k v hv x hx ↦ ?_⟩
  · -- Both sides are linear in `v`, which is the sum of its parts of each index.
    set T := D ∘ₗ h + h ∘ₗ D - (LinearMap.id - π)
    have hT : T v = 0 := by
      rw [← sum_indexProj (R := R) ind v, map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      simpa [T, π, sub_eq_zero] using hh.2 _ (hbound x) v
    simpa [T, π, sub_eq_zero] using hT
  · have hpv : p k v = v := by
      funext y
      simp only [p, indexProj_apply]
      split_ifs with hy
      · rfl
      · exact (hv y hy).symm
    rw [← hpv, ← hh.1 k v]
    simp [indexProj_apply, hx]

end TauCeti
