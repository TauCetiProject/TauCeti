/-
Copyright (c) 2026 Fedor K. Popov and the Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, jcguu95
-/
module

public import TauCeti.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Binomial
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Signed Jacobi coefficient identities

Pascal recurrence and covariance for the two signed module Jacobi coefficient sums.
Pointwise truncation in each input supplies the finite cutoffs used in the proofs.
-/

@[expose] public section

open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {M : Type*} [AddCommGroup M]

private theorem negativePole_mem_of_succColumn
    (S : AddSubgroup M) (D : ℤ → ℤ → ℤ → M)
    (pascal : ∀ m p r, D (m + 1) p r = D m (p + 1) r + D m p (r + 1))
    (m : ℤ) (hZero : ∀ r, D m 0 r ∈ S) (hNext : ∀ p r, D (m + 1) p r ∈ S) :
    ∀ (q : ℕ) r, D m (-(q : ℤ)) r ∈ S := by
  intro q
  induction q with
  | zero => simpa using hZero
  | succ q ih =>
    intro r
    have hp : -(q : ℤ) = -(q.succ : ℤ) + 1 := by omega
    have hr : r - 1 + 1 = r := by omega
    have heq : D m (-(q.succ : ℤ)) r =
        D (m + 1) (-(q.succ : ℤ)) (r - 1) - D m (-(q : ℤ)) (r - 1) := by
      rw [pascal, ← hp, hr]
      exact (add_sub_cancel_left _ _).symm
    rw [heq]
    exact S.sub_mem (hNext _ _) (ih _)

/-- For a fixed pair of states and input vector, one signed cutoff column
generates all columns modulo an additive subgroup if the zero pole vanishes. -/
theorem allIndices_mem_of_cutoff
    (S : AddSubgroup M) (D : ℤ → ℤ → ℤ → M)
    (pascal : ∀ m p r, D (m + 1) p r = D m (p + 1) r + D m p (r + 1))
    (commutator : ∀ m r, D m 0 r ∈ S)
    (cutoff : ℤ) (base : ∀ p r, D cutoff p r ∈ S) :
    ∀ m p r, D m p r ∈ S := by
  have nonneg : ∀ (q : ℕ) m r, D m q r ∈ S := by
    intro q
    induction q with
    | zero => simpa using commutator
    | succ q ih =>
      intro m r
      have hq : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by omega
      have eq : D m (q + 1 : ℕ) r = D (m + 1) q r - D m q (r + 1) := by
        rw [hq, pascal, add_sub_cancel_right]
      rw [eq]
      exact S.sub_mem (ih (m + 1) r) (ih m (r + 1))
  have upper : ∀ (j : ℕ) p r, D (cutoff + j) p r ∈ S := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      intro p r
      have hj : cutoff + ((j + 1 : ℕ) : ℤ) = (cutoff + j) + 1 := by omega
      rw [hj, pascal]
      exact S.add_mem (ih (p + 1) r) (ih p (r + 1))
  have lower : ∀ (j : ℕ) p r, D (cutoff - j) p r ∈ S := by
    intro j
    induction j with
    | zero => simpa using base
    | succ j ih =>
      let m := cutoff - (j + 1 : ℕ)
      have hm : m + 1 = cutoff - j := by dsimp [m]; omega
      change ∀ p r, D m p r ∈ S
      have neg := negativePole_mem_of_succColumn S D pascal m (commutator m) (by simpa [hm] using ih)
      intro p r
      by_cases hp : 0 ≤ p
      · have h : (p.toNat : ℤ) = p := by omega
        simpa only [h] using nonneg p.toNat m r
      · have h : -((-p).toNat : ℤ) = p := by omega
        simpa only [h] using neg (-p).toNat r
  intro m p r
  by_cases hm : cutoff ≤ m
  · have h : cutoff + ((m - cutoff).toNat : ℤ) = m := by omega
    simpa only [h] using upper (m - cutoff).toNat p r
  · have h : cutoff - ((cutoff - m).toNat : ℤ) = m := by omega
    simpa only [h] using lower (cutoff - m).toNat p r

/-- The finite iterate-side reindexing in the signed Pascal step.
The cutoff term on the left is retained up to and including `N`. -/
private theorem sum_choose_succ (H : ℕ → M) (m : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), Ring.choose (m + 1) i • H i) =
      (∑ i ∈ Finset.range (N + 1), Ring.choose m i • H i) +
      ∑ i ∈ Finset.range N, Ring.choose m i • H (i + 1) := by
  simp only [Finset.sum_range_succ', Ring.choose_zero_right, one_zsmul,
    Ring.choose_succ_succ, add_zsmul, Finset.sum_add_distrib]
  ac_rfl

/-- Finite sum with the sign convention of the composition side. -/
private def signedSum (H : ℕ → M) (p : ℤ) (N : ℕ) : M :=
  ∑ i ∈ Finset.range N, ((-1 : ℤ) ^ i * Ring.choose p i) • H i

private theorem signedSum_succ (H : ℕ → M) (p : ℤ) (N : ℕ) :
    signedSum H p (N + 1) =
      signedSum H (p + 1) (N + 1) + signedSum (fun i => H (i + 1)) p N := by
  have tails :
      (∑ i ∈ Finset.range N, ((-1 : ℤ) ^ (i + 1) * Ring.choose p (i + 1)) • H (i + 1)) =
        (∑ i ∈ Finset.range N,
          ((-1 : ℤ) ^ (i + 1) * Ring.choose (p + 1) (i + 1)) • H (i + 1)) +
        ∑ i ∈ Finset.range N, ((-1 : ℤ) ^ i * Ring.choose p i) • H (i + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← add_zsmul]
    have coeff :
        (-1 : ℤ) ^ (i + 1) * Ring.choose p (i + 1) =
          (-1 : ℤ) ^ (i + 1) * Ring.choose (p + 1) (i + 1) +
            (-1 : ℤ) ^ i * Ring.choose p i := by
      rw [Ring.choose_succ_succ, mul_add, pow_succ, mul_neg_one, neg_mul, neg_mul]
      omega
    rw [coeff]
  unfold signedSum
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, Ring.choose_zero_right, mul_one, one_zsmul]
  rw [tails]
  ac_rfl

private theorem sum_shift_boundary {H : ℕ → M} (c : ℕ → ℤ) (N : ℕ)
    (hz : H N = 0) :
    (∑ i ∈ Finset.range N, c i • H i) =
      ∑ i ∈ Finset.range (N + 1), c i • H i := by
  rw [Finset.sum_range_succ, hz, smul_zero, add_zero]

private def iter (T : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ) : M :=
  ∑ i ∈ Finset.range N, Ring.choose m i • T (p + i) (m + r - i)

private def forward (P : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ) : M :=
  signedSum (fun (i : ℕ) => P (m + p - i) (r + i)) p N

private def reverse (Q : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ) : M :=
  (p.negOnePow : ℤ) • signedSum (fun (i : ℕ) => Q (p + r - i) (m + i)) p N

private theorem iter_pascal (T : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ)
    (hz : T (p + 1 + N) (m + r - N) = 0) :
    iter T (N + 1) (m + 1) p r =
      iter T (N + 1) m (p + 1) r + iter T (N + 1) m p (r + 1) := by
  unfold iter
  rw [sum_choose_succ]
  have shift : (fun (i : ℕ) => T (p + (i + 1 : ℕ)) (m + 1 + r - (i + 1 : ℕ))) =
      fun (i : ℕ) => T (p + 1 + i) (m + r - i) := by
    funext i
    congr 1 <;> omega
  have shifted :
      (∑ i ∈ Finset.range N, Ring.choose m i • T (p + (i + 1 : ℕ)) (m + 1 + r - (i + 1 : ℕ))) =
        ∑ i ∈ Finset.range N, Ring.choose m i • T (p + 1 + i) (m + r - i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun x => Ring.choose m i • x) (congrFun shift i)
  rw [shifted, sum_shift_boundary (Ring.choose m) N hz]
  rw [add_comm]
  congr 1
  have unshift : (fun (i : ℕ) => T (p + i) (m + 1 + r - i)) =
      fun (i : ℕ) => T (p + i) (m + (r + 1) - i) := by
    funext i
    congr 1
    omega
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun x => Ring.choose m i • x) (congrFun unshift i)

private theorem forward_pascal (P : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ)
    (hz : P (m + p - N) (r + 1 + N) = 0) :
    forward P (N + 1) (m + 1) p r =
      forward P (N + 1) m (p + 1) r + forward P (N + 1) m p (r + 1) := by
  unfold forward
  rw [signedSum_succ]
  have unshift : (fun (i : ℕ) => P (m + 1 + p - i) (r + i)) =
      fun (i : ℕ) => P (m + (p + 1) - i) (r + i) := by
    funext i
    congr 1
    omega
  rw [unshift]
  have shift :
      (fun (i : ℕ) => P (m + 1 + p - (i + 1 : ℕ)) (r + (i + 1 : ℕ))) =
        fun (i : ℕ) => P (m + p - i) (r + 1 + i) := by
    funext i
    congr 1 <;> omega
  rw [shift]
  unfold signedSum
  rw [sum_shift_boundary _ N hz]

private theorem reverse_pascal (Q : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ)
    (hz : Q (p + r - N) (m + 1 + N) = 0) :
    reverse Q (N + 1) (m + 1) p r =
      reverse Q (N + 1) m (p + 1) r + reverse Q (N + 1) m p (r + 1) := by
  unfold reverse
  have unshift : (fun (i : ℕ) => Q (p + 1 + r - i) (m + i)) =
      fun (i : ℕ) => Q (p + (r + 1) - i) (m + i) := by
    funext i
    congr 1
    omega
  have shift :
      (fun (i : ℕ) => Q (p + (r + 1) - (i + 1 : ℕ)) (m + (i + 1 : ℕ))) =
        fun (i : ℕ) => Q (p + r - i) (m + 1 + i) := by
    funext i
    congr 1 <;> omega
  have A := signedSum_succ (fun (i : ℕ) => Q (p + (r + 1) - i) (m + i)) p N
  rw [shift] at A
  have bound : signedSum (fun (i : ℕ) => Q (p + r - i) (m + 1 + i)) p N =
      signedSum (fun (i : ℕ) => Q (p + r - i) (m + 1 + i)) p (N + 1) :=
    sum_shift_boundary _ N hz
  rw [bound] at A
  rw [unshift, Int.negOnePow_succ, Units.val_neg, neg_zsmul, A, smul_add]
  exact (neg_add_cancel_left _ _).symm

/-- Finite Jacobi coefficient with the three families in TauCeti's mode convention. -/
private def finiteDefect (T P Q : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ) : M :=
  iter T N m p r - (forward P N m p r - reverse Q N m p r)

/-- Signed Pascal identity for all three Jacobi families with
explicit boundary conditions for the shifted sums. -/
private theorem finiteDefect_pascal (T P Q : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ)
    (hT : T (p + 1 + N) (m + r - N) = 0)
    (hP : P (m + p - N) (r + 1 + N) = 0)
    (hQ : Q (p + r - N) (m + 1 + N) = 0) :
    finiteDefect T P Q (N + 1) (m + 1) p r =
      finiteDefect T P Q (N + 1) m (p + 1) r +
        finiteDefect T P Q (N + 1) m p (r + 1) := by
  unfold finiteDefect
  rw [iter_pascal _ _ _ _ _ hT, forward_pascal _ _ _ _ _ hP,
    reverse_pascal _ _ _ _ _ hQ]
  abel

/-- Jacobi defect with the finite-support sums and signs of the native weak-module axiom. -/
noncomputable def defect (T P Q : ℤ → ℤ → M) (m p r : ℤ) : M :=
  (∑ᶠ i : ℕ, Ring.choose m i • T (p + i) (m + r - i)) -
    ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose p i) •
      (P (m + p - i) (r + i) - (p.negOnePow : ℤ) • Q (p + r - i) (m + i))

private theorem defect_eq_finiteDefect (T P Q : ℤ → ℤ → M) (N : ℕ) (m p r : ℤ)
    (hT : ∀ (i : ℕ), N ≤ i → ∀ j, T (p + i) j = 0)
    (hP : ∀ (i : ℕ), N ≤ i → ∀ j, P j (r + i) = 0)
    (hQ : ∀ (i : ℕ), N ≤ i → ∀ j, Q j (m + i) = 0) :
    defect T P Q m p r = finiteDefect T P Q N m p r := by
  unfold defect finiteDefect iter forward reverse signedSum
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi => by simp [hT i hi])]
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi => by simp [hP i hi, hQ i hi])]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm ((-1 : ℤ) ^ i * Ring.choose p i) (p.negOnePow : ℤ)]

/-- True state and vector truncation suffice for the full, signed Pascal recurrence.
The first slot of `T` is the state iterate; the second slots of `P` and `Q`
are the modes applied directly to the fixed input vector. -/
theorem defect_pascal (T P Q : ℤ → ℤ → M)
    (hT : ∃ k : ℤ, ∀ i ≥ k, ∀ j, T i j = 0)
    (hP : ∃ k : ℤ, ∀ i ≥ k, ∀ j, P j i = 0)
    (hQ : ∃ k : ℤ, ∀ i ≥ k, ∀ j, Q j i = 0)
    (m p r : ℤ) :
    defect T P Q (m + 1) p r =
      defect T P Q m (p + 1) r + defect T P Q m p (r + 1) := by
  obtain ⟨t, ht⟩ := hT
  obtain ⟨f, hf⟩ := hP
  obtain ⟨q, hq⟩ := hQ
  let K := max (max (t - p) (f - r)) (q - m)
  let N := K.toNat
  have hKt : t - p ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hKf : f - r ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hKq : q - m ≤ K := le_max_right _ _
  have hKN : K ≤ (N : ℤ) := by dsimp [N]; omega
  have tzero (s : ℤ) (hs : p ≤ s) (i : ℕ) (hi : N ≤ i) (j : ℤ) :
      T (s + i) j = 0 := ht _ (by omega) j
  have pzero (s : ℤ) (hs : r ≤ s) (i : ℕ) (hi : N ≤ i) (j : ℤ) :
      P j (s + i) = 0 := hf _ (by omega) j
  have qzero (s : ℤ) (hs : m ≤ s) (i : ℕ) (hi : N ≤ i) (j : ℤ) :
      Q j (s + i) = 0 := hq _ (by omega) j
  rw [defect_eq_finiteDefect _ _ _ (N + 1) (m + 1) p r
    (fun i hi => tzero p le_rfl i (by omega))
    (fun i hi => pzero r le_rfl i (by omega))
    (fun i hi => qzero (m + 1) (by omega) i (by omega)),
    defect_eq_finiteDefect _ _ _ (N + 1) m (p + 1) r
    (fun i hi => tzero (p + 1) (by omega) i (by omega))
    (fun i hi => pzero r le_rfl i (by omega))
    (fun i hi => qzero m le_rfl i (by omega)),
    defect_eq_finiteDefect _ _ _ (N + 1) m p (r + 1)
    (fun i hi => tzero p le_rfl i (by omega))
    (fun i hi => pzero (r + 1) (by omega) i (by omega))
    (fun i hi => qzero m le_rfl i (by omega))]
  exact finiteDefect_pascal T P Q N m p r
    (tzero (p + 1) (by omega) N le_rfl _)
    (pzero (r + 1) (by omega) N le_rfl _)
    (qzero (m + 1) (by omega) N le_rfl _)

end TauCeti.FormalVertexAxioms.ModeQuotient

open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

/-- Absorption followed by signed Chu–Vandermonde for the iterate side of the
    Jacobi commutator. The inner state-mode index has been shifted by `j`. -/
private theorem covariantIterateCoefficient (m k : ℤ) (j h : ℕ) :
    (∑ uv ∈ Finset.antidiagonal h,
        Ring.choose m uv.1 * Ring.choose k (j + uv.2) * (Nat.choose (j + uv.2) j : ℤ)) =
      Ring.choose k j * Ring.choose (m + k - j) h := by
  calc
    _ = ∑ uv ∈ Finset.antidiagonal h,
        Ring.choose k j * (Ring.choose m uv.1 * Ring.choose (k - j) uv.2) := by
      apply Finset.sum_congr rfl
      intro uv _
      have hfac := Ring.choose_add_smul_choose (k - (j : ℤ)) uv.2 j
      rw [sub_add_cancel, nsmul_eq_mul, Nat.add_comm uv.2 j] at hfac
      calc
        _ = Ring.choose m uv.1 *
            ((Nat.choose (j + uv.2) j : ℤ) * Ring.choose k (j + uv.2)) := by ac_rfl
        _ = _ := by rw [hfac]; ac_rfl
    _ = _ := by
      rw [← Finset.mul_sum, ← Ring.add_choose_eq h (Commute.all _ _)]
      rw [show m + (k - (j : ℤ)) = m + k - (j : ℤ) by omega]

/-- Reindex the two finite iterate sums by their diagonal. The tail bound
is on the actual state-iterate vector, so entries beyond the diagonal cutoff vanish. -/
private theorem iterateDiagonalSum {M : Type*} [AddCommGroup M] (H : ℕ → M)
    (m k : ℤ) (j N : ℕ) (hH : ∀ h ≥ N, H h = 0) :
    (∑ i ∈ Finset.range N, ∑ s ∈ Finset.range N,
      (Ring.choose m i * Ring.choose k (j + s) * (Nat.choose (j + s) j : ℤ)) • H (i + s)) =
      ∑ h ∈ Finset.range N, (Ring.choose k j * Ring.choose (m + k - j) h) • H h := by
  let R := (Finset.range N) ×ˢ (Finset.range N)
  let total := fun uv : ℕ × ℕ => uv.1 + uv.2
  let w := fun uv : ℕ × ℕ =>
    Ring.choose m uv.1 * Ring.choose k (j + uv.2) * (Nat.choose (j + uv.2) j : ℤ)
  let f := fun uv : ℕ × ℕ => w uv • H (total uv)
  have hcut : (∑ uv ∈ R with total uv ∈ Finset.range N, f uv) = ∑ uv ∈ R, f uv := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro uv huv hnot
    have hz : N ≤ total uv := by
      by_contra! hc
      exact hnot (Finset.mem_filter.mpr ⟨huv, Finset.mem_range.mpr hc⟩)
    simp [f, hH _ hz]
  rw [← Finset.sum_product']
  change (∑ uv ∈ R, f uv) = _
  rw [← hcut, ← Finset.sum_fiberwise_eq_sum_filter R (Finset.range N) total f]
  apply Finset.sum_congr rfl
  intro h hh
  have hslice : R.filter (fun uv => total uv = h) = Finset.antidiagonal h := by
    ext uv
    simp only [R, total, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_antidiagonal]
    constructor
    · exact And.right
    · intro huv
      have hlt := Finset.mem_range.mp hh
      exact ⟨⟨by omega, by omega⟩, huv⟩
  rw [hslice]
  calc
    (∑ uv ∈ Finset.antidiagonal h, f uv) =
        ∑ uv ∈ Finset.antidiagonal h, w uv • H h := by
      apply Finset.sum_congr rfl
      intro uv huv
      simp only [f, total, Finset.mem_antidiagonal.mp huv]
    _ = _ := by
      rw [← Finset.sum_smul]
      exact congrArg (fun c : ℤ => c • H h) (covariantIterateCoefficient m k j h)

private theorem shifted_range_sum {M : Type*} [AddCommGroup M]
    (F : ℕ → M) (j T N : ℕ) (hb : j + N ≤ T)
    (hz : ∀ s ≥ N, F (j + s) = 0) :
    (∑ t ∈ Finset.range T with j ≤ t, F t) = ∑ s ∈ Finset.range N, F (j + s) := by
  calc
    _ = ∑ s ∈ Finset.range (T - j), F (j + s) := by
      symm
      refine Finset.sum_bij (fun s _ => j + s) ?_ ?_ ?_ ?_
      · intro s hs
        have hs' := Finset.mem_range.mp hs
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro a _ b _ he
        omega
      · intro t ht
        obtain ⟨ht₁, ht₂⟩ := Finset.mem_filter.mp ht
        have ht' := Finset.mem_range.mp ht₁
        exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s _
        rfl
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro s _ hs
      exact hz s (Nat.le_of_not_gt fun h => hs (Finset.mem_range.mpr h))

/-- Reorder the expanded state commutator and shift its outer mode index.
The larger outer cutoff covers every retained pair `(j, s)` with `t = j + s`. -/
private theorem triangularModeSum {M : Type*} [AddCommGroup M]
    (F : ℕ → ℕ → ℕ → M) (J T N : ℕ) (hJT : J + N ≤ T)
    (hF : ∀ j < J, ∀ i, ∀ s ≥ N, F j i (j + s) = 0) :
    (∑ i ∈ Finset.range N, ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J,
      if j ≤ t then F j i t else 0) =
      ∑ j ∈ Finset.range J, ∑ i ∈ Finset.range N, ∑ s ∈ Finset.range N, F j i (j + s) := by
  calc
    _ = ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range J, ∑ t ∈ Finset.range T,
        if j ≤ t then F j i t else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      exact shifted_range_sum (F j i) j T N (by omega) (hF j hj' i)

/-- The first input-state branch of iterate covariance, with all three
finite sums and their actual vector support. -/
private theorem firstStateIterate_covariant {M : Type*} [AddCommGroup M]
    (H : ℕ → ℕ → M) (m k : ℤ) (J T N : ℕ) (hJT : J + N ≤ T)
    (hH : ∀ j < J, ∀ h ≥ N, H j h = 0) :
    (∑ i ∈ Finset.range N, ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J,
      if j ≤ t then
        (Ring.choose m i * Ring.choose k t * (Nat.choose t j : ℤ)) • H j (i + (t - j))
      else 0) =
      ∑ j ∈ Finset.range J, ∑ h ∈ Finset.range N,
        (Ring.choose k j * Ring.choose (m + k - j) h) • H j h := by
  let F := fun j i t : ℕ =>
    (Ring.choose m i * Ring.choose k t * (Nat.choose t j : ℤ)) • H j (i + (t - j))
  have tail : ∀ j < J, ∀ i, ∀ s ≥ N, F j i (j + s) = 0 := by
    intro j hj i s hs
    have hn : N ≤ i + s := by omega
    simp [F, hH j hj (i + s) hn]
  change (∑ i ∈ Finset.range N, ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J,
    if j ≤ t then F j i t else 0) = _
  rw [triangularModeSum F J T N hJT tail]
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [F, Nat.add_sub_cancel_left] using
    iterateDiagonalSum (H j) m k j N (hH j (Finset.mem_range.mp hj))

/-- Finite sum of the state commutator on the first input. The cutoff
can come from the truncation of `c_j a`, independently of the outer index `t`. -/
private theorem capStateCommutator {V : Type*} [AddCommGroup V]
    (g : ℕ → V) (t J : ℕ) (hz : ∀ j ≥ J, g j = 0) :
    (∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • g j) =
      ∑ j ∈ Finset.range J, if j ≤ t then (Nat.choose t j : ℤ) • g j else 0 := by
  let f := fun j => if j ≤ t then (Nat.choose t j : ℤ) • g j else 0
  have eq : (∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • g j) =
      ∑ j ∈ Finset.range (t + 1), f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ t := by have := Finset.mem_range.mp hj; omega
    simp [f, h]
  rw [eq]
  by_cases h : t + 1 ≤ J
  · apply Finset.sum_subset (Finset.range_mono h)
    intro j _ hnot
    have hj : ¬ j ≤ t := by
      intro hle
      exact hnot (Finset.mem_range.mpr (by omega))
    simp [f, hj]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hnot
    have hj : J ≤ j := by
      by_contra! hc
      exact hnot (Finset.mem_range.mpr hc)
    simp [hz _ hj]

section

variable {V M : Type*} [AddCommGroup V] [AddCommGroup M]

/-- The finite iterate side in TauCeti's signed mode convention. -/
private def iterateSide (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (N : ℕ) (m p r : ℤ) (x : M) : M :=
  ∑ i ∈ Finset.range N, Ring.choose m i • R (m + r - i) (S a (p + i) b) x

/-- Both input-state branches of the iterate covariance, after applying the
outer mode commutator and the state-mode commutator with finite cutoffs. -/
private theorem iterateSide_covariant
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (C : M →+ M) (a b c : V) (x : M) (m p r k : ℤ)
    (J T N : ℕ) (hJT : J + N ≤ T)
    (hOuter : ∀ i : ℕ, i < N →
      C (R (m + r - i) (S a (p + i) b) x) - R (m + r - i) (S a (p + i) b) (C x) =
        ∑ t ∈ Finset.range T, Ring.choose k t •
          R (m + r - i + k - t) (S c t (S a (p + i) b)) x)
    (hState : ∀ i t : ℕ, i < N → t < T →
      S c t (S a (p + i) b) =
        S a (p + i) (S c t b) +
          ∑ j ∈ Finset.range J, if j ≤ t then
            (Nat.choose t j : ℤ) • S (S c j a) (p + ((i + (t - j) : ℕ) : ℤ)) b
          else 0)
    (hTail : ∀ j : ℕ, j < J → ∀ h : ℕ, N ≤ h →
      S (S c j a) (p + h) b = 0) :
    C (iterateSide R S a b N m p r x) - iterateSide R S a b N m p r (C x) =
      (∑ j ∈ Finset.range J, Ring.choose k j •
        iterateSide R S (S c j a) b N (m + k - j) p r x) +
      ∑ t ∈ Finset.range T, Ring.choose k t •
        iterateSide R S a (S c t b) N m p (r + k - t) x := by
  let H := fun j h : ℕ =>
    R (m + k - j + r - h) (S (S c j a) (p + h) b) x
  let A := fun i t j : ℕ =>
    if j ≤ t then
      (Ring.choose m i * Ring.choose k t * (Nat.choose t j : ℤ)) • H j (i + (t - j))
    else 0
  let B := fun i t : ℕ =>
    (Ring.choose m i * Ring.choose k t) •
      R (m + (r + k - t) - i) (S a (p + i) (S c t b)) x
  have expand :
      C (iterateSide R S a b N m p r x) - iterateSide R S a b N m p r (C x) =
        ∑ i ∈ Finset.range N, ∑ t ∈ Finset.range T, ((∑ j ∈ Finset.range J, A i t j) + B i t) := by
    unfold iterateSide
    simp only [map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hOuter i (Finset.mem_range.mp hi), Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hState i t (Finset.mem_range.mp hi) (Finset.mem_range.mp ht), map_add]
    simp only [add_apply, smul_add, smul_smul]
    rw [add_comm, map_sum]
    have eval_sum (f : ℕ → M →+ M) :
        (∑ j ∈ Finset.range J, f j) x = ∑ j ∈ Finset.range J, f j x :=
      map_sum (AddMonoidHom.eval x) f (Finset.range J)
    rw [eval_sum, Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ≤ t
      · simp only [hj, ite_true, A, H, map_zsmul, smul_apply, smul_smul]
        have ha : m + r - (i : ℤ) + k - t = m + k - j + r - ((i + (t - j) : ℕ) : ℤ) := by
          omega
        rw [ha]
      · simp [A, hj]
    · have ha : m + r - (i : ℤ) + k - t = m + (r + k - t) - (i : ℤ) := by omega
      simp only [B, ha]
  rw [expand]
  simp only [Finset.sum_add_distrib]
  congr 1
  · have hA := firstStateIterate_covariant H m k J T N hJT
      (fun j hj h hh => by simp [H, hTail j hj h hh])
    rw [show (∑ i ∈ Finset.range N, ∑ t ∈ Finset.range T, ∑ j ∈ Finset.range J, A i t j) =
      ∑ j ∈ Finset.range J, ∑ h ∈ Finset.range N,
        (Ring.choose k j * Ring.choose (m + k - j) h) • H j h from hA]
    unfold iterateSide
    simp only [Finset.smul_sum, smul_smul, H]
  · rw [Finset.sum_comm]
    unfold iterateSide
    simp only [Finset.smul_sum, smul_smul, B, mul_comm]

private theorem finite_common_tail {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ j ∈ s, ∃ N, ∀ i ≥ N, P j i) :
    ∃ N, ∀ j ∈ s, ∀ i ≥ N, P j i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨Na, hNa⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨Ns, hNs⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨max Na Ns, ?_⟩
    intro j hj i hi
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hNa i ((le_max_left _ _).trans hi)
    · exact hNs j hj i ((le_max_right _ _).trans hi)

/-- The iterate sum in the native signed Jacobi convention. -/
noncomputable def iterateFinsum (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (m p r : ℤ) (x : M) : M :=
  ∑ᶠ i : ℕ, Ring.choose m i • R (m + r - i) (S a (p + i) b) x

private theorem cut_iterateFinsum (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (N : ℕ) (m p r : ℤ) (x : M)
    (h : ∀ (i : ℕ), N ≤ i → S a (p + i) b = 0) :
    iterateFinsum R S a b m p r x = iterateSide R S a b N m p r x :=
  TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi => by simp [h i hi])

private theorem iterateFinsum_zero_left (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (b : V) (m p r : ℤ) (x : M) (h : ∀ n, S 0 n b = 0) :
    iterateFinsum R S 0 b m p r x = 0 := by
  simp [iterateFinsum, h]

private theorem iterateFinsum_zero_right (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a : V) (m p r : ℤ) (x : M) (h : ∀ n, S a n 0 = 0) :
    iterateFinsum R S a 0 m p r x = 0 := by
  simp [iterateFinsum, h]

private theorem stateCommutator_cutoff (S : V → ℤ → V → V) (a b c : V)
    (p : ℤ) (J : ℕ) (hZero : ∀ v n, S 0 n v = 0)
    (ha : ∀ j : ℕ, J ≤ j → S c j a = 0)
    (hState : ∀ (t : ℕ) (n : ℤ), S c t (S a n b) =
      S a n (S c t b) +
        ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • S (S c j a) ((t : ℤ) + n - j) b)
    (i t : ℕ) :
    S c t (S a (p + i) b) =
      S a (p + i) (S c t b) +
        ∑ j ∈ Finset.range J, if j ≤ t then
          (Nat.choose t j : ℤ) • S (S c j a) (p + ((i + (t - j) : ℕ) : ℤ)) b
        else 0 := by
  rw [hState]
  rw [capStateCommutator (fun j => S (S c j a) ((t : ℤ) + (p + i) - j) b) t J
    (fun j hj => by simp [ha j hj, hZero])]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ≤ t
  · simp only [hj, ite_true]
    have hindex : (t : ℤ) + (p + i) - j = p + ((i + (t - j) : ℕ) : ℤ) := by omega
    rw [hindex]
  · simp [hj]

/-- The two-branch covariance of the iterate sum on genuinely truncated states.
The outer commutator and the commutator on the state space are the input identities. -/
private theorem iterateFinsum_covariant
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (C : M →+ M) (a b c : V) (x : M) (m p r k : ℤ)
    (hTr : ∀ u v n, ∃ N : ℕ, ∀ i ≥ N, S u (n + (i : ℤ)) v = 0)
    (hZeroL : ∀ v n, S 0 n v = 0)
    (hZeroR : ∀ u n, S u n 0 = 0)
    (J : ℕ) (za : ∀ j : ℕ, J ≤ j → S c j a = 0)
    (zb : ∀ j : ℕ, J ≤ j → S c j b = 0)
    (hOuter : ∀ u n, C (R n u x) - R n u (C x) =
      ∑ᶠ t : ℕ, Ring.choose k t • R (n + k - t) (S c t u) x)
    (hState : ∀ (t : ℕ) (n : ℤ), S c t (S a n b) =
      S a n (S c t b) +
        ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • S (S c j a) ((t : ℤ) + n - j) b) :
    C (iterateFinsum R S a b m p r x) - iterateFinsum R S a b m p r (C x) =
      ∑ j ∈ Finset.range J, Ring.choose k j •
        (iterateFinsum R S (S c j a) b (m + k - j) p r x +
          iterateFinsum R S a (S c j b) m p (r + k - j) x) := by
  obtain ⟨N0, h0⟩ := hTr a b p
  obtain ⟨N1, h1⟩ := finite_common_tail (Finset.range J)
    (fun j i => S (S c j a) (p + i) b = 0) (fun j _ => hTr (S c j a) b p)
  obtain ⟨N2, h2⟩ := finite_common_tail (Finset.range J)
    (fun j i => S a (p + i) (S c j b) = 0) (fun j _ => hTr a (S c j b) p)
  let N := max N0 (max N1 N2)
  have tail0 (i : ℕ) (hi : N ≤ i) : S a (p + i) b = 0 := h0 i (by omega)
  have tail1 (j : ℕ) (hj : j < J) (i : ℕ) (hi : N ≤ i) :
      S (S c j a) (p + i) b = 0 := h1 j (Finset.mem_range.mpr hj) i (by omega)
  have tail2 (j : ℕ) (i : ℕ) (hi : N ≤ i) : S a (p + i) (S c j b) = 0 := by
    by_cases hj : j < J
    · exact h2 j (Finset.mem_range.mpr hj) i (by omega)
    · rw [zb j (by omega), hZeroR]
  obtain ⟨T0, hT0⟩ := finite_common_tail (Finset.range N)
    (fun i t => S c t (S a (p + i) b) = 0)
    (fun i _ => by simpa using hTr c (S a (p + i) b) 0)
  let T := max T0 (J + N)
  have outer (i : ℕ) (hi : i < N) :
      C (R (m + r - i) (S a (p + i) b) x) - R (m + r - i) (S a (p + i) b) (C x) =
        ∑ t ∈ Finset.range T, Ring.choose k t •
          R (m + r - i + k - t) (S c t (S a (p + i) b)) x := by
    rw [hOuter]
    apply TauCeti.finsum_eq_sum_range_of_forall_eq_zero
    intro t ht
    simp [hT0 i (Finset.mem_range.mpr hi) t (by omega : T0 ≤ t)]
  rw [cut_iterateFinsum R S a b N m p r x tail0,
    cut_iterateFinsum R S a b N m p r (C x) tail0]
  rw [iterateSide_covariant R S C a b c x m p r k J T N (le_max_right _ _) outer
    (fun i t _ _ => stateCommutator_cutoff S a b c p J hZeroL za hState i t) tail1]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [cut_iterateFinsum R S (S c j a) b N _ p r x (tail1 j (Finset.mem_range.mp hj))]
  · calc
      _ = ∑ t ∈ Finset.range T, Ring.choose k t •
          iterateFinsum R S a (S c t b) m p (r + k - t) x := by
        apply Finset.sum_congr rfl
        intro t _
        rw [cut_iterateFinsum R S a (S c t b) N m p _ x (tail2 t)]
      _ = _ := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro t _ hj
        have ht : J ≤ t := by
          by_contra! h
          exact hj (Finset.mem_range.mpr h)
        rw [zb t ht, iterateFinsum_zero_right R S a m p _ x (hZeroR a), smul_zero]

end


end TauCeti.FormalVertexAxioms.ModeQuotient

open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {M : Type*} [AddCommGroup M]

private theorem composition_commutator
    (C A B : M →+ M) (x : M) :
    C (A (B x)) - A (B (C x)) =
      (C (A (B x)) - A (C (B x))) + A (C (B x) - B (C x)) := by
  rw [map_sub]
  abel

private def pairSum (A B : ℤ → M →+ M) (w : ℕ → ℤ)
    (u v : ℕ → ℤ) (N : ℕ) (x : M) : M :=
  ∑ i ∈ Finset.range N, w i • A (u i) (B (v i) x)

/-- Covariance of a product of two modes over a finite coefficient range.
The same argument applies to either order of the two input states. -/
private theorem pairSum_covariant
    (C : M →+ M) (A B : ℤ → M →+ M) (A' B' : ℕ → ℤ → M →+ M)
    (k : ℤ) (K : ℕ)
    (hA : ∀ n y, C (A n y) - A n (C y) =
      ∑ j ∈ Finset.range K, Ring.choose k j • A' j (n + k - j) y)
    (hB : ∀ n y, C (B n y) - B n (C y) =
      ∑ j ∈ Finset.range K, Ring.choose k j • B' j (n + k - j) y)
    (w : ℕ → ℤ) (u v : ℕ → ℤ) (N : ℕ) (x : M) :
    C (pairSum A B w u v N x) - pairSum A B w u v N (C x) =
      ∑ j ∈ Finset.range K, Ring.choose k j •
        (pairSum (A' j) B w (fun i => u i + k - j) v N x +
          pairSum A (B' j) w u (fun i => v i + k - j) N x) := by
  unfold pairSum
  simp only [map_sum, map_zsmul, ← Finset.sum_sub_distrib, ← smul_sub]
  simp_rw [composition_commutator C, hA, hB, map_sum, map_zsmul]
  simp_rw [← Finset.sum_add_distrib, ← smul_add]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

/-- The positive-order sum minus the native signed reverse-order sum. -/
private def compositionSide (A B : ℤ → M →+ M) (N : ℕ) (m p r : ℤ) (x : M) : M :=
  let w := fun i : ℕ => (-1 : ℤ) ^ i * Ring.choose p i
  pairSum A B w (fun i => m + p - i) (fun i => r + i) N x -
    (p.negOnePow : ℤ) • pairSum B A w (fun i => p + r - i) (fun i => m + i) N x

/-- Both composition branches of the signed Jacobi coefficient transform
with the same two input-state shifts under a mode commutator. -/
private theorem compositionSide_covariant
    (C : M →+ M) (A B : ℤ → M →+ M) (A' B' : ℕ → ℤ → M →+ M)
    (k : ℤ) (K : ℕ)
    (hA : ∀ n y, C (A n y) - A n (C y) =
      ∑ j ∈ Finset.range K, Ring.choose k j • A' j (n + k - j) y)
    (hB : ∀ n y, C (B n y) - B n (C y) =
      ∑ j ∈ Finset.range K, Ring.choose k j • B' j (n + k - j) y)
    (N : ℕ) (m p r : ℤ) (x : M) :
    C (compositionSide A B N m p r x) - compositionSide A B N m p r (C x) =
      ∑ j ∈ Finset.range K, Ring.choose k j •
        (compositionSide (A' j) B N (m + k - j) p r x +
          compositionSide A (B' j) N m p (r + k - j) x) := by
  let w := fun i : ℕ => (-1 : ℤ) ^ i * Ring.choose p i
  let s := (p.negOnePow : ℤ)
  unfold compositionSide
  simp only [map_sub, map_zsmul]
  rw [show C (pairSum A B w (fun i => m + p - i) (fun i => r + i) N x) -
      s • C (pairSum B A w (fun i => p + r - i) (fun i => m + i) N x) -
        (pairSum A B w (fun i => m + p - i) (fun i => r + i) N (C x) -
          s • pairSum B A w (fun i => p + r - i) (fun i => m + i) N (C x)) =
      (C (pairSum A B w (fun i => m + p - i) (fun i => r + i) N x) -
        pairSum A B w (fun i => m + p - i) (fun i => r + i) N (C x)) -
        s • (C (pairSum B A w (fun i => p + r - i) (fun i => m + i) N x) -
          pairSum B A w (fun i => p + r - i) (fun i => m + i) N (C x)) by
    rw [smul_sub]
    abel]
  rw [pairSum_covariant C A B A' B' k K hA hB w _ _ N x,
    pairSum_covariant C B A B' A' k K hB hA w _ _ N x]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hm : (fun (i : ℕ) => m + p - i + k - j) =
      fun (i : ℕ) => m + k - j + p - i := by
    funext i
    omega
  have hr : (fun (i : ℕ) => r + i + k - j) =
      fun (i : ℕ) => r + k - j + i := by
    funext i
    omega
  have hmr : (fun (i : ℕ) => m + i + k - j) =
      fun (i : ℕ) => m + k - j + i := by
    funext i
    omega
  have hpr : (fun (i : ℕ) => p + r - i + k - j) =
      fun (i : ℕ) => p + (r + k - j) - i := by
    funext i
    omega
  rw [hm, hr, hmr, hpr, smul_comm s (Ring.choose k j), ← smul_sub]
  congr 1
  rw [smul_add]
  abel


end TauCeti.FormalVertexAxioms.ModeQuotient

open scoped BigOperators

namespace TauCeti.FormalVertexAxioms.ModeQuotient

variable {V M : Type*} [AddCommGroup V] [AddCommGroup M]

/-- The composition side uses the single signed summand of WeakModule.jacobi. -/
noncomputable def compositionFinsum (A B : ℤ → M →+ M)
    (m p r : ℤ) (x : M) : M :=
  ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose p i) •
    (A (m + p - i) (B (r + i) x) -
      (p.negOnePow : ℤ) • B (p + r - i) (A (m + i) x))

private theorem cut_compositionFinsum (A B : ℤ → M →+ M)
    (N : ℕ) (m p r : ℤ) (x : M)
    (hA : ∀ (i : ℕ), N ≤ i → A (m + i) x = 0)
    (hB : ∀ (i : ℕ), N ≤ i → B (r + i) x = 0) :
    compositionFinsum A B m p r x = compositionSide A B N m p r x := by
  unfold compositionFinsum compositionSide pairSum
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := N) (fun i hi => by simp [hA i hi, hB i hi])]
  simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

private theorem compositionFinsum_zero_left (B : ℤ → M →+ M)
    (m p r : ℤ) (x : M) : compositionFinsum (fun _ => 0) B m p r x = 0 := by
  simp [compositionFinsum]

private theorem compositionFinsum_zero_right (A : ℤ → M →+ M)
    (m p r : ℤ) (x : M) : compositionFinsum A (fun _ => 0) m p r x = 0 := by
  simp [compositionFinsum]

/-- The two ordered products have a common finite range by vectorwise lower truncation. -/
private theorem compositionFinsum_covariant (R : ℤ → V →+ (M →+ M))
    (S : V → ℤ → V → V) (C : M →+ M) (a b c : V)
    (x : M) (m p r k : ℤ)
    (hTr : ∀ u y n, ∃ N : ℕ, ∀ i ≥ N, R (n + (i : ℤ)) u y = 0)
    (J : ℕ) (ha : ∀ j : ℕ, J ≤ j → S c j a = 0)
    (hb : ∀ j : ℕ, J ≤ j → S c j b = 0)
    (hOuter : ∀ u n y, C (R n u y) - R n u (C y) =
      ∑ᶠ j : ℕ, Ring.choose k j • R (n + k - j) (S c j u) y) :
    C (compositionFinsum (fun n => R n a) (fun n => R n b) m p r x) -
      compositionFinsum (fun n => R n a) (fun n => R n b) m p r (C x) =
    ∑ j ∈ Finset.range J, Ring.choose k j •
      (compositionFinsum (fun n => R n (S c j a)) (fun n => R n b) (m + k - j) p r x +
        compositionFinsum (fun n => R n a) (fun n => R n (S c j b)) m p (r + k - j) x) := by
  obtain ⟨Na, hNa⟩ := hTr a x m
  obtain ⟨Nb, hNb⟩ := hTr b x r
  obtain ⟨Nca, hNca⟩ := hTr a (C x) m
  obtain ⟨Ncb, hNcb⟩ := hTr b (C x) r
  obtain ⟨Nsa, hNsa⟩ := finite_common_tail (Finset.range J)
    (fun j i => R (m + k - (j : ℕ) + (i : ℤ)) (S c j a) x = 0)
    (fun j _ => hTr (S c j a) x (m + k - j))
  obtain ⟨Nsb, hNsb⟩ := finite_common_tail (Finset.range J)
    (fun j i => R (r + k - (j : ℕ) + (i : ℤ)) (S c j b) x = 0)
    (fun j _ => hTr (S c j b) x (r + k - j))
  let N := max (max (max Na Nb) (max Nca Ncb)) (max Nsa Nsb)
  have xa (i : ℕ) (hi : N ≤ i) := hNa i (by dsimp [N] at hi; omega)
  have xb (i : ℕ) (hi : N ≤ i) := hNb i (by dsimp [N] at hi; omega)
  have ca (i : ℕ) (hi : N ≤ i) := hNca i (by dsimp [N] at hi; omega)
  have cb (i : ℕ) (hi : N ≤ i) := hNcb i (by dsimp [N] at hi; omega)
  have outer (u : V) (hu : ∀ j : ℕ, J ≤ j → S c j u = 0) (n : ℤ) (y : M) :
      C (R n u y) - R n u (C y) =
        ∑ j ∈ Finset.range J, Ring.choose k j • R (n + k - j) (S c j u) y := by
    rw [hOuter, TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := J) (fun j hj => by simp [hu j hj])]
  rw [cut_compositionFinsum _ _ N _ _ _ _ xa xb,
    cut_compositionFinsum _ _ N _ _ _ _ ca cb]
  rw [compositionSide_covariant C (fun n => R n a) (fun n => R n b)
    (fun j n => R n (S c j a)) (fun j n => R n (S c j b))
    k J (outer a ha) (outer b hb)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [cut_compositionFinsum _ _ N _ _ _ _
      (fun i hi => hNsa j hj i (by dsimp [N] at hi; omega)) xb,
    cut_compositionFinsum _ _ N _ _ _ _ xa
      (fun i hi => hNsb j hj i (by dsimp [N] at hi; omega))]

/-- The full defect in the two-finsum convention of the native module Jacobi identity. -/
noncomputable def signedJacobiDefect (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (m p r : ℤ) (x : M) : M :=
  iterateFinsum R S a b m p r x -
    compositionFinsum (fun n => R n a) (fun n => R n b) m p r x

-- Membership in a stable span can now be reduced to the two shifted input-state families.
theorem signedJacobiDefect_covariant (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (C : M →+ M) (a b c : V) (x : M) (m p r k : ℤ)
    (hStateTr : ∀ u v n, ∃ N : ℕ, ∀ i ≥ N, S u (n + (i : ℤ)) v = 0)
    (hVectorTr : ∀ u y n, ∃ N : ℕ, ∀ i ≥ N, R (n + (i : ℤ)) u y = 0)
    (hZeroL : ∀ v n, S 0 n v = 0) (hZeroR : ∀ u n, S u n 0 = 0)
    (hOuter : ∀ u n y, C (R n u y) - R n u (C y) =
      ∑ᶠ j : ℕ, Ring.choose k j • R (n + k - j) (S c j u) y)
    (hState : ∀ (t : ℕ) (n : ℤ), S c t (S a n b) =
      S a n (S c t b) +
        ∑ j ∈ Finset.range (t + 1), (Nat.choose t j : ℤ) • S (S c j a) ((t : ℤ) + n - j) b)
    (J : ℕ) (ha : ∀ j : ℕ, J ≤ j → S c j a = 0)
    (hb : ∀ j : ℕ, J ≤ j → S c j b = 0) :
    C (signedJacobiDefect R S a b m p r x) - signedJacobiDefect R S a b m p r (C x) =
      ∑ j ∈ Finset.range J, Ring.choose k j •
        (signedJacobiDefect R S (S c j a) b (m + k - j) p r x +
          signedJacobiDefect R S a (S c j b) m p (r + k - j) x) := by
  let I := iterateFinsum R S a b m p r
  let P := compositionFinsum (fun n => R n a) (fun n => R n b) m p r
  have hIter := iterateFinsum_covariant R S C a b c x m p r k hStateTr hZeroL hZeroR J ha hb
    (fun u n => hOuter u n x) hState
  have hComp := compositionFinsum_covariant R S C a b c x m p r k hVectorTr J ha hb hOuter
  calc
    _ = (C (I x) - I (C x)) - (C (P x) - P (C x)) := by
      change C (I x - P x) - (I (C x) - P (C x)) = _
      rw [map_sub]
      abel
    _ = _ := by
      dsimp only [I, P]
      rw [hIter, hComp, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← smul_sub]
      congr 1
      unfold signedJacobiDefect
      abel


/-- The covariance and Pascal statements use the very same defect. -/
theorem signedJacobiDefect_eq_defect
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (m p r : ℤ) (x : M) :
    signedJacobiDefect R S a b m p r x =
      defect (fun i j => R j (S a i b) x)
        (fun i j => R i a (R j b x)) (fun i j => R i b (R j a x)) m p r := rfl

/-- At pole zero, Jacobi is exactly the mode commutator. -/
theorem signedJacobiDefect_zeroPole
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (m r : ℤ) (x : M)
    (h : R m a (R r b x) - R r b (R m a x) =
      ∑ᶠ j : ℕ, Ring.choose m j • R (r + m - j) (S a j b) x) :
    signedJacobiDefect R S a b m 0 r x = 0 := by
  have hp : compositionFinsum (fun n => R n a) (fun n => R n b) m 0 r x =
      R m a (R r b x) - R r b (R m a x) := by
    unfold compositionFinsum
    rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 1) (fun i hi => by simp [Ring.choose_zero_pos ℤ (by omega : 0 < i)])]
    simp
  rw [signedJacobiDefect, hp, h]
  simp [iterateFinsum, add_comm m r]

/-- If the bottom high-mode cutoff kills the reverse product,
the DLM weak-associativity coefficient is the negative of the defect. -/
theorem signedJacobiDefect_at_bottom
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (K p r : ℤ) (x : M) (h : ∀ i : ℕ, R (K + i) a x = 0) :
    (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose p i) • R (K + p - i) a (R (r + i) b x)) -
      iterateFinsum R S a b K p r x = -signedJacobiDefect R S a b K p r x := by
  simp [signedJacobiDefect, compositionFinsum, h, neg_sub]

/-- Additivity of the signed defect in its module input follows from the
actual state cutoff and the two vector cutoffs for each input. -/
theorem signedJacobiDefect_add
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V)
    (a b : V) (m p r : ℤ) (x y : M)
    (hStateTr : ∃ N : ℕ, ∀ i ≥ N, S a (p + (i : ℤ)) b = 0)
    (hVectorTr : ∀ u z n, ∃ N : ℕ, ∀ i ≥ N, R (n + (i : ℤ)) u z = 0) :
    signedJacobiDefect R S a b m p r (x + y) =
      signedJacobiDefect R S a b m p r x + signedJacobiDefect R S a b m p r y := by
  obtain ⟨T, hT⟩ := hStateTr
  obtain ⟨Ax, hAx⟩ := hVectorTr a x m
  obtain ⟨Ay, hAy⟩ := hVectorTr a y m
  obtain ⟨Bx, hBx⟩ := hVectorTr b x r
  obtain ⟨By, hBy⟩ := hVectorTr b y r
  let N := max (max Ax Ay) (max Bx By)
  have xa (i : ℕ) (hi : N ≤ i) := hAx i (by dsimp [N] at hi; omega)
  have ya (i : ℕ) (hi : N ≤ i) := hAy i (by dsimp [N] at hi; omega)
  have xb (i : ℕ) (hi : N ≤ i) := hBx i (by dsimp [N] at hi; omega)
  have yb (i : ℕ) (hi : N ≤ i) := hBy i (by dsimp [N] at hi; omega)
  have hI (z : M) : iterateFinsum R S a b m p r z =
      ∑ i ∈ Finset.range T, Ring.choose m i • R (m + r - i) (S a (p + i) b) z := by
    exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := T) (fun i hi => by simp [hT i hi])
  unfold signedJacobiDefect
  rw [hI, hI, hI, cut_compositionFinsum _ _ N _ _ _ _
      (fun i hi => by simp [xa i hi, ya i hi]) (fun i hi => by simp [xb i hi, yb i hi]),
    cut_compositionFinsum _ _ N _ _ _ _ xa xb, cut_compositionFinsum _ _ N _ _ _ _ ya yb]
  simp only [compositionSide, pairSum, map_add, smul_add, Finset.sum_add_distrib]
  abel


/-- The signed defect is natural under a map intertwining the raw modes.
Only source cutoffs are needed to transport both finite sums. -/
theorem signedJacobiDefect_map {M' : Type*} [AddCommGroup M']
    (R : ℤ → V →+ (M →+ M)) (R' : ℤ → V →+ (M' →+ M'))
    (S : V → ℤ → V → V) (f : M →+ M')
    (hmap : ∀ n u z, f (R n u z) = R' n u (f z))
    (a b : V) (m p r : ℤ) (x : M)
    (hStateTr : ∃ N : ℕ, ∀ i ≥ N, S a (p + (i : ℤ)) b = 0)
    (hVectorTr : ∀ u z n, ∃ N : ℕ, ∀ i ≥ N, R (n + (i : ℤ)) u z = 0) :
    f (signedJacobiDefect R S a b m p r x) =
      signedJacobiDefect R' S a b m p r (f x) := by
  obtain ⟨T, hT⟩ := hStateTr
  obtain ⟨Na, ha⟩ := hVectorTr a x m
  obtain ⟨Nb, hb⟩ := hVectorTr b x r
  let N := max Na Nb
  have xa (i : ℕ) (hi : N ≤ i) := ha i ((le_max_left _ _).trans hi)
  have xb (i : ℕ) (hi : N ≤ i) := hb i ((le_max_right _ _).trans hi)
  have hI : iterateFinsum R S a b m p r x =
      ∑ i ∈ Finset.range T, Ring.choose m i • R (m + r - i) (S a (p + i) b) x :=
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := T) (fun i hi => by simp [hT i hi])
  have hI' : iterateFinsum R' S a b m p r (f x) =
      ∑ i ∈ Finset.range T, Ring.choose m i • R' (m + r - i) (S a (p + i) b) (f x) :=
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := T) (fun i hi => by simp [hT i hi])
  unfold signedJacobiDefect
  rw [hI, hI', cut_compositionFinsum _ _ N _ _ _ _ xa xb,
    cut_compositionFinsum _ _ N _ _ _ _
      (fun i hi => by rw [← hmap, xa i hi, map_zero])
      (fun i hi => by rw [← hmap, xb i hi, map_zero])]
  simp only [compositionSide, pairSum, map_sub, map_sum, map_zsmul, hmap]

/-- All scalar actions commuting with the raw modes commute with the defect. -/
theorem signedJacobiDefect_smul {K : Type*} [DistribSMul K M]
    (R : ℤ → V →+ (M →+ M)) (S : V → ℤ → V → V) (s : K)
    (hsmul : ∀ n u z, R n u (s • z) = s • R n u z)
    (a b : V) (m p r : ℤ) (x : M)
    (hStateTr : ∃ N : ℕ, ∀ i ≥ N, S a (p + (i : ℤ)) b = 0)
    (hVectorTr : ∀ u z n, ∃ N : ℕ, ∀ i ≥ N, R (n + (i : ℤ)) u z = 0) :
    signedJacobiDefect R S a b m p r (s • x) =
      s • signedJacobiDefect R S a b m p r x :=
  (signedJacobiDefect_map R R S (DistribSMul.toAddMonoidHom M s)
    (fun n u z => (hsmul n u z).symm) a b m p r x hStateTr hVectorTr).symm


end TauCeti.FormalVertexAxioms.ModeQuotient
