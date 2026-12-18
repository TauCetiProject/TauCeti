/-
Copyright (c) 2026 Fedor K. Popov and Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Jin-Cheng Guu
-/
module

public import Mathlib.Algebra.FiniteSupport.Basic
public import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Vertex.FormalDistribution
public import TauCeti.RingTheory.Binomial.PascalSum

/-!
# Substitution `z ↦ z + w` in formal distributions

The coefficient convention is that `c p q` multiplies `z^(-p-1) w^(-q-1)`.
The coefficient of `z^(-p-1) w^(-q-1)` in `c(z+w, w)`, expanded in
nonnegative powers of `w`, is `∑ᶠ k, (-1)^k * choose p k • c (p-k) (q+k)`.
The definition is total, but its additive and shift laws retain finite-support
hypotheses along the relevant antidiagonal. No additive map on unrestricted
coefficient families is asserted. These laws turn multiplication by `(z-w)^N`
into coefficient shifts, for change-of-variables arguments in formal locality.

The substitution coefficient formula (`VOA.subst`) and all-power multiplicativity
(`VOA.subst_mulBySubPow`) follow Fedor
K. Popov’s formalization in [Lean_VOA Substitution]
(https://github.com/jcguu95/Lean_VOA/blob/72b113f91d3cf4a9e9ea24ea5ab9a711db2a36a1/VOA/Maintained/Foundations/Foundations/Substitution.lean),
with its IteratedLaurent, Locality, FormalCalculus and FormalSeries dependencies.
We deeply thank Fedor K. Popov for this formalization and Leonardo Rastelli for
the underlying mathematics.
-/

public section

noncomputable section

namespace TauCeti.FormalDistribution

variable {M : Type*}

section AdditiveGroup

variable [AddCommGroup M]

/-- Substitution of the first variable by the sum of the two variables. -/
def substitute (c : FormalDistribution M) : FormalDistribution M :=
  fun p q ↦ ∑ᶠ k : ℕ, ((-1 : ℤ) ^ k * Ring.choose p k) • c (p - k) (q + k)

/-- The coefficient formula for substitution, including negative integer indices. -/
@[simp]
theorem substitute_apply (c : FormalDistribution M) (p q : ℤ) :
    substitute c p q =
      ∑ᶠ k : ℕ, ((-1 : ℤ) ^ k * Ring.choose p k) • c (p - k) (q + k) := (rfl)

/-- Substitution is additive at coefficients where both weighted sums are finite. -/
theorem substitute_add (c d : FormalDistribution M) (p q : ℤ)
    (hc : Function.HasFiniteSupport
      (fun k : ℕ ↦ ((-1 : ℤ) ^ k * Ring.choose p k) • c (p - k) (q + k)))
    (hd : Function.HasFiniteSupport
      (fun k : ℕ ↦ ((-1 : ℤ) ^ k * Ring.choose p k) • d (p - k) (q + k))) :
    substitute (c + d) p q = substitute c p q + substitute d p q := by
  simp only [substitute, Pi.add_apply, smul_add]
  exact finsum_add_distrib hc hd

end AdditiveGroup

section ZeroSupport

variable [Zero M]

/-- A vanishing tail on the relevant antidiagonal gives finite support. -/
theorem hasFiniteSupport_antidiagonal_of_tail (c : FormalDistribution M) (p q B : ℤ)
    (hc : ∀ n : ℤ, B ≤ n → c (p + q - n) n = 0) :
    Function.HasFiniteSupport (fun k : ℕ ↦ c (p - k) (q + k)) := by
  apply TauCeti.hasFiniteSupport_of_forall_eq_zero (B - q).toNat
  intro k hk
  have hindex : p - (k : ℤ) = p + q - (q + k) := by omega
  rw [hindex]
  exact hc _ (by omega)

end ZeroSupport

section AdditiveGroupShift

variable [AddCommGroup M]

/-- One multiplication by the variable difference becomes a shift after substitution. -/
theorem substitute_mulSub (c : FormalDistribution M) (p q : ℤ)
    (hc : Function.HasFiniteSupport (fun k : ℕ ↦ c (p + 1 - k) (q + k))) :
    substitute (mulSub c) p q = substitute c (p + 1) q := by
  let u : ℕ → M := fun k ↦ c (p + 1 - k) (q + k)
  have hu : Function.HasFiniteSupport u := hc
  have hv : Function.HasFiniteSupport (fun k ↦ u (k + 1)) :=
    hu.comp_of_injective (by intro a b h; dsimp at h; omega)
  have hpascal := TauCeti.Ring.finsum_neg_one_pow_mul_choose_smul (R := ℤ) p hu
  have h₁ (k : ℕ) : c (p - k + 1) (q + k) = u k := by
    dsimp [u]
    congr 1
    omega
  have h₂ (k : ℕ) : c (p - k) (q + k + 1) = u (k + 1) := by
    dsimp [u]
    congr 1 <;> omega
  simp only [substitute, mulSub_apply, smul_sub, h₁, h₂]
  have hw : Function.HasFiniteSupport
      (fun k : ℕ ↦ ((-1 : ℤ) ^ k * Ring.choose p k) • u k) :=
    hu.smul_right (fun k : ℕ ↦ (-1 : ℤ) ^ k * Ring.choose p k)
  have hwv : Function.HasFiniteSupport
      (fun k : ℕ ↦ ((-1 : ℤ) ^ k * Ring.choose p k) • u (k + 1)) :=
    hv.smul_right (fun k : ℕ ↦ (-1 : ℤ) ^ k * Ring.choose p k)
  rw [finsum_sub_distrib hw hwv]
  exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hpascal)

/-- Every power of the variable difference becomes the corresponding shift. Only the
final antidiagonal's coefficient family is required to have finite support. -/
theorem substitute_mulSub_pow (N : ℕ) (c : FormalDistribution M) (p q : ℤ)
    (hc : Function.HasFiniteSupport (fun k : ℕ ↦ c (p + N - k) (q + k))) :
    substitute ((mulSub ^ N) c) p q = substitute c (p + N) q := by
  induction N generalizing c p with
  | zero => simp [substitute]
  | succ N ih =>
    let u : ℕ → M := fun k ↦ c (p + (N + 1 : ℕ) - k) (q + k)
    have hu : Function.HasFiniteSupport u := hc
    have hv : Function.HasFiniteSupport (fun k ↦ u (k + 1)) :=
      hu.comp_of_injective (by intro a b h; dsimp at h; omega)
    have hdiff : Function.HasFiniteSupport
        (fun k : ℕ ↦ mulSub c (p + N - k) (q + k)) := by
      have heq : (fun k : ℕ ↦ mulSub c (p + N - k) (q + k)) =
          (fun k ↦ u k - u (k + 1)) := by
        funext k
        simp only [mulSub_apply, u, Nat.cast_add, Nat.cast_one]
        congr 1 <;> congr 1 <;> omega
      rw [heq]
      exact hu.sub hv
    rw [pow_succ, AddMonoid.End.coe_mul, Function.comp_apply, ih _ _ hdiff,
      substitute_mulSub]
    · congr 1
      omega
    · simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hc

end AdditiveGroupShift

end TauCeti.FormalDistribution
