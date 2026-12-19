/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Int.DivMod
import Mathlib.Data.Int.Init

/-!
# Bilateral sequences that are periodic up to an automorphism

For an additive automorphism `θ` of `W` and `d : ℕ`, the bilateral sequences `x : ℤ → W`
with `θ (x (i + d)) = x i` form an additive submonoid `twistedPeriodic θ d`. This is the
recurrence `θ (x_i) = x_{i - d}` after the shift `i ↦ i + d`. For `0 < d`, evaluation at the
indices `0, …, d - 1` is an additive equivalence from this submonoid to `Fin d → W`.
The inverse is explicit: `x (j + d * k) = (θ ^ (-k)) (a j)` for all `k : ℤ`, where the power
is taken in the group of permutations of `W`. The equivalence is natural for additive maps
that intertwine the automorphisms.

## Main results

* `TauCeti.twistedPeriodic`: the additive submonoid of sequences with
  `θ (x (i + d)) = x i`.
* `TauCeti.twistedPeriodicEquiv`: evaluation at `0, …, d - 1` as an additive equivalence.
* `TauCeti.twistedPeriodicEquiv_symm_apply_add_mul`: the explicit values of the inverse.
* `TauCeti.twistedPeriodicEquiv_symm_comp`: the inverse commutes with additive maps that
  intertwine the automorphisms.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition II.2.5.
-/

public section

namespace TauCeti

variable {W W' : Type*}

section Aux

private def residue (d : ℕ) (hd : 0 < d) (n : ℤ) : Fin d :=
  ⟨(n % d).toNat, by
    have hp : (0 : ℤ) < d := by exact_mod_cast hd
    exact_mod_cast (Int.toNat_lt (Int.emod_nonneg n (ne_of_gt hp))).mpr
      (Int.emod_lt_of_pos n hp)⟩

private theorem residue_val (d : ℕ) (hd : 0 < d) (n : ℤ) :
    ((residue d hd n).val : ℤ) = n % d :=
  Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))

private theorem residue_add (d : ℕ) (hd : 0 < d) (n : ℤ) :
    residue d hd (n + d) = residue d hd n := by
  have hr : (n + d) % (d : ℤ) = n % d := by simp
  apply Fin.ext
  simp only [residue, hr]

/-- The extension of `a` along the residue classes, using the `(-k)`-th power of `σ`. -/
private def extend (σ : Equiv.Perm W) (d : ℕ) (hd : 0 < d) (a : Fin d → W) (n : ℤ) : W :=
  (σ ^ (-(n / d))) (a (residue d hd n))

private theorem extend_step (σ : Equiv.Perm W) (d : ℕ) (hd : 0 < d) (a : Fin d → W) (n : ℤ) :
    σ (extend σ d hd a (n + d)) = extend σ d hd a n := by
  have hk : (n + d) / (d : ℤ) = n / d + 1 := by
    rw [Int.add_ediv_of_dvd_right (Int.dvd_refl (d : ℤ)), Int.ediv_self (by omega)]
  have h1 : ∀ k : ℤ, -k = 1 + -(k + 1) := fun k ↦ by omega
  simp only [extend]
  rw [hk, residue_add, h1 (n / d), zpow_add, zpow_one, Equiv.Perm.mul_apply]

private theorem zpow_apply_add_mul {σ : Equiv.Perm W} {d : ℕ} (x : ℤ → W)
    (hx : ∀ i, σ (x (i + d)) = x i) (j k : ℤ) : (σ ^ k) (x (j + d * k)) = x j := by
  have hstep : ∀ k : ℤ, (σ ^ (k + 1)) (x (j + d * (k + 1))) = (σ ^ k) (x (j + d * k)) := by
    intro k
    have hi : j + d * (k + 1) = (j + d * k) + d := by
      rw [Int.mul_add, Int.mul_one, Int.add_assoc]
    rw [hi, zpow_add_one, Equiv.Perm.mul_apply, hx]
  induction k with
  | zero => simp
  | succ i ih => exact (hstep i).trans ih
  | pred i ih =>
    have h := hstep (-(i : ℤ) - 1)
    rw [Int.sub_add_cancel] at h
    exact h.symm.trans ih

private theorem apply_add_mul {σ : Equiv.Perm W} {d : ℕ} (x : ℤ → W)
    (hx : ∀ i, σ (x (i + d)) = x i) (j k : ℤ) : x (j + d * k) = (σ ^ (-k)) (x j) :=
  calc x (j + d * k) = (σ ^ (-k)) ((σ ^ k) (x (j + d * k))) := by
        rw [zpow_neg, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    _ = (σ ^ (-k)) (x j) := by rw [zpow_apply_add_mul x hx j k]

end Aux

variable [AddCommMonoid W] [AddCommMonoid W']

/-- The bilateral sequences `x : ℤ → W` with `θ (x (i + d)) = x i` for all `i`. -/
def twistedPeriodic (θ : W ≃+ W) (d : ℕ) : AddSubmonoid (ℤ → W) where
  carrier := {x | ∀ i, θ (x (i + d)) = x i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply, map_add, hx i, hy i]

/-- Membership in `twistedPeriodic θ d` is the recurrence `θ (x (i + d)) = x i`. -/
@[simp]
theorem mem_twistedPeriodic_iff {θ : W ≃+ W} {d : ℕ} {x : ℤ → W} :
    x ∈ twistedPeriodic θ d ↔ ∀ i, θ (x (i + d)) = x i :=
  Iff.rfl

/-- **Evaluation at `0, …, d - 1`.** For `0 < d`, a sequence with `θ (x (i + d)) = x i` is
determined by its first `d` terms, and every `d` initial terms occur. -/
def twistedPeriodicEquiv (θ : W ≃+ W) (d : ℕ) (hd : 0 < d) :
    twistedPeriodic θ d ≃+ (Fin d → W) where
  toFun x j := x.val ((j : ℕ) : ℤ)
  invFun a :=
    ⟨extend θ.toEquiv d hd a, mem_twistedPeriodic_iff.mpr (extend_step θ.toEquiv d hd a)⟩
  left_inv x := by
    apply Subtype.ext
    funext n
    have h := apply_add_mul (σ := θ.toEquiv) (d := d) x.val x.property (n % d) (n / d)
    rw [Int.emod_add_mul_ediv n (d : ℤ)] at h
    simpa only [extend, residue_val] using h.symm
  right_inv a := by
    funext j
    have hr : ((j : ℕ) : ℤ) % d = j :=
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)
    have hk : ((j : ℕ) : ℤ) / d = 0 :=
      Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.isLt)
    have hi : residue d hd ((j : ℕ) : ℤ) = j := by
      apply Fin.ext
      simp [residue, hr]
    simp only [extend, hk, hi, Int.neg_zero, zpow_zero, Equiv.Perm.one_apply]
  map_add' x y := by funext j; rfl

variable {θ : W ≃+ W} {d : ℕ} (hd : 0 < d)

/-- The equivalence reads off the first `d` terms of a sequence. -/
@[simp]
theorem twistedPeriodicEquiv_apply (x : twistedPeriodic θ d) (j : Fin d) :
    twistedPeriodicEquiv θ d hd x j = x.val ((j : ℕ) : ℤ) := (rfl)

/-- The extension of an initial vector has that vector as its first `d` terms. -/
@[simp]
theorem twistedPeriodicEquiv_symm_apply_coe (a : Fin d → W) (j : Fin d) :
    ((twistedPeriodicEquiv θ d hd).symm a).val ((j : ℕ) : ℤ) = a j :=
  congrFun ((twistedPeriodicEquiv θ d hd).apply_symm_apply a) j

/-- **The extension along each residue class, including negative indices.** The term of
index `j + d * k` is the image of `a j` under the `(-k)`-th power of `θ`, in the group of
permutations of `W`. -/
theorem twistedPeriodicEquiv_symm_apply_add_mul (a : Fin d → W) (j : Fin d) (k : ℤ) :
    ((twistedPeriodicEquiv θ d hd).symm a).val (((j : ℕ) : ℤ) + d * k) =
      ((θ.toEquiv : Equiv.Perm W) ^ (-k)) (a j) := by
  have h := apply_add_mul (σ := θ.toEquiv) (d := d) ((twistedPeriodicEquiv θ d hd).symm a).val
    ((twistedPeriodicEquiv θ d hd).symm a).property ((j : ℕ) : ℤ) k
  rw [h, twistedPeriodicEquiv_symm_apply_coe]

/-- **Naturality.** An additive map `f` with `f (θ w) = θ' (f w)` carries the extension of
an initial vector `a` to the extension of `f ∘ a`. -/
theorem twistedPeriodicEquiv_symm_comp {θ' : W' ≃+ W'} (f : W →+ W')
    (hf : ∀ w, f (θ w) = θ' (f w)) (a : Fin d → W) (n : ℤ) :
    ((twistedPeriodicEquiv θ' d hd).symm fun j ↦ f (a j)).val n =
      f (((twistedPeriodicEquiv θ d hd).symm a).val n) := by
  have hy : (fun n ↦ f (((twistedPeriodicEquiv θ d hd).symm a).val n)) ∈
      twistedPeriodic θ' d := by
    refine mem_twistedPeriodic_iff.mpr fun i ↦ ?_
    rw [← hf]
    exact congrArg f (mem_twistedPeriodic_iff.mp ((twistedPeriodicEquiv θ d hd).symm a).property i)
  have key : (twistedPeriodicEquiv θ' d hd).symm (fun j ↦ f (a j)) = ⟨_, hy⟩ := by
    rw [AddEquiv.symm_apply_eq]
    funext j
    exact (congrArg f (twistedPeriodicEquiv_symm_apply_coe hd a j)).symm
  exact congrArg (fun y : twistedPeriodic θ' d ↦ y.val n) key

end TauCeti
