/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.NeZero
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Bilateral sequences that are periodic up to an automorphism

For an additive automorphism `θ` of `W` and `d : ℕ`, the bilateral sequences `x : ℤ → W`
with `θ (x (i + d)) = x i` form an additive submonoid `θ.twistedPeriodic d`. This is the
recurrence `θ (x_i) = x_{i - d}` after the shift `i ↦ i + d`. For `d ≠ 0`, evaluation at the
indices `0, …, d - 1` is an additive equivalence from this submonoid to `Fin d → W`.
The inverse is explicit: `x (k * d + j) = θ⁻ᵏ (a j)` for all `k : ℤ`. Mathlib writes the group
`AddAut W` of additive automorphisms additively, so the power `θ⁻ᵏ` is the multiple `-k • θ`.
The equivalence is natural for additive maps that intertwine the automorphisms.

## Main results

* `AddEquiv.twistedPeriodic`: the additive submonoid of sequences with
  `θ (x (i + d)) = x i`.
* `AddEquiv.apply_mul_add_of_mem_twistedPeriodic`: the values of such a sequence along a residue
  class.
* `AddEquiv.twistedPeriodicEquiv`: evaluation at `0, …, d - 1` as an additive equivalence.
* `AddEquiv.twistedPeriodicEquiv_symm_apply_mul_add`: the explicit values of the inverse.
* `AddEquiv.twistedPeriodicEquiv_symm_comp`: the inverse commutes with additive maps that
  intertwine the automorphisms.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Proposition II.2.5.
-/

public section

namespace AddEquiv

variable {W W' : Type*} [AddZeroClass W] [AddZeroClass W']

/-- The bilateral sequences `x : ℤ → W` with `θ (x (i + d)) = x i` for all `i`. -/
def twistedPeriodic (θ : W ≃+ W) (d : ℕ) : AddSubmonoid (ℤ → W) where
  carrier := {x | ∀ i, θ (x (i + d)) = x i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simp only [Pi.add_apply, map_add, hx i, hy i]

/-- Membership in `θ.twistedPeriodic d` is the recurrence `θ (x (i + d)) = x i`. -/
@[simp]
theorem mem_twistedPeriodic_iff {θ : W ≃+ W} {d : ℕ} {x : ℤ → W} :
    x ∈ θ.twistedPeriodic d ↔ ∀ i, θ (x (i + d)) = x i :=
  Iff.rfl

private theorem apply_neg_add_one_zsmul_apply (θ : W ≃+ W) (k : ℤ) (w : W) :
    θ ((-(k + 1) • θ : AddAut W) w) = (-k • θ : AddAut W) w := by
  have h : (-k • θ : AddAut W) = θ + (-(k + 1) • θ : AddAut W) := by
    rw [← one_add_zsmul]
    congr 1
    omega
  rw [h, AddAut.add_apply]

/-- A sequence with `θ (x (i + d)) = x i` is determined along each residue class modulo `d`:
its term of index `k * d + j` is the image of `x j` under the `(-k)`-th power of `θ`. -/
theorem apply_mul_add_of_mem_twistedPeriodic {θ : W ≃+ W} {d : ℕ} {x : ℤ → W}
    (hx : x ∈ θ.twistedPeriodic d) (k j : ℤ) :
    x (k * d + j) = (-k • θ : AddAut W) (x j) := by
  have hstep : ∀ k : ℤ, θ (x ((k + 1) * d + j)) = x (k * d + j) := fun k ↦ by
    rw [add_one_mul, add_right_comm, mem_twistedPeriodic_iff.1 hx]
  induction k with
  | zero => simp
  | succ i ih =>
    exact θ.injective ((hstep i).trans (ih.trans (apply_neg_add_one_zsmul_apply θ i _).symm))
  | pred i ih =>
    have h₁ := hstep (-i - 1)
    have h₂ := apply_neg_add_one_zsmul_apply θ (-i - 1) (x j)
    rw [sub_add_cancel] at h₁ h₂
    rw [← h₁, ih, h₂]

/-- The extension of `a : Fin d → W` along the residue classes modulo `d`. -/
private def extend (θ : W ≃+ W) (d : ℕ) [NeZero d] (a : Fin d → W) (n : ℤ) : W :=
  (-(Int.divModEquiv d n).1 • θ : AddAut W) (a (Int.divModEquiv d n).2)

private theorem extend_mem_twistedPeriodic (θ : W ≃+ W) (d : ℕ) [NeZero d] (a : Fin d → W) :
    extend θ d a ∈ θ.twistedPeriodic d := by
  refine mem_twistedPeriodic_iff.2 fun n ↦ ?_
  have hn := (Int.divModEquiv d).symm_apply_apply n
  have h : Int.divModEquiv d (n + d) = ((Int.divModEquiv d n).1 + 1, (Int.divModEquiv d n).2) := by
    rw [← Equiv.eq_symm_apply, Int.divModEquiv_symm_apply, add_one_mul, add_right_comm]
    rw [Int.divModEquiv_symm_apply] at hn
    exact congrArg (· + (d : ℤ)) hn.symm
  simp only [extend, h, apply_neg_add_one_zsmul_apply]

/-- **Evaluation at `0, …, d - 1`.** For `d ≠ 0`, a sequence with `θ (x (i + d)) = x i` is
determined by its first `d` terms, and every `d` initial terms occur. -/
def twistedPeriodicEquiv (θ : W ≃+ W) (d : ℕ) [NeZero d] :
    θ.twistedPeriodic d ≃+ (Fin d → W) where
  toFun x j := x.val ((j : ℕ) : ℤ)
  invFun a := ⟨extend θ d a, extend_mem_twistedPeriodic θ d a⟩
  left_inv x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    have h := apply_mul_add_of_mem_twistedPeriodic x.property (Int.divModEquiv d n).1
      ((Int.divModEquiv d n).2 : ℕ)
    rw [← Int.divModEquiv_symm_apply, Equiv.symm_apply_apply] at h
    exact h.symm
  right_inv a := by
    funext j
    have h := (Int.divModEquiv d).apply_symm_apply (0, j)
    rw [Int.divModEquiv_symm_apply, zero_mul, zero_add] at h
    simp only [extend, h, neg_zero, zero_zsmul, AddAut.zero_apply]
  map_add' _ _ := rfl

variable {θ : W ≃+ W} {d : ℕ} [NeZero d]

/-- The equivalence reads off the first `d` terms of a sequence. -/
@[simp]
theorem twistedPeriodicEquiv_apply (x : θ.twistedPeriodic d) (j : Fin d) :
    θ.twistedPeriodicEquiv d x j = x.val ((j : ℕ) : ℤ) := (rfl)

/-- The extension of an initial vector has that vector as its first `d` terms. -/
@[simp]
theorem twistedPeriodicEquiv_symm_apply_coe (a : Fin d → W) (j : Fin d) :
    ((θ.twistedPeriodicEquiv d).symm a).val ((j : ℕ) : ℤ) = a j :=
  congrFun ((θ.twistedPeriodicEquiv d).apply_symm_apply a) j

/-- **The extension along each residue class, including negative indices.** The term of
index `k * d + j` is the image of `a j` under the `(-k)`-th power of `θ`. -/
theorem twistedPeriodicEquiv_symm_apply_mul_add (a : Fin d → W) (k : ℤ) (j : Fin d) :
    ((θ.twistedPeriodicEquiv d).symm a).val (k * d + ((j : ℕ) : ℤ)) =
      (-k • θ : AddAut W) (a j) := by
  rw [apply_mul_add_of_mem_twistedPeriodic ((θ.twistedPeriodicEquiv d).symm a).property,
    twistedPeriodicEquiv_symm_apply_coe]

/-- **Naturality.** An additive map `f` with `f (θ w) = θ' (f w)` carries the extension of
an initial vector `a` to the extension of `f ∘ a`. -/
theorem twistedPeriodicEquiv_symm_comp {θ' : W' ≃+ W'} (f : W →+ W')
    (hf : ∀ w, f (θ w) = θ' (f w)) (a : Fin d → W) (n : ℤ) :
    ((θ'.twistedPeriodicEquiv d).symm fun j ↦ f (a j)).val n =
      f (((θ.twistedPeriodicEquiv d).symm a).val n) := by
  have hy : (fun n ↦ f (((θ.twistedPeriodicEquiv d).symm a).val n)) ∈ θ'.twistedPeriodic d :=
    mem_twistedPeriodic_iff.2 fun i ↦ by
      rw [← hf, mem_twistedPeriodic_iff.1 ((θ.twistedPeriodicEquiv d).symm a).property i]
  have key : (θ'.twistedPeriodicEquiv d).symm (fun j ↦ f (a j)) = ⟨_, hy⟩ := by
    rw [AddEquiv.symm_apply_eq]
    funext j
    exact (congrArg f (twistedPeriodicEquiv_symm_apply_coe a j)).symm
  exact congrArg (fun y : θ'.twistedPeriodic d ↦ y.val n) key

end AddEquiv
